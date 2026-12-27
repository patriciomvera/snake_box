import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s28737 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927833893154439208) (lf 57349) (lf 57349)) (node (lf 15906218149) (lf 1144030866067931220) (lf 15906218149) (lf 15906218149)) (node (lf 62127843418185) (lf 1098968479770247204) (lf 62127843418185) (lf 62127843418185)) (lf 62129856946281)) (node (node (lf 1269899) (lf 954875284275494988) (lf 1269899) (lf 1269899)) (node (lf 1499191) (lf 122606687879206) (lf 1499191) (lf 1499191)) (node (lf 1630359) (lf 7010555471708161441828) (lf 1630359) (lf 1630359)) (lf 17248985305)) (node (node (lf 2080595979) (lf 105564660367400) (lf 2080595979) (lf 2080595979)) (node (lf 17114325175) (lf 801728703729385480) (lf 17114325175) (lf 17114325175)) (node (lf 141302345474257) (lf 9002947953457562779696) (lf 141302345474257) (lf 141302345474257)) (lf 3522833)) (node (node (lf 127005875298439) (lf 954873083708735560) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595131529) (lf 792721504877281294) (lf 128106595131529) (lf 128106595131529)) (lf 13282128667113555558440) (lf 3359067))) (node (node (node (lf 1597579) (lf 139649520787582) (lf 1597579) (lf 1597579)) (node (lf 16040419471) (lf 1008919579114340430) (lf 16040419471) (lf 16040419471)) (node (lf 132505178579145) (lf 1044931881311469616) (lf 132505178579145) (lf 132505178579145)) (lf 141303419363561)) (node (node (lf 9961593097067773902854) (lf 7527028273677414498334) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 105015642841255) (lf 1004403882979688484) (lf 105015642841255) (lf 105015642841255)) (node (lf 761931) (lf 1153029267752779812) (lf 761931) (lf 761931)) (lf 1040507)) (node (node (lf 1810581) (lf 918836589839876136) (lf 1810581) (lf 1810581)) (node (lf 565315) (lf 9002749773083725561864) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1153055656971763762) (lf 1925351) (lf 1925351)) (lf 3309861)) (node (node (lf 31338833158153) (lf 105565600006198) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772278987) (lf 8707800029585975410702) (lf 15772278987) (lf 15772278987)) (lf 7449960491) (lf 3228009))) (node (node (node (lf 13221666949) (lf 12886425763) (lf 13221666949) (lf 13221666949)) (node (lf 16174686381) (lf 7822347340931912024140) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726248130400632900) (lf 140749837697080) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1990771)) (node (node (lf 3422724115) (lf 7379517371482252951582) (lf 3422724115) (lf 3422724115)) (node (lf 12953526455) (lf 1071972721602969648) (lf 12953526455) (lf 12953526455)) (node (lf 2056403) (lf 8560081975002093977638) (lf 2056403) (lf 2056403)) (lf 141304358985919)) (node (node (lf 12953329823) (lf 8265060171711282511912) (lf 12953329823) (lf 12953329823)) (node (lf 8412670172896167502018) (lf 8560081958509419560968) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 8707908142365311565886) (lf 7315693605) (lf 7315693605)) (lf 3359031)) (node (node (lf 101716705222821) (lf 7822338321638029361206) (lf 101716705222821) (lf 101716705222821)) (node (lf 15906480325) (lf 140748226986004) (lf 15906480325) (lf 15906480325)) (lf 13429734148749317144652) (lf 3416479))) (node (node (node (lf 1122313) (lf 113262583898190) (lf 1122313) (lf 1122313)) (node (lf 1089971177395601554) (lf 1004392885984198664) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974919) (lf 1071984265401319528) (lf 974919) (lf 974919)) (lf 8523800631)) (node (node (lf 10671546515) (lf 954868684722700318) (lf 10671546515) (lf 10671546515)) (node (lf 12953575611) (lf 1071986467847127148) (lf 12953575611) (lf 12953575611)) (node (lf 14832804045) (lf 1153051258388316202) (lf 14832804045) (lf 14832804045)) (lf 17248952513)) (node (node (lf 774711505958748292) (lf 109963646435400) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535120437257) (lf 1153025967338799112) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 9003056057440805912656) (lf 7047274535) (lf 7047274535)) (lf 3457357)) (node (node (lf 163834346430498) (lf 139650863153278) (lf 163834346430498) (lf 163834346430498)) (node (lf 8781650092566125297862) (lf 8707800032884510294036) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140203907735787) (lf 878301993499017246)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12483657891) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040468651) (lf 918844288031883336) (lf 16040468651) (lf 16040468651)) (node (lf 7583965261) (lf 828753601639153702) (lf 7583965261) (lf 7583965261)) (lf 62129856913457)) (node (node (lf 13624270987) (lf 954876383787122766) (lf 13624270987) (lf 13624270987)) (node (lf 93696104703966975552176150) (lf 116012436684880) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288981) (lf 6789203550022498926628) (lf 6510288981) (lf 6510288981)) (lf 16443449529)) (node (node (lf 1532059) (lf 954857690277511208) (lf 1532059) (lf 1532059)) (node (lf 106115691389105) (lf 1044923083607834632) (lf 106115691389105) (lf 106115691389105)) (node (lf 9445746397716005191888) (lf 9003056039848619868208) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3473689)) (node (node (lf 31338833174565) (lf 954875282731991116) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769540) (lf 1062937482520002574) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638257833) (lf 3408225))) (node (node (node (lf 1089541) (lf 107215270101046) (lf 1089541) (lf 1089541)) (node (lf 16040583311) (lf 1080980471687282772) (lf 16040583311) (lf 16040583311)) (node (lf 1080978823360118984) (lf 140749300826160) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 141303419347177)) (node (node (lf 113810124955783) (lf 819749700785061918) (lf 113810124955783) (lf 113810124955783)) (node (lf 135801968418983) (lf 1044957720103157796) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007691) (lf 1153035864822644772) (lf 1007691) (lf 1007691)) (lf 16846315707)) (node (node (lf 10551960965571011592206) (lf 1080966176425508904) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 7674593206973476683784) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 8781587028970692018232) (lf 1990891) (lf 1990891)) (lf 3227943)) (node (node (lf 57728186064937) (lf 954865387798429750) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939109294114947140) (lf 1153051256509267982) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906726059) (lf 3342703))) (node (node (node (lf 2617319431) (lf 112163273785420) (lf 2617319431) (lf 2617319431)) (node (lf 132503030833321) (lf 8855392030659290234956) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311307415701) (lf 1071961175657136190) (lf 119311307415701) (lf 119311307415701)) (lf 16443662515)) (node (node (lf 7748434236364146507923) (lf 8855256897381701435422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276715) (lf 950373883738456132) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056347) (lf 8560118003799113007142) (lf 2056347) (lf 2056347)) (lf 140204310388927)) (node (node (lf 303139) (lf 9371900844932887904296) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 7674647250169005228040) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 1153051259730493502) (lf 16443580645) (lf 16443580645)) (lf 3547567)) (node (node (lf 128104447385737) (lf 8855364996966898057270) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929465414) (lf 7674584206371291693076) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507057823917) (lf 3359103))) (node (node (node (lf 598025) (lf 123158188548192) (lf 598025) (lf 598025)) (node (lf 417829) (lf 1004403881100640264) (lf 417829) (lf 417829)) (node (lf 1777875) (lf 1099008062188847212) (lf 1777875) (lf 1777875)) (lf 2023607)) (node (node (lf 12282159239) (lf 9371846796239801221150) (lf 12282159239) (lf 12282159239)) (node (lf 106115691372703) (lf 140753462091886) (lf 106115691372703) (lf 106115691372703)) (node (lf 778319) (lf 8707691961886615994416) (lf 778319) (lf 778319)) (lf 3219847)) (node (node (lf 1368103) (lf 123157785968736) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 8781587002582412951560) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 1153051260938453072) (lf 15638257863) (lf 15638257863)) (lf 3440975)) (node (node (lf 15772000427) (lf 1080973874214862920) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092016033906830) (lf 1153052356423565332) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192058063) (lf 918841536971112478)))) (node (node (node (node (lf 1335429) (lf 12886310979) (lf 1335429) (lf 1335429)) (node (lf 12819243151) (lf 1080973874617516104) (lf 12819243151) (lf 12819243151)) (node (lf 7584096337) (lf 1098969579281874982) (lf 7584096337) (lf 7584096337)) (lf 62129722499121)) (node (node (lf 1417349) (lf 1008922877850550356) (lf 1417349) (lf 1417349)) (node (lf 101717107957927) (lf 129757338665068) (lf 101717107957927) (lf 101717107957927)) (node (lf 794713) (lf 7674674287159932289060) (lf 794713) (lf 794713)) (lf 15638143161)) (node (node (lf 12550627475) (lf 837769597523771432) (lf 12550627475) (lf 12550627475)) (node (lf 106115288670369) (lf 6125057697579801018376) (lf 106115288670369) (lf 106115288670369)) (node (lf 876647) (lf 1153051258790969392) (lf 876647) (lf 876647)) (lf 3408159)) (node (node (lf 26940786663433) (lf 1008919577772163150) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769480) (lf 1153011674090078222) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15638241449) (lf 3514795))) (node (node (node (lf 1122437) (lf 954870335600754742) (lf 1122437) (lf 1122437)) (node (lf 1071961176731369614) (lf 1144046259633373296) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 696403) (lf 1071954578587369522) (lf 696403) (lf 696403)) (lf 132506789224625)) (node (node (lf 3288457225) (lf 918828892587393054) (lf 3288457225) (lf 3288457225)) (node (lf 9076626847213796245654) (lf 950373881725190182) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 1153051257985663012) (lf 1827037) (lf 1827037)) (lf 1711434936395595868)) (node (node (lf 88521357582479) (lf 927847087629516840) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681115941660810297348) (lf 1153012773199069192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 1153049060304551992) (lf 1990819) (lf 1990819)) (lf 3162411)) (node (node (lf 101716168335525) (lf 900825490804768822) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249124504285802504260) (lf 747685509006147604) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 16846250155) (lf 3482023))) (node (node (node (lf 11208302727) (lf 131953878917232) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 9371900865823608832078) (lf 1466419) (lf 1466419)) (node (lf 8117540287063797563540) (lf 1044942876427747396) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2007157)) (node (node (lf 696341) (lf 918836589168787486) (lf 696341) (lf 696341)) (node (lf 1126004372998078634) (lf 1071972723750453328) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321741) (lf 1153035864956862502) (lf 6510321741) (lf 6510321741)) (lf 9445881518900173848766)) (node (node (lf 1351843) (lf 900819992575541302) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 7674674271766769500168) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 1153035866970128452) (lf 15906676933) (lf 15906676933)) (lf 3408201)) (node (node (lf 128105521160329) (lf 9371954895824997842998) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644899552838074382) (lf 1153018271562596372) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1080994218402152620) (lf 3473791))) (node (node (node (lf 110512261111941) (lf 139650862964862) (lf 110512261111941) (lf 110512261111941)) (node (lf 466981) (lf 140746615939080) (lf 466981) (lf 466981)) (node (lf 1777815) (lf 6494001601647080685604) (lf 1777815) (lf 1777815)) (lf 17114783927)) (node (node (lf 1261038683465875464) (lf 9371864810638310735902) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 140200686117023) (lf 7674485120582419595272) (lf 140200686117023) (lf 140200686117023)) (node (lf 1827023) (lf 8781505959779352690736) (lf 1827023) (lf 1827023)) (lf 3326211)) (node (node (lf 88859811120682653817520134) (lf 112163072344140) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514274869385) (lf 8781695088973470040072) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 1153051262549065832) (lf 16040911015) (lf 16040911015)) (lf 3375445)) (node (node (lf 15772115115) (lf 1080976073238118476) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434573) (lf 801730904363253796) (lf 62127843434573) (lf 62127843434573)) (lf 16175194319) (lf 1144003926154002462)))) (node (node (node (node (lf 1335431) (lf 113262785298510) (lf 1335431) (lf 1335431)) (node (lf 11476983951) (lf 1008918479602712652) (lf 11476983951) (lf 11476983951)) (node (lf 123709085573321) (lf 140748898172970) (lf 123709085573321) (lf 123709085573321)) (lf 13577312604388730732592)) (node (node (lf 1171471) (lf 774711505487986718) (lf 1171471) (lf 1171471)) (node (lf 105015777091735) (lf 1004393987374891044) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777877) (lf 9002839860469435924516) (lf 1777877) (lf 1777877)) (lf 1108019664322756792)) (node (node (lf 1269909) (lf 8264961092519480180776) (lf 1269909) (lf 1269909)) (node (lf 1153027620231119024) (lf 7010501413119470108680) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925349) (lf 1153022671622438962) (lf 1925349) (lf 1925349)) (lf 3522847)) (node (node (lf 57727112241161) (lf 1144030865128407124) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181279307) (lf 1153018271159943182) (lf 7181279307) (lf 7181279307)) (lf 15638012073) (lf 3228003))) (node (node (node (lf 1220741) (lf 1080963977066709046) (lf 1220741) (lf 1220741)) (node (lf 7583703081) (lf 8855355999663247949896) (lf 7583703081) (lf 7583703081)) (node (lf 1990867) (lf 936849888300892216) (lf 1990867) (lf 1990867)) (lf 8892402629997261095088)) (node (node (lf 149538950201352) (lf 1080958479173025822) (lf 149538950201352) (lf 149538950201352)) (node (lf 466999) (lf 1044951123838697520) (lf 466999) (lf 466999)) (node (lf 1810587) (lf 1153014974235623462) (lf 1810587) (lf 1810587)) (lf 14093884496544365527102)) (node (node (lf 8191210140627843104918) (lf 1144019869743693864) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713432342661) (lf 6789194527430081380360) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 1153052358839484472) (lf 7315726437) (lf 7315726437)) (lf 3326251)) (node (node (lf 97318121824393) (lf 1008911881861857334) (lf 97318121824393) (lf 97318121824393)) (node (lf 15906480331) (lf 936836693356052500) (lf 15906480331) (lf 15906480331)) (lf 7315742797) (lf 3187075))) (node (node (node (lf 13355835527) (lf 109964250579016) (lf 13355835527) (lf 13355835527)) (node (lf 133602945163411) (lf 9372026976508780085344) (lf 133602945163411) (lf 133602945163411)) (node (lf 729159) (lf 1071971071261786192) (lf 729159) (lf 729159)) (lf 134706416615636)) (node (node (lf 1237015) (lf 1144016570537721886) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 1062977069569114216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761933) (lf 8707655929791062081578) (lf 761933) (lf 761933)) (lf 17249067201)) (node (node (lf 1351717) (lf 1008906383632629814) (lf 1351717) (lf 1351717)) (node (lf 15503777927) (lf 9002839845076273135624) (lf 15503777927) (lf 15503777927)) (node (lf 15369543845) (lf 1153052359644790852) (lf 15369543845) (lf 15369543845)) (lf 3539273)) (node (node (lf 8560118005452542083208) (lf 113262584086606) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 131405666967751) (lf 1153019371074240532) (lf 131405666967751) (lf 131405666967751)) (lf 1957999) (lf 878294296917508126))) (node (node (node (lf 109962438189190) (lf 1008916280780783688) (lf 109962438189190) (lf 109962438189190)) (node (lf 303125) (lf 950357387842568212) (lf 303125) (lf 303125)) (node (lf 1827015) (lf 8781397866791225835556) (lf 1827015) (lf 1827015)) (lf 17249001705)) (node (node (lf 1261056277933637640) (lf 8855446048566051340318) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12819325087) (lf 738678308946083848) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517712) (lf 1153029268558086192) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293455)) (node (node (lf 100616656707719) (lf 131954281644144) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035269) (lf 1153002877996924942) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 1153055660864077932) (lf 1908841) (lf 1908841)) (lf 3490133)) (node (node (lf 130303739125925) (lf 1080977172749746254) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192783) (lf 936838893184614436) (lf 62128917192783) (lf 62128917192783)) (lf 16040911055) (lf 102265857007656))))) (node (node (node (node (node (lf 90117) (lf 927848736896958504) (lf 90117) (lf 90117)) (node (lf 1062946280693907620) (lf 1080987068354396256) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436448841) (lf 140748495519780) (lf 5436448841) (lf 5436448841)) (lf 62129856946257)) (node (node (lf 1400971) (lf 1008918479804039244) (lf 1400971) (lf 1400971)) (node (lf 34638441930791) (lf 116010289201200) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023575) (lf 7674638258362913259556) (lf 2023575) (lf 2023575)) (lf 17248985273)) (node (node (lf 1302683) (lf 900814494748966952) (lf 1302683) (lf 1302683)) (node (lf 140200551833759) (lf 828750301493657608) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709890896033) (lf 1153035865627951152) (lf 123709890896033) (lf 123709890896033)) (lf 3375385)) (node (node (lf 8486322021408760414342) (lf 1008916279237279816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668971721) (lf 801728704132038670) (lf 128107668971721) (lf 128107668971721)) (lf 16175145191) (lf 3391835))) (node (node (node (lf 1335443) (lf 139651064365182) (lf 1335443) (lf 1335443)) (node (lf 12819161231) (lf 1080977173152399438) (lf 12819161231) (lf 12819161231)) (node (lf 132506252353741) (lf 1062946279820984368) (lf 132506252353741) (lf 132506252353741)) (lf 132507192074449)) (node (node (lf 10671480971) (lf 8264898036627138740254) (lf 10671480971) (lf 10671480971)) (node (lf 105015642841239) (lf 950373881590972452) (lf 105015642841239) (lf 105015642841239)) (node (lf 1007709) (lf 8560226089090658467876) (lf 1007709) (lf 1007709)) (lf 17114816755)) (node (node (lf 120957017735316) (lf 927843789094633512) (lf 120957017735316) (lf 120957017735316)) (node (lf 1614019) (lf 1153011673687425032) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 7674701319752812838968) (lf 1990887) (lf 1990887)) (lf 3326245)) (node (node (lf 57728185999397) (lf 900822192269885494) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893197963) (lf 8781587005880947834894) (lf 13893197963) (lf 13893197963)) (lf 16040960235) (lf 3342697))) (node (node (node (lf 13221798021) (lf 12886425667) (lf 13221798021) (lf 13221798021)) (node (lf 12953460905) (lf 8265069198701746569292) (lf 12953460905) (lf 12953460905)) (node (lf 102762089264516544363790356) (lf 936853186835775550) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 111830139851395719213236274)) (node (node (lf 10134659219) (lf 7527091324072197799966) (lf 10134659219) (lf 10134659219)) (node (lf 12416639145) (lf 140751649767472) (lf 12416639145) (lf 12416639145)) (node (lf 1728667) (lf 8707655927592038826022) (lf 1728667) (lf 1728667)) (lf 141304358887615)) (node (node (lf 15100813471) (lf 8855355982071061905448) (lf 15100813471) (lf 15100813471)) (node (lf 7822338331541218279556) (lf 8707655911099364409352) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 8781695118660283990078) (lf 7852564517) (lf 7852564517)) (lf 3424567)) (node (node (lf 128104984289445) (lf 8265060179407863906358) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906611405) (lf 6567779561946705330196) (lf 15906611405) (lf 15906611405)) (lf 132507057873069) (lf 3473789))) (node (node (node (lf 73735) (lf 113262785462350) (lf 73735) (lf 73735)) (node (lf 1089973376418857106) (lf 1004393985495842824) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 581655) (lf 1099005863165591656) (lf 581655) (lf 581655)) (lf 2023667)) (node (node (lf 12282159251) (lf 1008911880251244574) (lf 12282159251) (lf 12282159251)) (node (lf 106115691405471) (lf 140753326932051) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810645) (lf 8707664940288851722288) (lf 1810645) (lf 1810645)) (lf 17248821441)) (node (node (lf 1026915284316102818) (lf 112162669690956) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729259970569) (lf 1153029265873731592) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 1153049061915164752) (lf 7449927719) (lf 7449927719)) (lf 3490125)) (node (node (lf 1342130965958639626) (lf 927851486883987528) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8191291231262545068174) (lf 1153035863748902932) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507192090831) (lf 107214867251230)))) (node (node (node (node (lf 1106053) (lf 13087752364) (lf 1106053) (lf 1106053)) (node (lf 12819243175) (lf 927851487286640712) (lf 12819243175) (lf 12819243175)) (node (lf 62128917192777) (lf 855775199403425830) (lf 62128917192777) (lf 62128917192777)) (lf 62129856716849)) (node (node (lf 13624500363) (lf 1008919579315667022) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407757334) (lf 122609506451536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 7010564478907416199204) (lf 5973385289) (lf 5973385289)) (lf 17248887001)) (node (node (lf 10671579283) (lf 1008900885806055464) (lf 10671579283) (lf 10671579283)) (node (lf 106115691389089) (lf 1062937482117349384) (lf 106115691389089) (lf 106115691389089)) (node (lf 8302034753247350751392) (lf 1153049059767681072) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3490073)) (node (node (lf 22542605918217) (lf 1008918478260535372) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 1071944681774759950) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16175145189) (lf 3440993))) (node (node (node (lf 1409359877) (lf 900827140072210486) (lf 1409359877) (lf 1409359877)) (node (lf 855780697633505422) (lf 1144030866470584404) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1080987069898670284) (lf 828760198708920370) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 132507057856721)) (node (node (lf 13892706439) (lf 102266125402142) (lf 13892706439) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 140751649669156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 614427) (lf 8781695104366632828964) (lf 614427) (lf 614427)) (lf 16846250171)) (node (node (lf 10551960982613777399830) (lf 1144016571208810536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 8560036922513145774088) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 9002947957855609290808) (lf 1925315) (lf 1925315)) (lf 3326247)) (node (node (lf 57727649128457) (lf 1008908583326974006) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249052440094493458500) (lf 1153052356020912142) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 16846282987) (lf 3375473))) (node (node (node (lf 2617368583) (lf 113262785413198) (lf 2617368583) (lf 2617368583)) (node (lf 132504104607917) (lf 9371900864724097204300) (lf 132504104607917) (lf 132504104607917)) (node (lf 134704738771093) (lf 1098982773421408318) (lf 134704738771093) (lf 134704738771093)) (lf 16577880243)) (node (node (lf 1220629) (lf 9371765731446508404766) (lf 1220629) (lf 1220629)) (node (lf 138001528610995) (lf 140751649931332) (lf 138001528610995) (lf 138001528610995)) (node (lf 9224371956932425629850) (lf 8781478932684030279718) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445881521099734106334)) (node (node (lf 319523) (lf 9372026945722454507560) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 9002812823478508863496) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 1153052359242137662) (lf 15638241477) (lf 15638241477)) (lf 3293509)) (node (node (lf 101716705222793) (lf 8265096208204882935862) (lf 101716705222793) (lf 101716705222793)) (node (lf 100948774286038799349235726) (lf 9002749779680795328532) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507057627309) (lf 3383707))) (node (node (node (lf 4899282953) (lf 123158390112352) (lf 4899282953) (lf 4899282953)) (node (lf 417813) (lf 1044951121154342920) (lf 417813) (lf 417813)) (node (lf 1827033) (lf 140753327358060) (lf 1827033) (lf 1827033)) (lf 17114783987)) (node (node (lf 819742003734659206) (lf 7822338308443889827870) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117047) (lf 720654014831771656) (lf 140200686117047) (lf 140200686117047)) (node (lf 1040479) (lf 1153022671488221232) (lf 1040479) (lf 1040479)) (lf 3227907)) (node (node (lf 10846928731713944436742) (lf 131953878990960) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99135754527527676485861384) (lf 9002947931467330224136) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 1153052360450097232) (lf 15638257831) (lf 15638257831)) (lf 3457359)) (node (node (lf 102815948431499) (lf 1144024268998164552) (lf 102815948431499) (lf 102815948431499)) (node (lf 1712209) (lf 1153055654958497812) (lf 1712209) (lf 1712209)) (lf 16175194343) (lf 927848736225869854)))) (node (node (node (node (lf 1597573) (lf 13087801516) (lf 1597573) (lf 1597573)) (node (lf 16040583345) (lf 1144024269400817736) (lf 16040583345) (lf 16040583345)) (node (lf 114912858317001) (lf 140748629737510) (lf 114912858317001) (lf 114912858317001)) (lf 62129454063665)) (node (node (lf 1679493) (lf 1080987068958376032) (lf 1679493) (lf 1679493)) (node (lf 101717107957911) (lf 134155385176180) (lf 101717107957911) (lf 101717107957911)) (node (lf 729161) (lf 8560118002699601379364) (lf 729161) (lf 729161)) (lf 1153056760913527000)) (node (node (lf 12550627467) (lf 864791195287994408) (lf 12550627467) (lf 12550627467)) (node (lf 141300197695649) (lf 6493992579054663139336) (lf 141300197695649) (lf 141300197695649)) (node (lf 876611) (lf 1153052358302613552) (lf 876611) (lf 876611)) (lf 3440927)) (node (node (lf 57727649128487) (lf 1144027566593523790) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443753096) (lf 1153014972625010702) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16175145161) (lf 3539297))) (node (node (node (lf 10000343173) (lf 1008906383028650038) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176731336846) (lf 7600977402648716738632) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 942163) (lf 1098976176351641650) (lf 942163) (lf 942163)) (lf 141303419117745)) (node (node (lf 5435940873) (lf 927836091842150430) (lf 5435940873) (lf 5435940873)) (node (lf 9076653869361651826838) (lf 1044957720237375526) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 1153052357497307172) (lf 1810643) (lf 1810643)) (lf 2089087)) (node (node (lf 105014166282391) (lf 954868685393788968) (lf 105014166282391) (lf 105014166282391)) (node (lf 97926681115943859833552900) (lf 6789167505832317108232) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1597603) (lf 8781713129760258621496) (lf 1597603) (lf 1597603)) (lf 3195179)) (node (node (lf 92919941079177) (lf 918839889314283574) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027432139) (lf 801728704534691860) (lf 14027432139) (lf 14027432139)) (lf 15772246187) (lf 3424627))) (node (node (node (lf 13355786375) (lf 131954483085424) (lf 13355786375) (lf 13355786375)) (node (lf 7717969971) (lf 8855446074954330406990) (lf 7717969971) (lf 7717969971)) (node (lf 9003002018649834406036) (lf 140750643003460) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 958549)) (node (node (lf 14295408787) (lf 954865386187816990) (lf 14295408787) (lf 14295408787)) (node (lf 1126004372998078618) (lf 1098994321514725456) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 794717) (lf 8781695105466144456742) (lf 794717) (lf 794717)) (lf 9408965512754617893054)) (node (node (lf 1368227) (lf 918834391085056054) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 8560117987306438590472) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 8707908145663846449220) (lf 15906676901) (lf 15906676901)) (lf 3424585)) (node (node (lf 6789194545579406164104) (lf 9372026953419035902006) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912858300615) (lf 6789203541226405904404) (lf 114912858300615) (lf 114912858300615)) (lf 1080994218401956012) (lf 3506559))) (node (node (node (lf 92368171745412) (lf 139651064529022) (lf 92368171745412) (lf 92368171745412)) (node (lf 466965) (lf 950373880114577422) (lf 466965) (lf 466965)) (node (lf 1728711) (lf 6789149506826970382372) (lf 1728711) (lf 1728711)) (lf 16577781943)) (node (node (lf 1261056275651919880) (lf 8265069173412979130398) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12819325111) (lf 1152999579059339272) (lf 12819325111) (lf 12819325111)) (node (lf 2089183) (lf 1153025970023153712) (lf 2089183) (lf 2089183)) (lf 3350935)) (node (node (lf 12282306727) (lf 113262583971918) (lf 12282306727) (lf 12282306727)) (node (lf 128107132035271) (lf 1153049057083326472) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 1153052362060709992) (lf 16577781927) (lf 16577781927)) (lf 3391829)) (node (node (lf 8633913990596238000266) (lf 1144026468021420108) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465229) (lf 828752502127525924) (lf 5436465229) (lf 5436465229)) (lf 17114718443) (lf 1144021518340046878)))) (node (node (node (node (lf 1597575) (lf 123156846370912) (lf 1597575) (lf 1597575)) (node (lf 16040419495) (lf 1080976073640771660) (lf 16040419495) (lf 16040419495)) (node (lf 132505178595529) (lf 801737501433020464) (lf 132505178595529) (lf 132505178595529)) (lf 132507192107241)) (node (node (lf 2080497675) (lf 6715371534432717832222) (lf 2080497675) (lf 2080497675)) (node (lf 135802505339063) (lf 950356289404665892) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272265) (lf 1153022670682914852) (lf 15101272265) (lf 15101272265)) (lf 1153056760108089528)) (node (node (lf 1319061) (lf 8855256902879259574312) (lf 1319061) (lf 1319061)) (node (lf 1153027620231119008) (lf 7674584199774221926408) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990885) (lf 1153025970157371442) (lf 1990885) (lf 1990885)) (lf 3178789)) (node (node (lf 31339370061861) (lf 1080987067414872160) (lf 31339370061861) (lf 31339370061861)) (node (lf 5167996939) (lf 8781505941087655018510) (lf 5167996939) (lf 5167996939)) (lf 8855486620552901755048) (lf 3342691))) (node (node (node (lf 1351813) (lf 1080963973643788342) (lf 1351813) (lf 1351813)) (node (lf 167133284016168) (lf 8855365006862502707272) (lf 167133284016168) (lf 167133284016168)) (node (lf 1728659) (lf 1044936279357980728) (lf 1728659) (lf 1728659)) (lf 9445818464107209818288)) (node (node (lf 149538950479886) (lf 1144008873956327454) (lf 149538950479886) (lf 149538950479886)) (node (lf 3825655849) (lf 1044957720908464176) (lf 3825655849) (lf 3825655849)) (node (lf 2056415) (lf 6789194543922755797030) (lf 2056415) (lf 2056415)) (lf 14093884494345342271550)) (node (node (lf 8191210140627843104910) (lf 7527172394363048755240) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377215173) (lf 7010555456314998652936) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 1153055657374416952) (lf 7852597349) (lf 7852597349)) (lf 3178801)) (node (node (lf 101716168335497) (lf 1080969475899916342) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027432133) (lf 1044923084413141012) (lf 14027432133) (lf 14027432133)) (lf 7584194661) (lf 3219847))) (node (node (node (lf 11208417415) (lf 112163072270412) (lf 11208417415) (lf 11208417415)) (node (lf 133603213598867) (lf 116009215262728) (lf 133603213598867) (lf 133603213598867)) (node (lf 974937) (lf 1098992669026058320) (lf 974937) (lf 974937)) (lf 2023543)) (node (node (lf 253975) (lf 900825489194156062) (lf 253975) (lf 253975)) (node (lf 1564735) (lf 1071984268823871592) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1153018273038991402) (lf 15101305045) (lf 15101305045)) (lf 141304358904033)) (node (node (lf 10773348921001831055364) (lf 1080963977670688822) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486430125394151096454) (lf 1153022668803866632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041038983332) (lf 1153055658179723332) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375437)) (node (node (lf 8560118009301034123400) (lf 116561118969940) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912858267791) (lf 9002839851673342902292) (lf 114912858267791) (lf 114912858267791)) (lf 69826572574799) (lf 94568940027934))) (node (node (node (lf 109962438189188) (lf 1144024269602144328) (lf 109962438189188) (lf 109962438189188)) (node (lf 958501) (lf 1004403881905946644) (lf 958501) (lf 958501)) (node (lf 2023647) (lf 1153012775078117412) (lf 2023647) (lf 2023647)) (lf 17249001657)) (node (node (lf 1261056277933621256) (lf 9372026940224896368670) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 17114325179) (lf 747685508200841224) (lf 17114325179) (lf 17114325179)) (node (lf 12986944728738600517712) (lf 8560226095687728234544) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375377)) (node (node (lf 12282290311) (lf 139650863038590) (lf 12282290311) (lf 12282290311)) (node (lf 114912455598217) (lf 738678309348737038) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 1153055660998295662) (lf 62129453998121) (lf 62129453998121)) (lf 3539285)) (node (node (lf 15906218155) (lf 1144027567533047886) (lf 15906218155) (lf 15906218155)) (node (lf 6510223439) (lf 1044925284241702948) (lf 6510223439) (lf 6510223439)) (lf 17114718415) (lf 107214867333160))))) (node (node (node (node (node (lf 90119) (lf 1008913530189774888) (lf 90119) (lf 90119)) (node (lf 11879669927) (lf 1144037463137697888) (lf 11879669927) (lf 11879669927)) (node (lf 62128917192781) (lf 792724804620124198) (lf 62128917192781) (lf 62128917192781)) (lf 62129856946225)) (node (node (lf 1663115) (lf 1080976073842098252) (lf 1663115) (lf 1663115)) (node (lf 34638307680295) (lf 122607358967856) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002143725928598) (lf 8560081973902582349860) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16443580633)) (node (node (lf 1269907) (lf 918828893258481704) (lf 1269907) (lf 1269907)) (node (lf 17114325151) (lf 882793497022201864) (lf 17114325151) (lf 17114325151)) (node (lf 123709622460577) (lf 8707908134668730171440) (lf 123709622460577) (lf 123709622460577)) (lf 3408153)) (node (node (lf 1384489) (lf 1080973873275338824) (lf 1384489) (lf 1384489)) (node (lf 119311039013001) (lf 936836692953399310) (lf 119311039013001) (lf 119311039013001)) (lf 132506789404841) (lf 3318163))) (node (node (node (lf 1597587) (lf 107214867447862) (lf 1597587) (lf 1597587)) (node (lf 16040583335) (lf 1144027567935701070) (lf 16040583335) (lf 16040583335)) (node (lf 132506252353737) (lf 1071953479075741744) (lf 132506252353737) (lf 132506252353737)) (lf 141303419363537)) (node (node (lf 13892706443) (lf 8855193846986918133790) (lf 13892706443) (lf 13892706443)) (node (lf 135802505322675) (lf 1004417077119418404) (lf 135802505322675) (lf 135802505322675)) (node (lf 761883) (lf 8707800041680603316260) (lf 761883) (lf 761883)) (lf 17114816747)) (node (node (lf 1302559) (lf 954865386858905640) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 6494001586253917896712) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 8560226100085774745656) (lf 1892547) (lf 1892547)) (lf 3162407)) (node (node (lf 57727112224777) (lf 918836590779400246) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634004080183119200394) (lf 1153035863346249742) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846266603) (lf 3178861))) (node (node (node (lf 1105927) (lf 13087801530) (lf 1105927) (lf 1105927)) (node (lf 16174686377) (lf 8855365009061525962828) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726248130400632852) (lf 1044939577892864062) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577896691)) (node (node (lf 12013707411) (lf 7822239229252087496734) (lf 12013707411) (lf 12013707411)) (node (lf 12953526441) (lf 140752455073840) (lf 12953526441) (lf 12953526441)) (node (lf 2056395) (lf 1153018272770555942) (lf 2056395) (lf 2056395)) (lf 140204578889967)) (node (node (lf 15101075617) (lf 9371864816135868874792) (lf 15101075617) (lf 15101075617)) (node (lf 8412634141899923931268) (lf 1153018270757289992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 1153049060707205182) (lf 6778560549) (lf 6778560549)) (lf 3506487)) (node (node (lf 101716168319113) (lf 8855355989767643299894) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854109071898132676) (lf 6789140490831622602772) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 130307900154029) (lf 3506557))) (node (node (node (lf 73733) (lf 116561118781524) (lf 73733) (lf 73733)) (node (lf 8929061901273685835922) (lf 950356287525617672) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 974871) (lf 140753058922600) (lf 974871) (lf 974871)) (lf 2089207)) (node (node (lf 10671546503) (lf 1080969474289303582) (lf 10671546503) (lf 10671546503)) (node (lf 140200686117051) (lf 140753327775852) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810637) (lf 7674674293757002055728) (lf 1810637) (lf 1810637)) (lf 1157564758318907584)) (node (node (lf 1026913085091496068) (lf 113262181318734) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729796874249) (lf 8560226073697495678984) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 8781713142954398154832) (lf 16040927463) (lf 16040927463)) (lf 3359055)) (node (node (lf 12550774955) (lf 954873084648259656) (lf 12550774955) (lf 12550774955)) (node (lf 8781650092566125297806) (lf 1153049057888632852) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16175194347) (lf 105564056305694)))) (node (node (node (node (lf 1138821) (lf 12886310947) (lf 1138821) (lf 1138821)) (node (lf 11879637135) (lf 954873085050912840) (lf 11879637135) (lf 11879637135)) (node (lf 6510223433) (lf 936839992696242214) (lf 6510223433) (lf 6510223433)) (lf 62129722695761)) (node (node (lf 1417355) (lf 1080977171206242382) (lf 1417355) (lf 1417355)) (node (lf 93696104730988573316399126) (lf 127558315409512) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 729173) (lf 9002812838871671652388) (lf 729173) (lf 729173)) (lf 17248886969)) (node (node (lf 10671579275) (lf 1080958479844114472) (lf 10671579275) (lf 10671579275)) (node (lf 141300197744825) (lf 1098966279136378888) (lf 141300197744825) (lf 141300197744825)) (node (lf 9445746397716005191840) (lf 8781713125362212110384) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3522841)) (node (node (lf 57727112241189) (lf 1144026467081896012) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 1098966279539032078) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132506789388457) (lf 3473761))) (node (node (node (lf 2483101701) (lf 918841538581725238) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176731369638) (lf 1080987068757049440) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1080987069898670280) (lf 936846589766008882) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 141303419347153)) (node (node (lf 13892837519) (lf 105564660285470) (lf 13892837519) (lf 13892837519)) (node (lf 9076653869361651925158) (lf 950356289538883622) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007643) (lf 1153049058962374692) (lf 1007643) (lf 1007643)) (lf 1144052310303654074)) (node (node (lf 10551960982613777399822) (lf 900825489865244712) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115943860034904130) (lf 8707610875103090622472) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925283) (lf 1153035866164822072) (lf 1925283) (lf 1925283)) (lf 3424553)) (node (node (lf 57728185999369) (lf 1080966177365033014) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249124497688531386436) (lf 1153055654555844622) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16040943819) (lf 3408241))) (node (node (node (lf 9597689991) (lf 123157785895008) (lf 9597689991) (lf 9597689991)) (node (lf 132504104607913) (lf 8855446073854818779212) (lf 132504104607913) (lf 132504104607913)) (node (lf 134704470204565) (lf 140750240350270) (lf 134704470204565) (lf 134704470204565)) (lf 16846315699)) (node (node (lf 5704425491) (lf 105565599809566) (lf 5704425491) (lf 5704425491)) (node (lf 138001260109995) (lf 1044951125986181200) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 1153025969352065062) (lf 1810525) (lf 1810525)) (lf 9445881521099733975230)) (node (node (lf 352291) (lf 102266796605494) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 1153019370268934152) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 1153055657777070142) (lf 15638241445) (lf 15638241445)) (lf 3342661)) (node (node (lf 128105521225897) (lf 8855392018564662329398) (lf 128105521225897) (lf 128105521225897)) (node (lf 100949364644900102929465358) (lf 1153011674492731412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 130307497500845) (lf 3408255))) (node (node (node (lf 4899282953) (lf 131954281570416) (lf 4899282953) (lf 4899282953)) (node (lf 958515) (lf 1044957718224109576) (lf 958515) (lf 958515)) (node (lf 1777863) (lf 140753461575790) (lf 1777863) (lf 1777863)) (lf 16577880247)) (node (node (lf 3825393673) (lf 8265060166213724373022) (lf 3825393673) (lf 3825393673)) (node (lf 12953575583) (lf 6789041405042750504968) (lf 12953575583) (lf 12953575583)) (node (lf 778271) (lf 8560145030894435418160) (lf 778271) (lf 778271)) (lf 3252619)) (node (node (lf 10847144912192706764834) (lf 139650460385406) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 114912455614661) (lf 1153035862943596552) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 1153055658985029712) (lf 16577847527) (lf 16577847527)) (lf 3490127)) (node (node (lf 129205167038635) (lf 954875283671515212) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523156041) (lf 747687708834709540) (lf 44535523156041) (lf 44535523156041)) (lf 140203907735759) (lf 1008913529518686238)))) (node (node (node (node (lf 1138823) (lf 109964250415176) (lf 1138823) (lf 1138823)) (node (lf 16040468623) (lf 927853686309896268) (lf 16040468623) (lf 16040468623)) (node (lf 123709085573325) (lf 792727003643379754) (lf 123709085573325) (lf 123709085573325)) (lf 13577312605488510992464)) (node (node (lf 1679533) (lf 1144037463741677664) (lf 1679533) (lf 1679533)) (node (lf 135802102669491) (lf 17181597856) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272277) (lf 8707691955289546227748) (lf 15101272277) (lf 15101272277)) (lf 1153056760913526968)) (node (node (lf 10805797013) (lf 7527091329569755938856) (lf 10805797013) (lf 10805797013)) (node (lf 141300197630113) (lf 6567779555349635563528) (lf 141300197630113) (lf 141300197630113)) (node (lf 106994141370981130044981282) (lf 1153055656837546032) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473695)) (node (node (lf 31338833174537) (lf 1008922876307046484) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 7674638246268285353998) (lf 1663051) (lf 1663051)) (lf 16175145129) (lf 3162467))) (node (node (node (lf 11074084997) (lf 1008913531129298998) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176328683662) (lf 7822338331533634011208) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1745107) (lf 140749435043890) (lf 1745107) (lf 1745107)) (lf 9445818464107210014928)) (node (node (lf 5436219407) (lf 954857689606422558) (lf 5436219407) (lf 5436219407)) (node (lf 9076653868811560468630) (lf 950360688256548912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 1153055656032239652) (lf 1810635) (lf 1810635)) (lf 14093884496544902529118)) (node (node (lf 105014166282383) (lf 1008911880922333224) (lf 105014166282383) (lf 105014166282383)) (node (lf 117111747322053) (lf 7674611221371986198536) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 9003074058645175894072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244331)) (node (node (lf 128104447402149) (lf 927847088569040950) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871749) (lf 828750302298963988) (lf 130305886871749) (lf 130305886871749)) (lf 9224444023324234301610) (lf 3252619))) (node (node (node (lf 10134610055) (lf 139651064479870) (lf 10134610055) (lf 10134610055)) (node (lf 102816619585683) (lf 9371954912317672259668) (lf 102816619585683) (lf 102816619585683)) (node (lf 9002984002601856041108) (lf 1044949473497514064) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16443662549)) (node (node (lf 14295408773) (lf 1008908581716361246) (lf 14295408773) (lf 14295408773)) (node (lf 1126004372998013082) (lf 140751650029648) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241820749) (lf 1153049059096592422) (lf 6241820749) (lf 6241820749)) (lf 17249067249)) (node (node (lf 1400995) (lf 927841590339813430) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 8707691939896383438856) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 9003056050843736145988) (lf 16443547845) (lf 16443547845)) (lf 3457353)) (node (node (lf 8560118009301034123428) (lf 109964049203272) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 131405666967755) (lf 7010564470111323176980) (lf 131405666967755) (lf 131405666967755)) (lf 1067481769849749676) (lf 3539327))) (node (node (node (lf 109960357789828) (lf 927851487487967304) (lf 109960357789828) (lf 109960357789828)) (node (lf 958521) (lf 950349691261059092) (lf 958521) (lf 958521)) (node (lf 2023635) (lf 7674593222366639472676) (lf 2023635) (lf 2023635)) (lf 17249001717)) (node (node (lf 1261056277933637652) (lf 8265096195010743402526) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 105015911309471) (lf 6789068426640514777096) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826975) (lf 7674728336952530599984) (lf 1826975) (lf 1826975)) (lf 3514795)) (node (node (lf 11342766215) (lf 116561118855252) (lf 11342766215) (lf 11342766215)) (node (lf 114912455614601) (lf 1153051256106614792) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 1153055660595642472) (lf 15503777959) (lf 15503777959)) (lf 3424597)) (node (node (lf 11879686315) (lf 954876383183142990) (lf 11879686315) (lf 11879686315)) (node (lf 53331750412361) (lf 855774099891798052) (lf 53331750412361) (lf 53331750412361)) (lf 16040943823) (lf 94569275613224)))) (node (node (node (node (lf 1204363) (lf 123158389948512) (lf 1204363) (lf 1204363)) (node (lf 12819193999) (lf 1144026468424073292) (lf 12819193999) (lf 12819193999)) (node (lf 132506252353743) (lf 828759099197292592) (lf 132506252353743) (lf 132506252353743)) (lf 141303419363565)) (node (node (lf 2080497671) (lf 837761900271173662) (lf 2080497671) (lf 2080497671)) (node (lf 101717107859607) (lf 1004399484933111844) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843417) (lf 8560145024297365651492) (lf 1843417) (lf 1843417)) (lf 1153055660596461752)) (node (node (lf 14832378005) (lf 105565599891496) (lf 14832378005) (lf 14832378005)) (node (lf 1153027620231053472) (lf 8560027915313891016712) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1876163) (lf 1153049059901898802) (lf 1876163) (lf 1876163)) (lf 3195173)) (node (node (lf 26940786647049) (lf 1144037462198173792) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893214411) (lf 1153025967741452302) (lf 13893214411) (lf 13893214411)) (lf 7449976939) (lf 3178857))) (node (node (node (lf 1613957) (lf 1080971125167358006) (lf 1613957) (lf 1613957)) (node (lf 11879686313) (lf 9371873840927309676616) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 1062950677867495480) (lf 1744981) (lf 1744981)) (lf 9445818464106941382832)) (node (node (lf 1225023082331226120) (lf 837769596852682782) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 466985) (lf 1062965522348212272) (lf 466985) (lf 466985)) (node (lf 1826971) (lf 7010555472807673069606) (lf 1826971) (lf 1826971)) (lf 115457101795695841518534718)) (node (node (lf 8191210140627843072142) (lf 8265042157312772997160) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111478853765) (lf 7231916385199915925512) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 8781587032269226901566) (lf 7047258149) (lf 7047258149)) (lf 3211569)) (node (node (lf 128105521160359) (lf 1144019870683217974) (lf 128105521160359) (lf 128105521160359)) (node (lf 14832771277) (lf 1062937482922655764) (lf 14832771277) (lf 14832771277)) (lf 7584194637) (lf 3375485))) (node (node (node (lf 13356032135) (lf 112163273834572) (lf 13356032135) (lf 13356032135)) (node (lf 837769598262853778) (lf 122606285029384) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 729111) (lf 140751448309840) (lf 729111) (lf 729111)) (lf 8523800691)) (node (node (lf 450583) (lf 918839887703670814) (lf 450583) (lf 450583)) (node (lf 69823216672799) (lf 140753059340392) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305037) (lf 1153035865225297962) (lf 15101305037) (lf 15101305037)) (lf 141304358904001)) (node (node (lf 95119098552453) (lf 1144014372453990454) (lf 95119098552453) (lf 95119098552453)) (node (lf 1646665) (lf 7674701293364533772296) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 8707908152260916215888) (lf 1892455) (lf 1892455)) (lf 3391821)) (node (node (lf 8560118009301034107016) (lf 123158188736608) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 131405666967695) (lf 1153022669609173012) (lf 131405666967695) (lf 131405666967695)) (lf 13503521126143666995278) (lf 107213927727134))) (node (node (node (lf 2885804043) (lf 927853686511222860) (lf 2885804043) (lf 2885804043)) (node (lf 958485) (lf 140751649538068) (lf 958485) (lf 958485)) (node (lf 1826967) (lf 1153014974101405732) (lf 1826967) (lf 1826967)) (lf 16577798329)) (node (node (lf 1269787) (lf 819749701456150568) (lf 1269787) (lf 1269787)) (node (lf 140200551866527) (lf 765699906710355976) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457348696) (lf 8707800048277673082928) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408145)) (node (node (lf 15503646887) (lf 918844286689706056) (lf 15503646887) (lf 15503646887)) (node (lf 128107668906181) (lf 747685508603494414) (lf 128107668906181) (lf 128107668906181)) (lf 13282160193960349040680) (lf 3359063)) (node (node (lf 11879686309) (lf 1008922877246570580) (lf 11879686309) (lf 11879686309)) (node (lf 7583965263) (lf 1062939682751217700) (lf 7583965263) (lf 7583965263)) (lf 9372026984762366017742) (lf 105564391890984))))) (node (node (node (node (node (lf 548871) (lf 107214598930486) (lf 548871) (lf 548871)) (node (lf 11879669903) (lf 1144046259230720112) (lf 11879669903) (lf 11879669903)) (node (lf 6510223437) (lf 801732003874881574) (lf 6510223437) (lf 6510223437)) (lf 62129856913489)) (node (node (lf 11476787339) (lf 1144026468625399884) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 101165807853624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 1153018272636338212) (lf 1777753) (lf 1777753)) (lf 16443580601)) (node (node (lf 1269899) (lf 927836092513239080) (lf 1269899) (lf 1269899)) (node (lf 9371810785588751548574) (lf 936836692550746120) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 141302345375905) (lf 8781695110963702595632) (lf 141302345375905) (lf 141302345375905)) (lf 3424537)) (node (node (lf 26940786663461) (lf 1144024268058640456) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035209) (lf 1044923084010487822) (lf 128107132035209) (lf 128107132035209)) (lf 15638257865) (lf 3375457))) (node (node (node (lf 7158066364012550996100) (lf 105565331415094) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040386703) (lf 1008922877649223764) (lf 16040386703) (lf 16040386703)) (node (lf 1008921229322191048) (lf 1098975076840013872) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 132507191877809)) (node (node (lf 10671480967) (lf 9371702681051725103134) (lf 10671480967) (lf 10671480967)) (node (lf 100617327796375) (lf 1044951123033391140) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007699) (lf 9002947946860493013028) (lf 1007699) (lf 1007699)) (lf 17114816699)) (node (node (lf 34636696870927) (lf 1008908582387449896) (lf 34636696870927) (lf 34636696870927)) (node (lf 1663171) (lf 6789149491433807593480) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 8707800052675719594040) (lf 1892515) (lf 1892515)) (lf 3211559)) (node (node (lf 31339370061833) (lf 927843790034157622) (lf 31339370061833) (lf 31339370061833)) (node (lf 1679437) (lf 1153049057485979662) (lf 1679437) (lf 1679437)) (lf 15906726091) (lf 3244397))) (node (node (node (lf 1006706695) (lf 109964250529864) (lf 1006706695) (lf 1006706695)) (node (lf 16174817457) (lf 8265096220299510841420) (lf 16174817457) (lf 16174817457)) (node (lf 134704738771141) (lf 1062953976402378814) (lf 134704738771141) (lf 134704738771141)) (lf 16846332147)) (node (node (lf 12013723795) (lf 8264961087021922041886) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897448) (lf 1044957721445335096) (lf 105565532897448) (lf 105565532897448)) (node (lf 1663131) (lf 7674674288259443916838) (lf 1663131) (lf 1663131)) (lf 140204578824383)) (node (node (lf 123158188531870) (lf 8265096200508301541416) (lf 123158188531870) (lf 123158188531870)) (node (lf 8412670170696942895236) (lf 6789203534629336137736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 8781713133058793504830) (lf 15906709733) (lf 15906709733)) (lf 3350935)) (node (node (lf 128105521160357) (lf 9371864823832450269238) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695823) (lf 7010501419716539875348) (lf 1695823) (lf 1695823)) (lf 132507057823949) (lf 3539325))) (node (node (node (lf 335881) (lf 116561320345684) (lf 335881) (lf 335881)) (node (lf 466995) (lf 1004399483054063624) (lf 466995) (lf 466995)) (node (lf 103367511432038938879508502) (lf 1071986464424575084) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2023655)) (node (node (lf 12282224791) (lf 1144019869072605214) (lf 12282224791) (lf 12282224791)) (node (lf 12953575607) (lf 140753327874156) (lf 12953575607) (lf 12953575607)) (node (lf 794719) (lf 8560118009296671146032) (lf 794719) (lf 794719)) (lf 3187075)) (node (node (lf 1026915284114751620) (lf 116560716202068) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135164195684672269221896) (lf 8707800026287440527368) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 9003074071839315427408) (lf 16577798375) (lf 16577798375)) (lf 3408207)) (node (node (lf 11611234443) (lf 1008916280176803912) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125265038) (lf 1153051256911921172) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140203907735783) (lf 107215269904414)))) (node (node (node (node (lf 1204357) (lf 12886311075) (lf 1204357) (lf 1204357)) (node (lf 16040468647) (lf 1008916280579457096) (lf 16040468647) (lf 16040468647)) (node (lf 7583965257) (lf 1044926383753330726) (lf 7583965257) (lf 7583965257)) (lf 62129722695729)) (node (node (lf 1679499) (lf 1080977173353726030) (lf 1679499) (lf 1679499)) (node (lf 105015777091763) (lf 129756533358700) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288969) (lf 1153019372147982372) (lf 6510288969) (lf 6510288969)) (lf 17248755897)) (node (node (lf 12550660251) (lf 1144008874627416104) (lf 12550660251) (lf 12550660251)) (node (lf 141300197744801) (lf 140748226887688) (lf 141300197744801) (lf 141300197744801)) (node (lf 9445746397716005126304) (lf 9003074054247129382960) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3359007)) (node (node (lf 31339370061863) (lf 954876382243618894) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262138234951729288) (lf 140748226936846) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15638241481) (lf 3490145))) (node (node (node (lf 4630814725) (lf 927848737836482614) (lf 4630814725) (lf 4630814725)) (node (lf 1071953479747289230) (lf 1144037463540351072) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1080987069898653896) (lf 1044932980823097394) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 141303419314385)) (node (node (lf 927828394254614662) (lf 900814494077878302) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9076653869361651925142) (lf 1004399485067329574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 9003074047650059616292) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 958573)) (node (node (lf 10551960982613777367054) (lf 918839888374759464) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681079912863791333380) (lf 8781397851398063046664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 8707908139066776682552) (lf 1990851) (lf 1990851)) (lf 3506473)) (node (node (lf 89462576903014139050622984) (lf 1144016572148334646) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12249124504285802504266) (lf 738678309751390228) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 16040943787) (lf 3457393))) (node (node (node (lf 10134560903) (lf 123158390063200) (lf 10134560903) (lf 10134560903)) (node (lf 1080969475564863656) (lf 9371954907919625748556) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9003002018649834406084) (lf 936856485370658884) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9224480056519836713138)) (node (node (lf 5704425477) (lf 900822190659272734) (lf 5704425477) (lf 5704425477)) (node (lf 855786745484361882) (lf 1062965524495695952) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321749) (lf 8560226090190170095654) (lf 6510321749) (lf 6510321749)) (lf 9445881521099197104318)) (node (node (lf 417827) (lf 105565331488822) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 7231952413996934955016) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 8707800059272789360708) (lf 16443613413) (lf 16443613413)) (lf 3375433)) (node (node (lf 128104984289417) (lf 8855446061760190873654) (lf 128104984289417) (lf 128104984289417)) (node (lf 100949364644900102929432590) (lf 8707655917696434176020) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1080994218402152652) (lf 3441023))) (node (node (node (lf 110512261111943) (lf 131954483134576) (lf 110512261111943) (lf 110512261111943)) (node (lf 7852154917) (lf 140751649439752) (lf 7852154917) (lf 7852154917)) (node (lf 2023641) (lf 140753864228980) (lf 2023641) (lf 2023641)) (lf 17114783975)) (node (node (lf 3825377289) (lf 8855355976573503766558) (lf 3825377289) (lf 3825377289)) (node (lf 17114341567) (lf 7010402333927667777544) (lf 17114341567) (lf 17114341567)) (node (lf 1843423) (lf 8707718983484380266544) (lf 1843423) (lf 1843423)) (lf 3293443)) (node (node (lf 10847144904496058220550) (lf 109964049088584) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595147973) (lf 8707908112678497615880) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 8781713156148537688168) (lf 16040911047) (lf 16040911047)) (lf 3539279)) (node (node (lf 12550758539) (lf 1008918479200059468) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412365) (lf 792723705108496420) (lf 53331750412365) (lf 53331750412365)) (lf 17114734831) (lf 1080971123556745246)))) (node (node (node (node (lf 1204359) (lf 112163273670732) (lf 1204359) (lf 1204359)) (node (lf 12819194023) (lf 954875284074168396) (lf 12819194023) (lf 12819194023)) (node (lf 132505178595533) (lf 936842191719497770) (lf 132505178595533) (lf 132505178595533)) (lf 13577312605488510795824)) (node (node (lf 112161729888388) (lf 1144046259834699888) (lf 112161729888388) (lf 112161729888388)) (node (lf 105015777091751) (lf 17181696160) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368585) (lf 8781478931584518651940) (lf 14564368585) (lf 14564368585)) (lf 1153056760913395896)) (node (node (lf 1319067) (lf 7822239234749645635624) (lf 1319067) (lf 1319067)) (node (lf 869299194036617376) (lf 6789140484234552836104) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892581) (lf 9002839868166017318962) (lf 1892581) (lf 1892581)) (lf 3490079)) (node (node (lf 57728185999399) (lf 1080980470345105492) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302231115) (lf 8707655914397899292686) (lf 5302231115) (lf 5302231115)) (lf 132506789159081) (lf 3195235))) (node (node (node (lf 13221568645) (lf 1080963973643681827) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 8265060189303468556360) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 855785095008075832) (lf 1728707) (lf 1728707)) (lf 9445818464107210014896)) (node (node (lf 5436219401) (lf 1008900885134966814) (lf 5436219401) (lf 5436219401)) (node (lf 1515577) (lf 1004403883784994864) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 6567806593440074252326) (lf 2056413) (lf 2056413)) (lf 14093884496544902398014)) (node (node (lf 8191075032088930599054) (lf 1080969474960392232) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125907840344261) (lf 1153014972222357512) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 1153051259327840312) (lf 1876069) (lf 1876069)) (lf 3309867)) (node (node (lf 101716705222823) (lf 954868686333313078) (lf 101716705222823) (lf 101716705222823)) (node (lf 13758980293) (lf 855771900063236116) (lf 13758980293) (lf 13758980293)) (lf 1941613) (lf 3449251))) (node (node (node (lf 11208351879) (lf 109964049014856) (lf 11208351879) (lf 11208351879)) (node (lf 133603213631667) (lf 9372026969911710318676) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002017000365523092) (lf 1062963872007028816) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443547861)) (node (node (lf 116558232961156) (lf 1080966175754420254) (lf 116558232961156) (lf 116558232961156)) (node (lf 1126002723126591642) (lf 140752455336016) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761941) (lf 8560081977201117233194) (lf 761941) (lf 761941)) (lf 17249067233)) (node (node (lf 1466531) (lf 954863188104085558) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 8781478916191355863048) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 1153051260133146692) (lf 16443547813) (lf 16443547813)) (lf 3490121)) (node (node (lf 8560081976655523119240) (lf 112163072458828) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912858300559) (lf 9002812830075578630164) (lf 114912858300559) (lf 114912858300559)) (lf 1080994217999302828) (lf 756694358199435294))) (node (node (node (lf 900812293645844612) (lf 954873085252239432) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7852204053) (lf 1004392886789505044) (lf 7852204053) (lf 7852204053)) (node (lf 1728663) (lf 8560036937906308562980) (lf 1728663) (lf 1728663)) (lf 16577896633)) (node (node (lf 10330573028832359645192) (lf 9371900839435329765406) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 140200551866551) (lf 7674512142180183867400) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843297) (lf 8560172052492199690288) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 15503532199) (lf 123158188621920) (lf 15503532199) (lf 15503532199)) (node (lf 119311039013061) (lf 1153055654153191432) (lf 119311039013061) (lf 119311039013061)) (node (lf 9076870068535266164902) (lf 1153052362329145452) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473749)) (node (node (lf 11611234469) (lf 1008919578711687246) (lf 11611234469) (lf 11611234469)) (node (lf 5436465225) (lf 882795697656070180) (lf 5436465225) (lf 5436465225)) (lf 17114718439) (lf 107213927809064)))) (node (node (node (node (lf 1335435) (lf 131954482970736) (lf 1335435) (lf 1335435)) (node (lf 16040583339) (lf 954876383585796174) (lf 16040583339) (lf 16040583339)) (node (lf 123709085556937) (lf 936845490254381104) (lf 123709085556937) (lf 123709085556937)) (lf 132507192107217)) (node (node (lf 5301854223) (lf 864783498035396638) (lf 5301854223) (lf 5301854223)) (node (lf 135802102669479) (lf 950357388916310052) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777865) (lf 1153025969217847332) (lf 1777865) (lf 1777865)) (lf 2056315)) (node (node (lf 1810593) (lf 900822191330361384) (lf 1810593) (lf 1810593)) (node (lf 1153027619828400288) (lf 8781388844198808289288) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1876131) (lf 1153051258925187122) (lf 1876131) (lf 1876131)) (lf 3227941)) (node (node (lf 57727649128485) (lf 1144046258291196016) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772262603) (lf 1153029266276384782) (lf 15772262603) (lf 15772262603)) (lf 7315742763) (lf 3211625))) (node (node (node (lf 11074183301) (lf 12886425635) (lf 11074183301) (lf 11074183301)) (node (lf 12953460909) (lf 8855446071655795523656) (lf 12953460909) (lf 12953460909)) (node (lf 64327135043605) (lf 1098979474886524984) (lf 64327135043605) (lf 64327135043605)) (lf 9445818463007429755056)) (node (node (lf 149538950479880) (lf 864791194616905758) (lf 149538950479880) (lf 149538950479880)) (node (lf 106115288719529) (lf 1062972119417978928) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728715) (lf 7674638259462424887334) (lf 1728715) (lf 1728715)) (lf 141304358985967)) (node (node (lf 8191210140077751713934) (lf 7822338313941447966760) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377247941) (lf 7674638242969750470664) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 1153035866567475262) (lf 7315693637) (lf 7315693637)) (lf 3244337)) (node (node (lf 128104447402121) (lf 7600977392753112088630) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906513101) (lf 1098966279941685268) (lf 15906513101) (lf 15906513101)) (lf 7315693645) (lf 3391869))) (node (node (node (lf 7305658333200028598407) (lf 113262583201827) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1089973376620322978) (lf 950349690455752712) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 974931) (lf 1062977066146562152) (lf 974931) (lf 974931)) (lf 8523800679)) (node (node (lf 3691241495) (lf 927847086958428190) (lf 3691241495) (lf 3691241495)) (node (lf 106115691405495) (lf 140753059438696) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843421) (lf 1153049059365027882) (lf 1843421) (lf 1843421)) (lf 17248952545)) (node (node (lf 125905692598437) (lf 12886425772) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874309) (lf 8560145008904202862600) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 8781695128555888640080) (lf 7449944167) (lf 7449944167)) (lf 3440973)) (node (node (lf 163830118498314) (lf 131954281758832) (lf 163830118498314) (lf 163830118498314)) (node (lf 131405532717199) (lf 9002893894868871446548) (lf 131405532717199) (lf 131405532717199)) (lf 13503584176538450182222) (lf 819744752982736926))) (node (node (node (lf 1171595) (lf 954875282128011340) (lf 1171595) (lf 1171595)) (node (lf 7852040213) (lf 122606553661476) (lf 7852040213) (lf 7852040213)) (node (lf 2023623) (lf 6789194542823244169252) (lf 2023623) (lf 2023623)) (lf 17248985321)) (node (node (lf 2080595987) (lf 102266125484072) (lf 2080595987) (lf 2080595987)) (node (lf 12819292319) (lf 792721504474628104) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457315920) (lf 8781587024572645507120) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457297)) (node (node (lf 15503515783) (lf 927851485944463432) (lf 15503515783) (lf 15503515783)) (node (lf 119310502109321) (lf 765699907113009166) (lf 119310502109321) (lf 119310502109321)) (lf 108807456308923179341512744) (lf 3424599)) (node (node (lf 15906250925) (lf 1080980471284629588) (lf 15906250925) (lf 15906250925)) (node (lf 53331750395977) (lf 1071946882005975076) (lf 53331750395977) (lf 53331750395977)) (lf 1974385) (lf 900827139132686376))))))
set_option maxRecDepth 524288 in
private def p28737 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c3c4878b0f961f043db87c90f7e1c1c3588e3111fa38cc0348e2f120538ce07c827301e538c6275866105ba1ada717c7f50fee0b7c33482c1120a11f425d82b305aa05f4716c1f10a69241616f84350fea1fdc71682c10cd2126421a858706a21a6c24286e101d224342de89051c120cd406a8073071d38b66d88535099616cc16a4e2b85ea039c6c64e2989de126448086e3828a1b8a713c49109f9389606884449c4713bc26f850c9c430d3c1c84e1f8f821efa70dc48d0862133c0688e1a8dc7137c371850c8eeb1edc3ba4e1d8862122470dc4451b52362a70cc44501ea1dce3b987c10e09385e17d86cc85cb1a9c33284f30db20b943664e158cca13cc2c185350d4a17843654e13886a195c2d585349c231e4438b45d789de175a707c4990d2d056e017815a9c17125c27184509c13138419a84509c0f0e8c6cd4dfd8aea15cc2424dfb8d4e19c43664df996921924012853480bb054c2ba805c8e171e4438541f38b52020c0fd81f282db0a0c2b1816c9bef127c2424df596a2001c1388b1a95ef055c32582a915ee060a0e0c1570381377e02a84849bb301f40f14dc98cd236be24f85990d3105b60a4818902d92da60038ddf1b912d766f0871a9693055c3248260966b055c32682608e971e143a543c382c21c6a1dcc3b90786132a2c0c5610b012ca60ab801704c12bde00b826495e316846c047a18bfe173a3cdc49709091e661be859a8e67186c2cd405d80ba060a34ec0411b5d1a5634a846f0d391cc63da87a08223044c08880268e4f0b8416747258e6a1bb46e7470d8abe18242be434986460f041a446f781f21ba637b870c82cb05442a681648dcf154c320c15102c914ee02c8484850b0c8c1a442538aca166a025c15102c5001e0258006838303146e941618f721c92025c151029605340a78b29166a2d240b081b116a20704139827515ee2dac062804a8383052c594816103622d440a78b4902a237f457b803f1bb105860a68b3502ce05840e08b6a800f001c0a882530aa608040b14253800e059c32041e182a2010c2ac816483830544136827d16922bdc01f80c502ca146c0f2826282cf05442ab803b02c9012e0f28dd2800f14ec5a4800704ce2d42003c53b1692059c00381f903822cfc0e38b6516ce183c29c81b1165215840c2879903822cfc0e38b6516ce183c29c81b1165215840c2828516ba37e43738725043a05bc0258af0800f059c0e38b6503622ca42b0853b1692061459a8df503c2094c39986e90e4e05bc003879b16ce14e4398479b8402059e01d81668f3305b4394cdfb0e49059e29d8b4902a2059c2ab826d16d51bb637687288e63376c2cf87390de71454379879a8a7705446fb8af7007e14ec0b385530aae19067038b668a7737dc57b80c5007e06140a88e09166a382c3988b510362071c6fa8b2916ca0a040f085611afe1ccc39a852f0c82192435486e90dda2dac39387990a7605bc6e78007008a2bc428a80270b42044c5b4822905a91cc610087309c1b173c6f5c5a50b4e132a398ce09166a078439886e70e762d9c0c281c1167e09d45b5823b0c1e37ac5b24e0b9c1237dc57b80c502a2374c12e8b6b050237d413a8b509beb2cd40c28df49c1337dc57b80c502a207e45b381e51ba6381e3578b6a9c0b08ec701c7250f721cea700c535004e060429a80270ce637fe07482b29bfb09cc5a8827d16d60b0c0a885570c92059c00782609bef09cc6fb8b509bf71b9c6fcc79d0af937de13e8b6b0d062db26fac1b1038e2ca45b2856102da1c9c374873303c307842cf820116cd37ae33f8b6c9bb7167c0f041c182a207f40e08b511bb62bdc13b8b6b0aae37aa6f9c7270f761cca0b0c151007605826f8c10905a537be2ab81511bd537b60a881669bd700ec0b34de9848a091c4804de78646010c2ac834488ab126422a4de5829605b26f1c1510a9a058a6f0c7b90e61377e08d8b069bbb19a415884710d31376e01f81fd03822d440a88dd982ce155c13a8b6a9baf125c6eac4e308a5374e3248262838300ec0e08dd182a2058238fc7b50e3d175e26d84950a15174e2e985190bad373e0a6804b02dd373637d8dcb8f961c3a6e4cb1b04f22bda519cdc9146628e41f98a3a946710241fe8a329b93103c20183f7148937166e28d749b8f01242b0816e9b8b35e43008d7a9b87022c26547558f621d526e0c4ef086a12542424dbf8326061c58e4dbd89de127436f850c9b7713bc20a839d07c536e608181369b3b13c46ce437d86fa0dbc2424db79b6e184c3088d2e9b6f339c3068ce89b6b16ac2fe4db385ae36c635586a90a690e4e6c7813f021b0434013438d872611b41c64daf864611342aa83489b5b05442ac81668b5716b42d584ca9b570e8426585ab07d1041e0828107004d36a63c48da78f821dca6d2c5bd139d368e1cb83aa8edb0e8c1f446f58dea1db26d0c4f1069e0e7420983e29b3f13bc20c8d9d869e0f9a6cdc34f09de10641f14d998d4e1b3a6cbc4ef083e13742844d95964a2ce40cb8b409b271c3c3e587029b231adc168c7170f221f4a167c2d109920b3a6c7c0e1021604fa6c6c10f027103de06e80d101ed362e2738489099e13f26c4c1030271361e06f812a9b0b139c208849109fd360e26884e7080e13e624884f88103020404284ca9b0305340f04d7f818a09826bec14902b5) (q (ReplayFast.packedGroup 6 0x19a44a74ecb8e0e1edc3c584d309f93ad675a80f49c13174c2de8c3c91fb13cc47e475386a21212229c32b06cd01b64bb8ecd09a60adc24884e702c613f43c587b70ea61c1c16386691d9625d421a84e308a625bc03680f101f2032c2318451065210341b3445389c610d44bb849109a6139c27e878b0f6e1c1c76682b702c6019c07880f90196036406d84531c12382c456868312e20cf427a8e47080e1214039836d16d93b7620285bd1ad13b6e09484ab07953b661cb83a89daf00cc03b8ed5802e035a769c94f1da3037427cc49109ce03e473384f89d9f124437b8d8a9d9b12644ba8163056e3b2a37bc6f70f253b2e6c580d10f161edc3838ec980ce03c2763c17d0aed3b1601880729d870fac210841b1d4a25c2760c4f1069e121275fc6510d313af634c8ebb8af20daa70bc4f30cca385a75cc2bb01ba386275bc4ef09ba107c2854eb581ba253a3b1c7910ec53ace3bc87c49d63194434a4e7589de39d2757c6650daa3ab62798e178d4e385a755c41f1d5325c42e985bd18453a9e27384fc9d4b368c4b94ea38f6e1d4a750ce6701e13a7e73280f0888710c42214e9d8af62d0274dc69b0ad2121274cc6650d2d3a5e6d089728ddf00243c286ee9d2b036c07a4e93830e3072748c06701f1361e27682dd1b0d37ee2798dfa9d1f06b459148fd87d60fec203897311fa25c23bcc7910ef13a363a487009d17058c03c806716893a265b88b1f031a2cba743c7cb0ec903ee0b1807900ce2ce2078c0fb08ba03c2740c3fb131d113e21a844e9cdb10d470447af8f621eba65ec6670b061a4a640c4850d26164c1ad4b3b967632f40c58c809b2b33040d68d949b2313ac6c84e4589ea039c087813e9c73120423f82ae91330e7426542ad89ce134c350889885570aac24182ac9b2336440954e2b89ea38aa6fdc2f71bf5375e21a8dd69c5f10c419584408e831f2c3a04dd58be6243a6c6c34d0efb1f2c3be8466921f19ac3378534921710d46ea4909895a38c2483c4ef084a126c284490384d22fca480c7d10ed71ec43b548ff80d203e2168c4ed05ba0b4247ec5ed069e0e741f048998d6e38bc27e47f789ea0bf46c6416382c6242c37189008feb13bc0a18e4482c7134c713878b0f6e1c1c48388990922036c0b18499093e2424481870f80d2179e06880f282c7179c48786a102c6134c71387870f961f24483889911fe042471888fd0cd239b43fa87f70d321c3c481858f0b0e24366d88e808e1f1c3c0b1890109a6389c483889901b61244370890d08221e2c3db870709ee0d74034807901e62da471c842e84ef09dc0794e8585be0c5a483c70f1202134c71387870f961f242f3890f0d421b844868141120e23f4174c10305d13a0e21c84ca9d030bcc16982d504ae38b273fc40d1cfb01a45b44e7b80d22c1a70ec4cf0ca63872722c0e705fe3622620c0a3004d1c3e73681630d2a15e448086e3121631040a088990922036c38788fd0cd21a5c24c849f1c8a242448180790f1601a420687b716ee1d4c383836b1cbf10fc079470f920231040a0870f11313106736816318de310447e86690d2e126472f4c4198822264480870f8dc6242c2f3870f121d31064808e6d02060ba447e82b9188139e633486969cef1a847184e7589ba108c2844e7380d203ca483c4f509d6198435b86b505b6176c4834e7189ea39c2168c6a105a2361a738c2e31b1939be2ec82308e331d2438c4e6d8bce243c2758901058223f433086e3121639b418986e1061a243435084d31c4e1e1c3e587c91c621ad444c85db09ea241e081813b015a241a736c9010dc6242c16088fd0bce243c736814111321c3e16e870e9cdb2404371890b09220b0447e80dd056e058c6378a9509a6194c71389090f16126427184530f6e032c38380f49cd709ec64747438f6e1d0a734c0f51ccf1e2c732c7b70e0d1c5e33386630a691c3e2f3890f09d61c3c71887c90fa61f2c3c887870e2e389c2528d869cc71274730c4df1ca10b461688e308e1f179c48784eb095a128c6c3870f1c4d397e32989089cb313cc178813909921b3271cc0cb01a23962387ce390e1d397635286a30a69396e21c86a30c9d115621a84549cb339544844e5789e61a9c17e86d29cab10d427084529ca7194c70d4e51886a114a227c335089d389e2738e269c9f10d42274e4d8f221e3a725c0c504b9364e6c980f49c9313cc18285ef0da1391e072807b86a6121203cc079001601ea722c499093a127c484890b1206139c2678e43881a13e270ac58b1c291cce2b285470e6539062bc82b70d3538fe32a86571c7b17cc2fb85349c4b10c47124e3b8d36152432c416382c6243c2f3c90105ca23fa2f0c5e10bce14d271cc7cb0f0d0ba627a82e901ce04e20b1c8ff02c6240270cc48d086238620b1c16312121b8c5fb890a9c6f127c2c9869a8dc713bc24e86e29c6b1a846c58e311c5f1e1c714c7cb0f912fde3288e1a82c7138c08486550fea24047178163113213d4171813b1b1a03840738261059e081c482c31d0d060c5a0b1ce2f120238a448584d30d421fd432b81630caa13ac328849101b613f43c387890f161f2c3e087b70f921efc3838e310d6238cc47e82df05820c6c091867f0196113407a827114fe2fdc5fd890506c6240a717c9011c52242c26986a10cae195427586510282226424880db09fa) (ReplayFast.packedGroup 6 0x3a8c3c38e29028e040c78e897b0d42374c1b485790d36120c32d8eab027d3c863728f1d92ee25e42088f1712de01a4269849109f61e4c7468f1d1e3f026405c4f1d92ee25e42088f1712de01a45b481470206024c03a804f1e370c1409f4f179e2e25d478cc33502362bda78bc97709a612444bc841109f61e246d3806d0b32127c7728f130dca1a6c34a847f1e2b19441c4832908813c4e24f8f118cca1a64712c6511c490e7e1cf84ca8f9703a43e54f0f8fa638440974f0d893a1b7c2844f0b8be20f92784cd8b1e0f36a42204f058f0e372c0944f038886369c3c484fa9e0303840134eff8d421ada30bc5bd0c2d3bf624884fe9df711c455a4ef992e225e42e985bd16153bde06c80db156a22b2704c9711c1225e277ac55506893bce1ce83e09de3127426f850a9ddf0e5c1e54eed89560f2a775c53d1af93ba627d8da908893b9e07080c89dcb124426780d109f6399c7544ee385b604fa770c54b06893b7e3b980f29db705cc1594dff82f237fa766c17303b53b2e07c8e650f1613fa75bc39707913ad62bc81dc9d570b6c1564ea980da0adc1618eb49d3b25c44bc85d30b7a349a745cded03b9396e19a8e429c9705cc1554e4786520cac721896e9c8b176c1e44e438b320e3270ac4d11b1e1e2c73287891c3e1d7424885bd075212a4358827d04ea03d2709c2711949382e33486989bf30d3c1c44ddb85763b426ecc6510d61374e1a58461069a1ad44b985d907cd3726019803708a1371e0748dbf80a612126dcc33f1c9d36b62a785510d2611fc1c44dab89b614226ccc80f10261ae435a82db0cc20e4c073894e8f97038c01347c187e216f43ddc3a907923a1c3ad47b98caa384a3dbc4e91db50e4e27a83928f6b1b5470a47b382ae37e23d8c4f11b551ea601d8dac81ef123407b47a389ce390a0adc54502b51e5e27a8e468f2b052c6ec4791832236fa3c2c1991b8d1e0e0a68dda825b13b4096416b829605aa27fc4e709fd05be0a5816e83c705340f141df829a077a197c321065d0cc61908330865b0c84196433386420cca1e5c4e9079511162188444888310c422046b789d61ada094c4ed025104be276812e8d7313ac35c46b589d61ad235ec4eb0d790f4627483d0879f13a41e743c989d20f221e6c4e907991d5e3c887568dd71ed4375477f8f761dfa38ec7bb0e391d863d887608dff1ec437f46438f6e190a233c7b708cd1cb63db872c8de31f04378475d8f821d72257c7cb095d1d1e3a387a88f031d1c3d1474d8e8e1d3237cc7850df114563dc85148c871ecc32145158f2a14523bfc7970a2912be3c084ae8de31e0c25744678efe119a004c6f100111bae375800882e3052c0b84d9781be04ae276812a9b1f124427dc4e709f5362632480c705260982227c49709c2113a35dc4eb0d7535fe0ab8e4a95ef10d470545738ae62bda58dc2c31b912ad627a8db894e3055c6e947c989e636623b6c4f10ed90d061918340868f0c8c1a3464f8872193a064c43b0191060e0a981828a1f13bc287450d89de1432285c4ef0a151426277850888af10d422b4451886a11421d2c32707490d0e1918342868b0c8c1a243e389e20f8a1adc32506b50f9627883e487c313c41f043e789e20f9a1f4c4f107d11b4e27986d28d9713cc36546cf89e61b3a003c0071635098e0ab826284cb055c132426182ae098212ec15704b9097e0ab825e8f7f055c6bf413d89ea04f23b2c4f51b1104de27a8136827313d409c413b89ea04ea366c4f30d991b4627986d08e9f126c75b42f585ea3912174c14105d11d263358e5a83e705540f9424f8936365a07dc4f51b1d01b603684df09de058c24e80fb0dbe39d46de89070a1225c40a1896f00f20fac20e88ad00ce124c538897301b60d341cb809f07961d943e5874f0df61c0c1b480bd035203e207dc4df02c625e407d824f04721d240b18067093a13bc7458509168a33ac1c382bb0f1f3b3434d474982c625e411c8067049e1d244b78079081e2bfc2838b3e8e93058c4bc8239049e12743a48eb71d511d260b18979049e03ec28382bd02c608e40338ce5167210241fe897112e60d3c6dd804d012601ca07dc979093a137c2778163049e019c11c80fb0a1a3a2c2848b45028610644568973013e2e640268073001a02ba07dc16312f208e4033824f0d1a03ec4b780791d3903ee341868d02c625e411c824f093a137c07d85071d5503ee0b189790472093c07d840907fa25c44b9834f1b760e241c8804d006e01ca07dc9791a02194c4ba844f12e2174c2de8cfc80db01b40b182bd01f51cbe081870781ce1c0617f813f89ea04fa27ec09909e613f445681030606039c09f44fd89e6026404f897306020d3c2fd83e9098a1b4a07dc16300ce25dc24884e701f613f45ad8079093e164c34d8669129e037476580f889fb25dc07d816300ce124427386d512f6134c35084fd0f0e1e243c7878b0f261f2c3e087910f6e1d243e487bf0e5e1c1c38080f901e2036423280db01ba0ab435a88ad129e0b6c2ec84f5020604fc04c8ab512de103405c4ab58cd20b6c159816901961b544bd86a112ee134c0b18067093e164c34c86510d6216dc068827912ea06bc21a84e308a208dc242836d0c7103ee0b18067092225e41278d85047210443c58ab701f6339459c8ab50f6e127c1ba870701f2036406e84851d9b))) (q (q (ReplayFast.packedGroup 6 0x1a6c2418ee31d7d3b961a789770922139c1f584d309f61e243ae8ee49e4b09ec6584f158e02139c21581470dca19944af85fb1cad3b960368599093e16f40308797871e0ca41d8470189ce1e5c21684e707d6051c4bb849109a613ec4b78069015a1e2c73281031da63c8c380894e91fb1a8435a479789ca25dc24884e707d6134c27d878b1cca01b47728975092e39b42278335019623f42cc8ea91e221a6c03086690f2d3c4603685991d523c4c1c748fd892e10d44bb849109ce0fac26984fb0f1639943c38e87028e040c27a897900da1b9433a85990cae23f4242838f00c23c8a772c9770922139c1f584d309f61e246d3806d1e22034422286511dca166434a4f1388fe1a6a788c9770922139c1f584d309f61e246d3806d0dca127c77285991e2123f6407881306a2397447e4edb89560eaa74ec77301e13a5e17f8eda83df07bc16a4e438102025a70ac7031c0f372c71489099212361a6d5c099013e3a5a37ac4951b55139e27386f509be3c326ccc03300e91bd637a897512f23664207840912de3c644b84d9989ce1bd44ba84951b561b5c4bd86a1086a050c45684df09de36644b7806909262da46e9894f0cd2371c7924dd39c623b4c37487d49b33139c37a8975092a36ac36b897b0d42050c45680db12f201b478c89710ba616f46cc8dd301323c3c4a782c316363a7432b8ded1c253666038833d1c851bd62738143115a25e437a840f08120ff44b7897112e6093c1a78da10132126c26b848d01b601b42cc86d707220e244bd806106521a84787894f16361944220877b0dd238ca6a7c46714e71c4c3b487b68deb135c21e84e7028622b406d84df12f213bc036849d0a121b5c4bd86a114e625c42e985bd1a9e2b3c2cc8e1500e2374c04c8f0f129e0b0c3348b1b1b32194424286b11e261bd43e24dd39742027c4b98e07012d29ce27384df093a142436b8143115a13bc539896f00d23c5438486ff1e3e139c26f849d0a121b5c4bd8143115a13bc5398f150e0638a473b894f0cd201b416187090dfe1d543828e1f12de01a435084d7091a25e46e983690af21a6405f86510c1e1ac278ac96f00d23c52539c97b09ae12344bc806d101e204c2cc8e1500c201c403781071e5a1c0c38287091c52369c37f8e77129e0b0c78f8a729e5b25e426b897b1c2a018478ac48d01b6179a787c2dd1e1e38c2539c97b12f236844b985db013e2e8c53985ab0bfa199c2b78f150d3138560368599091a10c406d84ed07220d2c1a789730bb6027c1e787670ed2369c2338e150cc23cae161894e9e37118c1b34f178062025c00a807487bf16ac1ef83a491fb13d4240834b08e60d3c2658973072a0f241e585db01323c6c4bd47979da6253a273c97709a6124447e8971080e13ec3c58e650f2e051c08184e712ea10d427184991e2e01b42ca84d30922101c27d878b1cca1e243ae87871d0e13d47528f231e3a04fc04c8ed3129e19a47964ed381ba0ae407c4ebf8cb6199475f4ea580da0184721839106520d3c75244e780da1654269849112e2101c27d87931d1a1e246d38ee51da625bc034832b0882194434a8f1f09cd3b4e4b884071dca10f4036859509a6124427d87931d1a1e246d387871d0e127c70a806100e2366478e813f013202f411b8ed307123c4e1a5834f1e553b4e2ca82850aa2156431c822703a93afe156897a9b33127c240848307121a642aa828491fb1e5c4bb84d3092201b46cc840d07f625bc4b985971e3223f41ce834f12ea25ec1f086a10bb23a9c3c387891c52369c35a8661129e127c78a8b1a9b33051c3cb8d9912ea25dc269849109f61e2c73284e51e323c5a712c06d056e0b0c7694d9992ee134c24884fb0f263a340818d99013238944b7806901713aae1a683ca9c4b3b94036859509a6124427d87931d1a1e246d38e1500c202e26cccee500da1654269849109f61e246d38d9912de139c712869489cf10c426984fb0f161e1c71484e70daa25ec3508dd31e3a04fc06c80e708ce19844a7477f8afa1dfc3cf4d9980da16543c48e1f1b4e1e1c71484d30922061424f8f1312f61a8470a807100de36642ec8de91e3a18e409f85b709063afc3584e15893e390c1c8832908fe3afc220479792ee134c0a384f5092225e420884fb0f0e3a1c75589710ba616f46b48acf0dca19943cb897509323ca470a8ba102623cb62428ec106963cae77789729e53138c4bb84d3092225e420884fb0f16399478bc96f00d23ca45b44e1589a6124420884fb0f16399427e894f01ba0ae470a80f50652032c57b47978cca25dc4bc841112e216f456784d3092213ec3c48e1f1b4e1e1c743814709ea01b47728d4f0b32127c3cb8699013204c432884851d821ac41a5897309520f2a6a7c43d12e225bc034832b16d2353c723c03706851e5e332880f1026166424f86990f2e194422083291c8e0e24038895f09020bf41c94eab92ee134c2488979082213ec3c58e65028e139478b896f00d22da475589751e533c74793c96f00d2040c24c8f23027e0134792cdc900e93c8e06c80e701f23c8615c894e9d573c5c4b7806912ee134c2488979082213ec3c98e8d0f163a8c3c38e87028e3aac04c80ad017a25cc1a683cf0c120da2755c1471e3a040c7558471027d3c7617c895e9d573c844bb897908223b9478b896f00d2134c24884fb0f16) (ReplayFast.packedGroup 6 0xd3454788ad0776393c4b78973069a0e1427184950a1a1b5c341867512f62a1c5de894e81531ddc4ba832d09fa12541c285d70f8e203406a80cb09c614340548979102225c42e98ef90b7a01d402985bb18d120461c2877712ea138c27e84950a1a1b5c4bd832d0bae1f1c40680d3019625bc20a8973069a204472786830cea2a1c4a78a8f115a2ef60738e2b156a3704538805906b615d41584a8f81b6027c0798a739cca29ca543c4eb01ba3b4c15c86610e062a1c3be4811870a1ddc4ba84fd0776175a406c4e3070a11441dd8f168f8f0e143bb897509c613f424a850d0bae02a419689790e9e25c42e98ef90b7a0dd41bd8c6915ee032c2ddc6d70cea25ec6e086a101b21ac407986e90f8d13f6196877712ea138c1c2897709f61e2c3c98e651d1a3b4c4a7849909fa25bc2dd832908a2032c07980db1dee22b479480ad085916ee27d878b1cca3a8c1b384631c6513f624b897709c601b479b85991c4a19a434d86e509fa02f411b817303aa076c01a8dec81530cb43bb897509c60e143288a8f12de12647288e4f0196035419485bb0bae143436b897b0d42203445683bb070a3be4214807501ca02a455a480d80da036c6e980f3129e1c2416186690eaa3af22ddc97709f638943c58f331d463aea196c77712ea01a44b78a8f0b7625dc269832c8b7701a44b78979070a1d3c4b885d30b7a31a44bc838500d225bc3a789710b7a174c27184970a1a01840368f370b321a0c70480ef05722ef44a780d502e637b40ec432d80d225bc547877712ee13ec3c98e8d0f1639943c48e1f0eba1e1c6e5897900d225bc030897500da166419688ad020601b42cc84e31e6e0e1427380cb01aa3aa46f681dd03b20834105813a89cf138c091432d92ea01a44b7849700ca018c1c28811101a036c2738129095a03fc08086b1001216ec2de874d12e20cb419a80bb0c1e3142547c77712ea125c4bc84e3070a19447288e4f089e035419d89710ba637b42de827b17f91dde1c284d7151e3cc406886530f1e3b7c3bb8ef70dfe3c7a09cc48302713cc626b838500d225bc7988f3f884a3cf626f849b0a153cd608180e705fe04e2791c34d013e3cfc5394edf9dbe1112547ca8f070a3cd426f849d0a1a1b5c4bd86a11e7a22b408180d10f1e1dc43bd8e290dd203cc791846502720b6c35b4f3f9d460da279eca8f1e77036c79cc0d11dbe1e3a79ac4d71e633cc44bb4f179e2e3be2799c6950d3219943724f2f875e3c7625486b0951f36ac4bb84df070a01a44b7874f0ba6018421e83850936142c20c89730a1a25e43a789710b7a2a3c277806d0dae16644bd86a10bb6319c78e88ad020616ac2fe851706a20e3c790c03d05093c761c2806d01b6027c7878b89129e085411382c303b536ae26b8f309a9f1e243cbcda70f1f135c79744e780c2027c6d5897312e20d3c2de8796870b3c744b7849300d20e1427383eb1a9e25d4271878f12ee141420e814312e622b41a6809f01b629cc7518e6506ce03cc75fc3291d63032c228478f9a9e25d4269878e9d17118c07c478f9e3a25bc24984e707d613ec3c58e6500d23a2c1c2806d0b2a12643c74d4f89ae353c75889769a9f0e14036859508623c744b784931d16139c1f58505083a050c75f8973115a196c274834d013e036c6a74eb1870a01b42ca84d71e3a25bc2498e8b09ce0fac27d8eb10f153c761c284e7084a25dc24883eb084225c426884fb0f1639943c4875d083625cc03685971d16127c78e89751e66018479a8ea91e221a5434d869d0cd23c845ee4f3581962bdc1948da29e67127c1c284e7084a25dc24883eb084225c426884fb0f16399403685971d161e3e7698e250f1d3c9e334869a9e3b0e14273842512ee12441f5842112e2134427d878b00da165c7458eb181a23ac2745cf3512de01a4273850712ee134c799897509c610d41f5849109fe1e2c7328ea3028e13d41c286330c5e01b424c8e251da63c8c4a78669090a1a641a5865706ce0ca42288f1d01aa3c9c7454f359e6625d424b84e70a0e138c21a83eb12ee124427f878b1cca051c27a83850c6618bc0368f35019603547548f371bda0774030837506f63c8c727867509093cde24b86570676393a79ac49709c62bdc7288555067a0dec3418e8a9e67139c2838977099e0fac2488f3189fe1e246d38f2f81a2194c2224f2d8ce20c0c3694f2b8b3216441a24eb1891a39943ba8ea91d62111275fc06d1d7e1a6c06e8f2a9e2b036c281c09f0f6d0e161c281430a053b8e182880f8d4e1b32281c80f09ce0e1428285070a0613bc4bc88ad1dc625cc20a89710ba616f44b8896f092601a45728b751dca25d46e4807506ae013c24286690cca253c4bd86a11ba53b9621e832b1c8e355a771c0db101e25bc249806909ce0e14282850707d60d3404f8a731dc63a8c73283691c8203e2407c385028601b42cc84e7070a10644b9841f12e213644bc85bd0ba61414283850309de22b406d809f1dc61a6c3498ebf058625d421a865712be042440748138ed61c52407c973115a027c4078813175201ec057801d011203ac265848506a236c44af407b80aa01ea771c6690cca253c4bd86a11e1d3afe34d8693056e1944380c0d11c310e160a3897909ce1c0421589710ba610bc2de8f151dca02b45ba8387070a25dc26981470206124427383eb1c4a)) (q (ReplayFast.packedGroup 6 0x95c32c4f55801a01d27a9c2c11cf11d361218ecc80131d340044f51810e009a7a5c0ad07d13cee2de83ae9e13166421745d580da05142ea4eb98ce21e5a740c5ef0d9d38ee15c8e189c6b03446edc2b901e936b670387869b570144762497d880e10344be498584c20074007809692a700dc1424909864e132a459c2bf049a0c623cbc5ef0da1175603681411d7217543cb88b7116a22bc26789848f2f254c75c87970baa22cc0368909132e26044b3490981b601b44a98eb90f2e175445989091c75353e16082471e8d24262678909130225844c2cd4f0f45260637082c112fd02f63c98e8d0179242606d8e81130922ce03681411e76260406d8e3b00da050426788b31ede1b8420687a31eaa1e1c6d58909129936ae4bf806c8bab01b475c89530baa0b043348991132e3d2c4cd49918dc238da2eac06d02823ae42ea88b71e9622d22eac7971d7217544c0c99512ae2664388c66105ba0ab22eac79700da3ae44a98981133625644ce82dd12d2036c75c85d50836264404f8711025d25fe123897e9303127c4a9806d099e22cc37085931b560fac4c08e370d2a11fc328838906523c222eac5930dc2127c08485d51c6e1a5423a847b08fe199c1c483910646155401b828509ca0f041db863f0996093471a8db08bab164c370849f06160c44162863d0c7e168c6d685d51bb61a4c65e847f0cc60e241c88323067214d471ac01900e5376e32c86470c920b4a6d5c59300da1b84267849f1eaa3a6471b86950f0e1e243c9847f0ca2369c746844106520e3c1c480610836376c6d589089bb73d444aa4dab80da376c6f4897f85c20c62459c99f1c6a256a3cbc06d02823ae44a986650db21e5c17586d1116625fc2f788b892ff199436c86d112fe17bc4cb497f81b6199436c86d11c7636ac20683fb12fd38ee740898292ff26142f6897e9167199436c82eb0d9a1a8c24f8e3a8f2f01b40a08eb912a622cc3cb8f3b916a3d4c45780dd1d011e5e03682e50f2e259a740c0691e711e5e03686d905ca199474087969d33133c27d4e8192c210344b4479792c225a46c587871b963a1c7b647118f2e1c42459c6d90cca050475c8e811d3222dc45c84cf1c6e3d5418583fb0da217b44594e818db219944ca899709a638dc7aa830b1d0217b43684e998db20b9433289811c6e25aa4c0c0db058a058c0338f3892a701b40a2898100da3ae44ca8953130601a40a08f3b116d38ee36c82c10ce238ec74c4f7185ca259a7b7c8af12a238d44c34f6d81b6140c4b28f6b85de17ec3684f698aca39724c0c9531d7226027b3c255004d3d3636686d11e9a3d9634d86a50d4615942a48534930301b40a08f4b116a26046c280db00d21e2c7328e32921338a46e5890912d93d8e72e86ca9eab0adc1628f5502c5254e24f89529b0f036c06882b901ea386438184a51b96361a7b0c7450e8638447afc7cf12113d761218f5982e607527abc17503a53d0e2a785a30a69254e0368eb912a63d5c4ca8d85028210443c3878b116a38a473280db1e863d6471982431eb7019c0b14f599b0a036c3c58e651c66018403381630b323b327a6c6d91d313d0e4ab8f431cee058c7a689989eaf01b475c895309ae01b47a581410ca6034445b80db1c323b7c15e82b900c2058c4ac86690b321a6c18a8ecc9e9b16647a64971813e25c41e64f5580ce13e46ed80db1ea7050445441f183e20b527a8c09f01713d3e27284ca9e9b199436c869a9e8f0b9c18c4ceb833a33aa75cc48d092226524a9cf470bfe174c189831105820b140b182391a22254c2de898892a7135c2de86af1d72254a7a5cd4f1b153ae60688eb89d9f019c7674f4980ce376a7a3c2c502c60c4c18882390236024c5e88dd104f2321a7a2c74d0e453d0e4ab899500ce134c6ed4f418b2a1a5279fc55106893cf61ad84849e670eec2284f31813e3aaa794c7630fa53c76051813692ef25dc0944f178dae3a62788c09f17093c0e35386d29df30d3c1f04ef78b7a3c741d44ec38af601ac1b54ebd8cc6193a75dc03d06853ace267848907fe0cac7814ea9827e3a9605180a7004d396e27281070245140e1a685029c4b1b54332869a9c1319943654dd384ae193a628c0ad027d2ef63308efe950f164429a497b8ab20a124bcc76b0f1925de23183ca92eb176c4b9c3cf079a118c4b8c4ab025125be25483ae92bf0d3c215494f8472058a456ce291d0e204635085db0d6a11841e7480d80a207523e3c5d90d6916ee01e8344870b19343df432d9d661ac2036c06d065a25e41c285bb12ee1dde26f8dbc8b770fac206840707f625bc4b88973069e0e742f883e0865b0fac1c28411081e25dc79e896e80db0e14036848708b2116c2468493092225d44b7897709c61d3c2eb8f3f0a1a25c420c89790dae25cc4bd83970bb61a84054c3c912021ad2036c3850eee25d427180a900da0cb46de897689fb37240ee432d89a613ec3c58e651da6253c1c28e3301b6257c71588ac80db1ddc4ba806912de0e140548f3f12ee134c27d87890f1639943ae849700da165c03084e31e6e0cb406580d51d5237b40ee84fd12e23a943198f11089a1a5227ec4211cb50cb61c2806912de3cfc4bb84d3092e01b42cb8e6d15ee25c41948ec31d4902a63bb897509c60e1419680a909a613644bb8971092a175c3a7841512de20344b980cb01a6) (ReplayFast.packedGroup 6 0x2b867bb812295b30bec3539040957b2af456c860915c141060848f7ca0770c9421b84849f43007421d8fa0a05f0e441c590098a960a127f7c5f11df11f86052876c8fbf1f7c3f080269fa30be47df4f398b7a22e2737c0991cdd36de07280c3004d31866db8c609c33194c70c4f2f891a3ce2787c0df1e1d05fe0a9817e9e2f00cc0394ee983464022321c4cf1dd110ce219864281ef0ae407b41b9837236aa550c311154134d626e8fee995f013c7c9478f893a3c5a0adc48d0f1d05260a4815a8d9f1254817466b87ce0f941ab8fd08bc319bc3358e5d0bc21b3a3cdc4350f350f7e21a84e3099602241ef47bb872e1eea3e0c39709b21f0218fc6e1063d3256657827504f63252657cd3504e232ba794c4d91e5d207e24c8fda902f205c2de881e9d130fc47944d5f892a136c7274cd39032208c2ed881e96232c447448199034a31e2655c6ad09952dc66ae8cfb0c0a357a588cb7119a6062c6554791962240ec3c88c77033a2caa81fc67709093d1e11f8f4682571194095503d80ce13e281dcb11168232140c58cc09edf0c8c1928f6e8387070c6f15039893240de271845094f712642284a7794ee09c453d503581d61212819c85d0656219a818c6d51c11111680185cf0b4a1b2a196c4d7065a111230bc4090c2d37e620d8df8a05f136c228502982e60bcc1594a878b122a1a7b2c49d0dae199478b86d11eca1b32810c939113e0b744894349807a15441a44ffb8bd6179429a4ff189e213bc7f84ae789e213bc56b8ff115cd2ade0ab815505ad0a36330828c8f0b052c3c24aa980a201ca534ca69205d2a8627784f5028d2a762ca86e4837f06fc8144a99897a12ec7be4a6d83d2079c0bf9021030529a65348a6d033a2aa2534c19f153115c62b8818294cf0e5c3508ffa94c329a45308a9d0342299a530c1a703362982534cab715420674534417f8a4a05fc013502f953a299c0d28abaa05b0144026822ea05713cc27a901f9342407c4f050298ad6409e0288182a04b167c0f14a9983562982531ca63155e299c0c58a9c94c7298c0c3819114c1298e531819d153117062ce85c0956740948138a99033e2aca813c193030e2aa2812ca9d15760634557502382ee07527bdc4bd097613cc27a8f7b060d408600d8534a03f0b74466501d809240420b8c04902e1406627884f52031406e1df8faea03301fc5af50178b42078a80ac4f109de0efc21350138c12157c2bf42c985920c1a808c56302dd403e2ff90028b8b171429a500d80fe02ba74cc4891d31402e1fd84fe993b24d449883ef125d2d7e02680ae96bb2d740f14ac796be2b1c55b819f15410a3606f82dd1ec20a325afcb5f1576068c54e4b5f833606a45544b199632068c0d08b5e963332740d68b18a013067c0d28b38a00f00b46be500586f6379a5e9d00517a609e4644500584d609a45e242a3818e0a8c13050038b46173a2f4c5e906aa0f82800c3810a9600dc1a34fff8a8e153c3494ffd891e13fa7fdc3f90bb63fe435a845b08c213ec4bc83c89ff31f443e9876b1c9a0f2422c84fa9fef164434c4fed806e152c1c0834498c3349c672860f1a492c966338c250c1e3182588cb25033e064c0d58b10964b3fb40d2818d16493fb67f68b129feb2c24607818b17f53fce06282649fe30efc2154ee989123ba27f7c4150a113fb60cc8c708097154c0254feb89b612542864fe9821e0b3c103813a9fcf0f347f2c4a109f53f8e36786d10cde39727f0c4d109f53f7e0588b8e801300241984fdd807e010c2284fdb89c6393a6d6cdad1d4d39ae73587889fb3138c7cb47c98bf61f227e2c13d098e12041f44f29872e176c1d78f290d6931067d98fc50eca040c09d80d501ca310225cc4b709720b527ebc1770aed3f561858c289fa710b4736842a9fa30e8c0134e6d892e39b27e7c5a707493f3624b83909f9703240134fc9807200f4228438585aa0e14167410d9f6604f409d80e502193f1e48786d09f8b138c3b28fb3020611c4072813b08a201fc01e80269f1300ec7c44f3b88123cea7e1ce5d1bab1b346ea86ce9f1710347c54fc18f021c8a7dfc10f02753ef62388481071d3eee29e8d7d078605ba7cacfbb04d63e527ddcbb304f22fc27dcc66105593ede13682869f6b3d141974ee782163b9a738c0e11ce13ece07087649f63040c0914faf87ba10aa7d6c397079938660688e189f5707941674f0181ca3c02722c401072e0d347224bd584d22f527d4c2e10639396623784711cb13e9e17886cc9b1b13a46c64fa58bde18da7d1c0ad027538ee0688e3a9f4304141d284ca9f3f39947694f9d8bb23e6e17786d09f3304140914f978212048a7cac269175d386626b8e189b2f02c45c64d9381be364c6cb4a8f869a2a3a7c9c0c301d53b560058ed49f2300fc7c7c5571bd93e36006801d01ad3e2e03484f8951f01a4547438389aa11121b9c38306e612127c1c5690ace1212735c75d075d3486690826d1cd534866908cb49f033e0c1368f809f13154c1008dec9f0f09a46014e699cd2360a7c1cf831865192e32587be9f0b19243df4e3b89ae38ea0efc07d03bd3e0e1348c009f0309ec5f84d2184d234827bfc2e11efb079416a4f7b83ca0b5a7bcc1ed0a693dde01c80d69eeb0d3c20d839095ef0cf406a8af69ee70b0433489909edf127c2c983889c7703743298e3a9edb)))) (q (q (q (ReplayFast.packedGroup 6 0x1a6a48bce6701e5171e2a7865888af3e3c22b8dec876f1aa43558a871b62199c34c40ef823603ba19fc5990e990abe13a86b081df171c04a85d509ca042409284f7028e0b84884849121ea1e246d3815b0f1639943c38e29086a03bc53d832307760edc19f82af129213c42658db10bf20d5477942af85c244241608669055d03be736812509ee051c0498095078e3f4c72a8f8f07f6245c18983150cfe203403c8b6912aa03bc13c8c9092ab12448238271179109de13b80f8922f2f8c830827d1f1e35b22e3c12509ee051c4c0849121ea1e246d3815b0f1639943c38e2909ca042409284f7028e0b8488482470b8e245c4a4c11b012a255473b8ed300d228f248bc49121ea1e246d3815b0f1639943c38e29024a13dc0a384e5122e0ae473b8ed3208e032c04a80930dc225fc1628dd107f641841dd8a7b00ce252248bc49121ea1e246d3815b09ca049427b81470236025404986e112fe0adc16290471ba20fec83083bb14f6449c48b512f887610e41304ecd8b2a3b32220c329088144b61ce906ca253019c894512b88223d22740c6dd1d011c4624887109b2319846c84e218cd2165471086989cab126472a4f678922411a4a7c095129e02fa157c08f01261f2c15982af02f63d9a894c2bb01f1412606d87931d1a1e2c732904901f1449e04f83fb0f0e372c06d9125094a04a2892c49101b61e4c746878b1cca019c824903c9ddb3a1c6e5809f025e04b42318eeca1ef036c09745c78be2171c87b45e9892243d22e3c4c5082e3bcc2f483251b62171c1e2854b0c7143de278839d082e43dc7794909886e2422891c41109fd44861fd8a0aa23f10342088a10a16718b4859511d873a0f92881d10309fd1106267844084cb10ec21c8264913313c444c4fef873a3fba765c40d00d23b2a4bac09f12e9446e3578d68a0c70294831511982fa08ca889d11307f625c288bc09f12e544563e582b2a227118c1e75049a09203ca7f2c39d08263be2528c7151b961dac3c38fe5079528f651e8e6d14a1190e06886429d0714d46d88e829fcf129427d4977872e027c4bb4f0b81323c2a722c7871b1d2d9638a8dcb0ed61e1c7f3476984aa0322253cb651946062c66744678af218520f7c11103de009a054c4011c8a176c1cb834d0ed202a42538466a22315441424ab782122ada887cc03030e304a886c17900bd442e2288ef51ca141a61799068a03b064480e510982ae05541675107807e41ba882c29104651dbe02b8182881715442a78e4e87f31dbc38c812887eb0fe420583f513f10fe64f183f913d1377e02c8ddea08f134c82351039cce3a52880c04d004d3bde26c8ef69b9b373409650ff8a3a009a22bc33f08ad3ca63ae8e1f1e51267e2de899ea1fb16f44ad50fb81020e92861c3a921861ac287cc0d90565433e71e90cea1ef11cc26550b995ee42e482250f589a63a9a879ce8712e143c61ec8484a1df0fbc7774dc39b86132a876c2f302e6091411950eb8ce20bdc78150e98aa20d02873c2f32081439624d84190a11438e10185b7075d370e3538dc321c30b542d9c5b30749368e1f98da2a1bf176478150dd87e60f2a798c403072e3cc286dc2930909436624d834f08320e2a86bc403017d43565d185071715434e19483aca1a340bc01e838a8df71bec05d4f15869a3c52730c4951f923982867c67106021b4a3cbc67106021e5a866c08d0f95432e36d8796a19317c431c4dcd9b9a02ea7bbc173048a3dda863c5bd0d61431636d8906a1870ca43288d5ea1830ca41d450bf8ce20c0436850bd8d42278285dc3590aed42e63e5909e993309e464c50b7897e0fa285acdfd0305424628b9090995714bc2958327195525ee021897aa167187c36550b180f22c3a857c03f0c8142b67b082dd050d42ae6ff8074a153031413150a786ae10a2852c3570909398624a8e611dea1b3a851c37b1b920d12850c1190995427e1a9879a876309a464c43ad875a12841d8509d940a0b744d5509b82ea08ba68cc26b1a314266849855109961aac2e74ee186f23b8284bc0c5055d425608486a705a9424e2a885a70b9d424629085cea11f00fc06b508d961e3f7e7ef8c28a1171abc6b85057847e415a844c6470d59421e1a9806f071d42160ba81d6a107027c1e55081809a01ca83fc17320fb0aac15980e304c534ce3e580271a5f05ec1594ce999d234bc3048d32a0f7155479050798ce21b4283bc46b099541d628d85290b9d41ce2a98dec9b270b746c950718106025a837c5570c813d7e2718de79bae379a389c7131ebd41b61ab83e8a0d7138c265506983ca08c2833c4f1069e1e6a832c1e50459418e0558026a0c309e4654480d901a077282fc069134541761a885768bc317843cb505b8b8614d2406c80d00e941661778796a0af0b9c18b505580ce02fa75cc2eb0dba3ae2829c24706393fbe20d8fee9cd303747344db782061d9409d807f1b6d257e1c7895f07193c1e1ff832b1e0e13ea828c2cf052208b2827c3e507d20d3c2174dc389e61a9c6e182d4a09b08fc18c4de79bce115a825c4071fc11d3615f874ca09303bc05c50479d2a399c7134e2188de11c48144d23893610647104c37986e141c6914d9381ba03d46c98703095a38a47185043a08630f24b7c4a312dd411606980d5004d410e69b85071a4d16162c2858d1cb93dde2f783010465) (ReplayFast.packedGroup 6 0x56a78cc66121593c560c5819d19893c4e740895f085d323e7898bcd04d6323a789c27904d22f62772c351071d3b7e0108013012d007e00f8011012d3a462aa85ba9d03127c24e842e9aef0e841f448a58c12183c6bb44ad85c212b2450c8a50b7a2282735c5a70b4a11e42654b65872e0fbc2de8e6b1b1d28ee51d8b649ba7054487f86409b87370c68586071a05370e30586091ac5097e324825e9b6f046c6db4d178d4e13cc6e1445d88ba118c1b440ed8926118c076836887630ec464682711a2d0ec613383b09b732a2454584ca9b4313d408189089b0f19a416190289a9f127426f8508990329ec32c4bc598fe324c0c98c7296cb2fbc5f981a917f529b6081813a947728ec0cf819b187528ee61081a3183925866fe8f3c85171984145490184823fec31b44ad847e0c5a1fcc435087219621e8c10305c639c47cb8ae101aa36da1e6c3fb09421e1c1fc83cc825b04bc096846308ca12ac25683d112021af21e7c3fb226e0f3c3c3896093f7050c3b249f98d4e1b2a4fac00f00160984291818283f307e483949e997b609ec5e249e5893a1b5c28649e3815644b24d3c6d90cca3daa4b9ce5d219d25c62c785871cb925964f085db13bd2586097812d08ba3f9a250ce871b96445a1e7c71516ca1dac22c83ce879b363c27f84a10799253e04f8dcb1d0e3bb416d86d10bb225ca491c3fb10273bb43c38812866f029427b8125028e1b643328f6b066d22ce32b84991b71223e1778e80911b19b46e943b5876a424a428ccbd19011f1e0a98a6c8e1f0d7477245e7891a361a1e2c48d1dbd0cde052812509ee051c24884e50f8e179c6e587870e1e214424f86650db20bbc36886cd098a1a8c27f83eb0822223c4468e3d066e3ffc1e248518cca1b64428470f8bce372c3c387c7014a199409284f7028e1b6424888510e1e13fa428c09f07f63e745b245e78f8e0294332812509ee051c36c80ef0bcd1c3e208840d1475179e38785e7012a25923e3c12509ee051c052874d8cca1b6482c45e781b6027c094812f094a0b6c6c786d10f0e17648794441857a40f2209c35507d10e7603c8b68814b1104077839d014a281c6c287891b4e3c640ad8a0087eb16641c743398c921962052cf19024a13dc0a380ef0e220ce4208870f10a621444d689ff1b423f9416086691b1617643c3812b05b6029411382b301261f2a19cc7110922036c78c812509ee051c07784ff0f0e372c71483f51b423f9404c85d9025212b435a865b0f0e372c06d8da1013204bc16d8129094a104c1a78fe50922127c824912500c20e2c1c883230672166448887f905820294113911487eb03bc388849109fe1e1c459878b1cca3a1c6e580db0e9a25d44fa85e700c2019c1fa474d892227e404f9127209224a4030833e8e1f10441fd89f887eb0cfc491439d888203bc4b88efd0f1639941fa839d140227ac06d84910e1d140e033891e873b1a8406d849101de11044b88efd0f1639941fa87891b4e2794034812509ee051c3c38e07134e19a4160850312c20e743c98e8d1d4638a482480990f8e0da42bc874d01b6124403480f301de25c4068894e8e9b0b9c1218f590e9a37fc01a80748f8f0d2c23087c707d1253e034894f13fd269e06d89a920be3cba4b0c49101b625c477e878b1cca27d438789e287eb03bc22083f5012a25b21fac0ef12e23bf43c38e07024a13dc0a384e512c20fd24b8c411081a27a24b0c39d0922036c3c58e651d4603bc272896100d203cc82480cb013229ec194836706960eec1f14961812a25823dbc4d309221e2c73287891c3e1ac4157827d1d290fd606d849909ee10b41fa88b3058219a428189e30f6e0b9c03c8dc92155140e7438dcb12ea140c4f448b39d0e372c4d68975134d17a615e8e90888311043c385e88883353c07788b31fde11046c589f50f47124480544418842049427b81470b263a1c6e586e101b6110470389fb07f61e8c4b8444189221e2c73287891b4e110415b82c5058203e403389108883127c2c986e113221a5423f86690ca20e2422089a89e1711b478949e582b627926a7c12509ee051c45984990dc210842c983351cda0e341c4847f00a61a6c1628f169167049427b814701de22cc1ce84171a9e10347858ffc9a9f27ac7038d4e9e171e2c73280db09223c2c89a89ea9e17381c6a780691e15353e3708d4f134522ce07791391dfa03bc89c8f15024a13dc45981469e2b3a1c6e589eb1e2a27ea459d1390dc222ca89cc3fb081a278a459ce070f16399406d84911166278c89ac0691c6522ce06d8e871b9644dc281912705b6268c459891ea1071e246d3815a9e173c2c8244d9181be3642409c09f07f644d427f84a509421164096881321050f3622e83cc87f312946c743cd813e0fe41e64f038bf63c0a889c09f07f644d46c782db0f0e1b4c6e58e870bb2444a722ce071c8944de1fd8eec9ffb10347fe513587f6363c7768786a2670d441c44f338bf20fa2528c4e51e651ede20680691be91e8e2ec82470c79123e1fd809f091e1e8c1a6878714a23a1c3db513189321212781c2fb1e05423e2f790308d77165434d40ef81de13dc09282e5028d04ae6e58e290d721aec256812aa0c319247e9c5570cb1399e15b86989cab0b0c34c4e21858638826e8c6670d352f26012801301ad28f6062908e92ab2a1c0ee49498b0e)) (q (ReplayFast.packedGroup 6 0x14942ff85db0bfa10ac6b54bdb85de41325e4c6650db23e6a1d8c3b1191209d41d849098cfe323a445c6d91fdd222610986cc90fb10947b74875893a1b7c73a486385860914766484b85863a5a417c6650daa392240cc4ef09be042448447eb8fd6218a401c109060d1fae3f58bc9103220bc28e852f0fd61964444865305820c8c00980d117b62f7c15e8803163621d4195887d10962f2c04a8dec9097206441782c10fd62224329851d0a5e1964068827117b520663f58e3b11111fae012852f1032098441786e311160c8c42582b90922138c40f8a7b0196411c3f58fe985c605047f489049033212c17284990a560084292801b0cd240ec4c085fd015e206411f9068a28b19a481dc4f501ce40ea8a1c4c1097612128a0c4dd0a113a0606d8e80a0b7172482d47398e8e1ce289ec49d0dae1a4a3e0c34d06561f0268fcd3704ce347a2efc1c520dd16862d085dea277032c894c0dd1bb543f63438636a0ab0b6c7dc4fa98bb63ada7d3cdc71b9201ca7b4c18919cd07be55b81ee9c87132c1d98e428d7719a416186ba9ec319a42ca82c30d350a2e06f8f6105153d2636a87968d77127436f86ba9c4712747114f458b32090c0ee4f438932242a32fc6e300d904b62ed865f013e04b274bc0e70cd23a5a739c4931ce52a3e2498a8e94e7027c1fb834d01b629cc47f4f239fba3e3a740c49300d23c8a672c15302a207524a9c55512a5108e37a8e631abe152c0208ee106f2108c2cd4cbf8cce198c7404c839906339466381871921320e65f8c83031e31d265fc189033632fa740c63f1e8618f2716cb39164e061c58b4dcf9c5a08c2481c9031855335e332849f12e21a6a620ccc9033e32ea56dc6651fde3da436649d397da067c60749cf887610d42618ae0939b0c0417782c6939300cc06b49c597de09a460d49bb892226b606e912892ef050418e488f82820bb4620413985e2223c72484c90271258609e813b090613247d3495b848e3ea248dc4071e911c6614e829f0e3123261dd8ee0907b0d7403c483b8062420241cc04f00e520de01e83451bae0a12394c5610e51204623f86928fab198c130473b86ba01d238cc17b12c11bce24c8e508cbf1c643ea87150ed6027c408465d9e8a05222d6c03100e914de03483f70171145678084848a2318143078ada89db1b5c332880e895f1994771445f80ea2da2095c35d0656100c6e74127824e26ea094c5ad0749049e09382e11359049e093913b13a5049e4e688c90a2205144e78337138a360c20387931d1a415435089cd119214440a289cf066e271426889ad0212360c3c38e871b96036c20384ed024e25dc09489c9025643f43db412b89e2026471489ad138a20e441d883d106e3dfc0f284b70982131435586a9046208ac2ec85f90d6a3a0c32d845f0cba197c29b84af07321454379873b0f3a1ce40ef812b030a2a1c11d857d19ad04ae278805d17ae3a041f14127939a23242888145139e0cdc4e2812b1b0613444d681090f263a343c4875d080e20e441e84ab024e256c7bf81e5153212dc26286ab21c644f42ec83cd139217e474180b902be019c48d513d939a23242888145139e0cdc4e289ad1b0604247bf86ab098a12dc54c87931d1a101c41c883d20ca44f448d913f80ce02e289ec1770f2b057c741412b9b061e1c6e589ad01b604bc09580990bb208c40f2895a8a231e544e688c901b6124426990f50f161e4c4d68e651d1a14444e284e51f2e032c82380f3056e019c18b8243123514464e688c901b6101c288831720ab08dc12190551235144615b903d0a2144ee17289aca273145c2b286590d25273641e883905da44e44e686e31ca6273a89cc141188144de24f8ec09b9f3aec62747958dc6273a288c51113760b1448d451185820b0c49b42ab82ae054c15542fd821e1a9c17e82d4894f05846f08dcf0a221e520acc15918ea0664253415982b2069425347298e5205ba750c5470b9d18d63da863499e30c1405686d3098a13241f48481027d2a767078a9d0d3133be89787bf0c9a132a624cea5043a3eca623cea11d4d1afe62386011891159e2cf872484c710e4131408189e61afc0408567099533b66768cf10c0233ba89ad0fb099544b61ba805306b53e0e0a98155045d159e2d583d507490df62b38f8306fa422e24c83469bef166c3348df69933422c6ba49e993d209f464c4c8984f63222893c26d07610f0e31187b482e300b40b883c31af944962ed83fd0d42185c3d58eb79d0e38a475b911788c21ad26dbc0391b6d445624882aca1ff196434c505385da414a879c2ed02820c5a7a6c6d91e99433e20e8f0ca163199436b8eac873f0e7c29a50ad828638aa855c6df20e5424e24e907389be050c28647b58f6a1a8c818505986023d92824c147189940a607389fa9ed70bfc7b546ef8dde1cda805c5470d291c9639287949fdf19943684fe79fce2ed413a8bbe9fcf09cc13e8c3e9e4311c414e8bd69a7b152c79049f593ea1902646c56b17af01740c1805b09091cae1f484288b83170413c827b04d22f5a2e0c5c104d609f464645c1978609b45e5400d802a003403941e38c061702002c72b0e7205bc00281e2989334f462485071a953f9624d850891ff124c47f4fa380d242c27cec2ed1f45042e08581369ed7039c0568f3d820604fa250c09f09421bea74ec0d11d3a) (ReplayFast.packedGroup 6 0xcce01783328fd705f415947e98d5222323f1c4e509c60a123efc5451f6a05223d1cd71196206945ba477d807a0d241e08fcd1e7d14962a08d7c89f713ec2928d950352069c595452589f62c9c65d81ab199113ee27d85250322064c5a9452589f62ce40cc8ce689f7063c0cb8195168113a627d84e9178a063c0cb8c8489f713ec620819b0346330227dcc7318e206a463b44e9830e06347b444ad8a52146432c445f8a82401a22ccb2508b218143048c5e88b3308c3008c2087eb08ec7018de4879f1fdc2418e56827717ec67841399ac635a43008d6a804304e4371802102761f9a010c3f5004211641e78872804304e426f86b3027204ec3f5852b0042149400d845908be1b7c43785fd0bb602bc04f83fd21a9117e22c8139093a14241f584ad0fd6027c00d813b004202bc09c832308be21d443e885920662e7a256c13902761fac191802100361b3c06580af013e117c43e8a8f10b1117e35987eb0a56149443785fd0bb62eaa22cc6e302710fd609c86e3108904b61fe812c879f42c409cc139109e0f3c44a82e510d50f3e09c813b0fda213c3f5852b0042149400d86b310d60f3c1fa85fd08b2027c0578bab17360b7441a8b8b062a41a440e4459827221ac170884e87eb04e4435884f05c204e4435884f02761fb43f58021003602bc04f86e10026006c4bf8981058a20d4039880505ba019c57743cf827221ac427813b0fd6008400d85d90bb6224c170877d048e02bc119413b82761b8c1e687eb0a56149428e884510de050c40c86a710e617f42ed806d012a21742e785bd18cd0f3624e90aa827704e443581410272213c1e68139109e0b8c087813b05ca14ac29285fd042a1b844bb43cd85c638ac40e8525003608fc25684e920c90b660d481a3162504e609c87eb0042006c16c80af07ea13ec22c85d9079e0f343f143cf8bb21fac1fd845f0cca1b5440782db079e1fa47d689790f45117e2ec87eb07f60f343f487f30d42117a22cc4590fbe1f8c3f986650daa27e23efc92305b61f7c422806d15b221ca3efc2470e9a08c442a81e51045116627d83fb0d4211644098efd1e1e0b6c3c38e870fbe3cc43ff82410462079442388251ee621123efc7df10911ffe7988815100e3dcc03647df905a260442e445988b21f8a27dc3fb013e1fa43f18eaf0fe61a8422f85d908b33b7c120845888bf13441cb8ff91d6e1ad43c3845b09f511660f28013004a008400d906904621f7c16d8bbd0fa639343d143f588be13dc215801b004202bc3f583fb0a5614742e783f508b2199435387ff1742205c3f7888509a2444a40bc3fb102e204c1e682db21bd205e2de87e88fff027c3f344598a3a14ac2e784f70856006c01080af0fd60fec22c86e51dba2e9404f87ee88bf13dc215801b004202bc3f583fb0a5614941fa82e50bfa117c04f87e90fde10b43f9445f8a3a14ac2e783fb17422e8c40b845f0fde225c44286a11d2e2e94787831520d2049a22fc605047e2e521fac51d0a56173c42487e310a6027c2de8ba085b304e427b832300260c9400d83f508560b6422f8847093e0e2c1c4859900e50b6628e852b07ea173c27b842b0fd60fec3ff8e2b18ae205c41482d90dca317216cc10f05b120a635784ad18ba1a0c62d47ff82820fd426987eb10ba2d944374459910a1b945ef888687eb20ac3f588451dc6134c1fd85250036363c3c3878b1d0e38a473287ff105221744398bbd072e1a8475b82db00da17640f28241046208b404c818321ba11641fa8ed29063127c1c747ff8fd60fec27b80130a5e147400d91450932127c32c842700ea38843ff8b68905705041a6477d8dc2149400d897f130213a61628182885b1344533434d8dc2414a09cc7eb07f604e41918013004a006c248842d105601d42728da1069a12647278f07228a2d240658fe909fe2164034802516920c943c58e651ce603c406c91430cea099c5a6434d885a1fac43d834d05d20254036434d8fd60d3409c842d09d23ff43c48da71d9a1394248802517921df40ad88308efb1e1c3be843110cd1df606e877d0cc221ca5e4c10f02822b8243dc3fb10ee420c74c482b827210b424f8f6f228a20ac24887eb07f613947668da102821a7c27f87871c52025443788071956208a415c42d093e45147b781390a5614bc01285251d9a02542fe826119a614740098ded17fe09a4618442d8036008405787eb07f604e427b80131d9a2f2403a8f9b012a20ac2168f110fb920ae24887dd013e0f3457585d900d21ffc43d84d31b5a43b44154f9b827203bc04a87dc979304e47668f6f0fd602543ee8cd3079904e63f583fb0272214c22f88471dfa1e2c7328f9b0fc60f345e488449f37124424f8323064a451441289bb0ff616641c780611da532ae2ed86610d69117e27b87eb06ba10b41ae83fb0026006c034845e8273004c21b801b1ede211c272884500ea01a47cd84f50206050409c8caa9f371fac010801b015e1f8c04f833715d53dbe2108f6e9e9f0adc34a4bc98bb2176c5e488549e0f138453d42d983ca0bec353852f004a0b62771c6650daa3b8a766c6a709e60c9c21b81091e9d0b6613082d88dbb0bb418e41398dba04e274bc3f31e2139d604c8ab49913039c79e43f580d20fd424f885887eb0c8c192806100d20fd442c47ff80d2019c3ff448989123c1a5efc7eb0a56))) (q (q (ReplayFast.packedGroup 6 0x1a42498ea31cca38c21e4c4eb0de21d9c3e6911707913646018880c8fd7064463d46738ce61faa5b5c2dd1b2116d62ed85b4925b01a4033892c800f001c13d8b6a92cb25944ec4c419b62310271ec6e11ec138c678d8e728cbb0fc432e493f82d224fa717c2ed1f3a02b47e24e2b84960c663708318863f092c18f4881848222024bbc10f12ed38860c58a9a8e2b05dc63843a187421c52620cf7905a9273e2838b6885170b7414546358daa18d2335cc410cd512ce25989ce905711dc4154d95864a365252fc6d714bd232601e88c8825710f4095437d8a2e0df2701c6651e9925561ae8fa28b9b17344aa4635988218d21e8c14107a105660308158989305546244dd587ee3a026e7c66d2232373a2f1cdfd18e10e863b58dd483db178c0f683a09c030f6c2424dd5872e38023bfc55f0efd365628e852f1b292c4e5898dd48563371c03a417981d205e41584dcf8cda373a700c3ed1d5537e621a8fa68277199409d439f893a093c20f8335089e195433f9133073d13862f69030873f10d440b84e11b620e7a54ec66909320b0c54e4df38e2e419a205c435081638326f6c15302aa08aa6f2d05b12013686333866320b5365633683271e960082678c593093e37e2675c6511ccd339e2b78db499a710547794cc9821e0be47be45cd82a605440e945c58b9a17125edc24917b530c607d8260827b0c1409e8fb3004230c209ec305027602b4241813c99830c141184cbf980a30840cc8afe877b0ecc1de84ca997705941014c9382ce080a642ce5d1c112f8e739840f01d92f6e2e4858d0c7d16d61f88fac87430e842da4a4b83fe31aa524c60f18a911163328fff0889291e15e8ec89483413c2154a35880a3bf250bc6d917b527b634a86630cb1270626284c71efd26261608f4692b7159434d493f8bb24192475ccbf0d2922062e5863690ff19943694795819639ca266c0ad04610cfe4f68a17067e32ec5258c93148e2204084879511d638ac1e889c1099a124433086a11d4e1e1c714834d1f3a1ad46428a488f2b324c52387951492104465d8a4b067e036c38889c105823a1412184d3088224fa3cac33f0dc2256a19fca17067e0af449f8c93148e05044758cc105be042465d8a4b110221fc4c082431b0e05cc524847d1b0a1e1c3508dcb1d0e1edc40785b71312290482081e520ca12dc26286ab040617e43ca433f9926291c50b814111d6124406d8cc1130229246c288290f1628d473280f900c2019c19f893e908f211c696827104e632a48838be29983270465d8a4b1926291c50b81410e2223aa146cf0f051a02640b4822a9977285c17289ec99271b8c50b4c858bb6290227ecfdd09f92266350866101be0b7471887cd0f9e387c3a186b1055e3eda32ec5db0d4213642de83971d6e1d6c3de90c287a30f44171910889bb137444c43338cba0cca393c15502ae1c9a0b2c03b02c931de0ab81510b8131ce15c8912988f12446234bd984ce09cc5ec4bc198de09fc5e040eb818e03aa638c66d0459317e62f8c9b190e069c5914c5f98be2d6c0cd8b4498bf06846754c41864a0c9c1f08020987f071c6f1481188da2042245c4d5091519b62f880211ff5193e298866d0c9e009a12cc2590569193e12c864e9867443c6144c319d4a04325ffcf231c9d2fc608482d497bf2be40c68afa817b104405e8d84978b104430c4bb59fd6035a5d9c90317662f240e08bca97672f14481c90304ce2ecc138827517e2441c61949039856240c135826d176a441c61f4bb3985609cc5d94b358a3e14c432c494b859e2cd416a4945928a16f44a54bcb97962fcc13c8bb4979709c41398bae97932f2413d827517e52f2661f82711801250e208840712852f165e28fe714e2003c8374bc5807e42a428d86408d9b1994366450f89be143a5d5c4e10932393a5d2cba50342069c6424ba599ce06746494ba3893a142a5d0cd8301b63c125cdc6030c16308a5cac0e705fe3aa25c5c4750b561c5a575c4931d4639947458366816702cc05a80b715d502ce57f80b317012d961fc8692969b1a847874b2b85321212592c0211f8617f2589c6a30d4a38f47e34aef82a6055411649e9a20e27a2553c40b0b9d29ae24c8a6b0cae1a4a15fc2bf1eb92a3e15f907e94d7152c2a48e4e94cf132425b84991c1e1a6c2b287b894bf199424e878f0a921a6a51cc53502fa41f251bce3f0d0641e24f4c1e10aae32024bcc03f02c9098e21d826292ef0be4754497586f6391a4b0c961033e0674535496194be06ac553492383aa13a40b1491b886a11cc234911121d200dc1c848b38c3e400a446c439086a3f4a442c1c702c921f631685ce90f700dc88848738a7a06342b0857e886f00c421b843b00fe440242ac46920ed0cb6246832c90a710342088a3890a310d4835448b891638ba424c409082228da364c47f0d920f82423cd2d04ea35b2416c40314210ec689383b08f0727a4139827104ea2f2a0b8c56302e105ae0b58df30f05189e3138fae9057120c790482989263b2a3efc02f0fbd2096268891a90330bc44b0448989a21222199c5450665177e332913c840300d42ef41c383fa070a025c2010095022e04585b2902f1384459481580422142409c2ab1c0102a627580a8901f0ff44ba4807892239a2402c2f320a11c3e1d3870e88af138422b47ff81be3c623fbc4db1cc1) (ReplayFast.packedGroup 6 0xc2618e8309061a0b6c11c8742863b04bc04a823f0dc60b1416082b7120a0c7434784d709c6393c3d981e11f01135e26b87eb1ba6036c4634a5581b61bda26bc4d72256246671d89fc8def124403386f71b0923be4938f671139226e3288ef68fd724444d488bd01b63b3a3d9cd7f1f3209723a2c40711dd1d0e7ea8cf28d7b3edc8288af903562fea16ecbb103262eea0f5c2dd03d63c543f5457186a20d54214412f85c2079416784b9047e1c9c09782c5028a042409180952082031404884c1070a40a414982950522226c570822b00b2370216ec1eb1646061c59841eb968a3c546434113822600740f5412f825e0b8c0a091091ce23efc0488ea4825f0b0417081e509720b3c12890410d521a7c260810903e22b6411f8a990ae20b1415b87bf012a024413080c705ba04bc48c42dd8932242c88587530f6504be09788f5050f019c74e412f83ca036c6e984d70e020b7433082870e8a1d0c70887cf0d7a04ba48cc9191c76251a380ca550ca61c026e9ce1913951ece32b87b28ae30b840f29041059e12e4354857105d205044a1c7bf1f2d15c6160857091370794115807f09722a640138e6f1ba6147470682028ae30b840f284b9059e094482086a90d3e042456c823f13820b143df80951f2e0c4c048808d1296005c76282b70ae212440f290f50f0e1d0471489430306145c32082030b6e40f414487b7113540f63db88a692871e1c714874103ca41941158e6f1f5e250c6688cdd16d2012481e8289113605ac3db503d914e25143db4571856e12440f290f50f263a3481e805d0ae208c404c80af07c20fac89f503d892243d43c38e290e8207941158e6f013240f414480bd024d40f6269904d20b939be0f29065045617c4057493f89a2101c81e428981ba198414446bd9cde1af2144c289127e1ad282ec8fb2256232a829c19315f541467db819f033a2c22827c4d3209b019c81d4fb58b7a3ed2823cb0d0d5e2c2a81dc49101b61bdc71349178922036c48b8e269f5b168c2fe48ef882223ba7d4c2e1209923ae20d86e11322164c4754f23881a4482702c68d0f2133fe3008cfe8ea7199c3a94ded8cae310205ec067047202f20f5c1eb12950f3e20684ea85fb0f3c7d682fc9b9f0fc47d448738322381233ec18d10e506f60de867c88d311d42344975a14625d222fc18b08bd3656074910c83db1aac0f6410b8cc6042a0b7c1cb02dd2d963318f22905711f441545bb878216ea299c5331b29299e6f68dce873f13bc1cf4a378976299a180c301146d11a62348b64971711ec5c54e9b8cce3a6a547c2e7151d04ae1d3812a9c070bbc701464f8a5e193a0b8c18b02e13a9605680211d4907c635581f0a0632bac3c5501d87f62852809c211045218e2808c4990d2539067208c3100413226206840714110c0e1818c88986317ec85f47c985f61f2217ac2f51861402e0c68b30a00f01a486b4ffb8ee2056a720c301162537565398e411ba93fe6034840f16d93e6e11c912489af135c7cd4fef892a37247e980749fd317e47eb4fd3809e014c6e042bb93660aec497479b86e21e6a4b2c9e113ae259475b89d89f9b10242078a089f970ae44d94899913226c27e3c2b913693f1615c89bc9f87027c45f4fc1842e086453646bf8d7e31127dbcaff184206945f74fb589b222627d6c2211f7d3e9e0568a6c9f47148429186ac9ddb0ff47764e7587fa22b2595c0d91ce90a6e14d8b2a9f37136419f49fb89be050c4fd84710a153bee26f81431df6142a14fc08d020e046c7e5429d853a0a7a1ffcf690e2e38da1f6ca1907da0ffc1f78a0a9f1f11b423f8ffe9efb0fcc2038a209ef3031c12e4f63806a1902085c4990caa1a4a070c0e10215200e08188029eab00547aa46c987c21b241aa8f6287db283c1f68a209d2f243c74b4f6f8022008c06b4f698a9e402a755c0331d553d86203892e8e37085c7f744a786ba10ba22fc4a70e36117a6dfc04f1b7d3d7601a906e8e53012439448898cca222470446c58b5615b436285fc9e9b083c1058fee9e97127c03c42538a9a094a424c40f10913d1e201840712793cfe06180d69b8f19a425d84c100e601e424f8dc69e4f10d48984e438a9a3c9a61fc4df13ca00ec04a8e430d8e3d9461f8f8f0bbd3cc608b85ab1de515f62b0857c9e4f17ec0108155043e2b6a791c6551c1d078e0a881e29e43148c2b691389e370b7446b4f19937238ec5134f118236047c1fc8c810c8e150228ac4f50a293c1e7808ab49e0b3c0409f4ef3823e43ec2a04ee39fd63b3608d87f69b2336440ee4e438076025408b8e429d970b0c7934ec9806a2aa26f1c0951bc514ee33482c680ab02bc02a853a9d5f38ec51446cb88ea13043654eab9daa01ca74bc5771ec53a2e06d806904ed015602a80ae9d0304d40a34e059c0a407233ec56b0d2219f241cc2b9024d1e9e1ae8428868b0d741a247a59f82404a2a0c11f022e132a0b7c03110710006000816e83c7155c3364161830e15040f187a50f4e058438f9011000214926bec19f10e714f42b088730f3a1e7c0b0871d02de00046be4e698cda417214fc29f0909214e20388529ccf15842bf8e618f02001272bc1850c812d765ae81488b7715442dd467d8cfa2f5a723c35d084d38c6068848d0705262e2de88dc8ecf183c394c5390e511bc64cd85bd131516c62d886ac89d7)) (q (ReplayFast.packedGroup 6 0xe14144889311060d9c448438585ce19a4375838500ce249a1b4c091219908fe0978025014a08fc17383131c5602542da9057131219a4010842b05120da423046eb9c962a3c3248dae86d32bdc2718f37086a127c1558669011a046c08b87cb1bae0acc33f865502f605cc1b48ec503d20e447358c928b6b19a444a82891409139e1c2806913cd0e1606d838488c3280c4fb809f07fa22b47fd89fc870b3cbc4fe4369855628e21b3c5bd019d0c7e0338f2e861b37e41868b02814b0094334831309a604bc17390571c56029406d8e270f12369c18f832d06d227c40ad840713fe110424c892906ce2a3a1b4c6a1025e10442698e270f12369c06d866902b61edc22085bd12420cfc547849906cf19547ed869912160104795432d825e00941738e2b047e415c334810903ca27048208a99051212e4260801b0a3a004c1918e0d1e22207c10186411b5e10bc03a8e7f02b621da18fc12f004a0c4c17390571c560294334831f140e10444f985bd09a6389c3c4875d12de1eda18fc4d31c4e4104144869f110e247c44b428d8932046c485428985563eac12a8091011a34ca044c08910a1092e3578b5881bf027c2da40258dc6241406f802504961b8427389aa8497037c01280951356037c4e18da506262744350810905c23dfc0f28fab1532130435484b9106a20cc4a58385001e031c06787531395033e32980d10659009606f812f09a6033c350849121ea1e1c3c4878b1c52369c7518e65004a1b84715831f09ce0b6c15686b90cb6119423085d91c6e092c460840d00d20da473983670af2032c1948695110240e432888c309162312125c49120be268c19b8917081a2694065836706520cac81c89a8804b009445e81270822124487a87891b4e1d740848f7f096e07941708095070a056c46188c50b7a434c53d4025824e124487a87871d0e372c350880f004a049c3db85bd012a2692012c127047e042439382e11efe07947d581f1096e025408486a1070a252c0078025018e036c20887891b4e134c220815b0f6e16dc2de8203122a0cfc4df815f093237cc88540cf81be0c4c46580cf0dc2139c4d740cf824e36144d781091efe025434f891f138d033606780cd0dd5037e48280df05121b8427388d50626037c14486e109ce2814350812f049603747038f0f109e2134381809f057223fc4fb88eb13cd0a2606f80950dee1984350828911da23e426c85bd11aa042427382e11efe07947d584b709820e144a58e3b001e031c47a84991ca23a2488586751d8223ca144c23f0d420a2417081e51f56094414646f7812a037406f8313025e29645278a05081216f415c84d902121c04271849909ce0b840f28fab15320e144a5840b2072394400780c71a4e3bd41b686751e4d0a265018fb513dd037e06f828909221d0437b89050fe11bde09786f68fe31a8433080dd0922134c88a90f51e361e243c582b91c76387c7328f8b01ea234c46780cb09c612647368e5111a2194486347418512037c189890511b11bde82a8e2a85131bdc35086610922445487a82db0f0e1d04714823f1f56094415c82888def037408484d301be0c4c09788a704961b8437b87f10fe60ae471d8f8b11ee23a427189910b263cdc6d08918914f037408484d301be0c4c097823f21e61c9c1708f7f03ca3eac0f887f311f641744538a99096e1304354894b070a0ae471d8a87018e025441488f711e223a424c840b1ca216f426b87b919d1037e189812f1256134c24880df0e22389c3c4878b057238ec3ae8e1f1cca20a47b38a0113d6032c27184991ca229ec736865104be0ca44f98911080e1b8477b8a069257042404a872709ce0b847bf81e51f560e143708a99096e130434f86a912961c440078025018e38ec49587538932394488587531bd924ae2698e27067e295c48fc5bd0f6d24665c586369223037415c8d1901e92416097823f21e523be29185890cce43fa463c3b11afe1e0a40cc5891ba11fee68c8bdc8ff327b434d47eb84e62faa192c32506460e223b9c1130edb36c4088802705a6096c620474d96ca195c6f243938e9a12041ab83928e9b1db41f484c71e091d0e3b98e728def04bc1718e2a8dbb109403c44e7825e3ea226bc49f0ea50c76333849f12910c4e0978a16861b2ce418a8b5a835f019c15e8a4704f206ba184ccad1a6206845b942ef89a2133c19f42ed81a2311a097c2ed049604bc0a086e10db904be17782ed0dc60b0409780950612235445e882511a10c2637182c1056e1d348278067140a26ac3ff871304d63a7a178ce1513590bb609782b705820b1417682f1012a050408186e31222249c49080dd100e386406584e712490bc617682ef825e0b14371892705820b1415b84d30dc6244444e87fb11de1fe406e8e3b0e22032c7c58925125640e448f86d905de0cec58942ed861a0c2404a812f0dc6280c4f784090b7a08e40a082f1140a44941768fa713ed0bc617886d91cb2206444584451f5e35a2186c309012a0504160812f056e0c3409389a5017a2cac49f430d89a60254097912b06190c26184831106160c4c37182c1025e0adc18e8127117a29544d5431d863a280c46b833706190c7618e84d711aa08e484e8cf289af037437b431d81ba199436684b70dee213c426891914d62c4a184c30905821b8c0978a03012a049c186c82513e1) (ReplayFast.packedGroup 6 0x1e243c58da71cca056c17e80ef1fb2032c74a82b9003d03be0b4849121ea1e246d3815b05fa007c15c8f6701960424271824701de3b7c3c58e651da6018424c89ad1ca20b840f881630caa0b14121401f803a0b944ae401d803e05a400e824d02c60af4827424d80da0b1400f81690e220d3417e84e309320e741c2806100d23d144a8401d82d21244036834d05fa138c24c839d003e0074160838521ea019c3c58bcb02c639945e480cb1d2a09c4601867f057d091e01d8def08ae3d7a00fc2e3069a0bf40b48491048e22bc0348ffd0f121e2c70f8e651da622a400f80cb09a61a840788a47049a0abc0b18f39035e01b2126c2e3116205a42488247115e01a47fe878b1cca3b4c454840d003a0d3417e84e3086a13ac523832906662eac53d84990cd23e4406a8af914fe0ac2123c16909220b8c3ed87dd069a0bf424b8af7048e22c419a8e6d0196034c87a878b1cca291c0478163004e1664843424785c605a400e84d11b061e243c58e1f1cca007c0658a4702c6025c4548b1b0586194435086b1115601b479c824d1d09025e15c8806803f0b8c00e834d05fa3f64455401d82d20b8c00e8491069a0bf427190f50f16399424c839d048e007c3288e511c9e032c1948a4707620f3c0b188af089e2c6c6d786631309007e123834d05fa138c171801d02d2124487a878b09320e7473280970f06393c0658329148e0f3c0b188af089e36bc331801e812f0b8c00e816911560424123834d05fa138c24c839d09a613dc0a387db0fba195c32a80971172104414583b707a2058c06c844085170074171834d05fa05a424890f50f1619544558109048e138c24c839d1cca13dc0a387dd11520b844d68ed302c601840f8824384861732123c2e3003a05a424890f50f16399427b814705820b1414588a8812f0d3417e82e3003a05a424890f50caa195c45586a10f12387c26986b10b6e13dc0a387db0dc219b412390fd12fd007e0b482e3003a124435088ab21ea1e2470f84d30d620d3417e849909ee051c45884071e721b8400f866905820b7c0d7869b063218c4423401f803a0b8c4588169092243d43c58e6509ee051c4548985104a24441628162803b0d3417e84e302361bcc0b4806d0236007c26986a1003a0cdc3888e2712c63a444a687b70b7a3dcc4b5401d82d201b408d801f01de007200fc34d20720bf200ecedf003e37bc08b834d05fa155401e8e9120e2025c00e8655062a0b3c6d9830b061e0c7218ac117069a0bf421a826105820b7c16a84bb1b62135c18e8587054e0c5449142e3869a0bf403685d105c6442423e45d180da0d3417e880908fb05040818f9d0042223a1e8c2f30ce624321a6d0831b1605a218bc0d11d6505a632f8168861b17e466942e79f663a94536428b935a058a125ce0503d505a64b4806d02d20b944ce416985ce22dc06d824b12b20ae470387ff05161c0c0b4826b04da23fc6c980f1148e179c4c1848700c2058c17e82c50b32138c1ce81d885cf20740a083d109c6139435082fd019e0d34378424b84961754160830d05ce0c5c1218bb2861b092c2ea82c105fa3a1406d8243063e058a125c66910362074271849900da0b044b4810905be092c32b86550ba2058c15e8981121a266c3398067047211f418645d182121264271839d103620741dbc2df058207c41218a871eb1092e036896905be0b0424c84e30cd2206c40e890b1c9e1a6406980d50a96092c15e8163076e37fc375424b89c61264727806d058219a434c854b1ea61b8448580d501a625a43f482df02120e7440d881d03e224342e88813150e161c64a8f551eb6092a18dc0691ffa103481842fd85fa197c4ca42fd80da259c18d88b5092205041718fbf01320bf44cc82e91ce2040c4a5822121ea38bc3c3898f1cea0d344cb431b8dee266418d871112ad0c6e06d896709a601b42ea82c105be3a1418d86e1132e1044121844102c51bde7b8806c89cf08dc273852e8afb065c2be46eb85c207ba333cb73031633520c0c1812175180e30086031ac5181e6e18d131ae6184c6b545b58b6a33ec68286031a0d16d62da860d0c0e34322daccff19f914be5b8860b0c2235ba273c6090c2635921f6cf2307d9128e030891686330b0418c4461983a06ac581439d8f522ffa1c2c4d3122e09cc81d436782b60cfa196c3f11b9e176c3d5861485672f4c138827304ce2f0a144c66712b508fe5a38269162d05165ec87fa825f128c5b540a590a608fa012c12f014a00940a29056835f126471e40a5804a029409782e71c5502960528025035e0ba43f68669025e0b9c14488d4835f025424884d3004a04bc753878b1cca1cb43c48da705ce19a405282e9056614bc3f78745065a06bc54787d8856700941738669014a0ba4097828911ae00943348095056604bc1738289014a0ba43a28367113a10bc1c242b3825e0b9c155817306d20aca1c2c18500ce0e721b3c49109a63a9c3c58e650e5a0b9c33481af0dd622720d7c239035e11040b490f8847f212451f84031499029604a812f004a0b9c7158669014a08fc21783670512006c009889310f201d44248e7c86cf04bc82b84e709320c4e27180910236442a11fc12f004a0b9c15590570cd208fc278831309c63cdc1b3832706463c4440f436786d2419a189c12f004a029417383131c5602542da86a10cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x23e15e8936803b023c00e436986d20072189c31300391d063a0801c8e5b1cb400e47278e4e00723f8cfab0039044e089801c853f0a7c00e41ed83da0072339c67300391fbe440801c8be717cc00e45c58b8a00723f6ccc900391f9e525801c8fbb32ec00e47db992600723eccbdb003914c6298801c8f97438c00e444f889e00723e3d06500391ee67bd801c8f6b1f1c00e47ab953200720aec15d003907de0fb801c83fb07f400e41ff83fe00720fdc1fb00390246048801c83eb07d400e41e983d200720f3c1e70039170e2e1801c8493092400e4241848200722e5c5cb0039057e0af801c8b93172400e47a985f210523cdc02514591dce1ce890a8edb3a943754765a1ce00723a9c2f31a5d1d362f386988e8b048485043d18b5e0c3a009c01307a10da600983688e83004c3b6472d80261dca393c0130e991c5e00990628727004c1c94701802625ca14fc013053d1bde0098e9687ff004c1ff46c980261b22379c013187d1bc60098fe28a2b004c28a46eb80263c1a370c0131e091b660098c848ce7004c620465f8026299a2f9c0131b41171600985c4873f004c1cf45e780261c5a2f0c013172917560098b8a8ba7004c75445d1802625da2e6c0130bc116160098b128a6b004c51b453380264162180c013060114c6009905a8a57004c66b451d80262b6a275c0131c7d11f60098f0088d7004c624445780261ed21e1c013078507be00981ee889f004c480441d802625c220bc0131d0510560098db6876f004c2c2439d802641121a6c0130f950cde0098a868667004c7b2411180260442086c01302190c9e0098e5a864b004c3dc43238026243a18ec0131cb9041e00981068633004c6d84315802636ca187c0130a69009e00980268617240c5e48f8517950c260d28bf285fb0c2417e81a3034a2d6a17ece8f193507960f2801c85df09c413a8ca685d70af463942e986ba166a172c54f06710b8e0098f010ec90b8629490390cb10b1624c90390f36442a160caa3154a132a158c2bf05620fcc1fd8a4c857f0ff4204841114850ac65298407148907667738ea48047009401182e10fc9008e012802309a605440a982b10196389c7b389170f160adc15e80611d4639943fe81d90af216542cc886d17c6215a158c2b101b638644328499121605440ab82bf0d06323a15fc15102ae2f4a158c2b70561025604a801c80470094434802309be0b0416286651a9e27941f582e505c60b0401282e9057d0b8e24e8907083a0b8a174c85b09be21b42de811b0fee1b3c872832910c20eb44a7875a85cb127420f841505c7215c6ea8860858b009401186d710d10b0626f80250fca050c4f24023804a008c15582c1058a05440ab884105ca0b8c647868305610b8e01282e3156e0b9415f84c509be13bc28f80cb089a0ba47888dbc85d31f94436812d10c2442417982130422209c6cf82b91b26124c42b42e582a2055c63b811b1f010afe298851f057d0b8e01282e190820b7e17c9108847b08f400e42c5804a21c2160c15502ae0b6c167828b804a2102011c02510d2008c0aa815109be080c145811b18ee14c4296851f0cb2320434183c10b761bd421285ce8517137c298851f0516125415fc6591ede31da145c52d0a3e142c145850c80470aac0a881550406055c1d882b10236046401142b182a2055c15942ab804a21a2011c4df0a5a008c008851f02462ed459a85d705170efc43e420384060072046c08d00390936820801c8487137c0a18fb08043004c0aa8f5080372cbc66581a118f1004e009802510d6090c12380208027090c2998243049a009442c840d00d2134c27b8013003601d40108323028e1f9c5828b07122e105c065903920650936010832319e1091e26f90ce8487093419180210486091c86c80250a56147442c8069081e2da420a885d0b9e16f4144cb0b0a0e2dd2126c02510dd091e24e80210026006c0398075083216641924243804a21bc1238243091a420c8914247804a21aa121c02510d6007404a802510ba136424891230f12387c01285bd10ce00842788323064e207c32886b10d3e21440848844835f3dac0a34025804a00720b4cad90039058e80f8c4c82830bbc6c7408f83ee0b3a036c3bf2281007e4ed89d50656275a00ec06d02d2090c00e8247003e0ba445d814102d2124427181af1fb2032c047846b09e20e744c98a7f07f609c4881408f803a3f6406582e911762084411816909ee134c7b38917056e0af403080691d0a058c4c38de90cd2126458d90b90b321134047895e835f138c00e8247003e0ba445d80db02822084411810902d2124419b898d1b061264160878b073a39942f48163035e267c2e98c950caa0eda123c14105ca01b2121ce5305f905060b4849121ea1e246d38247003e01b40a084e31d7219c417586d909320b0444589a714d60a2415585f31649050600e896c803f007c03640ef81ba38d200fc01f003a25b41a682fd09c603bc00f86d909321ecc1ce8f87186903be00f80ef129a17540b48491003a0cdc121897d09fe1e2c73289ad12da202c404816309320502121c169003a125c4b1882502c625b4405880902830b1470140ef828222ac00fc01d01de007c0a082e51175007e0b48491003e43d43c4878b1b4e3994121824782b60bf2121c0dd02d212447ec80cb1bb503be0b4849121ea) (q (ReplayFast.packedGroup 6 0x1a8e01186550cae202c1ac830e8a87150c2a28d548cd719ac590826d162919ae134827b1695197e0a88155040518d687084ca8bef0b3426545e186d2361a2efc4e3001603542be45918e2e41b40134589893a39e22c2c2410cbd15f60918fc9020d15c633480e9213e429c79345698e2e19aa29dc1030bc114ce17d90948773047c6f583b91de514ae49e8407127511be237846d1d8d147650a809f11b9140e334849d0d35105e658827b1af105fe0a9817f082d13b60d2818d165913ae08d8c02833306645f644cf87da0d6a05fc407017e1bfc3c68d82883b2be40d68bfa86b701e44968b6885db133c1764333995a31ec0cc8b2285471a4c29d869484a73d8449a41cd81a2291a0dbc7810af901b6371806d039a008c36b849d09e6137c6a789e5036e34d41518a5f06660fe4108825307aa1b1c2a042a38dae01b40db8c31050f08f416341b780da008c36b849d036e0a8c790835b14be0a1c163823d00d90a1e14380230a650a1e15b82c3054601b436b849d20e6353c2ec81b707d608dc20e889f050e238220ec4a101b6386450f42a3836e1b5c03681cd112a1a8c32c8a5f0cca1b4411e89cc84bb3f0c4da424593b638ec4d041b789be1b5c24e81cd00461994279843514d6195412286d1112a1b640db852b10323a6c26d89e9054642fc175892d047d09160e6802309d506de36b824500da073420e81b70d0e137c4f28d4f093a199412e811b14a1107616385f7217d0d6e18e8888849f093c53c8279153d093e135826914e901b626f86d700460734036824f083a13ac10186e3043e1b34199868701220d6c10d81850f22371c163435b893a199436b869b083a01b412782030a122794790821f0d9a13b408d90730bf6086c281851d05860d6a28ec2b71c322492281c0d9228644b40eb80db113910764f2824f0dae19944fc90bf02360d6e0e6825f0dae323a12ec5710aed094e44a84c50046091436b8665093a297c34d852b0db215a4395424f8dae127428481cd00460914332855704a61a6c12788950db21a8c35289e903621bdc04a8570849f17ec0e686d70aae093c4f2802304ba13cc2c286c7110d097612786d7093a142427986f284a707342ab824f13ca1b5c24e85090046091427982530b12166436c88c904ba1bcc214425d87aa3c42129c1cd0aae1b5c011806d13d21f742918e430db1093e0e6888d0dae1b2c03682030982087c366406d848a1b5c24e806c839b1e3c2ef8023048a1b5c332849d09e6093c0e68253038e16242c882c30a3a1b642228337216210e43a4825d0526005c1ad821f1a6a1072222c5af0b46080a20ec4450405094e0e6824f0bbe094c36b849d0d4e093c122841d00db01b4222441d80f2140a129c2450dae1b3444a873304a60c4610f8202839b093c3c785df0dae199424e81cd083a3ffc44484b713ca01e4188892d10ed140e43b80690a0510763c785df039a008c36b89cd0a39093e2ef80230dae107444482450bbe163c2c380230dae147436c821f0b32127412784451186080a122c6d71a9e008c1e185df0c6a137c86288750cca423c2f790cb139a1a8c12286371dc6171a461c16702ca177a077ce6501dd23062618dbf020d22f621d8540917701243b348b9886a22de04a897a916b023401348b1926608e4514414f8876035a0a5c14b029a053c65b48af8f0603141d848ad8522409a455c56503b50a4e348848505263de216cc1ad05b122a61f582b11b3a0292453cdbf00e521e623b8473087621e244bc41504850fbe1f78ed88e2b1c5418c46c989c612ec04a8dbf12ea40e4046839c8117022c7e782028c6b1b5433284df093a3c341e1869a8bdb138c19244e189c2131436a85ed0c6a0f847c786c8912b1b5c70444db89b63fba3b3c1930ecd21ae352886a86270254189474d80461d32170c51905c1224e2078ec29123124c74547158a4e1c523a9c0e90ea503be24680ee911f187c80d47b9804a1ee2166c64d059915960a9856487a305541e841ed8b8607b2169c1bb1b550a5614a864a84af0bcc884831905a607c412b830e9117055c324830e8de705443794887823e3cc2378c1931ccd0a7e048829e8d931b243784673a21219ca32fc2f30cbd0e861d090f6910709040b9871518e214c40af8202910311ac37547158a46145c122871490f3017c01342cd859a16c243bcb770d5e2dd2059c0b3183e2e140588b0684b32bb405a8b38810f021c0aa8021069a09622b2c07f00ae009a088c11105ad0f462b283d090e30f54094486f8ac23982435c4f30b563822356c64d0d5921a6163869480ef0d7403b4867863a1b4a432c19b168121766568be504fe35d242ccc8717a209fc68a4833974a20cc0d28c7e90a70d64242805b03ae0b1a427cae90c122b7a426c4f121e121263248c80908b0a44147822c903b207411848418d061a242224835852e0b1a338c671056909be6a68c9f04de346a419c1ab1749209e5e08c029047127c21344cd8be213322f1c5c90bc614c2410c40708121e6a40ec297045d206e2718499064a242a409c51711dd032606480268b6b035421a839d0dd6016428a457f8a7215840cc857e8a5f343c680860d1a11139e2da84e70c1e14ba405c5e71e4d20262bb830e900f194c50f47fb8932102a3d4c7a904851fde0a1824301ce2ad406980d500fe37043f9c059004d) (ReplayFast.packedGroup 6 0x4de2ca802300ea17942f8813709de21d424e877702be19b42f384690d26191c77941378482165431f802300ea17942f881e302be179c09b869283c701d40f186550c8e17942f58557111602244468689038a09042ca863f0be2008c048808d012a109c4bd90871f7a0e3c08380c908f2048489a433982061b82064c1070191022603a85eb0b2a09040118f4101121c9c1e9855710320ce21e9c1d50773086c101433980ea17ac0118f410b2a022439382410c7e17c44298137893e044604a84268113008c03a85e50b2a0ffc1208f891b2101d62ca82410c6e01d47a0859500463e240ee81d50062014440681071c6e0ffc23d86630b4a169c42885c680eb00942ca82410c7a18dc00f80230586022403a846d093a127c3448fd70fde14c408884b5096e3af47c480910242047c21383e9015a1c5c12d901f060e17da088c025004616541208637011201d42368fd70932127429885c9022204240f280a5062a096c0a38ae08223009412085950c6e18f4161808900ea127c00f849d0d121fbc21381fb1f120444118822f10060c1c0dd813703f3046c0f9c11d04f609e45f5411d996a09f45e64111804a02b40a387b31f01022601185f280eb0b0c2ca82410c7a18dc00f80230d263ffc03a84f502061fbc2e18469014a097c8448089022207cc265808d03f202b41f4848106ae2ad408e8ee7004e057464741f9848218f43f786370b8607cc046810309ea008c04883b90e8a1fca0f9c10309ea12d489a84b5020613d4011808d07a61454242800f02662b82088c5950d26090431b8fff00ea170c00f8023014a422423481fb020613d4120822d099a02441dc810c814b0be40f287150fd901d604880250482165431b8693014a02242e385231ffe0ce423485c30fde0b0c31e801f0046444403a81b102ea04440f2821703ce407c01381f309de137c1238fa083e700948244111804a0904088901f060e1c7c1188f930dc6403203ac0250586090400f802300ea07e41168803062a0c1a03ac0250586165412081d703e612c426f8dbf028e3e54657848506ea01d20f9c24108ae07cc6df44578b8609040f9845719e216b222bd12d08ad07ce3dc8df103e608b222bcfa12069022612085950c6e170c3f78fff0046138c085830f118623541ac8177090211e41a88fa10112075c6cc8dc90589022627180231fba07e40838027011208ba052c2410b2a18dc7ff86930046130425d86470b4a0c3c46183d102ee0d442d68f8903ad007e012806d0cca1b5400f84570b2a1a4c34d8e49211e029425b84c9028e048a22bc02508ae3d2416344578046007c71285ef08ad104e084831487db009464e43c3804a1b4c203901c803f1b5470b801e863b009478c401f8daa0c7400f85cb1139007e0128023063a138424f806d07da007a18ec0230786127c23686d50cca01b446785c90b9642cc30f85c30b9a0c7437b84c50446104a467c6d5119d007e012849f09323aec36a801f1aa10bae01282ea861b0d5418648e9811a050c05680910dd5236601282c691af036c47f452f8a5e35843078d6691ab0d547f448d3a1523e02086cfb302a61594086471f8e3e2f1c1358c8a8e3f09e45ea458d852e0a8415943d186b2121402d8576850709e41398c9082d70a0c0b540018ac21c7c37680011dd50ede2c683b707a122762f7889c91a319a424246d78a92222a348c4750dad104e30f8413084d14ae7a3852b081a250209bc4710d2204dc111821103ad20ce24c80d68da320cc36848cf84823e92184cc3b06122c0a465c227182506de29c859f035215840db8004918b07147b148bb917635cc6b886051a150ece1d98870918719b42f38fd7061d1b2e0a386ca8adf11e42b783249177229468886010c1e344a44ec2410c7500fe01f8884912b2f9c5f4860117c9178628f852d0b9e197a2d9c0230bc10ef604181170a820ef42d948778c922422435c66921b5214e2ca87f90aae3d02420c08d073a15f240cc49d0ff1202669d827d17b91fce773876c8bef17dc5fa47999ad2358c3078d028f1f227c49c89350e22244a288cabd0a222ae43008ac08e6705d4399474984da309a399d02d03b51cae32a8f428d9333b4364860f0c0a350a364c6c91a811c6e24c8e548de70b0c6ee46e389e238022fbcbb704fe312a131c2630bed13b67fa8b110c0213b45fe46d981a63d0a36bc47308722022369cf7d14310b8e04882e28da32d4c7748b168d9318246a3412f9c8a129409746c783162d5a338c54b0f310f4619186d2865b0bdc87587e907a24252164c28f05910c0677386e10fe6145215ac6a10b7a0cb209ec023004e2d243348752814b0ad416186830d0e19dc03683010d12008c01c811b096604f404a869d0ce2210436486c7040206c44af80a516d2307c62b8c5511763032363c2c300da13cc10186c703ae086c38d46c7995e36fc2d68ec10d8d1b26789842b085e32bc89b4671856a0c04341811b02320484259802310d6023416186870cee1a24279908f0bde3e9431e86470a9e3e242e3830f073a1b244294301847a0ad634186711e9a385c0e0867700460b1c4e68301056a3e3401c834c8ce31a0c70b81c1220e008c16389cd1c820c0485f854f1f1a080c10d8039069a19c2070c46b01c11b3621586c68d9730a46358c65182622ec58746c785623172352c34d0569))) (q (q (ReplayFast.packedGroup 6 0x127c845428994fe09ec549428789c62102137c4e302423e247ca82e504d709ac600827d175d09ae13d8279177d098e0128286844b242c04685b4843f411c3168b06835f0e3406f419f98ca31741af8c5280f3031c06180788303141c5b941459df2037a097c5530b9d022e046808a81bf009406f8181025e138c7298a0c825f009406f8181025e124487a87891b4e056c5068499062504be01280df03020514509812f0206215c09180cb082a0b6c70e8a0d0932124488a8fb90cb626c42da80e71e3904be097814582d20512097c02501be0604097911f0dca0254217814718b904be04a80251426037c46d8181191204bc4d8802501be060446d838500c2218c4964145804a275206fc089004a06bc0a2819f11b602540368a131412284406f85db0ed627543e8821f11f906be012806d14261a8404a8a0909b2067c46d8247142216f44ea8899004a284404a8fcd021228242de84df09de19a40d7421f804a02545048a110b7a3f3408486a109be13bc32d8661136206be0678a0d0ff6136c2d9892d05120d6a0cfc095004a0f340a18ef110ae23a42144181804a283a0b1c091116903be077878a828b00945054137820613d479683df0605022636f800c80f3170434182b280eb0094006824103ca080c30e8075100a0b1c012800d00ea1a0c011824103ca080c2f9861d0b9218a404680910dbe02940a38f8100f214c412d8027205a421203cc1771fae235411781d700a602ba03ac24103ca080c2e180230be6003430e85c90c5218b404680910212025436f808900ea408c03c4089915e1e0c419874c80f3080c08480230d020fe403a85230b8e138c03c813d018e031488584d7226e2b1c53b83ed050501e608482b305ae0e7425d83d080eb222c18a40038a7a1c343ce879f1bc21c7480b80031dd500861488b290305003601280750046003401085cb0be6170c2e4808900f2127c1ff8f750d260fe41638137028a323c34e838f1dca11e4298810b0c8e3e341d28744828b192444582911cd104a604680c8822334741358be480f3008403a81110c3e353c2e5861f0be201e2088c0210b92008c08883f90112170c2e5800d00ea090431e81290a46191c324813703f6405420981450eee091c779414582c605142134163804a0b1c17e80e0828b00940d786bd01c104de03a8167022104a601085c90046044404485f300ea14c432c84990d3616ec012849909c6008c81c82c702fa15dc1ac811b1081044604480210b92008c03a81110cda058c2984111804a01d401180210be6022480888690b9209043f481110096217408e8859033e0382088cf8d1daa42bc690864d0122193a044c0250042186c03a824101121a1c163804b1a4207ec42240e1804a2472044c2410b26008431585cb1a9e003403a884702ca317c2954087901209d43f5402180ea090401087db03d2021c2c186870dae02241208075004600843ed81e5010e07a42c1858b061e1a1c5b2868510ee024408d812101ae14340708136811325e40a240878042022404380230aaa0eec227810b20f5021e012824100ea003404480210fb607a40f281e70c6e17c4110821f0436021c0888fbd1e7a1b2a043c01f21121f6c01184ef0eee024443c83bc804301d40108087093a078a043c021048218dc2f8808900ea025441181e28043022401180750482164c2c585830c461f740f481e503ce179c18784390252060401080ad02210086012824100ea1f740f380230b1607a42f38583061e10e400f80890c4607940948181043208742c9811109e202ac1ed81650122008404388af203e0a4c137418189de1274839824700a904a601284390b06164c03a8241003e0604277849d20e6091c2118697058e04a438c8233053220540058ed5110a17020c0c0750482007c0c08025044a0b1c0a3812902ca3e02112c02502061c1c1634181826e040c3838165118d04de0128147176504a601282c92209022603a82410c7e18ec2c985f11a9e025403cc025099d003603a82410112003431f859300f1003603a81290112090401180790b26127c1bd8637001a04dc75581e30fb608847628031002e06020f1c0250545060601280231eba1f6c0f2821f14e20ce40a38f94826f042c40f8657089d04a626f86dd1e1902262e180230be601d4094862b026e1a6c24c8088826f0094094861f0c56172401185f30b9601d409b853102c6171c34484e312ea320478b8181058d058e0128cbd08de21a209bc12900ea18ac08585c9118a008c2f98079093e04dc34941298b92170c01185f300ea04a430d866d0216022446281631e961a4a0b1c10b026f0b947558c8e81131a541728f5d011104a6120863d0b2601d403c408980460ffc76b82b280eb009409b8595004601d42f5801f01120b0c30f8d4f0a62042c2e5816310f607140dd85c908d217c42f2824103c6023408d8147025213d40528f11110e1ab42e041e3804607ec018808d03c608a41738b5e83c70094085802304561bac4018307062a096c32489c9104d058e01285c90bd609040118f89210a075c112822701220234083872d0dc2051c0b1413781120b0c03a85f10b2a0904011863f026e080c10d82210106087c0eb83b300620ce4012801f0bfe02540f2901f03c6109c0a3835d18162fd433e8c4483c7007c27784df0eee046c08b82630e3d) (ReplayFast.packedGroup 6 0x2024401857118b90b5e0f282d6885310a45b643338666199c0d2900a8887038c3b4443788e642da0cac59901bd006e00d8437163e065464b443783121b1a212c42501bd107e20f80de871b0a7446c436589e619bc2424361871a037c1b083650e622cfa1b2c35f06ca2cf21b0c38d01be33ec5a0836119ed10a66b183631aa110661dd8284877f35c45ba83631aad062e0c58c75195206543468c90831706840c58cd10d1a331a186c30d06310dce20c80de83d307a400142c189261d0c221426f9cca2bac75f80f084cb031441986991c16192a0cecb0d1b2e309a0b8c109063221447b6414f85723b42090c55507f101ee884874080b330a462e861318c9000e2968445000605c410185a5205a058c21d85a700b201ec29085290a62171442984f509de13cc7f886dd203222a418384c8800714b4290852904061714298851900060464090814f04ca10ec0ce84f51c19099613280030236048429685210a52080c2e281190122023429885a50b4e11142c882b1085636e2132c2030b4e1694001811b09de12cc3a2414f8a5201ec02c80031fe6080c08c80910b4a169c22282310f721d14428814e8007000c1018055823e09ba001c20300f601642d285a700060154277854104ca093a02ac0030a5a148429482030b8a14c42d285a7088a015452088a9028e13d4660854108462b5202ac2030b4e16940018091011a14b402a419d802e10ec80684f11c19015608b8719028e13d423e88bd0ba5000e048808d0a5a148429482030b8a14c42d384450246130c25e8105020616441b982b1058210ac2118b690cca02cc60f8c59182e2fe402a819d00061a2c62a4373812201ec02c8445077e15941b9822c877f01ec02c844504620dce036830682e300c4816810680f701ec101826f02e10b0604885910d9905c6290852d0a5201ec28c841300b2250a03dc0950a66080c294852d0a4216dc298807b09de13c421182b115cd01ee290852d0406169c2d2851908260164897854080b3148428c80590212095a02cc095088a14b4046809106d20164117823102f605cc36840598a5a080c04885a50b4e111402c902d086e4064083854104de37aa02cc59b0a32080c03d85290a4214b438082810b4a169c222837300b2005c21d854109ea13c48064059822e047c42a809102c615a42b2805902e228cc158902f09de102a0b8c117023e16dc5b482c102e213bc2118ae682e3045c08f88550a82102c5588ad1069205c42a28ac886e7166c101809100f614b42d285a7088a3cd41b981630ad201641df8a8b15122fe43a2827917710efe51982b1093619ca1b9c0170876041480684f1108d01ee10185c304060efc2228ff106e61d241178857015610ac214849b0cd201ea42bcff10a5a16942d385410122041c42347498a5a080c048808d1fe211140b988570e910dce2968373088a10ec0b1902d01c20b0c7ab43738b360dcc11c82c88b37170c1014373830a080c222852d1fe2023404883690e92215c1b9902d1d890dce0c285210a321e442cd866906e62ab47108a6490af14b42d285a702f61594083843b10a71504423c26f09951d261b48091045e08c40bd86d18542032414f80730e910b6636882d9174a219458e484598ae31643028c1e90872dbc1b08d52906320c406f484195e62e7c1b18ba68e6333d41b18cfa876712646ef839c810b02141d9438f871e037a19cc339028d108621080de8e1b1cc438646f18a721bc241fc221040520b634b84bb04a6190a3a4c023011a00e401380c5105a441c3a4883501622e0c1368b8c906b2c041368b0c8e931d2460d482d938a20b40588b0104d22be2416cb8304d22dea00ac01510123e32413c15b0975208e43f84228ac315840c68fba8e9f11c41a68c8c8ce71d3c2eb90d08993108c69f44b7896e13240914355821219cc1aa824d098a3cca40acd2301bd01be03780de901b367c06f480989c61264420401381ce004a1a7c34f01bd201e24d80de900b3f9406f4803904217bc20885f28017054c005801500ae1b823fec241047a133a3f9cd250312333a3f7c241219100960128fca8fd70094810478f804a1e3a3f4c02511610d6e012835a848b0094122451d804a1472129c02504a50976012825c811f009404747e5804a201a3edc02510690aee01282ba8f3f009480f479d804a3f123bbc0251f8d1d3601289648e5b00944c54727804a3aba38cc0251d011c560128a9c8def009441646e5804a42f236ec02520551b4e012885e8d97009443646ad804a218234bc02512691a1601287e48cfb00943fe4147804a051a336c025137919660128a1c8c9f0094497463b804a285230dc02511b917de01289b28be7009450d45ef804a28622f5c02510b517960128a1e8b9b009451145bb804a28922dac025126116b601289d88b17009446f4583804a26d22bbc0251441154e0128a2a8a5700944ed44e1804a26da26dc025144d133e0128936899b009444f44bb804a24ca23dc025127111be012884288af009441f444f804a2682217c02513ad109e01289dc8847009437243ff804a238a1f6c02511c90f7e01288be87b7009447043d1804a23321dec02511cd0c1e012830686b300945144315804a28c2189c025145d0b9601289e0859300944ef42c7804a26e20cccff5034a0662151d11b1ad90a661e0865e8527)) (q (ReplayFast.packedGroup 6 0x15e40ca8595011e025c213806d0dca127426f85bd09b2100c0348015089e03b43a88e1f0d62212c44883d081db124c1b5845d06520cac0798eb10a55025e00f8595011e15e40ca85bd080601a4249904b0f121e2c70f8ea31cca117413b8136803f025c20180690926115c2378185027e109c6c187870f121e2c7148da71c3e3a8c732814f0ca2122409b852b0b7a16e42df84e3093209bc047801f05ca1b941338e3308ca03b447e84330efd053e00a844f099e056c295413789b20e9c358869f026e1b9209fc4d9012e01a42498015089e0b0c334828b074e137c35d806d093a023c37286990b7a194435887c50e161de4245852b0fee195c1e880db01e6032c11e903909fa0d1204bc015089e0b0c33483a7061a1a6432884d9012e109c35d806d011e1b9420485bd0d621ef43e2874d0ec60dcc1a790d30711025e00a844f058619a41868699012e01c40308651074e12442038d830f16399409f801f05ca190c71983850a56036423283d109c6445427a82c505b63c9c0e08e38827f005422782c30cd20c3434d8d830f1639943c48e1f080e13dc34c809700c2136432883a7011e108c2de86b10d3e04de2488015089e190c719852b01b604dc1e84097827e025c213413f89b20054227866905860c3434c8651074e1aec036808f0dca10242de86b10f7a1d341b982a4812f0054227866905860c3434c86510516101c321852b012e034c0e0817902c5025e00a844f0cd20b0c18686991b061e2470f875d080e194481c83291dee024e431808e802b0a0400a828b0126040c1e68427092243d43c3878b1c5239944dd80e10b2a053c17286e50cc23ee435a82db0bb209041938069061a0e84217800d012e0914065843509c604fc7a1833d04be19d40468300874310842e58638864f005404983cd084e124487a8f9f0f15053e00a882f0127005400f83d105020b943cf80930e22109a049c01509be1b7c43a82470a8210bc2d6809f07410056049808f05160f440a78427112e01b40a1824305b60b945de87cd1b4e00e4145815b0a56034c00a876c829f134c2088efd0f1639943c48e1f0eba12441408245029e44a42718499027e01a40658329066a3d0c44d842e8127023c06e8281024a129421384910e220b9426990f50f1639942088147095210bc27284c90516123c73985ad019617ec4f18093064d12a62de8491050243d43c58e650f121d7426982450f6e138c24c813f09524302264c30d048a0cd409f44a5811e0494140806d0f3e0b94703812d0eb616b42a1834f09920b4478784a5095602646dd8f3b085d150e03682e51c0e1c0c06e88d704e639ca2a0c425100914fe0f09037220e3f6a0c0c06b081e06045b4453d9b7e121403b83708a6702542174531811e125c2184529804e0d3484b41278af2049a290c5f1011d121e1b1838e88a70d2c229834e88eb02541a24471803e023a228c241011d10c620d83ed869e0e221d5c249011d0d6618f8388862b15e41c44009875e0eac29f832100110b7e1a783e685930654156c30d054b0d3c06f4127865206ba089c0df20120e2a087c2df0f5103be15287d4811f0b2408780ef011e42b43cd849101ce1b2c27a866921ea1e243c58da702b60d6421a849909c63c9c53583ed06320c7c74d8069081a0adc13740ef81de043e23a808f0d961ea421140ef88ea0c54047810f024e424c3cd80ef09ca044c39380dd092220e487a88290f160cd4732813fa2761142089c661011e11c42438499061a43d415683590f0e0b6c21880dd027e363405685cc81df023c849879b0be620840778499061a0d6403484a709120cac5b68d5110f61abc38740ef8be6023c23a90930f36360c3c58e650f0e38a409383150cc2043c36584f501de0d6421a84e31dfe23f406e8491104a20e489487fd05b6176441480cb012207c43f881130f8e40e4728847d1bfa0cec44540ef811e424c3cd80ef1b0511d635383ed8fda023a185c34f07c5023e047866505920c2c3cd84d3011e0fb43538f03222617320c5c2fb02123ab43e484751a2d05660c5815888f311e467344bd897a230226ec60f0de10666030819889af138c2be4001831a0002267c6690e350fbe26883ee883300f420c44c98d661b921c8c53d0a850d7600885de86830d741a0434786ba0d1a1a1c35d0685037e1c880de87130e2406f438b8716037a19ec33d01bd106e20d80de86f30de406f437b86f6037a19ac33501bd0dd61ba80de86e30dc406f436f86de037a1b6c36d01bd127e2cb80de892f164c06f407180e2037a19dc33b01bd0e7e2c380de870f163c06f43818702037a1bfc38701bd0dde1bb80de86b70dfc06f4353892e037a1a8c35301bd0c7e1a880de861b127c06f430b80da023e04783ed01b6148418f84ce84af0b4470384ab0eb60eaa047c4c907da0d6418a8521086a1b2c04782c90212095c40b839f01be29cc2e6830d09b9095e164808f086a1b2c26f84ef06b62bdc79b864104ae049c46c830b0ffe046c12882b284af042412b836909ad0d6e2f984cf00ce023c24a86cb09be13bc06f86f706b609bc38981270ae23b3440445218592042418a86a109920fb406d85b3024e20e438987ff1e1e39941288099013e23fc2e680df1b36131416b44c987da008c211879b09a60c543888e27024e1e246d3815b06b202540a3849b952e) (ReplayFast.packedGroup 6 0x5c03788ab0165015602a8ce5012a01644bd8353050d01660c78095004e016440140b5882217ba02cc18f012a009c186843107850156672818f012a009c0ee806f02c601545fd8bef0c26023c1e188af00b20c342184059812a0d6c143907a80ab024467281dd00de041c0b1805503f60f4c09f405584060154091827104d20314615404b804e143c0d58c29009602dc05a8b0f171e00c404a81b718ca01640cd808f1f121f6431e8c03033e35f446541b7985202dc587802103923fb46018c530292151401787210e9606b4197849f104106b6201840d0bdd06ae228850f004e06a62088409034f02542f7419f868a067a013cc5d004e2fe413d827118b61a0c61c41899746108a0c3c2db02d7425400a415d8782080a014c3511b7e037a013c1fd1f12307c0258027182e315c01481b3039207146068c55034e06dc61c4029804e305c2cf8029183e012c0ae802101662c1c1148227188630346c080490e6a05ac3768c390f0a221462a4029983e012c0ae8c591f12061c09f8885039206d40c48df4804f07d460f802103f6315c0fb8bf9035600a4292871d0e7a009c1108187035106ae0fa8c1f03f607dc0258021004e05540f481e50442086410e846b18b2061c09f8c0d1886158c04783f5076e0a043cf402783ea020c0aa8a89151602cc01881f717f209ec134827904e2316c6168bb91872031414a80271392112c6df41a9804208ea0d3c6111491066e02c863f011d04ae24f808e8097008404a804b03361a5c32785d7025612ea0cdc04b107a39fa0c4c8731819012e0258189040600840f280e08313008404a804b031e16dc0fd8189011e1a5c3278253146a13445fc8c170f121d743e583ad07320e6c5ae4189804202440468095009617240c483490fc600541a984351f2e008c1ce844d05123e041a88bc910d623620c4c18f04a62fe462e8c4f0c5218740a4854518aa1e9462c404b8042012c0c48c570336063c34b804b04a610441fd8de3011e1fbc2da419b8096315c04a84030c9d06260108189032620f473d41938c22100c206808f0c9e21d434b41898042062404a818f02ca094c62a418f89be201c2854189831207dc60b80b7016a2bf441d8b7e8313012c2bc813f00d6062460680b7016a2bec41d8b7c831300ec1138aa9016501ae2cf84dc804300840c2818900d61f720c3c845173630943088c6680d70614025806b00421a340c7406b830e01ac0c98c08832343ac00a418983ee00840c481910d1a064e0c38e9317e506460fb818f80d630ca0c4c1f700d630cc01081f7030e01ac3468c08830f01ac0c38c0503362fb20c3c18f03122fba0bcc6af18dd01ae0108035030a059201ac185006a2fbc0358c1d034236ac57f406b829e00d45418a85004201ac14881bc80d7008401a8a83150a036414b81bc806b00840a78035030e02cc0df806b05220a5c06c406b804215ac0a78185000605e403541878042053c0c2856b04461dbc06c8003052205e636b8bc8806b00840a782030c5608e40474021806a00840bc89d30d7a06146d541798326061c5fd414f83ca0052010c191004205e40c281f7029d06460bc80350042064410081a9034e09b461741a7832609b46034021806a05e40c28021032208040d381a99822064c6314021852200844fa41a7830a05e40f080350076190428b81a7004206460c881ab20a5008628d85170041064660781911611069e328803502f206140d388ad04fa0b720d3c0c5103e272201ac179030a30840d38cbf180a06345f78201006a309c37386af1845069e0c2817911b20a4414b81818fe200520bcc179184230740d68aff02f228ec01a8185183a41bc13a8c2682f328ec0c281790352118401a8193155230220bcca3b1876069c0c78b091d92303a0a7c7db01b104fe273813e80d7036400a82f30f7206fc481806b14b606f2035c06b0472025a09fc639011d03661678014817b19a46ef8d94812f125c047401f873e0d6200ac015027e14aa00ac0bd012a10bc04b84270922412c3c58e65080e134400f80e100ce0054227866909c612642208a47057a036406d80cb04de0f4481c84f506da3c9a09fc095085e025c213849120961e2c732801f039a038205ec095085e025c2138407003e03840338b69012a10bc04b8427080e00542278669003e20f418680bd15122a2c09bcdbf1d8902f600f883d061a02542178097084e124482587871d0e038400a844f0cd2051c27a8103026e16b43838099210202f48778037011e0d2c24b8388826f00c40764097812a10bc00f80e100ce0054227866909de137c036849d05ca025c7788f0d0286023c1e884090472036c89285ad16d203b46e48f2f0a5503b641e834f210201cc1f184bf1b7d025e00f80e100ce025c1238373011e20f42bd80ed03022c22076c01f002a113c070809706e6091c04787f507a2036c24980ed0652224c3ac86e90bd103b600f809706e620f424e8095085e038403380ed065614ac40f90390a7e1a1c0e082bd047d03b600f80e100ce025c1b9883d160a141c5b1409780da0b9404a842f003e03842d68097084a3e6c04740978b5a127404a8015089e19a43d386df079a37541e8401f8a66007c2bc8595032a023c03484030b7a025c21380ed00da1b9426c84930e0a1c2470f87550d620dac32883290656357c29540ed803e)))) (q (q (q (ReplayFast.packedGroup 6 0x13bc015811b02c60d5c7c0824504c901ae24a82490c6618c40f1405789be13bc01583bb040600f41a283430a32155421a84951216046c08c8feb00ae091c36d9135059a3e0202bc3bb007a0d0c24a83450aaa242c08d8feb023210d446484df011e020401583bb007a0d0c24a83450aaa242c08d8119119213bc047851b040607942d88851010a1162022c1ab1115010e303808e805707840c280430ab222e40a887e3012a25ec1a283531f1207dc0fe808d003a17fc24f802b0a8218fc02c900506da01140a381170baa1452022c059211a089c0228c1918d631940358c12808b34446858cdb168a33142bf859f10dd00ae0f08559008602541a2801d011a07f40fb897b06a61f8c45c8151008a1b7c015836d0c4a015c84d828680af054402b404583c215640218095068a007424f808d03fa01141e68425048e02dc057404583c215640218095068a007424f808d03fa3e244bd83530fc622e40a8802b200a0db40228057828e046c28a86751bcd01162ff8185050e015c0ed867b00ae01146ef8a5d01422aec55f8729155d02865488a810ece2a32015c49f011a07f47c4835302a200ac143835100de037a015c49f027e054405981470236045c23e8de70b5615bc405401d811a07f47c4809512f61564021834506a61f8c45c815104320074015842309e61994050825f1bbe379c26b8107028e14540d8856f027d028600e802b084619942798219011a07f47c4809512f61564021834506a622e40a880a1027e00a43618339050d028600e802b084619942798219011e02340fe8f89012a25ec2ac8043068a0d4c3f181e111720544802836d036212140a3828700b6076c3418f5f0232020604084588057007410c808f03fa3e2404a88bb00fa3ebc015407d816a1e62015c01d0432023c7c48095005601f412980b5200a35a203ec60f0c22358c5d39005009302c45b9402b803a023c0fe81f71f1202546888cdb173202d403e8d03204a40142158737168a0f1c37c8fdf008e02840928146803b086404781fd03ee3e242ac8043012a0d144bd87e303c2061445c815109de01b411f900506da0dcc05e8e231176042c08d8117110e059c6f385ab103614d484481771b8215746c4801d029608a412c827719862d0c66c8b97179e338c39281df00fa00ac060851300921bba13bcb99198a159c66d425984a6183c66a8cdf0ace2e9a129cba901622dd205ec559008602541a288b903c21f8c4bd808f043208fc1b9836d200a13bc0fe8f8906a605442838287017a1164283806d09de023c04681fd03ee3e240c2815110e205d40ed86830cf63d7c1d9811919de36d42ae8253182a2e0461185671809094e41a80b1170e183c5c4423f80da13bc04681fd1f120d4c0a8813f1de214242ec811b022e379c2d5881b0baa1944341856f101631841b4823f04a61a7c844801d05b600943ce84090b7a3ca43e686b884a7235444342198086025410c40b5881202d211dcad7158a182c57442199e56078205bc35100de05d405b40b389ea02ca0e9c52f04ea31820c9c41b011d059e2d5856d061d058634c836f090901ee17b8014800b00140fe8290800b2ce40b3828b16ae00145a8823b16aa181413b808e800b059c1458b571672182c04782a504b20014101807b043238b203dc0050406096410c8005162e2ce45aa816705162d5c305808f03a62c9c0b0809507e6094c12385b4800b059c1458b5716aa167459c860b011e096401d81f7166601ec5938563032600143a385dd07ee125a0c9c1670a9a395a03dc54d007601fc2b58057044601ec00a416782ce2d4412c819305b213ec7c48227027d064e0b3829716722d4412c8b5304762d5409f8193107e07dc599806b044e2c9a0c9c03d032607740af8474852f2d445a98b4f06be06ba11dcb031f120a5a0b3c2911f120a4411d818516aa1abc0b38b5884772d4c5aa8b390c1e023c5ad862516ae14e4307823b0e1a1cfa148cb1705222c0a16ec41300290a963148b5a85172c0c1458297962e0a4608d827915e90a2e59c828b0c46023c7c48b55012a08e414885bd0c9d0a461458623012a2d6c784850716050a2e59c8b510516023c3088b551f122c5c14883a7078208e420787df169d0a4659c8b510516023c3088b550a8e400a145c62116b509de3178b5a84e302542e7426f8276108a0aac155082a055c06c415582aa1052135ce470c5e0e3a133c67504cd067e0cf81ae84d334dc69886011a7106f60de801484cf19ec1d8425f804610d433283b2848b21ac130423f8046031c1a68b4883df0fc41cb83a90f761d741a587ad08ce037a0ebc1e504050706403834f022506fe0b48014837b0be43f841b78a123fe440341b1894e10ac186834f0a2906ae18f80de833f103c214419b807a07ba059c4ef028d016645d8637011d01560488095031e016402a801903350156011805900aa02cc0b181c500961a0c13580c51f0102ce04a8091031e015402c819b011a02cc0cf849f035e06ac236834f050e02bc1a4901305cd06ae0d780b70efa06c441f813e833f02540c78803004d066e013801706a201bc0598057016e127c047841107fa208438b8a42816f037c0d781d706a625ea02ac055032a01540c780950042009c05b89410822025a05bc027092e208202ac05500b302540c780270042094a02ac09100aa) (ReplayFast.packedGroup 6 0x10941b9841f09de0db41bb802b02d2043c7cb869d024a04b45fe827b18d104b60478945114204b42da412582d2079416d8235049a02bc26080c10fd501ae016805f0a0e1404046800300ae0dcc212841f09de0db41bd8377005601ac05b8125042a082406c803d02ae21e400a81091f2e18d436286a922860da43df41258056000c086c14f040502de1098310806b00d400a406b841e0ee201ac03500ae00b402f850700060de41bd802b03ca080c107806a806b015c0168425011e017c283800306f20dec01584ed005a017c283800300ae109404784ef06f20db41bd8377005600d4101851105b2079410b8fc1053a1b24036879e806b082c10280350982130c16a8014806b00b402f820b0056061402b84ef06f20db41bd837707d600d458c838d186d00d6016805f0a0e082c0158003040a00f4086805709de0de41b6837b06ee02dc01a879f059e03ac242867b0cea411c18481a1083900d60a98057005a13bc1b68377006902de036802c80bf000c02b802d084a023c1bc836d06f60ddc015805f016e04940bf83330416081427787a305fa03640a086af1b8905fe092820f0665049604788bb0406086c3c840b780be000c02b802d084a023c1b9841f09de0de41bb802b09be143405b81e91176080c779811703ca01b47d18db4816f015c1bb802d09be41cc02f8003084a023c20f84ef06f20db411e80b704160814107801503160b3c0758125090a0aa43f540b7802a000c11e8057005a10940478379016e0ddc011808d00be107c1b6817f0aaa078a0bfc4df0a1a046c01e84ef106e05fc46c81410cee0bcc352417f8a060bac13440b7847a08dc02b8377005a41cc1b983eb0bb2084c10480b70fae128440040b780ae0db41bb802d09de137c286841f06e6017c4438425022e1b148a183690d8a450c05b80e99296005205bc0c701b1017e05b8057005a10ec23b8003084a023c1bc836d06f600ac074865f1176080c0b182210436017a074c4c1086a015c1bd823d02ce00f4046841903ea147c43c821101d1059e260820b040a03a65f880e0816f130402b802d084a023c1bc837b005608e405b80e9041608140a8cbf1002903a602b802b06f60de4199400380ae00b420f84df0aa21094277837700560d240fd81ff01d23fac001887c829710d41a440eb80b60a9c07541419b1240fa074c349022e102a060c0e911a102f621d912f01ae093a05dc2610b8102862d18d76808f14540a3403586d22342016c14f006a00ac1dd80a100ae00b419d8047042602f2050c2410141011e21a842b004613c41ea85f50bf20c3c06c864d0c921d1441b402d80560eec01a80bb008e015c1bc837b01ca09041078213085617ec0608423005904161b48669109900b6666802d1a922e745b0845f193d03061dd80c081cb0d2410140bb9f5e189c050c61f040500d602383bb006a0fac1948105046e08f412080e5013202840a580bb0dfa1bfc3ae878d0282250445189471b9a135476d414b87760414120842b01ca02ac050805706ee042e0118147050d0396011805706da00ac1dd8105048210ac1f484c7096a10dc6bb87e1047a0dec1bb810b0296106419e80e50d3a048c0a385e70a290396728839d00be0394074814711b22f220a5c05700560414120808f06f215442aa814b037e108a0a5cdc50d5e3c92085c05706da0eec082824108560fa4262808f008e0de4105810b0aa2208c092cd451a9618046a4410b80ae0db41dd8105048210ac1f484c5098e082c16a84b506ee106419e810b028e0364143817b0f650466395830e820b00ac101855103d20eec43e800d04e1011e01583bb020a011c05ec0c10405011e08280bd00560eec02b837906f6090410a820f085617ec211802d98fa2cdc66f8b93197200b40238560821709040508392817b02f4082c2db002a442425c87ab0fe200ac1dd805706ee061c0848bf109821aa40828203046208b484c803d0aca031c2f1410585b62fc426291090fe20eec01a805706da08f4120842b07d202b4055816304aa1faa05ec015030e0b6c01583bb0182080c10a8bf10d52090421583550aaa108c02b837b03f208545f884c5021207c425c87ab0fe200ac7cb808d0122031405e8c13161e300c5c7845f0fcd03062a888b2817b083c0bf8551040500d605e805706f20dec0158035028e01aa05ec02b00ae0de41bd80350f220ccc31983bb04de10aa050c0ad077610aa01ac15301420834105803501f6040c0058162806b028402b836d041e08341208035012a10ac1f484b5098e051c09140a180ae0de41bd802b017a00ac02b837706f60db41bc8a6905b20a740c288d8806b00d4050818500ae0de41b6837701820834107820b012a1a7421583e9098a208c0f140c18142046c0c2805706f20db41bd837700560b6453484b3071900d6050811b0056090401a40bd92c202de55c8a9b034a2992050c11b00ae0de4015837b00d73fd40cc8bde80af00ac05b80bd00d6015c04085c903ad015e05e80570776391c05b802b014200f404680810a36147c2e4820301820a3444040c1807a17c406084e3028e234c09140c1898e04142c840bd848202de02b8095094d015e02b80b58aa2020202bc05701431554040c03d08e9015e02b806b812a00f41a14057812a008c24a890b00820d1428d805700d61e9c77080d3086a)) (q (ReplayFast.packedGroup 6 0x46c33f8e628003002c120808f0352000200dc24d002900060df800b0482108c0058035040e084400d8003005632a46688d6b1a7e337457887350dda00040b68d631a5a1a1c13d8d6c80ab174400a403580aa006c02b8035046a017402fc2f900290176001805b828e009a02bc055001609040478003081e10241fe841105be02545214055807a000c02a83e707ca0b7c88e846d06ae0e8c1a183450a3e15543b9405580063bec00d800b00aa07d411a405580aa002c120808f047a08dc16d805b0b6a015c266405b8056000c005823d007a006c02a84ef0482023c24e815916d2016c02e807300be01e43f98acd00d501e60d1818d1562331c035c67b1b7d017e6518aa318ea065c6df867b192101761c090010cf23f4c03b405b8dea32a46688d6b228240040c6860310f6357202bceed013e1bea02ac01b00160904047823d0006103c20483fd05be00d411a8efb002a0bec179858b0b6a18ec2dd8583066a0bc424685e4806b07d4005401b802a002c0018241011e00d4207803d047a01542b585751552006a02ac00b0416081416780030482023c01a840f02a600f411e8aa900aa006c2a5805e80ab103c0a9835100ba095445a4035801606e400a80950016000c5b480690416054c01e8035050a0d4c06c805e806b002c0018b6900d208f42a580270236006c084815306a20174221816280370c3406f400b807a000c00d800b006a00ac149806b00aa2b1c559802300a2010c3418095050a02343b940558006006c09f8035005607a402a805712360a6434840578056006c005805509d2061402b88d880ab000c00d813f00d600d4149800b030a00ac0f4815300a20154291817d00b642d40fd815d0b9e18f403c816280ab000c01a800b030a0a4c035802b03d2054c2f3808b00a20c3c0c18439090a0154070834c81171204239853c80d7000c01a801b027e002c0c2802b03d20b643c88153069207ec3be857500ba0c3c40e86550db2159202dc02b087610d43da80e480af00ac00d800b09d21e445598003027e00d41e0834903f60d14116835306e20a6a02ac003006a0a141a283530036002c0c2848100b63b1406f401b812a00f400180350526002c0c2802b03d23fb41428345086a0e7c24b801b02a6179c187865500aa023c346882b047619c202ac153030a00ac5308161011a1d3a00dc03d000600d41a28497050a10d47f682930036002c0158a6303d6092c33c867f0046320c0b08f43018615a4158401b807a1274001802b03d200d400581850046179c03684ef00360d141a3815d10ea450421a81e705d219fc1be874f08fa0d3473180551bbe3e4a00dc003005607a401a8023073e0c3c00d82850bae1954022401b86de127401581e9000600d400581850046179c277839f061e10e42428089011e0e04036815d2282079c0f2868d0a2a1d3c1a6801b19060c1c3cf860b16750156119822f03ce07941a68306808b046c73140438c7a010a005c00300160114116805503f604fa02ac02b03d2000c01a804515de025469e808100060e7c0358118808b002c0018035005607a402284f5060a0be4046808b086a138c04a803d01020d4c02a8f83045e1bac16f80570b623bca02ac135014e0152022c0450117000c01a803d012a0a12022c00b000600d401581e9011a138c022809501023fb41a9813f154e07ec117902d015e091c085405580460a1a022c095000600d4040806b106e0d4c21a802b03d2022c02a814701661bd406382030b9e18a402282b2818f02540f2821d05be3bcc36090888117000c04a808100d6015441b81470d061bd202bc11b022e02cc41b86472269002e0018035001600f402b8217011640b401581e9042e057410185cf007a0d141b880e506a610d40a9808d073a058c41b858d05a60acc44580c706ca01d4183408b8056000c01e8057042e039401a815d068a0d4c0f4808b011a01ac41b80c901b315ac0d540c9886a054c18780c9111619140bd87b917ad03260a9839d02c6060c07182a10191022e1118003005600f401a821702ba0d1416f80e5086a054c0f4817302ee05d4187808d0fc6041c1ce808b106e191c44587b90995015e00180350102015c035c11b00a9015e0018035012a00ac02b81e9106e01ac0bb80d880d702540018035106e0a14040835300ae00ac0f4806b01b3222c38f406b8ad62aa40d5400b82a6000c01a802b03d2040c06c806b00160254187856b02ee00f40408073050a0d4c0d540d98056023427a8153000600d40f48223042e080c0ae814b007a020437582df0236036477940e183ce0572035c153011a040c0aa8095007a20dc370864903b1015e02b82db02a601ac00a40d9812a13d40a984c1106e00f4040907b0c8e11f41a98dfd061d01ae015808d02aa0b8c04a84f5000600d40f481e5049a080c0728231106e173c26086a90262111c2f1405780ae05f40bb812d0029015e16d8153000600d401581e9061e015c035817302ea1e7c0f282cf0632096c0cd406b85b6038402fc3190499015e1918866806b15442a5813e8007015c1bc802d084a023c001805f0a0e01ac22c806b006a00b402f85070006015c212808f09de0de41b6837707d608f409281530416081444b81670d7e03640758485055215cc096c1690fd5049600a823d00d600b402f85070a0200d4046800300ae) (ReplayFast.packedGroup 6 0x3442f784d5000241ec00b83ff03ea036c19582c0801b005c278800d01120aac000849900a2051c143804f02f61a8a029c09512a500a604a8089002e003403085ef00021944718877b0dd203dc7b582c6802f005c0448029002e014600084e30cae01440de818d1f0a212200bc017011215dc0068061055600040a383ff061a11c406d809f06263cbc5a684db058e0a1c32a8657009a05d200bc09501120f0c723800d01221cec02d804f002e0aac02a405185fe0224155800a8053136c0688095011217bc26a848d0aee0e5c1e1800d00c200043288383078a1dc423180dd1d0e0b1c1e580990e5d0036044800100a200343418005057200a2028c05109320224155806900ce025c34b80e7050e051c04482ab0149014604482ab000202cc006867f0d061a0402880670d2e0eac0ee88130aae4184084801480a30004044800d0d06136c0ad877b0dd203dc0028029858e0af40498696800302240008029063a022400080510d2e0aac0be40518112000401484db02b61dec37481cc8053022400082ab09c600a4030806900ce0d4c34b890b1c9e04ac069800301be0d440b14029903e3d0c0288449086a022400082ab000600ac029814717920a24143804b012e19ec01440538056000c22480d3086a022400082ab09ea0554029813300ba19ac690837104ce121202ec095011203bc242834f06e20f0c5b4405397923e0414a822480a3025404481ad0006010608d8026800302540208051000201a404481ad16d200b440f4041812a014c0288001008201a404481ad0922134c753878b1cca3a8c02e82b70f06032c07980c708ba0eac75a405d812a01a404481ad09f20c6c06e805d0bed031e04a80691cca12441e780f301e2037415d805d86561382029c0950002010401580690922134c753878b1cca014a028c09500020104034849109a63a9c3c58e6500a200ac029ced30bee0c5c40f84e080a302540288041000201a404481ad0922134c753878b1cca3b4c17782ed188e0c6c27080cb06521152028c0950112000472385210002024439d8053107a01440e4805c80a30254000883d00a201a404481ad0922134c753878b1cca3a8c063857903a211743ca8782818f12442698ea70f263a3405c8099075601640fd822e80a7025404480011c8e13c4016883d0756014400880c701b20324018873b00a601346bb805d03aa156c2f3868f03b50176000883d075607140fb873280a301440d981bb0e7600cc3c1404180ba212c04a805d02e6061402084510502022400081ad028e009c723852101c2050406c82c30e2a1bcc0188207147a3f9a0a0cc29182631b42b183f481c302540008069011206b4106405d812a00040348089035a083c41e8e471ed6051c0d18954808302540008069011206b424884d31d4e1e4c74681531e3e0c0c0a08147107a068a000c0010cca038418680970d2500060118041000212442698ea70f12369c3c3815b040a154c2708e07104a0f6c05284ba80030254020849109a63a9c3c58e650f121d741a98fdb12160ca406591290bee00046d1858280830254044805d06a63f6c00080230786010202ec451011201740a380210922134c75387891b4e0c3404b8e0b0586209a02ec0950922134c753878b1cca1e246d387871d0e02240818f6b0e0e0f0c04c80230082212c0ad84bb00ba118c2f4405d812a1794777833e808302241a98fdb12160104069853b00b9083e034883d16d1022e0458162841b068c587420b88e629bc565848715b9076e04a80890e76391c022804d086d039e186806f06a2076c01680de814b02940af80748017025433484f501ce3c9c271810302aa29ec7a1856f00150636015807482fb01ac0a7817d01ca0632000c0890a42000202dc08900b508260358180840f07740ea80510e75081604a836683eb0c3429841f1907a01cc1a8838883db20f41ad88a683d734543578d1083cf13bc279807883cb017c0aa41db832a07661a8838e83af17fc7d6401d8bfe00720e0c5ff094d06e62ff87a6811f09ac04740898112023a0d8c5ff085506962ff849a831317fc0c4401585ae0052009c0130029043e087801482e305c400a41a3843e023a03ac01500ea023a006c00d011d029600a80a5011d04be2ff812e83430cb400a419b8bfe17820ccc5ff0fd104f609e8014832f17fc23c418d9106023a0c5c7530029061e2ff87fa83070bd400a417f9f2e00520bec765002905ee04781ed002905de257801482eb00542c2808e82db17fc20541699c2e00520b3c5ff1c1905862ff8ea082bb17fc6fb41599b0e00520abd1090029054e3cb808e82833ddc04741358bfe4242098c5ff076904b62ff9074824b17fc6da41199fa20052085cdfb0029042618c801481d71aac00a40e58d520052071c6a70029038636a808e81b318bc04740c98c5a023a063c625011d030e2ff85fc8167042400a40ab85960052045c255002901e62ff842280d70bcc00a40198032179c6df40118032004439d405799f22d141b18d0a803f0c3400f40459b7e1cea01ac0950017000401e800300160d141a18555008a175a005c00109de002c01a8211007a08f4001880700ae137c4fd8509210201ac06f8113086a403433c8dde80d70d448064057801600d4001834f07c2000440384b50a161424055803d047a01cc06f81c10002))) (q (q (ReplayFast.packedGroup 6 0x15c0118f2100a204141314057832609e46568cb301a232c201ec0230d0e1a0c3448657207200f402b847509ae0d4400180de80af195c08b8003010200240d5809515ae17b2027c0470076008c33b86830d12013c02c903909c600dc25e805702450166341803b008e013c25680b90396008c33b86870d061a2402b8e23096e00c40b78889097a048c2588dbf090a01dc18f8375069e01440cc809480af072c33b8689154204da027c201155609e453e404780761a1c341868901ce013c023843b086a2724105404f95422a5a024c1b5032d011e01d823d0d121a0c33b8687008e00cc453404781ce057c0cb403b80761a0c343854f01da010c00180470a9e030c2d385a507f21d14170404782f62b1201dc6870d0600ec001804680771a1c341803b008f353c03e403b8d121a0c34386770076080c02c84450092020c027804700a201b40d240478122008c33b86890d061a1c02b82030106016427883d91b7e1cec1b9804718d630a40648c6480af2b0c56e80c915c9013e01185171e420fe481c811b073a388c027884d0349012602c822100ea082c02c908d022e047c024838f03720d3c036817c8093015c1df88410192012201dc02b0d061a1c10081cd00ea04a4344903720c200ec01181d100ae032408841d18d0e1a241c7848106a20a7a094ce23036900ee34186870402073401186891a2235c40318d69000640dc1df9061071e00ec24083510251073610086830d0e039c0af807586c207340d7806300ea210a0afc15f036b06b40dc415f8236388a05cc54f0185021e0ae80ff0b8d02160af802b0d9e07dc0468e2309de021c40c8f1105c2353c0da80b9010a0f5c11741cd885206ba03fc07f009a41cc05741c189de04da080c551020203b40a241b9834a000c1a788308003079c000413983ae000204ac139000101f604a807d000106de0e98000836707bc00041b19e7600020d6c095038200020d4c001012a06e20d2c001012a06c20d1c1b70001067e00080950349066e04a8340833302541e14197833e00020c4c189000104be0008095025d064e44a8000804b0254012418d800202540cd4187833200020c2c2b50001060604a851c82fb065c000417b909e00020bac001012a061a0b9c893000105b65e2800082cf373c0004163812a1cb40004161812a3bca0aec001012a05b20aac65d0001054e21680008283000404a8166827732ac00041358f820002099c09502c20002098d125000104b60ae8000825722940004125901e0002054c0a90001044e00080950269042604a907a820304c400040ff812a04b400040f7824a0002079c617000103be76e800081db000404a900e81cf025434e40e38c120002070c239000103662ed800081a3180400040c98c1e0002063c5bd0001030e04a87a1000102e604a83a4816f025432c40a5812a193a04bc0950c75024e04a833e811f025430d4089812a17da03cc0950bd501d6308800080cb100400040638c26000202ec60d0001016e202800080ab1024000405388220002028c0c3000100b630a80008053103c000401d80f2000200bc619000100360308069059100260008095001a002400b806d0019005e15f813b028d003600681a90001003600080950012008c20783fd081213bc26f8143100e18ec32c861b002e00743348001012a103c1a7880709de0fac006401d812a0004204864f07fa18ec20783eb0bee0aec1788b4d05a21ffc246809901fa094419f82df030214fc0c380b6802f0254000840f07fa102431d834f0012050c30d865909be0fac40384ef00460654156838900e2007400585f7169a026411e814f061604c4101400d81220da40768dc10225002e04a86690586382c34e805306d20b12004c001012a1024208840f07d6063c2f74001812a005c271800d092243d43c98e8d0112002c0a380010166048c011844b0d3a00a400483fb0a6e02e4030828706a2025c1c740098052005c044800b028e10f4006849121ea1e4c74687890eba134c0288407004e02e4016806900ca018c5d08193095603fc08086d30011014604a800d002e138c044800b028e02cc09180cb00021a7424890f50f16399402a4029812a003400b84e30112002c0a380b30246032c000869d092243d43c58e650052014402ac61b0c76036c73981f480a302540148099001a124487a878b1cca005c27180890016051c05981230196291c000869d0896008c2698407004e0a1c01680db122e39cc030819306a21ff4047908c805b02240058147002e008c00084e30166048c2258287001a032c24890f50f163994894843507be162c1b4866909e24292014c00d092243d43c58e65002e138c044800b028e02cc09180cb148e44a401183c7013e09740be84cc802f003400580010ca2005c70d83da802f005c006849121ea1e1c0148e2900d611c42708e770aa500a600684d30112002c0a38157002e006c25b80e30196154c48b871100ce13840be84ba8017008c05280950112002c0008651105a126429f80748017025400684910112134c753878b1cca26ec00585f7080e005c27084e3093214fc46c8a4701960a0c0168a7a801700a404a8023001a12442698ea70f12369c17f800b06cd00a6033800d0922134c75387931d1a101c78f872e802f00345fb8000801b022400684db00520254044800d09b6) (ReplayFast.packedGroup 6 0x2426c80d90366049c0c2402f8a0e0dcc012858a805b00240a1816300aa137c27780690166033c5b483db0a0e05d45ba401380121f343e8875d0f5e0ea4016832906290016002805f0232055c05182e2800b001400984df005e1ab42c5803d1c0e02cc2c181230cd201ac01c800103160234294403d80121a8426c80c700aa1d6c3de83ad0d620ca43288d5f0fc900be00486a109b20e5c0b3875b0361004e00281a50025009600486a109b2031c1868397030a059c2bc875b0f7a0ea435883290ca220441c740138d66007402540078012162c0a980d907fe04d40aa83da800b1acc27880250d4200bc009849d1de2388c002803d07b610d41ae80450cea001a01ec6a102c6033a002c6b30d4200bc0098069093a058c0028033819e0f6a002c68509e210d4000800510120ae41ab80c107bd00be00484d902c60ffc02d84911fc21e2470f86b1001219441ff801d09b213c4025800318a6207c1ed832b087e0d3c017806106fe3d3c6234025801213c435980db004a004c1a7801d00960fac186802f00c20dfc06386a118d600cc00086b3003a003c34d80990cd22d3416340338012136406384911fc213e43c482b71c3e3764014402f803a2c3c033804b152a06d41cf8195070e19f43c78369025900960128009004f01940d68026804b002406d84f109be2e8c0348025005e032c73987030e12381c37f80b3200e08dc0c6808d000600cc21a84951fd600fc1ce815d0cea19fc6df8b0901922c2a019c4e10066061a017c4df02fd009600484df01b6135419582c1019605fa009c373031d00260098009011e1fd40448025002600240478243019601e444b82db09be00bc0a18ba3016e03745de87cf1cca23fc07880f5100e0184033848d014a024c0ca828700060762004c02f016e1a8400980430012176406c8097007a02247038f0f0e06026446b880c807b01e4334803c8013011c3e98e110011011e01780b700f239dc47e80890cb600f610480010079002601780b70026010c3e687cf0fa2369c732876b11ae049404b8373002602cc021800909be13bc03c80011a5208142fc8175064a410c3578d2a8087009415b80790cd2082401ec18b011500ce1b48158805f01b4009c00d002500a634c86950cca0072009c1a700a6124427f8da9034e014c26984ff0f0e38a40598013011200a40478177016e1a845de813b05b6025c0a780ad01f603a2014cdad0051004e0008669016601e41028e0f033e195c0098146805305a405b400f81423da4061400180520004006c1bf0039001e001881e800300ec01480010cf6003c017810f00da02dc35082b7011e036c70c8009012610d440f8f4301aa032c00382c301123c3c38981811cca0dcc00680f0800f02940f680670006001a017c00f00da02dc01d82b70926043c04780db11ae386438187090126381c3aa881f01120ca416181730149003e01480010cf61a3c021800f1de212cc1b98049000600ec6af8043001e3bc4014802f00da19ec34784df096602cc0bf8ae100723cfc06286e30079003e021803b0052000402a80c70d1e1a3426f850700a2015c1f6800f008e071441e400f807600a400080c700aa141c02780ff09be014433d868f008e20f41618059001e00cc05d4059817a011202bc8b7009e15440cd8100809f013c6b34051818e00ec40f80511e85010e02a80c7007600a4000806d09be010c40f8f4300060624028c11502ea359c015804f84f63292021c03b0052000426f804302fe00ec014800100860154036867b0d1e1a3426f8507009e01440d780df035600d423980b301ed01460148507007600040178055018e19ec347868d00a200c445381f102962b3a028c2c3038a072c0dd807100de170405e808d03d202bc0b0814f015608aa027c03b008e20f416181c50b8244bc024c0310089011e03480068087046c7c6802f1daa02bc0368ef1035200e4259867b0d1e3cfc06b8485018a0dd401ec209056e236411e819d0ca609b42a983db0ffe1382017c67b0d1e008c0a182430072089406b80c5037900a601d8047009200a40ff841680530124023803b082e00ec01e8049008600a46ad827b194100a601d8049005213ac08e4029807600f40248043009e01440708091072200bc0a487210e461d2c3c0802903f20cc421e81f31daa01cc0dd8c650b02304a014c091005207e40f9873b1daa00fc62e404f807a012401d804f00a33454643827f1852046c5e8404f808600ec028804e8087154400180ed00850146089803b00a22ddc13d8b2280a3065c07180b100a2015c8468b91175a046c13f8b7880af223c1ee806d027101466bd8cb318da09fc08d8be8809f35d413d8cac809300f401d80491f123262024c03b007a011c0fe802b1f1235e40f58063054600fc4088049038a0efc41840498ca6061a023c03b007a16dc64c804703c616dc64c80c9047a07aa023c30d0b6e017415181ad0a0a05e201fcfdb1abe06b41a9403d807a16dc01f810d038e059201fc1c3007600f40fc8178807b00ec01e803f1af100f601d803d007f044c07f81330a8e16a42d2802305ba054414787bf04c207cc00781c70c8100f613d827d196200fc5f3403b8d0e1a0c344804f00760484105403b808e00ec2a780ed018600d4170403b8d061a1c01d8047009e00f4256868903fa0424024819700da)) (q (ReplayFast.packedGroup 6 0x2c002831309be2e8c00183eb000200340048007000a0c4c26f800b1746000c06380010166127427780230d3e03ac067855302ba393c4048c3d0d460da43ce400d8012001c059800b000a0c4c04884df011a048c25984d9018e12742778745072a0ebc3af877502b6154c72780d3027a0052005c00701660014005800d001e0c4c27784df093a000400880870cfe353c00180090cfe1524063800109be347c08d88488023002402a8005018e137c27785890a0e00440ba85470aa605043298ad280230064821400f8012042c03d81910cfe1a340b585af018e0684099854d19290036004800b000e02cc00684f300da0b1c18e80c70002138c24c815d057234dc33f8c950056393a006c009000e02cc002800c8017002400380b3000a002c0df800d86261e7433684ef09be12740008e3b018e01542a9815d2085002e0048669000e02cc00281bf062613bc26f849d0002031c34d869900aa141c043904304e6046c5f04007837e002400585b709ee016c0028007001a003c81c85531d321e343d78011002615e40ca801701c211ea009c519003a40e418680010ff1004627b801d017204bc0f9400f8012003400585b709ee016c05980050652000c00785531d321e24080875d07de16ea007c0030aa2052c271801d15ae0502006c00b016a0024003800520720c5c2a94007801213dc02d8007034a0102003c00b000a07941de8007069e002418680cb000a13440ff811b004211ec0ca84a3001d001e08d80068017002427b800b001a06941e381ad1b061e343d7800502d2053c0638ce1002211ec07080f302da157c57887390b41004600480c702d20c340028001032a34dc765879c801b03bc004400b89ee0032003c00909ee009a002c6b3000e0074004800700aa002c0d68069000a051c5b6805f003606f407281830062029c39d400b8012001c002814700160044009805f02a6006c0de85b501ca02b40c14013801200440708067017d00460058007000a051c34b80110aee02b402f801b037a03940c1401180120384098400f81be000c1c7400b8012001c00281470206015435980c709b21a84000801d061a0654014869b0ca2120c32d86b10f7a1f1471481671c9a1adc77e82db18a215da003c025000a002c003850703520044048873b06ae0134000800e8023001c00280250016141c0d4883d0022127426f84ef022e046c048873b06ae01340098ae5008a1ec4000823d0cc6021419b82068027031c004400780120094002800b107a001c277849d09be1424009801f0002015411e8031008a19d40db401f801201540638ace802720f4346867f0392046c3c14007804a002c41e801101fe001c0e78337039207a2003c0090b6e002c249849d004a0184002805509be050c277800109b21a840098007003e0f7c3348e0b0ca202e435885a30b4e1f141f0875708e6114c0228dc907b5007e3508025001620f40308661003e38a435a85d9047a053c39980910e75007e24987031da5004e00480010d4213642db802500160044249849d09de036c009801f0d3211fc32d80a9005a1c0c3de82af11fd00b67148e070d6a1adc2c185d905b60f84262801a803f127426f84ef0166021a009c1131c1602e42a785a70b5205c416e400b893a009426f84ef0d66002c009819500e201bc0168033003e0e2423f823d031a041c0a0854f00023fda016c025002601bc03881950016001426f84ef0a0e00bc06184690a5a041c0a040138016044c2db849d004a001426f84ef0d66004c283837306f604e401686a1006a002435084d9004a01840028055028603640988eb71ab203840c387030f7a133424686b101b6397a009c009000a1acc005803300260e1c07681330b4e05142bc84ef09be127401685b70d42061401ac0cf0bc900ce0898101027200d2009c49d0016007c0098024803f11cc0a583888017002400280390a0e0154063800b0d1a19fc693801984ea359a005c009000a015401c8507018e2b3c24e80250016176409f8035047a004e1c4847f0381002e004803b0066036c00280550072141c0638acf093a009403084df09de1acc6b280b301ee05f42d585170a4e007c00c8329006e01cc0098001072e349c0058776807700240028055018e00e4283849d00760fb2009c0090d42136406383a900261d7c3b086b51cca1f0c32d845b01f233ac35840338012127400280390a0e00cc1f68055018e00ee000802b1c26349a019c009000a050c06386a10b160554019403980121274012800500aa137c0a184ef0d66353c1b9837f0072058c2c584d90d422b8c5728d71072e03640aa8131079204ac07e8f2101ed00e600280251a9e0dec1b98009018e355c190849d029e33840a6811b00fe40dc5f38ba9013e027404d81df0bca033439a402580120014012806900aa273c004802500d2137c2778a6f018e2dd401c802f80023da2016d039022a0572012c009005a00142838003018e0dcc403805509be13bc012802f032a0e1c2da806714de2dd401cc0b3028100be1c7881100763c2a016c00909be068c403802d00aa031c26c8039005e2da403385b5032a06bc06f83290902095c0ac8582805f00244038055069e20541c581950cfe04040f0804e805b002400280550286058c350849d005a00bc01c858b069e20541c58195020213340338b668073) (ReplayFast.packedGroup 0 0x1bf000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28737 : (runProg 6 (evenMask 217) (s28737,get4 s28737 0) p28737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h30 h62 h64 h70 h76 h78 h87 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u62 (R u30 (R u26 Z1526 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1532 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1537 26) 30) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28737 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4286,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u70 Z1140 70),(R Z5742 u29 29),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2061,(R Z7305 u16 16),Z2061,Z2061⟩,Z2841⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4628,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1360,(R Z6240 u16 16),Z1360,Z1360⟩,⟨(R u107 Z2239 107),Z7426,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z3090 124)⟩,⟨⟨(R u45 Z633 45),(R (R Z5317 u22 22) u32 32),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u87 Z1616 87),(R Z6768 u16 16),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2475,Z7676,Z2475,Z2475⟩,Z3399⟩,⟨⟨Z982,(R Z5475 u22 22),Z982,Z982⟩,⟨Z1879,(R Z7056 u16 16),Z1879,Z1879⟩,(R Z2652 u60 60),Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4366 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1190 87),(R Z5769 u32 32),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2087,(R Z7338 u16 16),Z2087,Z2087⟩,Z2871⟩,⟨⟨(R Z326 u23 23),Z5200,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1397,Z6312,Z1397,Z1397⟩,⟨(R u45 Z2299 45),(R Z7473 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z5365 u29 29),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6791,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),(R Z7732 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3495⟩,⟨⟨Z1003,(R (R Z5653 u29 29) u32 32),Z1003,Z1003⟩,⟨(R u109 Z1930 109),Z7159,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u49 Z2694 49),Z3795⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4514 u29 29) u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1231 87),Z5817,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2176,(R (R Z7361 u16 16) u64 64),Z2176,Z2176⟩,Z2893⟩,⟨⟨(R u1 Z414 1),Z5249,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u124 Z1446 124),Z6482,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2323 109),Z7507,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3241⟩,⟨⟨(R u78 Z806 78),Z5392,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1778,Z6824,Z1778,Z1778⟩,⟨(R u49 Z2529 49),Z7808,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3572⟩,⟨⟨Z1026,Z5681,Z1026,Z1026⟩,⟨(R u70 Z1988 70),(R (R Z7187 u16 16) u64 64),(R u70 Z1988 70),(R u70 Z1988 70)⟩,(R Z2757 u22 22),Z3875⟩⟩,⟨⟨⟨Z141,(R Z4562 u32 32),Z141,Z141⟩,⟨(R Z1304 u90 90),Z5972,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2222 43),(R Z7389 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u107 Z551 107),(R Z5271 u32 32),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1600 87),Z6690,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2360 109),(R Z7629 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u124 Z3308 124)⟩,⟨⟨(R Z930 u90 90),(R (R Z5455 u22 22) u29 29),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1850,(R Z6862 u64 64),Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z7835,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3675⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R Z5716 u29 29) u32 32),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2043,Z7279,Z2043,Z2043⟩,Z2815,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4326 u22 22) u29 29),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1178 87),(R Z5753 u32 32),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u8 Z2065 8),(R Z7310 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2847⟩,⟨⟨(R u65 Z233 65),Z4652,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1384,(R Z6270 u16 16),Z1384,Z1384⟩,⟨(R u43 Z2243 43),Z7434,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5321 u22 22),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1656,(R Z6774 u16 16),Z1656,Z1656⟩,⟨Z2482,Z7680,Z2482,Z2482⟩,Z3436⟩,⟨⟨Z991,(R Z5482 u22 22),Z991,Z991⟩,⟨Z1884,(R Z7064 u16 16),Z1884,Z1884⟩,(R u124 Z2663 124),Z3759⟩⟩,⟨⟨⟨Z35,(R Z4476 u32 32),Z35,Z35⟩,⟨(R u87 Z1194 87),(R Z5775 u32 32),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2098 u72 72),(R (R Z7342 u16 16) u64 64),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2877⟩,⟨⟨Z344,(R Z5210 u22 22),Z344,Z344⟩,⟨Z1401,Z6332,Z1401,Z1401⟩,⟨(R u45 Z2309 45),(R Z7478 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z746 u16 16),(R Z5369 u29 29),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1731,Z6800,Z1731,Z1731⟩,⟨(R u113 Z2515 113),Z7756,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3501⟩,⟨⟨Z1007,(R Z5657 u29 29),Z1007,Z1007⟩,⟨Z1964,(R Z7169 u64 64),Z1964,Z1964⟩,(R u113 Z2714 113),Z3825⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4524 u29 29),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1240,Z5824,Z1240,Z1240⟩,⟨Z2196,(R Z7374 u16 16),Z2196,Z2196⟩,(R u113 Z2928 113)⟩,⟨⟨Z455,Z5254,Z455,Z455⟩,⟨Z1503,Z6630,Z1503,Z1503⟩,⟨(R u109 Z2327 109),Z7526,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3255⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5407,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1782,Z6833,Z1782,Z1782⟩,⟨(R u113 Z2550 113),(R Z7814 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩,⟨⟨Z1031,Z5689,Z1031,Z1031⟩,⟨Z2017,Z7196,Z2017,Z2017⟩,Z2773,Z3880⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z4570 u32 32),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u30 (R u26 Z1312 26) 30),Z5992,(R u30 (R u26 Z1312 26) 30),(R u30 (R u26 Z1312 26) 30)⟩,⟨(R u107 Z2226 107),(R Z7393 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u107 Z558 107),Z5284,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1604,(R Z6708 u64 64),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7648,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3320⟩,⟨⟨Z936,(R (R Z5459 u22 22) u29 29),Z936,Z936⟩,⟨Z1862,Z6871,Z1862,Z1862⟩,⟨(R u113 Z2604 113),(R Z7839 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3683⟩,⟨⟨(R u87 Z1072 87),(R Z5721 u29 29),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2048,(R Z7291 u64 64),Z2048,Z2048⟩,Z2819,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4331 u22 22) u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1182 87),(R Z5757 u32 32),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u8 Z2069 8),(R Z7318 u16 16),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2856⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4676,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1388,(R Z6280 u16 16),Z1388,Z1388⟩,⟨(R u43 (R u12 Z2249 12) 43),Z7447,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u109 Z663 109),(R Z5352 u29 29),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1668,Z6779,Z1668,Z1668⟩,⟨(R u49 Z2495 49),(R Z7684 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3462⟩,⟨⟨Z995,(R Z5489 u22 22),Z995,Z995⟩,⟨Z1888,(R Z7081 u64 64),Z1888,Z1888⟩,(R u124 Z2669 124),Z3763⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4492,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u87 Z1198 87),(R Z5785 u32 32),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7350 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2885⟩,⟨⟨(R u8 Z359 8),(R Z5214 u22 22),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1410,Z6378,Z1410,Z1410⟩,⟨(R u109 Z2313 109),(R Z7485 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z755,(R Z5375 u32 32),Z755,Z755⟩,⟨Z1755,(R Z6805 u64 64),Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R Z7762 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3517⟩,⟨⟨Z1017,(R Z5663 u32 32),Z1017,Z1017⟩,⟨(R Z1969 u6 6),(R Z7174 u16 16),(R Z1969 u6 6),(R Z1969 u6 6)⟩,(R u113 Z2725 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4538 u29 29),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,Z5842,Z1254,Z1254⟩,⟨Z2203,(R Z7378 u16 16),Z2203,Z2203⟩,Z2946⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R Z5260 u29 29),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R Z1514 u94 94),Z6662,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2331 45),(R Z7556 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3262⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5445 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),Z6842,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),(R Z7822 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3653⟩,⟨⟨Z1035,Z5701,Z1035,Z1035⟩,⟨Z2022,(R Z7237 u64 64),Z2022,Z2022⟩,(R Z2782 u126 126),Z3884⟩⟩,⟨⟨⟨Z183,(R Z4586 u32 32),Z183,Z183⟩,⟨(R u30 (R u26 Z1318 26) 30),(R Z6027 u64 64),(R u30 (R u26 Z1318 26) 30),(R u30 (R u26 Z1318 26) 30)⟩,⟨(R u107 Z2230 107),Z7399,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5291,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1608,Z6742,Z1608,Z1608⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7664,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3327⟩,⟨⟨Z960,(R (R Z5465 u22 22) u32 32),Z960,Z960⟩,⟨Z1867,Z6875,Z1867,Z1867⟩,⟨(R u113 Z2614 113),(R Z7845 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3707⟩,⟨⟨(R u87 Z1083 87),(R Z5728 u29 29),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2052,(R Z7296 u16 16),Z2052,Z2052⟩,(R u87 Z2823 87),Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4344 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1186 87),(R Z5763 u32 32),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2080,(R (R Z7331 u16 16) u64 64),Z2080,Z2080⟩,(R Z2866 u64 64)⟩,⟨⟨Z300,(R Z5193 u22 22),Z300,Z300⟩,⟨Z1392,Z6296,Z1392,Z1392⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7451,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z5358,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R Z1673 u94 94),Z6785,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2507 113),(R Z7696 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3467⟩,⟨⟨Z999,(R Z5498 u22 22),Z999,Z999⟩,⟨(R u45 Z1898 45),(R Z7117 u64 64),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u124 Z2674 124),Z3769⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4498,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u8 Z1220 8),Z5792,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7356 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2889⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),(R Z5218 u22 22),(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R u26 (R u12 Z1416 12) 26),Z6474,(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨(R u109 Z2317 109),(R Z7500 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z773,(R Z5381 u32 32),Z773,Z773⟩,⟨Z1770,Z6819,Z1770,Z1770⟩,⟨(R u49 Z2523 49),(R Z7767 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3525⟩,⟨⟨Z1021,(R Z5667 u32 32),Z1021,Z1021⟩,⟨(R u70 Z1979 70),(R Z7182 u16 16),(R u70 Z1979 70),(R u70 Z1979 70)⟩,(R u62 Z2742 62),Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4556 u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1296,Z5865,Z1296,Z1296⟩,⟨(R u43 Z2212 43),(R Z7385 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨Z512,(R Z5267 u29 29),Z512,Z512⟩,⟨Z1518,Z6674,Z1518,Z1518⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7574,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,(R u124 Z3297 124)⟩,⟨⟨Z883,(R Z5449 u22 22),Z883,Z883⟩,⟨(R u107 Z1830 107),Z6846,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2558 113),(R Z7831 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3660⟩,⟨⟨Z1039,(R (R Z5710 u29 29) u32 32),Z1039,Z1039⟩,⟨Z2028,(R Z7247 u64 64),Z2028,Z2028⟩,Z2787,Z4192⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z4604,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u30 (R u26 Z1324 26) 30),Z6190,(R u30 (R u26 Z1324 26) 30),(R u30 (R u26 Z1324 26) 30)⟩,⟨(R u107 Z2235 107),Z7408,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 Z3083 124)⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5303,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u87 Z1612 87),(R Z6764 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R Z2456 u64 64),(R Z7672 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3388⟩,⟨⟨Z970,(R (R Z5469 u22 22) u32 32),Z970,Z970⟩,⟨Z1875,(R Z7052 u64 64),Z1875,Z1875⟩,⟨Z2628,(R Z7851 u64 64),Z2628,Z2628⟩,Z3713⟩,⟨⟨Z1128,(R Z5734 u29 29),Z1128,Z1128⟩,⟨Z2057,(R Z7301 u16 16),Z2057,Z2057⟩,(R u87 Z2832 87),(R Z4270 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4288,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1143 u94 94),(R Z5743 u29 29),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u8 Z2062 8),(R (R Z7306 u16 16) u64 64),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2843⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4632,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1365,(R Z6246 u16 16),Z1365,Z1365⟩,⟨(R u107 Z2240 107),Z7428,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5318 u22 22),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1617,(R Z6769 u16 16),Z1617,Z1617⟩,⟨Z2476,(R Z7677 u64 64),Z2476,Z2476⟩,Z3432⟩,⟨⟨Z986,(R Z5476 u22 22),Z986,Z986⟩,⟨Z1880,(R Z7057 u16 16),Z1880,Z1880⟩,(R u124 Z2659 124),Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4368 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1191 87),(R Z5770 u32 32),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2089,(R Z7339 u16 16),Z2089,Z2089⟩,Z2872⟩,⟨⟨(R u87 Z340 87),Z5203,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1398,Z6326,Z1398,Z1398⟩,⟨(R u45 Z2300 45),Z7474,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z5366 u29 29),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6792 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2512 113),Z7742,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3496⟩,⟨⟨Z1004,(R Z5654 u29 29),Z1004,Z1004⟩,⟨(R u109 Z1931 109),Z7160,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2708 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4515 u29 29) u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1232 87),Z5818,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2177,(R Z7371 u16 16),Z2177,Z2177⟩,Z2916⟩,⟨⟨(R u65 Z434 65),Z5250,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1448 124),(R Z6490 u64 64),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2324 109),Z7508,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3246⟩,⟨⟨(R u78 Z807 78),Z5393,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1779,Z6825,Z1779,Z1779⟩,⟨(R u49 Z2531 49),Z7809,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3575⟩,⟨⟨Z1028,Z5682,Z1028,Z1028⟩,⟨(R u70 Z1989 70),Z7191,(R u70 Z1989 70),(R u70 Z1989 70)⟩,Z2764,Z3877⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R Z4564 u32 32),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R Z1305 u90 90),Z5976,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2223 43),(R Z7390 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u107 Z554 107),(R Z5272 u32 32),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1601,(R Z6697 u64 64),Z1601,Z1601⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7639,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z931 u90 90),(R (R Z5456 u22 22) u29 29),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1853,(R Z6868 u64 64),Z1853,Z1853⟩,⟨(R u49 Z2588 49),(R Z7836 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3677⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z5718 u29 29),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2044,(R Z7282 u64 64),Z2044,Z2044⟩,Z2816,(R Z4212 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4328 u22 22) u29 29),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1179 87),(R Z5754 u32 32),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2066,(R Z7312 u16 16),Z2066,Z2066⟩,Z2850⟩,⟨⟨(R u65 Z239 65),Z4656,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1385,(R Z6272 u16 16),Z1385,Z1385⟩,⟨(R u43 Z2244 43),Z7436,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u109 Z657 109),(R Z5322 u22 22),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1657,(R Z6775 u16 16),Z1657,Z1657⟩,⟨Z2483,(R Z7681 u64 64),Z2483,Z2483⟩,Z3437⟩,⟨⟨Z992,(R Z5483 u22 22),Z992,Z992⟩,⟨Z1885,(R Z7065 u16 16),Z1885,Z1885⟩,(R u124 Z2665 124),Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4480,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1195 87),(R Z5778 u32 32),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z2099 u72 72),(R Z7343 u16 16),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2878⟩,⟨⟨(R u87 Z345 87),(R (R Z5211 u22 22) u29 29),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1407,(R Z6346 u64 64),Z1407,Z1407⟩,⟨(R u45 Z2310 45),Z7480,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z747 u16 16),(R Z5372 u29 29),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1742,Z6801,Z1742,Z1742⟩,⟨(R u113 Z2516 113),Z7757,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3506⟩,⟨⟨Z1008,(R Z5658 u29 29),Z1008,Z1008⟩,⟨(R Z1965 u6 6),(R Z7171 u64 64),(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R u113 Z2718 113),Z3826⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4528 u29 29),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1242,Z5827,Z1242,Z1242⟩,⟨Z2197,(R Z7375 u16 16),Z2197,Z2197⟩,(R u113 Z2934 113)⟩,⟨⟨Z459,Z5257,Z459,Z459⟩,⟨Z1505,(R Z6650 u64 64),Z1505,Z1505⟩,⟨(R u109 Z2328 109),Z7528,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3258⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5414,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,Z6837,Z1784,Z1784⟩,⟨(R u113 Z2551 113),(R Z7816 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3639⟩,⟨⟨Z1032,Z5693,Z1032,Z1032⟩,⟨Z2018,Z7200,Z2018,Z2018⟩,Z2776,Z3881⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4572 u32 32),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u30 (R u26 Z1313 26) 30),Z6010,(R u30 (R u26 Z1313 26) 30),(R u30 (R u26 Z1313 26) 30)⟩,⟨(R u107 Z2227 107),(R (R Z7394 u16 16) u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z559 u76 76),Z5286,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1605,(R Z6732 u16 16),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7651 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3321⟩,⟨⟨(R Z957 u23 23),(R (R Z5460 u22 22) u29 29),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1863,Z6872,Z1863,Z1863⟩,⟨(R u113 Z2605 113),(R Z7841 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3684⟩,⟨⟨Z1076,(R Z5724 u29 29),Z1076,Z1076⟩,⟨Z2049,(R Z7292 u64 64),Z2049,Z2049⟩,(R u87 Z2820 87),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4332 u22 22) u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1183 87),(R Z5760 u32 32),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2076,(R (R Z7319 u16 16) u64 64),Z2076,Z2076⟩,Z2859⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4696,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1389,(R Z6288 u16 16),Z1389,Z1389⟩,⟨(R u43 (R u12 Z2251 12) 43),Z7448,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u109 Z664 109),(R Z5353 u32 32),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1670,Z6781,Z1670,Z1670⟩,⟨(R u49 Z2500 49),(R Z7686 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3463⟩,⟨⟨Z996,(R Z5493 u22 22),Z996,Z996⟩,⟨Z1889,(R Z7106 u64 64),Z1889,Z1889⟩,(R u124 Z2671 124),Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4494,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1199 87),Z5789,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7351 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2886⟩,⟨⟨(R u8 Z360 8),(R Z5215 u22 22),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1411,Z6384,Z1411,Z1411⟩,⟨(R u109 Z2314 109),(R Z7487 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3211⟩,⟨⟨Z756,(R Z5376 u32 32),Z756,Z756⟩,⟨Z1756,Z6808,Z1756,Z1756⟩,⟨(R u113 Z2520 113),Z7763,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3519⟩,⟨⟨Z1018,(R Z5664 u32 32),Z1018,Z1018⟩,⟨(R u70 Z1973 70),(R Z7177 u16 16),(R u70 Z1973 70),(R u70 Z1973 70)⟩,(R u113 Z2726 113),Z3837⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4540 u29 29),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1258 26),Z5843,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2204,(R (R Z7382 u16 16) u64 64),Z2204,Z2204⟩,(R u62 (R u26 Z2965 26) 62)⟩,⟨⟨(R u78 Z492 78),(R Z5262 u29 29),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1515 u94 94),Z6666,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7558,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3263⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5446 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),Z6843,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),Z7823,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3654⟩,⟨⟨Z1036,Z5704,Z1036,Z1036⟩,⟨Z2023,Z7238,Z2023,Z2023⟩,(R Z2784 u126 126),Z3885⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4588 u32 32),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u30 (R u26 Z1319 26) 30),Z6146,(R u30 (R u26 Z1319 26) 30),(R u30 (R u26 Z1319 26) 30)⟩,⟨(R u107 Z2232 107),Z7401,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5293,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u87 Z1609 87),(R Z6747 u64 64),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7666 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3328⟩,⟨⟨(R u87 Z967 87),(R (R Z5466 u22 22) u32 32),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1869,(R Z6877 u64 64),Z1869,Z1869⟩,⟨(R u113 Z2616 113),(R Z7847 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3708⟩,⟨⟨Z1093,(R Z5731 u29 29),Z1093,Z1093⟩,⟨(R u8 Z2053 8),(R Z7297 u16 16),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u87 Z2828 87),Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4350 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1187 87),(R Z5764 u32 32),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2081,(R Z7332 u16 16),Z2081,Z2081⟩,Z2867⟩,⟨⟨(R u8 Z302 8),Z5196,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1393,Z6302,Z1393,Z1393⟩,⟨(R u107 Z2273 107),(R Z7452 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u124 Z3103 124)⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z5359,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R Z1674 u94 94),Z6787,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2508 113),(R Z7711 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3488⟩,⟨⟨Z1000,(R Z5499 u22 22),Z1000,Z1000⟩,⟨(R u45 Z1899 45),Z7149,(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2677,Z3774⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4499,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R (R Z1223 u22 22) u23 23) u32 32),Z5798,(R (R (R Z1223 u22 22) u23 23) u32 32),(R (R (R Z1223 u22 22) u23 23) u32 32)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7357 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2890⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),(R Z5221 u22 22),(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R u12 Z1421 12),Z6476,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2320 109),Z7502,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z774,Z5382,Z774,Z774⟩,⟨Z1771,Z6821,Z1771,Z1771⟩,⟨(R u49 Z2524 49),(R Z7768 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3545⟩,⟨⟨Z1023,(R Z5668 u32 32),Z1023,Z1023⟩,⟨(R u70 Z1982 70),(R Z7183 u16 16),(R u70 Z1982 70),(R u70 Z1982 70)⟩,(R u62 Z2745 62),Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4558 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1299,(R Z5966 u16 16),Z1299,Z1299⟩,⟨(R u43 Z2213 43),(R Z7386 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2999⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z5268 u32 32),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1572,Z6678,Z1572,Z1572⟩,⟨(R u109 Z2356 109),(R Z7577 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3298⟩,⟨⟨(R Z906 u22 22),(R Z5450 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1833,(R Z6847 u64 64),Z1833,Z1833⟩,⟨Z2574,(R Z7832 u64 64),Z2574,Z2574⟩,Z3671⟩,⟨⟨Z1040,(R (R Z5711 u29 29) u32 32),Z1040,Z1040⟩,⟨Z2029,Z7255,Z2029,Z2029⟩,Z2795,(R Z4194 u22 22)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z4620,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u30 (R u26 Z1325 26) 30),Z6196,(R u30 (R u26 Z1325 26) 30),(R u30 (R u26 Z1325 26) 30)⟩,⟨(R u107 Z2236 107),(R Z7410 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 Z3085 124)⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z5309,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u87 Z1613 87),(R Z6765 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R Z2457 u16 16),Z7673,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3392⟩,⟨⟨(R u87 Z979 87),(R (R Z5472 u22 22) u32 32),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1876,(R Z7053 u16 16),Z1876,Z1876⟩,⟨Z2647,(R Z7852 u64 64),Z2647,Z2647⟩,Z3715⟩,⟨⟨(R u70 Z1131 70),(R Z5737 u29 29),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u8 Z2058 8),(R Z7302 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u87 Z2833 87),(R Z4272 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4296,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1175 87),(R Z5746 u29 29),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2063,(R Z7308 u16 16),Z2063,Z2063⟩,Z2844⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4636,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1371,(R Z6248 u16 16),Z1371,Z1371⟩,⟨(R u107 Z2241 107),Z7429,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5319 u22 22),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1618 87),(R Z6772 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2479,Z7678,Z2479,Z2479⟩,Z3433⟩,⟨⟨Z989,(R Z5477 u22 22),Z989,Z989⟩,⟨Z1881,(R Z7062 u16 16),Z1881,Z1881⟩,Z2661,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4472 u29 29),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1192 87),(R Z5773 u32 32),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2092,(R Z7340 u16 16),Z2092,Z2092⟩,Z2874⟩,⟨⟨(R u87 Z342 87),Z5204,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1399,Z6328,Z1399,Z1399⟩,⟨(R u45 Z2301 45),Z7475,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z724,(R Z5367 u29 29),Z724,Z724⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6794,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2513 113),Z7754,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3498⟩,⟨⟨Z1005,(R Z5655 u29 29),Z1005,Z1005⟩,⟨Z1939,(R Z7162 u64 64),Z1939,Z1939⟩,(R u113 Z2712 113),Z3810⟩⟩,⟨⟨⟨Z88,(R (R Z4516 u29 29) u32 32),Z88,Z88⟩,⟨(R u87 Z1234 87),Z5819,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2178,(R Z7372 u16 16),Z2178,Z2178⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z440 65),Z5252,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1457 124),(R Z6492 u64 64),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2325 109),(R Z7511 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3248⟩,⟨⟨(R u78 Z819 78),Z5396,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1780,(R Z6828 u64 64),Z1780,Z1780⟩,⟨(R u49 Z2532 49),(R Z7811 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3578⟩,⟨⟨Z1029,Z5683,Z1029,Z1029⟩,⟨Z1990,Z7192,Z1990,Z1990⟩,Z2770,Z3878⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R Z4566 u32 32),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1306,Z5982,Z1306,Z1306⟩,⟨(R u43 Z2224 43),(R (R Z7391 u16 16) u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u107 Z556 107),(R Z5273 u32 32),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1602,(R Z6698 u64 64),Z1602,Z1602⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7646,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R Z3314 u126 126)⟩,⟨⟨(R Z933 u90 90),(R (R Z5457 u22 22) u29 29),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1856,Z6869,Z1856,Z1856⟩,⟨(R u113 Z2602 113),Z7837,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3680⟩,⟨⟨(R u87 Z1070 87),(R Z5719 u29 29),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2046,(R Z7286 u64 64),Z2046,Z2046⟩,(R u87 Z2817 87),(R Z4214 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4329 u22 22) u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1180 87),(R Z5755 u32 32),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u8 Z2067 8),(R Z7314 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2852⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4658,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1386,(R Z6276 u16 16),Z1386,Z1386⟩,⟨(R u43 (R u12 Z2246 12) 43),Z7442,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u109 Z659 109),(R Z5323 u22 22),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1658,(R Z6777 u16 16),Z1658,Z1658⟩,⟨Z2484,Z7682,Z2484,Z2484⟩,Z3439⟩,⟨⟨Z993,(R Z5487 u22 22),Z993,Z993⟩,⟨Z1886,(R Z7066 u16 16),Z1886,Z1886⟩,Z2667,Z3761⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4484,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1196 87),(R Z5779 u32 32),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2100 u72 72),(R Z7347 u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2880⟩,⟨⟨(R u87 Z346 87),(R (R Z5212 u22 22) u32 32),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1408,Z6354,Z1408,Z1408⟩,⟨(R u45 Z2311 45),(R Z7482 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z748 u16 16),(R Z5373 u32 32),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1752,Z6802,Z1752,Z1752⟩,⟨(R u113 Z2517 113),(R Z7758 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3510⟩,⟨⟨Z1009,(R Z5659 u29 29),Z1009,Z1009⟩,⟨(R Z1966 u6 6),(R Z7172 u64 64),(R Z1966 u6 6),(R Z1966 u6 6)⟩,(R u113 Z2719 113),Z3827⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4534 u29 29),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1245,Z5828,Z1245,Z1245⟩,⟨Z2201,(R (R Z7376 u16 16) u64 64),Z2201,Z2201⟩,(R u113 Z2937 113)⟩,⟨⟨(R u12 Z463 12),(R (R Z5258 u29 29) u32 32),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1510,Z6654,Z1510,Z1510⟩,⟨Z2329,(R Z7545 u64 64),Z2329,Z2329⟩,Z3260⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5443 u22 22) u29 29),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),(R Z6838 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),(R Z7817 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3641⟩,⟨⟨Z1033,Z5694,Z1033,Z1033⟩,⟨Z2020,(R Z7201 u64 64),Z2020,Z2020⟩,Z2779,Z3882⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4574 u32 32),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u30 (R u26 Z1314 26) 30),Z6012,(R u30 (R u26 Z1314 26) 30),(R u30 (R u26 Z1314 26) 30)⟩,⟨(R u107 Z2228 107),(R (R Z7396 u16 16) u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u12 Z573 12),Z5287,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u87 Z1606 87),Z6738,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7662,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3322⟩,⟨⟨(R Z958 u23 23),(R (R Z5463 u22 22) u29 29),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1864,(R Z6873 u64 64),Z1864,Z1864⟩,⟨(R u113 Z2612 113),(R Z7842 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3686⟩,⟨⟨Z1077,(R Z5726 u29 29),Z1077,Z1077⟩,⟨Z2050,(R Z7293 u16 16),Z2050,Z2050⟩,Z2821,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4336 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1184 87),(R Z5761 u32 32),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2077,(R Z7320 u16 16),Z2077,Z2077⟩,(R Z2861 u64 64)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4708,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1390,(R (R Z6290 u16 16) u64 64),Z1390,Z1390⟩,⟨(R u107 Z2269 107),Z7449,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u78 Z698 78),Z5355,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1671,Z6782,Z1671,Z1671⟩,⟨(R u49 Z2505 49),(R Z7687 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3464⟩,⟨⟨Z997,(R Z5494 u22 22),Z997,Z997⟩,⟨Z1890,Z7112,Z1890,Z1890⟩,(R u124 Z2672 124),Z3765⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4496,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1200 87),Z5790,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7352 u16 16) u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2887⟩,⟨⟨(R u8 Z363 8),(R Z5216 u22 22),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1412,Z6454,Z1412,Z1412⟩,⟨(R u109 Z2315 109),(R Z7488 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z758,(R Z5377 u32 32),Z758,Z758⟩,⟨Z1768,Z6812,Z1768,Z1768⟩,⟨(R u113 Z2521 113),Z7764,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3521⟩,⟨⟨Z1019,(R Z5665 u32 32),Z1019,Z1019⟩,⟨Z1975,(R Z7178 u16 16),Z1975,Z1975⟩,Z2731,Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4552 u29 29),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1292,Z5856,Z1292,Z1292⟩,⟨Z2205,(R Z7383 u16 16),Z2205,Z2205⟩,(R u124 Z2975 124)⟩,⟨⟨(R u78 Z503 78),(R Z5263 u29 29),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1516 u94 94),(R Z6670 u64 64),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2334 45),(R Z7560 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5447 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),Z6844,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),Z7825,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3656⟩,⟨⟨Z1037,(R (R Z5708 u29 29) u32 32),Z1037,Z1037⟩,⟨Z2025,Z7240,Z2025,Z2025⟩,(R Z2785 u126 126),Z3886⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4596,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u30 (R u26 Z1320 26) 30),Z6174,(R u30 (R u26 Z1320 26) 30),(R u30 (R u26 Z1320 26) 30)⟩,⟨(R u107 Z2233 107),Z7405,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z3079 124)⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5298,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1610,Z6754,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7667,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3337⟩,⟨⟨(R u87 Z968 87),(R (R Z5467 u22 22) u32 32),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1870,(R Z6880 u64 64),Z1870,Z1870⟩,⟨(R u113 Z2617 113),(R Z7848 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3710⟩,⟨⟨(R u70 Z1124 70),(R Z5732 u29 29),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2054,(R Z7299 u16 16),Z2054,Z2054⟩,(R u87 Z2829 87),(R Z4254 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4352 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1188 87),(R Z5767 u32 32),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2083,(R Z7333 u16 16),Z2083,Z2083⟩,Z2868⟩,⟨⟨(R u8 Z305 8),(R Z5197 u29 29),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1394,Z6304,Z1394,Z1394⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7463,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u124 Z3104 124)⟩,⟨⟨(R u78 Z710 78),(R (R Z5363 u29 29) u32 32),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R Z1675 u94 94),Z6788,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2509 113),(R Z7726 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3489⟩,⟨⟨Z1001,(R Z5502 u22 22),Z1001,Z1001⟩,⟨(R u109 Z1918 109),(R Z7151 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u49 Z2682 49),Z3793⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4500,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u87 Z1228 87),Z5801,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2155,(R Z7358 u16 16),Z2155,Z2155⟩,Z2891⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z5247 u29 29),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u26 (R u12 Z1427 12) 26),Z6478,(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u109 Z2321 109),Z7504,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3237⟩,⟨⟨Z775,Z5385,Z775,Z775⟩,⟨Z1772,Z6822,Z1772,Z1772⟩,⟨(R u49 Z2526 49),Z7805,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3546⟩,⟨⟨Z1024,(R Z5671 u32 32),Z1024,Z1024⟩,⟨(R u70 Z1984 70),(R Z7184 u16 16),(R u70 Z1984 70),(R u70 Z1984 70)⟩,(R u62 Z2748 62),Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4560 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1301 u90 90),(R Z5968 u16 16),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2214 43),(R (R Z7387 u16 16) u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R Z5269 u32 32),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1591,(R Z6686 u64 64),Z1591,Z1591⟩,⟨(R u109 Z2357 109),(R Z7622 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3299⟩,⟨⟨Z921,(R Z5453 u22 22),Z921,Z921⟩,⟨Z1837,Z6857,Z1837,Z1837⟩,⟨Z2575,Z7833,Z2575,Z2575⟩,Z3672⟩,⟨⟨Z1041,(R (R Z5712 u29 29) u32 32),Z1041,Z1041⟩,⟨Z2032,(R Z7256 u64 64),Z2032,Z2032⟩,(R Z2810 u23 23),(R Z4196 u22 22)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4624,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 (R u26 Z1326 26) 30),(R Z6230 u64 64),(R u30 (R u26 Z1326 26) 30),(R u30 (R u26 Z1326 26) 30)⟩,⟨(R u107 Z2237 107),(R Z7422 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z3087 124)⟩,⟨⟨Z618,(R Z5315 u22 22),Z618,Z618⟩,⟨Z1614,(R Z6766 u16 16),Z1614,Z1614⟩,⟨(R (R Z2458 u16 16) u64 64),Z7674,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3393⟩,⟨⟨(R u87 Z980 87),(R Z5473 u22 22),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1877,(R Z7054 u16 16),Z1877,Z1877⟩,(R Z2650 u60 60),Z3716⟩,⟨⟨(R u70 Z1133 70),(R Z5738 u29 29),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u8 Z2059 8),(R Z7303 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2834,(R Z4274 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4324 u22 22),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u87 Z1177 87),(R Z5749 u29 29),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u8 Z2064 8),(R Z7309 u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2846⟩,⟨⟨(R u65 Z232 65),Z4648,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1383,(R Z6253 u16 16),Z1383,Z1383⟩,⟨Z2242,(R Z7433 u64 64),Z2242,Z2242⟩,(R u124 Z3093 124)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5320 u22 22),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1621,(R Z6773 u16 16),Z1621,Z1621⟩,⟨Z2481,Z7679,Z2481,Z2481⟩,Z3434⟩,⟨⟨Z990,(R Z5480 u22 22),Z990,Z990⟩,⟨Z1882,(R Z7063 u16 16),Z1882,Z1882⟩,(R u124 Z2662 124),Z3758⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4474 u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1193 87),(R Z5774 u32 32),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2097 u72 72),(R Z7341 u16 16),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2876⟩,⟨⟨(R u87 Z343 87),Z5207,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1400,Z6330,Z1400,Z1400⟩,⟨(R u45 Z2307 45),Z7477,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3147 109)⟩,⟨⟨Z738,(R Z5368 u29 29),Z738,Z738⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6796,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2514 113),Z7755,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3500⟩,⟨⟨Z1006,(R Z5656 u29 29),Z1006,Z1006⟩,⟨Z1943,(R Z7166 u64 64),Z1943,Z1943⟩,(R u113 Z2713 113),Z3813⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4520 u29 29),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1236 87),Z5823,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2195,(R Z7373 u16 16),Z2195,Z2195⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z446 65),Z5253,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1460 u76 76) u90 90),Z6552,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u109 Z2326 109),Z7525,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3252⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z5403,(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1781,Z6829,Z1781,Z1781⟩,⟨(R u113 Z2549 113),Z7812,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3613⟩,⟨⟨Z1030,Z5686,Z1030,Z1030⟩,⟨Z1996,Z7194,Z1996,Z1996⟩,Z2772,Z3879⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z4568 u32 32),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u30 (R u26 Z1308 26) 30),Z5984,(R u30 (R u26 Z1308 26) 30),(R u30 (R u26 Z1308 26) 30)⟩,⟨(R u43 Z2225 43),(R Z7392 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u107 Z557 107),(R Z5276 u32 32),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u87 Z1603 87),(R Z6700 u64 64),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7647,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3318⟩,⟨⟨(R Z934 u90 90),(R (R Z5458 u22 22) u29 29),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1859,Z6870,Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z7838,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3682⟩,⟨⟨(R u87 Z1071 87),(R Z5720 u29 29),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2047,(R Z7289 u64 64),Z2047,Z2047⟩,Z2818,(R Z4216 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4330 u22 22) u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1181 87),(R Z5756 u32 32),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u8 Z2068 8),(R Z7315 u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2853⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4660,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1387,(R Z6278 u16 16),Z1387,Z1387⟩,⟨(R u43 Z2247 43),(R Z7443 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u124 Z3097 124)⟩,⟨⟨(R u109 Z660 109),(R Z5326 u22 22),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1661,(R (R Z6778 u16 16) u64 64),Z1661,Z1661⟩,⟨Z2485,Z7683,Z2485,Z2485⟩,Z3460⟩,⟨⟨Z994,(R Z5488 u22 22),Z994,Z994⟩,⟨Z1887,(R (R Z7067 u16 16) u64 64),Z1887,Z1887⟩,(R u124 Z2668 124),Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4488,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1197 87),(R Z5782 u32 32),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2101 u72 72),(R Z7348 u16 16),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2883⟩,⟨⟨(R Z348 u72 72),(R Z5213 u22 22),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1409,Z6356,Z1409,Z1409⟩,⟨(R u45 Z2312 45),Z7484,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u62 (R u30 Z3176 30) 62)⟩,⟨⟨(R Z749 u16 16),(R Z5374 u32 32),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1754,Z6803,Z1754,Z1754⟩,⟨(R u113 Z2518 113),Z7759,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3514⟩,⟨⟨Z1010,(R Z5662 u29 29),Z1010,Z1010⟩,⟨(R Z1967 u6 6),(R Z7173 u16 16),(R Z1967 u6 6),(R Z1967 u6 6)⟩,(R u113 Z2720 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4536 u29 29),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1253 u72 72),Z5831,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2202,(R Z7377 u16 16),Z2202,Z2202⟩,Z2942⟩,⟨⟨(R u12 Z474 12),(R Z5259 u29 29),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R Z1513 u94 94),Z6658,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2330 45),Z7552,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3261⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5444 u22 22) u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),Z6841,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),Z7819,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3652⟩,⟨⟨Z1034,Z5698,Z1034,Z1034⟩,⟨Z2021,Z7234,Z2021,Z2021⟩,(R Z2781 u126 126),Z3883⟩⟩,⟨⟨⟨Z177,(R Z4576 u32 32),Z177,Z177⟩,⟨(R u26 Z1316 26),(R Z6026 u64 64),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2229 107),(R (R Z7397 u16 16) u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u12 Z579 12),Z5288,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u87 Z1607 87),Z6740,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7663,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3325⟩,⟨⟨(R Z959 u23 23),(R (R Z5464 u22 22) u32 32),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1866,Z6874,Z1866,Z1866⟩,⟨(R u113 Z2613 113),Z7843,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3688⟩,⟨⟨(R u87 Z1082 87),(R Z5727 u29 29),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2051,(R Z7295 u16 16),Z2051,Z2051⟩,(R u87 Z2822 87),Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4340 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1185 87),(R Z5762 u32 32),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2078,(R Z7326 u16 16),Z2078,Z2078⟩,(R Z2864 u64 64)⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z4720,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1391,(R (R Z6292 u16 16) u64 64),Z1391,Z1391⟩,⟨(R u107 Z2270 107),Z7450,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z5357,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R Z1672 u94 94),Z6783,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2506 113),Z7695,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3465⟩,⟨⟨Z998,(R Z5495 u22 22),Z998,Z998⟩,⟨(R u45 Z1892 45),Z7114,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2673,Z3767⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4497,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1201,Z5791,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7354 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2888⟩,⟨⟨(R u8 Z372 8),(R Z5217 u22 22),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1413,Z6456,Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z7490,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z772,(R Z5378 u32 32),Z772,Z772⟩,⟨Z1769,(R Z6817 u64 64),Z1769,Z1769⟩,⟨Z2522,(R Z7765 u64 64),Z2522,Z2522⟩,Z3524⟩,⟨⟨Z1020,(R Z5666 u32 32),Z1020,Z1020⟩,⟨(R u70 Z1976 70),(R Z7180 u16 16),(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2734,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4554 u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1293,Z5859,Z1293,Z1293⟩,⟨Z2206,(R Z7384 u16 16),Z2206,Z2206⟩,(R u124 Z2986 124)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5264 u29 29),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1517 u94 94),(R Z6672 u64 64),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7573,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5448 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),Z6845,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),(R Z7829 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3658⟩,⟨⟨Z1038,(R (R Z5709 u29 29) u32 32),Z1038,Z1038⟩,⟨Z2026,Z7246,Z2026,Z2026⟩,(R Z2786 u126 126),Z4190⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4600,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u26 Z1323 26),Z6176,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2234 107),Z7406,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u12 Z589 12),Z5302,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1611,Z6758,Z1611,Z1611⟩,⟨Z2435,Z7668,Z2435,Z2435⟩,Z3339⟩,⟨⟨(R u87 Z969 87),(R (R Z5468 u22 22) u32 32),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1874,(R Z6883 u64 64),Z1874,Z1874⟩,⟨Z2626,(R Z7850 u64 64),Z2626,Z2626⟩,Z3712⟩,⟨⟨(R u70 Z1127 70),(R Z5733 u29 29),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u8 Z2056 8),(R Z7300 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u87 Z2831 87),(R Z4256 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4356 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1189 87),(R Z5768 u32 32),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2086,(R Z7337 u16 16),Z2086,Z2086⟩,Z2869⟩,⟨⟨(R u8 Z309 8),(R Z5198 u32 32),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1395,Z6306,Z1395,Z1395⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7467 u64 64),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3105⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R Z5364 u29 29),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R Z1677 u94 94),Z6790,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2510 113),(R Z7729 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3491⟩,⟨⟨Z1002,(R Z5505 u22 22),Z1002,Z1002⟩,⟨(R u109 Z1924 109),(R Z7157 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u49 Z2688 49),Z3794⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4513 u29 29) u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1229 87),Z5807,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2175,(R Z7360 u16 16),Z2175,Z2175⟩,Z2892⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),(R Z5248 u32 32),(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨Z1444,Z6480,Z1444,Z1444⟩,⟨(R u109 Z2322 109),Z7506,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3239⟩,⟨⟨Z776,Z5391,Z776,Z776⟩,⟨Z1774,Z6823,Z1774,Z1774⟩,⟨(R u49 Z2528 49),(R Z7807 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3547⟩,⟨⟨Z1025,Z5680,Z1025,Z1025⟩,⟨(R u70 Z1985 70),(R Z7186 u16 16),(R u70 Z1985 70),(R u70 Z1985 70)⟩,(R u62 Z2751 62),Z3874⟩⟩,⟨⟨⟨Z139,(R Z4561 u32 32),Z139,Z139⟩,⟨(R Z1302 u90 90),Z5970,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2217 43),(R Z7388 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u43 Z531 43),(R Z5270 u32 32),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1599,(R Z6688 u64 64),Z1599,Z1599⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7626 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u124 Z3307 124)⟩,⟨⟨Z922,(R (R (R Z5454 u22 22) u29 29) u32 32),Z922,Z922⟩,⟨Z1849,Z6858,Z1849,Z1849⟩,⟨(R u49 Z2576 49),Z7834,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3674⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R Z5713 u29 29) u32 32),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2038,Z7276,Z2038,Z2038⟩,(R Z2813 u23 23),Z4206⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4626,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u26 Z1327 26),(R Z6236 u16 16),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2238 107),Z7424,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u45 Z631 45),(R (R Z5316 u22 22) u29 29),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u87 Z1615 87),(R Z6767 u16 16),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7675,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3395⟩,⟨⟨(R u87 Z981 87),(R Z5474 u22 22),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1878,(R Z7055 u16 16),Z1878,Z1878⟩,Z2651,Z3719⟩,⟨⟨(R u70 Z1137 70),(R Z5739 u29 29),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2060,(R Z7304 u16 16),Z2060,Z2060⟩,Z2840,Z4280⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28737 ok28737)
