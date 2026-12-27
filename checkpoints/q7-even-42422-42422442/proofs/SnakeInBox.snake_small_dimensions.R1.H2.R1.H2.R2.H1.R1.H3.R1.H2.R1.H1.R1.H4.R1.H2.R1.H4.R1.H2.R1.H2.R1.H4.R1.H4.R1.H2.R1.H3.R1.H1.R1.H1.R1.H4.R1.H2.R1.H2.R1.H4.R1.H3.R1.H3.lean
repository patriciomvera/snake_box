import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s29468 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3449251) (lf 90119) (lf 90119)) (node (lf 1053936882281627786) (lf 105565197156382) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886871749) (lf 1004399483054063624) (lf 130305886871749) (lf 130305886871749)) (node (lf 1040495) (lf 9003074060844199149628) (lf 1040495) (lf 1040495))) (node (node (lf 1138699) (lf 11544101027) (lf 1138699) (lf 1138699)) (node (lf 133603213615283) (lf 138550680289404) (lf 133603213615283) (lf 133603213615283)) (node (lf 134704738771093) (lf 950367283447365652) (lf 134704738771093) (lf 134704738771093)) (lf 2056315)) (node (node (lf 10403094675) (lf 113262785462350) (lf 10403094675) (lf 10403094675)) (node (lf 9224218816401005428890) (lf 102266796671034) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241820701) (lf 950373882530496562) (lf 6241820701) (lf 6241820701)) (lf 3293443)) (node (node (lf 1843359) (lf 102266661453852) (lf 1843359) (lf 1843359)) (node (lf 117111478853765) (lf 918839889582719034) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 8560226075896518934540) (lf 15906676933) (lf 15906676933)) (lf 3162431))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 103915728511117) (lf 7379535385880762466334) (lf 103915728511117) (lf 103915728511117)) (node (lf 100948774286038799349235726) (lf 950352989259120652) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7449747505)) (node (node (lf 42333143932933) (lf 116561320181844) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702859460757) (lf 954875282463555660) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827033) (lf 1044951123033391140) (lf 1827033) (lf 1827033)) (lf 16846250171)) (node (node (lf 116558232961156) (lf 1008918479804039244) (lf 116558232961156) (lf 116558232961156)) (node (lf 139101174472877) (lf 113262584037454) (lf 139101174472877) (lf 139101174472877)) (node (lf 1827023) (lf 1071972722542493758) (lf 1827023) (lf 1827023)) (lf 3326221)) (node (node (lf 1315106069256880132) (lf 139650191573020) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893165191) (lf 9371864826031473524794) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 9002803822876323872788) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391821))) (node (node (node (lf 10000375941) (lf 13087801372) (lf 10000375941) (lf 10000375941)) (node (lf 7449485355) (lf 9298059819944828796958) (lf 7449485355) (lf 7449485355)) (node (lf 5436465225) (lf 1062972117002059788) (lf 5436465225) (lf 5436465225)) (lf 9224480056519836713138)) (node (node (lf 2080497671) (lf 139650057355299) (lf 2080497671) (lf 2080497671)) (node (lf 1107989974220161190) (lf 138550546104444) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272265) (lf 950356289807319082) (lf 15101272265) (lf 15101272265)) (lf 16980484285)) (node (node (lf 188425) (lf 98966649946140) (lf 188425) (lf 188425)) (node (lf 140200686117047) (lf 1144030865665278036) (lf 140200686117047) (lf 140200686117047)) (node (lf 876611) (lf 1071984262045827155) (lf 876611) (lf 876611)) (lf 3359007)) (node (node (lf 100616656707719) (lf 1144024264971190300) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147973) (lf 1008918479602712652) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 7010609518202224869418) (lf 15906726091) (lf 15906726091)) (lf 3473751))) (node (node (node (lf 10134610055) (lf 100066498166814) (lf 10134610055) (lf 10134610055)) (node (lf 7449600015) (lf 138550009200764) (lf 7449600015) (lf 7449600015)) (node (lf 696403) (lf 950363984509779982) (lf 696403) (lf 696403)) (lf 1135041812513980596)) (node (node (lf 1450127) (lf 900822184887795747) (lf 1450127) (lf 1450127)) (node (lf 94905178124558541550600218) (lf 109964049088584) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827019) (lf 950357389721616432) (lf 1827019) (lf 1827019)) (lf 17114833121)) (node (node (lf 10478164998020038606868) (lf 112161460944924) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581245) (lf 954873084379824200) (lf 1581245) (lf 1581245)) (node (lf 1990819) (lf 7010609499510527197192) (lf 1990819) (lf 1990819)) (lf 3244331)) (node (node (lf 128104447385737) (lf 927833892818894878) (lf 128104447385737) (lf 128104447385737)) (node (lf 99740291179273090748661770) (lf 9298113888429124780108) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104127590605) (lf 8707908134668730171440) (lf 139104127590605) (lf 139104127590605)) (lf 3309923)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 103915728511147) (lf 1008905283181477918) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306960629957) (lf 950367282642059272) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773452495) (lf 8707908152260916215888) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2885804043) (lf 112163273637964) (lf 2885804043) (lf 2885804043)) (node (lf 8929061901273753084066) (lf 927843789094633530) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8117540287063797563540) (lf 1062965520469164052) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8523833451)) (node (node (lf 12013756563) (lf 123158188548192) (lf 12013756563) (lf 12013756563)) (node (lf 173726931304476) (lf 138550680387708) (lf 173726931304476) (lf 173726931304476)) (node (lf 15101305045) (lf 1098994319501459506) (lf 15101305045) (lf 15101305045)) (lf 3547567)) (node (node (lf 303139) (lf 116560312827932) (lf 303139) (lf 303139)) (node (lf 7822338331541218279556) (lf 1135012671696896058) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 8560136005003482988558) (lf 15369543845) (lf 15369543845)) (lf 3195205))) (node (node (node (lf 2483101701) (lf 86865915133980) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884133) (lf 8264979101420431556638) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967695) (lf 950357387305697292) (lf 131405666967695) (lf 131405666967695)) (lf 7047094321)) (node (node (lf 1207006483456303108) (lf 138551552737404) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1098981675319574676) (lf 1008919577503727694) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728711) (lf 950352991003951142) (lf 1728711) (lf 1728711)) (lf 68727732019261)) (node (node (lf 116560313360516) (lf 1008919579315667022) (lf 116560313360516) (lf 116560313360516)) (node (lf 1135011022429913260) (lf 139650863104126) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1585320401457348688) (lf 1044951125180874820) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178773)) (node (node (lf 99517145063557) (lf 1008908577555300380) (lf 99517145063557) (lf 99517145063557)) (node (lf 40136939708425) (lf 8265096210403906191418) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608430249) (lf 8560226080294565445652) (lf 128108608430249) (lf 128108608430249)) (lf 3440975))) (node (node (node (lf 13221666949) (lf 116559171977244) (lf 13221666949) (lf 13221666949)) (node (lf 4228259855) (lf 9298113863140357341214) (lf 4228259855) (lf 4228259855)) (node (lf 6510223437) (lf 1099000914021089292) (lf 6510223437) (lf 6510223437)) (lf 8389566565)) (node (node (lf 13892706443) (lf 13087801526) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 112162401255500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761883) (lf 950363986388828202) (lf 761883) (lf 761883)) (lf 14093884496544902529118)) (node (node (lf 2080612379) (lf 900806791724777500) (lf 2080612379) (lf 2080612379)) (node (lf 140200551866527) (lf 900822192269885498) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925349) (lf 1071986468652433516) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 819747502366670982) (lf 1008919572671741980) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912455598217) (lf 1008919579114340430) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 8560226092389193351210) (lf 16040943787) (lf 16040943787)) (lf 3490139))) (node (node (node (lf 13356032135) (lf 878304192522305566) (lf 13356032135) (lf 13356032135)) (node (lf 11879686313) (lf 109963243749448) (lf 11879686313) (lf 11879686313)) (node (lf 1728707) (lf 1062972117136277518) (lf 1728707) (lf 1728707)) (lf 1135041811574325428)) (node (node (lf 1450125) (lf 1008913531397734458) (lf 1450125) (lf 1450125)) (node (lf 105016045559979) (lf 123158188621920) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056403) (lf 1004407182319927344) (lf 2056403) (lf 2056403)) (lf 17047716064)) (node (node (lf 10551960982613777399830) (lf 138549740404764) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 614467) (lf 1135019268498227276) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 9002866866674037407752) (lf 7047258149) (lf 7047258149)) (lf 3162419)) (node (node (lf 1044928033423917192) (lf 1144006674933071902) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772278987) (lf 9371900865823608832078) (lf 15772278987) (lf 15772278987)) (node (lf 1135037413930598604) (lf 8707718984583891894322) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 105565331374110) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 1004417075240370184) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017663182) (lf 8781713156148537688168) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 13624254603) (lf 139651064332414) (lf 13624254603) (lf 13624254603)) (node (lf 103915996995749) (lf 109964049055816) (lf 103915996995749) (lf 103915996995749)) (node (lf 680007) (lf 1004393987374891044) (lf 680007) (lf 680007)) (lf 17114833147)) (node (node (lf 5704425491) (lf 138551552901244) (lf 5704425491) (lf 5704425491)) (node (lf 106115557187765) (lf 918836590645182522) (lf 106115557187765) (lf 106115557187765)) (node (lf 16980353237) (lf 1044951124644003900) (lf 16980353237) (lf 16980353237)) (lf 3227913)) (node (node (lf 1351843) (lf 102266795671580) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 7822320309438543102010) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 8560226076996030562318) (lf 16040927463) (lf 16040927463)) (lf 3342661))) (node (node (node (lf 4630618117) (lf 12080144412) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486564) (lf 918839887703670814) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297806) (lf 950363984375562252) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1657385142991847472)) (node (node (lf 11610988677) (lf 13087801524) (lf 11610988677) (lf 11610988677)) (node (lf 105015642841255) (lf 1135030262674980960) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023647) (lf 950362886608748582) (lf 2023647) (lf 2023647)) (lf 14020088513050675216444)) (node (node (lf 188423) (lf 1008922877850550356) (lf 188423) (lf 188423)) (node (lf 8523341883) (lf 954875283268862028) (lf 8523341883) (lf 8523341883)) (node (lf 193520556818512) (lf 1044951125986181200) (lf 193520556818512) (lf 193520556818512)) (lf 3424537)) (node (node (lf 125906229436549) (lf 112163071557660) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259970569) (lf 9371954898024021098554) (lf 57729259970569) (lf 57729259970569)) (node (lf 1049465172316979368) (lf 8707709969688055742500) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375445))) (node (node (node (lf 1006706695) (lf 138549404860444) (lf 1006706695) (lf 1006706695)) (node (lf 2886000655) (lf 9372080983420424912926) (lf 2886000655) (lf 2886000655)) (node (lf 14027448525) (lf 950350790370050062) (lf 14027448525) (lf 14027448525)) (lf 139104664576213)) (node (node (lf 927828394254614662) (lf 123158390030432) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 67624193466427) (lf 138550680322172) (lf 67624193466427) (lf 67624193466427)) (node (lf 614427) (lf 1004417077522071594) (lf 614427) (lf 614427)) (lf 115457101795695841518534718)) (node (node (lf 10671579275) (lf 1134993975837704220) (lf 10671579275) (lf 10671579275)) (node (lf 1144019871287689374) (lf 1144016572148334650) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1925351) (lf 7674485120582419595272) (lf 1925351) (lf 1925351)) (lf 3227941)) (node (node (lf 97318121824421) (lf 1135030259721961500) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443769540) (lf 1135023667215827028) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 7010609521500759752752) (lf 1941613) (lf 1941613)) (lf 3408225))) (node (node (node (lf 11342520455) (lf 918841536971112478) (lf 11342520455) (lf 11342520455)) (node (lf 1378133375235407890) (lf 139650057699454) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 64327135043605) (lf 950349691261059092) (lf 64327135043605) (lf 64327135043605)) (lf 16577880247)) (node (node (lf 1712265) (lf 1135014320964337722) (lf 1712265) (lf 1712265)) (node (lf 138001528610995) (lf 954875282731991116) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056347) (lf 1062965522348212272) (lf 2056347) (lf 2056347)) (lf 16913268928)) (node (node (lf 10671579287) (lf 12886310940) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 1135020368009855054) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 8781587002582412951560) (lf 7852564549) (lf 7852564549)) (lf 3309875)) (node (node (lf 3959775243) (lf 105564660285470) (lf 3959775243) (lf 3959775243)) (node (lf 42336231399437) (lf 9371954912317672259668) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298226494919463764140) (lf 8707746011679214305340) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 130303739125901) (lf 1008906382693105694) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 950340894631034892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7449976913)) (node (node (lf 13624500363) (lf 13087801516) (lf 13624500363) (lf 13624500363)) (node (lf 134702322573477) (lf 123158188589152) (lf 134702322573477) (lf 134702322573477)) (node (lf 581655) (lf 950357388916310052) (lf 581655) (lf 581655)) (lf 17114816755)) (node (node (lf 10182981046450943836164) (lf 1135017070347386952) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 139100906021045) (lf 1135009372759359546) (lf 139100906021045) (lf 139100906021045)) (node (lf 778319) (lf 1071972722408276028) (lf 778319) (lf 778319)) (lf 3195149)) (node (node (lf 1351717) (lf 113261912113180) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 7600977394952135344186) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 8781695092272004923406) (lf 16040911047) (lf 16040911047)) (lf 3424585))) (node (node (node (lf 9463472261) (lf 107214866432028) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488437388) (lf 1135012669817847838) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523156041) (lf 1004417075508805644) (lf 44535523156041) (lf 44535523156041)) (lf 16577896691)) (node (node (lf 918828891447050372) (lf 116561320247380) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968418983) (lf 109963243782216) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023575) (lf 1044951123167608870) (lf 2023575) (lf 2023575)) (lf 16980599021)) (node (node (lf 12282224791) (lf 1144037461594194016) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405495) (lf 1008919578309034062) (lf 106115691405495) (lf 106115691405495)) (node (lf 876647) (lf 1071972723750453328) (lf 876647) (lf 876647)) (lf 3440925)) (node (node (lf 8412526037914533249156) (lf 138551351017500) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12101532526851584983048) (lf 1008916280579457096) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7315742763) (lf 8707800042780114944038) (lf 7315742763) (lf 7315742763)) (lf 3490133))) (node (node (node (lf 9597689991) (lf 94568603475998) (lf 9597689991) (lf 9597689991)) (node (lf 7449436175) (lf 12886311080) (lf 7449436175) (lf 7449436175)) (node (lf 123709085556937) (lf 950356287928270862) (lf 123709085556937) (lf 123709085556937)) (lf 139104664461493)) (node (node (lf 14026924173) (lf 139650191573027) (lf 14026924173) (lf 14026924173)) (node (lf 33539064422427) (lf 954865387127341114) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810643) (lf 1062972119015325738) (lf 1810643) (lf 1810643)) (lf 17114783983)) (node (node (lf 837756402512576650) (lf 12215189532) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575601) (lf 116561118937172) (lf 12953575601) (lf 12953575601)) (node (lf 1990891) (lf 7674611221371986198536) (lf 1990891) (lf 1990891)) (lf 3162407)) (node (node (lf 128104984289447) (lf 100066833711134) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769480) (lf 8265069196502723313736) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429788191944845590604) (lf 8560145030894435418160) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3514795))) (node (node (node (lf 13490004101) (lf 1008913529518686238) (lf 13490004101) (lf 13490004101)) (node (lf 102816619602099) (lf 112162401222732) (lf 102816619602099) (lf 102816619602099)) (node (lf 134705007239381) (lf 1004399483859370004) (lf 134705007239381) (lf 134705007239381)) (lf 1144050111280365750)) (node (node (lf 1204243) (lf 109964049014856) (lf 1204243) (lf 1204243)) (node (lf 7010609527555859234970) (lf 1144030865128407124) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389402717) (lf 1098994319367241776) (lf 8389402717) (lf 8389402717)) (lf 3219847)) (node (node (lf 12819095695) (lf 123156845821980) (lf 12819095695) (lf 12819095695)) (node (lf 97926681115943859833552900) (lf 1144030865799495764) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 8560081960708442816524) (lf 16443580645) (lf 16443580645)) (lf 3195197)) (node (node (lf 129204227498123) (lf 1135001674701570078) (lf 129204227498123) (lf 129204227498123)) (node (lf 59928551661581) (lf 950340894362599432) (lf 59928551661581) (lf 59928551661581)) (node (lf 909419) (lf 8707908141265799938108) (lf 909419) (lf 909419)) (lf 3252619))))) (node (node (node (node (node (lf 155655) (lf 3473785) (lf 155655) (lf 155655)) (node (lf 8633913990596238000266) (lf 900818892124389406) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886871693) (lf 950357387037261832) (lf 130305886871693) (lf 130305886871693)) (node (lf 909391) (lf 8560226103384309628990) (lf 909391) (lf 909391))) (node (node (lf 1006739467) (lf 13087719592) (lf 1006739467) (lf 1006739467)) (node (lf 102816619585683) (lf 139650191917182) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510330671253) (lf 936830091924209684) (lf 121510330671253) (lf 121510330671253)) (lf 8523849851)) (node (node (lf 12013707411) (lf 116561118781524) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 12886393012) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369933) (lf 1044951123972915250) (lf 8389369933) (lf 8389369933)) (lf 3326211)) (node (node (lf 15101075615) (lf 12886376476) (lf 15101075615) (lf 15101075615)) (node (lf 125908377247941) (lf 927847088837476410) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 7010501416418004992014) (lf 15906676901) (lf 15906676901)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812916909) (lf 7527109338470707314718) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929465358) (lf 1004396184787566604) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7315726417)) (node (node (lf 1206980094170578948) (lf 123158389948512) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 134702322458773) (lf 1008918477992099916) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777863) (lf 1062965521542905892) (lf 1777863) (lf 1777863)) (lf 9372081034555501134010)) (node (node (lf 116560313360530) (lf 1135019269370642508) (lf 116560313360530) (lf 116560313360530)) (node (lf 139100905971885) (lf 116561118920788) (lf 139100905971885) (lf 139100905971885)) (node (lf 2089183) (lf 1071979319612260414) (lf 2089183) (lf 2089183)) (lf 3358995)) (node (node (lf 99517413531813) (lf 105565598990364) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503777927) (lf 7822347331036307374138) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 8707709960891962720276) (lf 1908841) (lf 1908841)) (lf 3457357))) (node (node (node (lf 11074117765) (lf 109964249595932) (lf 11074117765) (lf 11074117765)) (node (lf 4228259879) (lf 7822338308443889827870) (lf 4228259879) (lf 4228259879)) (node (lf 6510223439) (lf 1071972719187050508) (lf 6510223439) (lf 6510223439)) (lf 2007157)) (node (node (lf 5301723143) (lf 139650057355331) (lf 5301723143) (lf 5301723143)) (node (lf 1107989974220161174) (lf 139650057732222) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123159866671304) (lf 1004399485335765034) (lf 123159866671304) (lf 123159866671304)) (lf 139104664527037)) (node (node (lf 172041) (lf 100066161573916) (lf 172041) (lf 172041)) (node (lf 140200686117023) (lf 1135030263480287328) (lf 140200686117023) (lf 140200686117023)) (node (lf 942147) (lf 1071984268823871592) (lf 942147) (lf 942147)) (lf 3408159)) (node (node (lf 127005875314855) (lf 954875276826345500) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147913) (lf 1135019269169315916) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 8560136020396645777450) (lf 15906726059) (lf 15906726059)) (lf 3539287))) (node (node (node (lf 11208351879) (lf 107214598815774) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567259275278) (lf 139649520828542) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 680003) (lf 1004407180038225934) (lf 680003) (lf 680003)) (lf 1135041812513849524)) (node (node (lf 1712271) (lf 900822184887869498) (lf 1712271) (lf 1712271)) (node (lf 94905178115550791936065562) (lf 112163072344140) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2056415) (lf 1004400585250062384) (lf 2056415) (lf 2056415)) (lf 17114833089)) (node (node (lf 10478164998020038606860) (lf 113260972589084) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581233) (lf 1008916279908368456) (lf 1581233) (lf 1581233)) (node (lf 8929278100447367282850) (lf 7674692286165279014920) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260715)) (node (node (lf 792726454291169416) (lf 954855490583167006) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13893214411) (lf 9371900864724097204300) (lf 13893214411) (lf 13893214411)) (node (lf 139104127590573) (lf 8781695110963702595632) (lf 139104127590573) (lf 139104127590573)) (lf 3342691)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 1135006072748081182) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 936823494854443016) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983758) (lf 8781695128555888640080) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9597722763) (lf 113262785265742) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 1008908582387449914) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406036) (lf 1071972719723921428) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523833403)) (node (node (lf 7748434236364146507923) (lf 123158187999299) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 173731159187514) (lf 139650192015486) (lf 173731159187514) (lf 173731159187514)) (node (lf 15101305037) (lf 950363987596787772) (lf 15101305037) (lf 15101305037)) (lf 3383707)) (node (node (lf 319523) (lf 123157382692892) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 1144019870951653434) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 8707709957593427836942) (lf 1892455) (lf 1892455)) (lf 3227973))) (node (node (node (lf 4630585349) (lf 107212987154460) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 9297996769550045495326) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532717199) (lf 1004400582834143244) (lf 131405532717199) (lf 131405532717199)) (lf 1657385143260479568)) (node (node (lf 11610988683) (lf 139649520484387) (lf 11610988683) (lf 11610988683)) (node (lf 1098977826827436180) (lf 1144027566325088334) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023635) (lf 1004396186532397094) (lf 2023635) (lf 2023635)) (lf 68727329366077)) (node (node (lf 1237015) (lf 1135020368882270286) (lf 1237015) (lf 1237015)) (node (lf 1135012671898681516) (lf 954873084245606472) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1585320401457348688) (lf 1062965523690389572) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3277077)) (node (node (lf 125906229469349) (lf 1135009369000722460) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453641) (lf 9298113878533520130106) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108474212521) (lf 8707800032884510294036) (lf 128108474212521) (lf 128108474212521)) (lf 3457359))) (node (node (node (lf 13221798021) (lf 116561319460892) (lf 13221798021) (lf 13221798021)) (node (lf 7449600049) (lf 9371900839435329765406) (lf 7449600049) (lf 7449600049)) (node (lf 6510223433) (lf 950340894765252622) (lf 6510223433) (lf 6510223433)) (lf 8389566549)) (node (node (lf 10671480967) (lf 109964250497096) (lf 10671480967) (lf 10671480967)) (node (lf 1531963) (lf 113261912883278) (lf 1531963) (lf 1531963)) (node (lf 1007699) (lf 1004407181917274154) (lf 1007699) (lf 1007699)) (lf 14093884496544902398014)) (node (node (lf 3959660571) (lf 918821190502694940) (lf 3959660571) (lf 3959660571)) (node (lf 140200551833759) (lf 918836590779400250) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990885) (lf 1099008065611399276) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 1035927981128999074) (lf 1008922871206674460) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107668906181) (lf 1135020368680943694) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846250155) (lf 8707800044979138199594) (lf 16846250155) (lf 16846250155)) (lf 3539291))) (node (node (node (lf 7305658333200028598407) (lf 105564056305694) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953460909) (lf 116560313516116) (lf 12953460909) (lf 12953460909)) (node (lf 1990867) (lf 1071972719321268238) (lf 1990867) (lf 1990867)) (lf 2023543)) (node (node (lf 1712269) (lf 1135009369000722467) (lf 1712269) (lf 1712269)) (node (lf 103916399648939) (lf 138551351410812) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728667) (lf 950367285326413872) (lf 1728667) (lf 1728667)) (lf 17047716032)) (node (node (lf 10551960982613777399822) (lf 12081004572) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 1144026467752984652) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 7674728314962298044424) (lf 7852630117) (lf 7852630117)) (lf 3195187)) (node (node (lf 1044931881915957384) (lf 98967590518814) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 13893197963) (lf 9298167932724164952142) (lf 13893197963) (lf 13893197963)) (node (lf 1135037413930598572) (lf 8560145037491505184828) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (node (lf 130303739125925) (lf 918834390145531934) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707800064226900869260) (lf 1062965519663857672) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139654017630414)) (node (node (lf 11476787339) (lf 12886310947) (lf 11476787339) (lf 11476787339)) (node (lf 103915996995733) (lf 112163072311372) (lf 103915996995733) (lf 103915996995733)) (node (lf 679959) (lf 950352990869733412) (lf 679959) (lf 679959)) (lf 16980599027)) (node (node (lf 1946329093) (lf 139650862964862) (lf 1946329093) (lf 1946329093)) (node (lf 106115557187757) (lf 927843789899939898) (lf 106115557187757) (lf 106115557187757)) (node (lf 16980353229) (lf 1062952873400885308) (lf 16980353229) (lf 16980353229)) (lf 3293449)) (node (node (lf 1368227) (lf 12886392860) (lf 1368227) (lf 1368227)) (node (lf 5302198343) (lf 8265042167208377647162) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 8707800029585975410702) (lf 16577798375) (lf 16577798375)) (lf 3342663))) (node (node (node (lf 2483200005) (lf 13087703068) (lf 2483200005) (lf 2483200005)) (node (lf 8707655931444491223180) (lf 927847086958428190) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125265038) (lf 1004407179904008204) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1657384043480219696)) (node (node (lf 13758472325) (lf 109964250480712) (lf 13758472325) (lf 13758472325)) (node (lf 105015642841239) (lf 1144037461929738336) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826967) (lf 950363986120392742) (lf 1826967) (lf 1826967)) (lf 14020088513050138345532)) (node (node (lf 10671546515) (lf 1135023667417153620) (lf 10671546515) (lf 10671546515)) (node (lf 69823216705567) (lf 1008918478797406284) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843421) (lf 1062965524495695952) (lf 1843421) (lf 1843421)) (lf 3522841)) (node (node (lf 6641602578041397330052) (lf 113262583201820) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874249) (lf 918844288031883336) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541313192) (lf 8560136018197622521894) (lf 128108541313192) (lf 128108541313192)) (lf 3391829))) (node (node (node (lf 2617319431) (lf 138551552344092) (lf 2617319431) (lf 2617319431)) (node (lf 7449436199) (lf 12081004712) (lf 7449436199) (lf 7449436199)) (node (lf 123709085573321) (lf 1004393985898496014) (lf 123709085573321) (lf 123709085573321)) (lf 139104664576181)) (node (node (lf 9597722761) (lf 138550679928867) (lf 9597722761) (lf 9597722761)) (node (lf 33539064487979) (lf 139650191949950) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007643) (lf 1044951123436044330) (lf 1007643) (lf 1007643)) (lf 17114816759)) (node (node (lf 12550660251) (lf 1144001175226662940) (lf 12550660251) (lf 12550660251)) (node (lf 1144019871287656606) (lf 109964049170504) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990887) (lf 7674512142180183867400) (lf 1990887) (lf 1990887)) (lf 3260709)) (node (node (lf 92919941079177) (lf 1144037459110920220) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 1144030866470584404) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8389501029) (lf 7674692308155511570480) (lf 8389501029) (lf 8389501029)) (lf 3440993))) (node (node (node (lf 13490004103) (lf 927848736225869854) (lf 13490004103) (lf 13490004103)) (node (lf 1378164162030886946) (lf 102266796572730) (lf 1378164162030886946) (lf 1378164162030886946)) (node (lf 12544308438262509879364) (lf 950350790772703252) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17114783975)) (node (node (lf 14027202697) (lf 1144016568389681187) (lf 14027202697) (lf 14027202697)) (node (lf 105015911211163) (lf 1144026467081896012) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956932425629850) (lf 1062972119417978928) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162371)) (node (node (lf 10671579279) (lf 109962706092060) (lf 10671579279) (lf 10671579279)) (node (lf 46734412161093) (lf 1144027567264612430) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 9002947931467330224136) (lf 7852564517) (lf 7852564517)) (lf 3359035)) (node (node (lf 10994736881380117200906) (lf 918828892587393054) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928551710733) (lf 950336496316022792) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413527748780) (lf 8560226102284798001212) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 103915728511141) (lf 1135007172259708958) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 1004384090159480844) (lf 1695823) (lf 1695823)) (lf 7449976881)) (node (node (lf 7453250302387237781643) (lf 112161730093132) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573461) (lf 138551351378044) (lf 134702322573461) (lf 134702322573461)) (node (lf 974871) (lf 950362886474530852) (lf 974871) (lf 974871)) (lf 17114816747)) (node (node (lf 117110136283283) (lf 1144024269602144328) (lf 117110136283283) (lf 117110136283283)) (node (lf 139100906021037) (lf 1144016572014116922) (lf 139100906021037) (lf 139100906021037)) (node (lf 1040479) (lf 1098994320172548156) (lf 1040479) (lf 1040479)) (lf 3244301)) (node (node (lf 160531180961796) (lf 116560447045660) (lf 160531180961796) (lf 160531180961796)) (node (lf 15503794375) (lf 7822338323837052616762) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 7674584206371291693076) (lf 16040911015) (lf 16040911015)) (lf 3457353))) (node (node (node (lf 10000343173) (lf 12885188636) (lf 10000343173) (lf 10000343173)) (node (lf 3288686631) (lf 1144019869072605214) (lf 3288686631) (lf 3288686631)) (node (lf 53331750412365) (lf 1044951121422778380) (lf 53331750412365) (lf 53331750412365)) (lf 16846332147)) (node (node (lf 1171471) (lf 123158390014048) (lf 1171471) (lf 1171471)) (node (lf 105015642742935) (lf 112162267037772) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002143725928598) (lf 1062965521677123622) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16980549869)) (node (node (lf 12282159239) (lf 1144037463741677664) (lf 12282159239) (lf 12282159239)) (node (lf 106115691405471) (lf 1135020367875637326) (lf 106115691405471) (lf 106115691405471)) (node (lf 942183) (lf 1071979320820219984) (lf 942183) (lf 942183)) (lf 3473693)) (node (node (lf 8412526040113556504708) (lf 139650862661660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101532530700077023240) (lf 1135017070146060360) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449960491) (lf 8781587019075087368230) (lf 7449960491) (lf 7449960491)) (lf 3539285))) (node (node (node (lf 10134560903) (lf 98966649987102) (lf 10134560903) (lf 10134560903)) (node (lf 4228177935) (lf 112161730134092) (lf 4228177935) (lf 4228177935)) (node (lf 14027432137) (lf 1004399483456716814) (lf 14027432137) (lf 14027432137)) (lf 139104664330421)) (node (node (lf 1171593) (lf 139650191573059) (lf 1171593) (lf 1171593)) (node (lf 67624059232299) (lf 1008908582655885370) (lf 67624059232299) (lf 67624059232299)) (node (lf 1810635) (lf 1071972721200316458) (lf 1810635) (lf 1810635)) (lf 17114783935)) (node (node (lf 33537050976269) (lf 102265856147484) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581247) (lf 123158188703840) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 7674638242969750470664) (lf 1925315) (lf 1925315)) (lf 3211559)) (node (node (lf 128104447402121) (lf 837761900271321118) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443753096) (lf 9298167929425630068808) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104127639757) (lf 8560226095687728234544) (lf 139104127639757) (lf 139104127639757)) (lf 3539297))) (node (node (node (lf 110512261111941) (lf 1134996726899245086) (lf 110512261111941) (lf 110512261111941)) (node (lf 100617462112403) (lf 113261912850510) (lf 100617462112403) (lf 100617462112403)) (node (lf 121510599237781) (lf 950357387842568212) (lf 121510599237781) (lf 121510599237781)) (lf 974965)) (node (node (lf 3422724115) (lf 109964250579016) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029098) (lf 1135030262943416416) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321693) (lf 950362887414054962) (lf 6510321693) (lf 6510321693)) (lf 3227907)) (node (node (lf 105014031999119) (lf 138550008840220) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111747322053) (lf 1135030263614505056) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 8781442889593360089100) (lf 15638241477) (lf 15638241477)) (lf 3244349)) (node (node (lf 129205167022219) (lf 1144008873956327454) (lf 129205167022219) (lf 129205167022219)) (node (lf 59929625468941) (lf 950350789967396872) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449927759) (lf 8781695117560772362300) (lf 7449927759) (lf 7449927759)) (lf 3375481))))) (node (node (node (node (node (lf 155659) (lf 3506553) (lf 155659) (lf 155659)) (node (lf 1053944578863022218) (lf 918833290633904158) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306155323589) (lf 950362884595482632) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735119) (lf 8707800055974254477374) (lf 8523735119) (lf 8523735119))) (node (node (lf 2885787659) (lf 12886278307) (lf 2885787659) (lf 2885787659)) (node (lf 133603213631667) (lf 105565599891514) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470204565) (lf 950373880517230612) (lf 134704470204565) (lf 134704470204565)) (lf 8389615675)) (node (node (lf 10403111059) (lf 116561320345684) (lf 10403111059) (lf 10403111059)) (node (lf 1548349) (lf 109963378065480) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 1062965522482430002) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 1843393) (lf 109963242962972) (lf 1843393) (lf 1843393)) (node (lf 117111747289221) (lf 954868686601748538) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 8560054940210190172174) (lf 16443547845) (lf 16443547845)) (lf 3547567))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 7600896314765679738910) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929432590) (lf 950356287794053132) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7315726385)) (node (node (lf 1207006482449645572) (lf 138550008840227) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 846776247694688404) (lf 1135019267558703180) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2023641) (lf 1071972720797663268) (lf 2023641) (lf 2023641)) (lf 2072701)) (node (node (lf 954862087049461892) (lf 1144026463994478627) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1135012671898730676) (lf 123158188687456) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1826975) (lf 1098994320306765886) (lf 1826975) (lf 1826975)) (lf 3391763)) (node (node (lf 95119098552453) (lf 900822184887795740) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486430125394151096454) (lf 8265069188806141919290) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 860263) (lf 8781505944386189901844) (lf 860263) (lf 860263)) (lf 3359055))) (node (node (node (lf 13221601413) (lf 112163272884252) (lf 13221601413) (lf 13221601413)) (node (lf 3288653839) (lf 9298077834343338311710) (lf 3288653839) (lf 3288653839)) (node (lf 53331750395977) (lf 1071979316256817164) (lf 53331750395977) (lf 53331750395977)) (lf 8389566579)) (node (node (lf 5301854223) (lf 139651064430718) (lf 5301854223) (lf 5301854223)) (node (lf 1107986125593821334) (lf 102266796605498) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761931) (lf 950357389318963242) (lf 761931) (lf 761931)) (lf 9335178535360133824700)) (node (node (lf 153933104447496) (lf 837756396002066460) (lf 153933104447496) (lf 153933104447496)) (node (lf 105015911309471) (lf 1144037462735044704) (lf 105015911309471) (lf 105015911309471)) (node (lf 106994141370981130044981282) (lf 1099005866588143720) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440927)) (node (node (lf 127004935774343) (lf 1135019264605519900) (lf 127004935774343) (lf 127004935774343)) (node (lf 119311039013061) (lf 1144026468424073292) (lf 119311039013061) (lf 119311039013061)) (node (lf 16846282987) (lf 8707709972986590625834) (lf 16846282987) (lf 16846282987)) (lf 3359067))) (node (node (node (lf 13355835527) (lf 837756396002107422) (lf 13355835527) (lf 13355835527)) (node (lf 1450033) (lf 12215287976) (lf 1450033) (lf 1450033)) (node (lf 679955) (lf 1004417075643023374) (lf 679955) (lf 679955)) (lf 1103514964915290292)) (node (node (lf 1155209) (lf 918841538850160698) (lf 1155209) (lf 1155209)) (node (lf 94905178124557991190806554) (lf 113262583971918) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826971) (lf 950362887279837232) (lf 1826971) (lf 1826971)) (lf 17114603713)) (node (node (lf 1302559) (lf 116559507521564) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 954875283403079756) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 8707709954294892953608) (lf 1876069) (lf 1876069)) (lf 3326251)) (node (node (lf 1044931881915957412) (lf 1008898686111711262) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15772262603) (lf 9298167931624653324364) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 9003056039848619868208) (lf 130307497500845) (lf 130307497500845)) (lf 3178861)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 130304007577771) (lf 1144013272002838558) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960629901) (lf 950373879711924232) (lf 130306960629901) (lf 130306960629901)) (node (lf 139654017663206) (lf 8781713142954398154832) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10403029131) (lf 116561320149076) (lf 10403029131) (lf 10403029131)) (node (lf 8929061900174174208146) (lf 1135009371954053178) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9002984002601856041108) (lf 1098994317488193556) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8255332411)) (node (node (lf 1220629) (lf 123158390112352) (lf 1220629) (lf 1220629)) (node (lf 1423205656064114716) (lf 105565599989818) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16980386013) (lf 950367286131720252) (lf 16980386013) (lf 16980386013)) (lf 3178761)) (node (node (lf 352291) (lf 138550545711132) (lf 352291) (lf 352291)) (node (lf 8412670170696942895236) (lf 7527172404258653405242) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 8560145012202737745934) (lf 7047274535) (lf 7047274535)) (lf 3260741))) (node (node (node (lf 1409392645) (lf 11544059932) (lf 1409392645) (lf 1409392645)) (node (lf 130304812884109) (lf 9371783745845017919518) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092566125297862) (lf 950362884863918092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1657385143260479536)) (node (node (lf 13758472331) (lf 139651064365182) (lf 13758472331) (lf 13758472331)) (node (lf 9002857884217955877012) (lf 1008922876038611028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728663) (lf 1004399485067329574) (lf 1728663) (lf 1728663)) (lf 14020088513050675347548)) (node (node (lf 188435) (lf 1144027568137027662) (lf 188435) (lf 188435)) (node (lf 1564735) (lf 1008916279774150728) (lf 1564735) (lf 1564735)) (node (lf 193520556818524) (lf 1071972722945146948) (lf 193520556818524) (lf 193520556818524)) (lf 3375385)) (node (node (lf 99517413499013) (lf 1144016568389681180) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 9371900854828492554298) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541542600) (lf 8781587009179482718228) (lf 128108541542600) (lf 128108541542600)) (lf 3490127))) (node (node (node (lf 7231862348606289805445) (lf 123156241842204) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449485327) (lf 9298167906335885885470) (lf 7449485327) (lf 7449485327)) (node (lf 114912858317001) (lf 950349690858405902) (lf 114912858317001) (lf 114912858317001)) (lf 7852564565)) (node (node (lf 13892706439) (lf 113262785380430) (lf 13892706439) (lf 13892706439)) (node (lf 34638710399027) (lf 116560447766612) (lf 34638710399027) (lf 34638710399027)) (node (lf 679963) (lf 950367284923760682) (lf 679963) (lf 679963)) (lf 14093884496544365527102)) (node (node (lf 3959676955) (lf 954849988058529820) (lf 3959676955) (lf 3959676955)) (node (lf 864796144299327646) (lf 1008908583326974010) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1876163) (lf 1099009165123027054) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 1035920284480454790) (lf 1135023662652096540) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595131529) (lf 1144027567935701070) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 8781587021274110623786) (lf 15772246187) (lf 15772246187)) (lf 3318163))) (node (node (node (lf 1122313) (lf 107215269904414) (lf 1122313) (lf 1122313)) (node (lf 12953460905) (lf 123157383282784) (lf 12953460905) (lf 12953460905)) (node (lf 1728659) (lf 1071979316391034894) (lf 1728659) (lf 1728659)) (lf 1040503)) (node (node (lf 14027202701) (lf 1135009371618508858) (lf 14027202701) (lf 14027202701)) (node (lf 105015911276715) (lf 139650863038590) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056395) (lf 950373882396278832) (lf 2056395) (lf 2056395)) (lf 139654889996480)) (node (node (lf 10551960982613777367054) (lf 12215222300) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630403) (lf 954876382914707534) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 8560226073697495678984) (lf 7315693637) (lf 7315693637)) (lf 3227955)) (node (node (lf 1044931881915941000) (lf 100067102146590) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8634004080183119200394) (lf 9371954909019137376334) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1067481769849749676) (lf 8707718990081450033212) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 103915460059277) (lf 927841589400289310) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898132620) (lf 1098994316682887176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1144045712696983758)) (node (node (lf 13624270987) (lf 12886311075) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460787) (lf 113262583939150) (lf 134702859460787) (lf 134702859460787)) (node (lf 778263) (lf 1004396186398179364) (lf 778263) (lf 778263)) (lf 16980599019)) (node (node (lf 5704491029) (lf 139651064529022) (lf 5704491029) (lf 5704491029)) (node (lf 139101174472891) (lf 954865387664212026) (lf 139101174472891) (lf 139101174472891)) (node (lf 1135030266232471756) (lf 1062965523153518652) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3326217)) (node (node (lf 1400995) (lf 109963377180700) (lf 1400995) (lf 1400995)) (node (lf 6912860231) (lf 9298059835337991585850) (lf 6912860231) (lf 6912860231)) (node (lf 15638257863) (lf 8781587005880947834894) (lf 15638257863) (lf 15638257863)) (lf 3375433))) (node (node (node (lf 4630683653) (lf 12215148572) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486540) (lf 954868684722700318) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092016033906830) (lf 950367282910494732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1990771)) (node (node (lf 13758734477) (lf 112163273736268) (lf 13758734477) (lf 13758734477)) (node (lf 135802505322675) (lf 12215287980) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023623) (lf 1004407181648838694) (lf 2023623) (lf 2023623)) (lf 14020088509751603462204)) (node (node (lf 12282159251) (lf 1144030866671910996) (lf 12282159251) (lf 12282159251)) (node (lf 8523341855) (lf 1135019268364009548) (lf 8523341855) (lf 8523341855)) (node (lf 1843417) (lf 1062972121565462608) (lf 1843417) (lf 1843417)) (lf 3375389)) (node (node (lf 8412526040113757855906) (lf 116561118134300) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12101532530700077023300) (lf 927851487286640712) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 128108407095464) (lf 8707709970787567370278) (lf 128108407095464) (lf 128108407095464)) (lf 3424597))) (node (node (node (lf 4764803079) (lf 139648916504604) (lf 4764803079) (lf 4764803079)) (node (lf 4228210703) (lf 12215222440) (lf 4228210703) (lf 4228210703)) (node (lf 14027448521) (lf 950352989393338382) (lf 14027448521) (lf 14027448521)) (lf 134706483601589)) (node (node (lf 1171597) (lf 138550679928899) (lf 1171597) (lf 1171597)) (node (lf 33539064487963) (lf 105565599924282) (lf 33539064487963) (lf 33539064487963)) (node (lf 104576584825608356753915930) (lf 1044957720505810986) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114816751)) (node (node (lf 12550627475) (lf 11544100892) (lf 12550627475) (lf 12550627475)) (node (lf 12953575613) (lf 112163072426060) (lf 12953575613) (lf 12953575613)) (node (lf 1892547) (lf 7674584199774221926408) (lf 1892547) (lf 1892547)) (lf 3309861)) (node (node (lf 128104447402149) (lf 94569275572254) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560226109437932765320) (lf 7600977402648716738632) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693645) (lf 8560136023695180660784) (lf 7315693645) (lf 7315693645)) (lf 3473761))) (node (node (node (lf 110512261111943) (lf 954870333990141982) (lf 110512261111943) (lf 110512261111943)) (node (lf 1378164161560985618) (lf 12886393000) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 12544200348022960848916) (lf 950352989795991572) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 17114783927)) (node (node (lf 1712305) (lf 1144016568389754938) (lf 1712305) (lf 1712305)) (node (lf 138001528610987) (lf 954876382243618894) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321749) (lf 1071972721602969648) (lf 6510321749) (lf 6510321749)) (lf 3187075)) (node (node (lf 12819095707) (lf 112161729380380) (lf 12819095707) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 1008922876978135124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 7674584201973245181964) (lf 6778560549) (lf 6778560549)) (lf 3391803)) (node (node (lf 102815948431499) (lf 954857689606422558) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535388872717) (lf 1004379691844468744) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 8707800054874742849596) (lf 1957999) (lf 1957999)) (lf 3506545)))) (node (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 1144014371514466334) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028197556239) (lf 1004392886252634124) (lf 61028197556239) (lf 61028197556239)) (lf 7449944145)) (node (node (lf 1155085) (lf 112163273670732) (lf 1155085) (lf 1155085)) (node (lf 103915996881045) (lf 139650863005822) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422855913029654) (lf 950363985986175012) (lf 12618104422855913029654) (lf 12618104422855913029654)) (lf 17114816699)) (node (node (lf 117110136283269) (lf 954875282128011340) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115557138605) (lf 109964049154120) (lf 106115557138605) (lf 106115557138605)) (node (lf 778271) (lf 950373883335802942) (lf 778271) (lf 778271)) (lf 3260685)) (node (node (lf 160535408844834) (lf 123157516910620) (lf 160535408844834) (lf 160535408844834)) (node (lf 13490512007) (lf 8265060181606887161914) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 8560081965106489327636) (lf 16577781927) (lf 16577781927)) (lf 3490121))) (node (node (node (lf 11074084997) (lf 12886237212) (lf 11074084997) (lf 11074084997)) (node (lf 4228259883) (lf 7600959365160463040542) (lf 4228259883) (lf 4228259883)) (node (lf 5436465229) (lf 1044957718492545036) (lf 5436465229) (lf 5436465229)) (lf 16443662515)) (node (node (lf 2080497675) (lf 138550545711139) (lf 2080497675) (lf 2080497675)) (node (lf 135802505322663) (lf 116560313548884) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 1071972720931880998) (lf 15101272277) (lf 15101272277)) (lf 16980549821)) (node (node (lf 819742003734659206) (lf 92369580179484) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117051) (lf 1008922876843917396) (lf 140200686117051) (lf 140200686117051)) (node (lf 843811) (lf 1098994321514725456) (lf 843811) (lf 843811)) (lf 3490077)) (node (node (lf 1368103) (lf 1008916274136809500) (lf 1368103) (lf 1368103)) (node (lf 12101532530700077006856) (lf 1144024269400817736) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040960235) (lf 8560081977201117233194) (lf 16040960235) (lf 16040960235)) (lf 3359063))) (node (node (node (lf 11208302727) (lf 98966650249246) (lf 11208302727) (lf 11208302727)) (node (lf 7449600039) (lf 116559776645204) (lf 7449600039) (lf 7449600039)) (node (lf 15101206733) (lf 950357387439915022) (lf 15101206733) (lf 15101206733)) (lf 134705544077493)) (node (node (lf 11879440521) (lf 105565599850554) (lf 11879440521) (lf 11879440521)) (node (lf 34638576115755) (lf 1135009372222488634) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056413) (lf 1071979318270083114) (lf 2056413) (lf 2056413)) (lf 17114718399)) (node (node (lf 51131384569869) (lf 12886278172) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953559217) (lf 138551351492732) (lf 12953559217) (lf 12953559217)) (node (lf 1925283) (lf 8560081958509419560968) (lf 1925283) (lf 1925283)) (lf 3227943)) (node (node (lf 97318121808009) (lf 105564391850014) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663051) (lf 8265069198701746569292) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 8707800048277673082928) (lf 139104127639725) (lf 139104127639725)) (lf 3162467))) (node (node (node (lf 13490266249) (lf 1135014319085289502) (lf 13490266249) (lf 13490266249)) (node (lf 133602945179827) (lf 116560447733844) (lf 133602945179827) (lf 133602945179827)) (node (lf 134704738771141) (lf 950362885400789012) (lf 134704738771141) (lf 134704738771141)) (lf 958569)) (node (node (lf 82814444134824463330082835) (lf 112163072270412) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9224227824150620029082) (lf 1144037462198173792) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241820749) (lf 950363986925699122) (lf 6241820749) (lf 6241820749)) (lf 3252619)) (node (node (lf 8191210140077751713934) (lf 139649520484380) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 1144037462869262432) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 8707709956493916209164) (lf 15638241445) (lf 15638241445)) (lf 3277117)) (node (node (lf 837764100167843978) (lf 100067639017502) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100344827939109294114947140) (lf 950352988990685192) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909415) (lf 9003056046445689634876) (lf 909415) (lf 909415)) (lf 3408249))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 954862087652933662) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 950363984107126792) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485263) (lf 8781587032269226901566) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5033271307) (lf 13087801512) (lf 5033271307) (lf 5033271307)) (node (lf 133603213598867) (lf 918836589839876154) (lf 133603213598867) (lf 133603213598867)) (node (lf 9003002018649834406084) (lf 1044951121959649300) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523833459)) (node (node (lf 12013723795) (lf 123158187999267) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860061) (lf 123157517598816) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389369885) (lf 1071972721737187378) (lf 8389369885) (lf 8389369885)) (lf 3514795)) (node (node (lf 15033958558) (lf 112162266251292) (lf 15033958558) (lf 15033958558)) (node (lf 8412670172896167502018) (lf 1008911882130292794) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 7010609502809062080526) (lf 16443547813) (lf 16443547813)) (lf 3178821))) (node (node (node (lf 872488965) (lf 86863767650332) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 7822257243650597011486) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644899552838074382) (lf 1004399483322499084) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7315529777)) (node (node (lf 9887797112474035109892) (lf 138550009159804) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1098981675319574692) (lf 1144026466813460556) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1777815) (lf 1071979317867429924) (lf 1777815) (lf 1777815)) (lf 68727732084797)) (node (node (lf 954862087049461892) (lf 954876383787122766) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1135012671898730668) (lf 138551351476348) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1843297) (lf 950373883738456132) (lf 1843297) (lf 1843297)) (lf 3424531)) (node (node (lf 125905692598437) (lf 954865381221548060) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 9298086856935755857978) (lf 1646665) (lf 1646665)) (node (lf 860233) (lf 9002866873271107174420) (lf 860233) (lf 860233)) (lf 3408207))) (node (node (node (lf 11074183301) (lf 113262784528412) (lf 11074183301) (lf 11074183301)) (node (lf 7449485351) (lf 8265096195010743402526) (lf 7449485351) (lf 7449485351)) (node (lf 5436448841) (lf 1098994316951322636) (lf 5436448841) (lf 5436448841)) (lf 7852679253)) (node (node (lf 10671480971) (lf 12886392995) (lf 10671480971) (lf 10671480971)) (node (lf 1107989974220062870) (lf 12886393004) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1007709) (lf 950362886877184042) (lf 1007709) (lf 1007709)) (lf 2089087)) (node (node (lf 1269787) (lf 105563719712796) (lf 1269787) (lf 1269787)) (node (lf 140200551866551) (lf 105565600006202) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892581) (lf 1071986467847127148) (lf 1892581) (lf 1892581)) (lf 3473695)) (node (node (lf 127005875298439) (lf 1144026463994478620) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107132035269) (lf 954876383585796174) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 8560145027595900534826) (lf 16040943819) (lf 16040943819)) (lf 3391835))) (node (node (node (lf 11208417415) (lf 837759151492251678) (lf 11208417415) (lf 11208417415)) (node (lf 106114751766697) (lf 12886376616) (lf 106114751766697) (lf 106114751766697)) (node (lf 1745107) (lf 1044951121556996110) (lf 1745107) (lf 1745107)) (lf 9298262528114529304756)) (node (node (lf 11879424137) (lf 927848738104918074) (lf 11879424137) (lf 11879424137)) (node (lf 105016045559987) (lf 116561118855252) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728715) (lf 1004406082808283184) (lf 1728715) (lf 1728715)) (lf 16980385985)) (node (node (lf 10551960965571011592206) (lf 123156577386524) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 581699) (lf 1008918478931624012) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 7674701293364533772296) (lf 7047258181) (lf 7047258181)) (lf 3522863)) (node (node (lf 8560081976655523119240) (lf 1134999475678314526) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13758980235) (lf 9371954907919625748556) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 8781713125362212110384) (lf 139104127393965) (lf 139104127393965)) (lf 3244397)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 103915460059301) (lf 837769596852715550) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132676) (lf 936823495659749384) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407344877774) (lf 9003083079038570184784) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 11476770955) (lf 138551552704636) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273685835922) (lf 1144016571208810554) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002017000365523092) (lf 950350791846445092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8255266875)) (node (node (lf 1946329107) (lf 138551351337084) (lf 1946329107) (lf 1946329107)) (node (lf 173731159187484) (lf 900822192135667770) (lf 173731159187484) (lf 173731159187484)) (node (lf 14832804045) (lf 950373883201585212) (lf 14832804045) (lf 14832804045)) (lf 3211529)) (node (node (lf 417827) (lf 139650057355292) (lf 417827) (lf 417827)) (node (lf 8412670172895966150788) (lf 7600959380553625829434) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 8707718964792682594318) (lf 7449927719) (lf 7449927719)) (lf 3293509))) (node (node (node (lf 2483134469) (lf 12079882268) (lf 2483134469) (lf 2483134469)) (node (lf 6936768500368374268044) (lf 900825489194156062) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8191291231262545068174) (lf 1004406080392364044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1657385143260282928)) (node (node (lf 112711552835723) (lf 12886376611) (lf 112711552835723) (lf 112711552835723)) (node (lf 1098981675319459988) (lf 1144030864859971668) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827015) (lf 950357389050527782) (lf 1827015) (lf 1827015)) (lf 14020088513050675347516)) (node (node (lf 253975) (lf 1008922875703066708) (lf 253975) (lf 253975)) (node (lf 4228341791) (lf 1135017069340753992) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401457348688) (lf 1098994320709419076) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408153)) (node (node (lf 125906229502117) (lf 109964048269340) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 9298167921729048674362) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542568) (lf 9003074038853966594068) (lf 128108541542568) (lf 128108541542568)) (lf 3539279))) (node (node (node (lf 1105927) (lf 123158389325852) (lf 1105927) (lf 1105927)) (node (lf 4228210727) (lf 9371954882630858309662) (lf 4228210727) (lf 4228210727)) (node (lf 123709085573325) (lf 1004392886386851854) (lf 123709085573325) (lf 123709085573325)) (lf 13724936101522781798484)) (node (node (lf 13892837519) (lf 116561320263764) (lf 13892837519) (lf 13892837519)) (node (lf 34638710399019) (lf 123157517533280) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007691) (lf 950373881993625642) (lf 1007691) (lf 1007691)) (lf 14093884494345342271550)) (node (node (lf 10671579283) (lf 1008893184392282140) (lf 10671579283) (lf 10671579283)) (node (lf 1144019871287689398) (lf 1135009372893577274) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1876131) (lf 7674476113383164837896) (lf 1876131) (lf 1876131)) (lf 3195173)) (node (node (lf 1035927981061849222) (lf 1144030862041055260) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035209) (lf 1008922877649223764) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 8781695107665167712298) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375457))) (node (node (node (lf 1188989884648439812) (lf 900827138461597726) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1466419) (lf 138550546071676) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1098994317085540366) (lf 1744981) (lf 1744981)) (lf 17114783987)) (node (node (lf 1450121) (lf 1135009369000796218) (lf 1450121) (lf 1450121)) (node (lf 105015911276699) (lf 927853684967718988) (lf 105015911276699) (lf 105015911276699)) (node (lf 1663131) (lf 1004417077924724784) (lf 1663131) (lf 1663131)) (lf 17047486656)) (node (node (lf 86441664369572064459407374) (lf 102266124582940) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663171) (lf 1008919578443251790) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 8707800026287440527368) (lf 7315693605) (lf 7315693605)) (lf 3277107)) (node (node (lf 1400875) (lf 837764099294576670) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 9298167936022699835476) (lf 1679437) (lf 1679437)) (node (lf 1135037413930401964) (lf 8781505966376422457404) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3408241)))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (node (lf 130304812884139) (lf 954863187164561438) (lf 130304812884139) (lf 130304812884139)) (node (lf 8707854107422429315212) (lf 1004380791624548364) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449976937)) (node (node (lf 11476885643) (lf 12886310979) (lf 11476885643) (lf 11476885643)) (node (lf 99517816152213) (lf 116561118822484) (lf 99517816152213) (lf 99517816152213)) (node (lf 974919) (lf 1004399484933111844) (lf 974919) (lf 974919)) (lf 16980598971)) (node (node (lf 5704425477) (lf 1008916280780783688) (lf 5704425477) (lf 5704425477)) (node (lf 103916399665325) (lf 1008908583192756282) (lf 103916399665325) (lf 103916399665325)) (node (lf 794719) (lf 1062972120223285308) (lf 794719) (lf 794719)) (lf 3178765)) (node (node (lf 1466531) (lf 112162400469020) (lf 1466531) (lf 1466531)) (node (lf 98531217785703672605851654) (lf 9371846811632964010042) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 9002947934765865107470) (lf 15638257831) (lf 15638257831)) (lf 3408201))) (node (node (node (lf 4630814725) (lf 13087719452) (lf 4630814725) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 1008911880251244574) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 950373879980359692) (lf 1712209) (lf 1712209)) (lf 7852679219)) (node (node (lf 112711552835717) (lf 113262785364046) (lf 112711552835717) (lf 112711552835717)) (node (lf 100617327796375) (lf 12886376620) (lf 100617327796375) (lf 100617327796375)) (node (lf 1630359) (lf 950373881725190182) (lf 1630359) (lf 1630359)) (lf 16980599029)) (node (node (lf 10671546503) (lf 1135030264486920288) (lf 10671546503) (lf 10671546503)) (node (lf 1432213954964701214) (lf 954876382780489806) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1843409) (lf 1071971067906121808) (lf 1843409) (lf 1843409)) (lf 3391773)) (node (node (lf 8412490009117514285188) (lf 123158187999260) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12101424440460528091144) (lf 954873085050912840) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1925227) (lf 8560226090190170095654) (lf 1925227) (lf 1925227)) (lf 3473749))) (node (node (node (lf 2617368583) (lf 139651063988252) (lf 2617368583) (lf 2617368583)) (node (lf 7449600043) (lf 102266125484090) (lf 7449600043) (lf 7449600043)) (node (lf 15101206735) (lf 1004396184921784334) (lf 15101206735) (lf 15101206735)) (lf 139104664461525)) (node (node (lf 11879440525) (lf 138551552819324) (lf 11879440525) (lf 11879440525)) (node (lf 67624059232307) (lf 900822191598796858) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827037) (lf 1062965521945559082) (lf 1827037) (lf 1827037)) (lf 17114816703)) (node (node (lf 12550627467) (lf 12080971804) (lf 12550627467) (lf 12550627467)) (node (lf 12953575613) (lf 113262584053838) (lf 12953575613) (lf 12953575613)) (node (lf 1892515) (lf 7674593206973476683784) (lf 1892515) (lf 1892515)) (lf 3326245)) (node (node (lf 97318121824393) (lf 98967322083358) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262138234951729288) (lf 8265060189303468556360) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8389501005) (lf 8707709976285125509168) (lf 8389501005) (lf 8389501005)) (lf 3490145))) (node (node (node (lf 11342520453) (lf 1008895937332641822) (lf 11342520453) (lf 11342520453)) (node (lf 11289920815357025861650) (lf 109963377967176) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12544308438262509879316) (lf 950356288330924052) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16577781943)) (node (node (lf 936845489046913160) (lf 1144021520219095098) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 102816351084699) (lf 1008922876307046484) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321741) (lf 1071979318672736304) (lf 6510321741) (lf 6510321741)) (lf 3195139)) (node (node (lf 10671546511) (lf 116559775957020) (lf 10671546511) (lf 10671546511)) (node (lf 97926681115941660810297348) (lf 1135023666544738388) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 6494019602851450667020) (lf 15906709733) (lf 15906709733)) (lf 3178813)) (node (node (lf 129205167038635) (lf 1008900885134966814) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928820162573) (lf 950337595827666952) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735147) (lf 8781587031169715273788) (lf 8523735147) (lf 8523735147)) (lf 3277173)))) (node (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 864793393640194078) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929465414) (lf 1004393985764278284) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7449944113)) (node (node (lf 42333143932939) (lf 113262785298510) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702859460773) (lf 1008916278968844360) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777875) (lf 950373881590972452) (lf 1777875) (lf 1777875)) (lf 16846315707)) (node (node (lf 98966046916740) (lf 954875284275494988) (lf 98966046916740) (lf 98966046916740)) (node (lf 139101174472885) (lf 112163072409676) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843423) (lf 1062965523287736382) (lf 1843423) (lf 1843423)) (lf 3293453)) (node (node (lf 1315106069256880132) (lf 138550679928860) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15503843527) (lf 9298077849736501100602) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 8781442893991406600212) (lf 15503777959) (lf 15503777959)) (lf 3342667))) (node (node (node (lf 13221568645) (lf 12885450780) (lf 13221568645) (lf 13221568645)) (node (lf 3288686607) (lf 7822320294045380313118) (lf 3288686607) (lf 3288686607)) (node (lf 53331750412361) (lf 1062965519932293132) (lf 53331750412361) (lf 53331750412361)) (lf 16577880243)) (node (node (lf 5301723147) (lf 138551552802940) (lf 5301723147) (lf 5301723147)) (node (lf 855784546461073558) (lf 123157383315552) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564368585) (lf 1098994318696153126) (lf 14564368585) (lf 14564368585)) (lf 16980484317)) (node (node (lf 188437) (lf 94568603435036) (lf 188437) (lf 188437)) (node (lf 106115691372703) (lf 1135023666410520660) (lf 106115691372703) (lf 106115691372703)) (node (lf 942187) (lf 1062977069569114216) (lf 942187) (lf 942187)) (lf 3522845)) (node (node (lf 1324114368157466630) (lf 1135017065582231580) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 114912455614661) (lf 954875284074168396) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846266603) (lf 8707664936990316838954) (lf 16846266603) (lf 16846266603)) (lf 3424599))) (node (node (node (lf 13355786375) (lf 107214464598046) (lf 13355786375) (lf 13355786375)) (node (lf 7449403407) (lf 123156846411872) (lf 7449403407) (lf 7449403407)) (node (lf 15101206729) (lf 950362884998135822) (lf 15101206729) (lf 15101206729)) (lf 1135041812513980628)) (node (node (lf 14026924169) (lf 107215270133818) (lf 14026924169) (lf 14026924169)) (node (lf 94905178124558541550665754) (lf 1144016571477246010) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810587) (lf 1098994318964588586) (lf 1810587) (lf 1810587)) (lf 9408965512754617893054)) (node (node (lf 10478164980977407000588) (lf 109962437656604) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559217) (lf 139650863120510) (lf 12953559217) (lf 12953559217)) (node (lf 1990851) (lf 7674647250169005228040) (lf 1990851) (lf 1990851)) (lf 3162411)) (node (node (lf 128104984289445) (lf 918826693564137502) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302231115) (lf 8265096220299510841420) (lf 5302231115) (lf 5302231115)) (node (lf 130307900154029) (lf 8781587024572645507120) (lf 130307900154029) (lf 130307900154029)) (lf 3228003))) (node (node (node (lf 900812293645844612) (lf 1144021518340046878) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 102816485367955) (lf 123157517500512) (lf 102816485367955) (lf 102816485367955)) (node (lf 119311307415701) (lf 950363984912433172) (lf 119311307415701) (lf 119311307415701)) (lf 206716105818216)) (node (node (lf 10134659219) (lf 112163273834572) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 1144052855360962684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369941) (lf 950367285460631602) (lf 8389369941) (lf 8389369941)) (lf 3285391)) (node (node (lf 1581215) (lf 12215287836) (lf 1581215) (lf 1581215)) (node (lf 125908377215173) (lf 900825491073204282) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 8781505939988143390732) (lf 16443613413) (lf 16443613413)) (lf 3309885)) (node (node (lf 1053944578930204834) (lf 837768497341087774) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100344827939109294114947084) (lf 950356287525617672) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735119) (lf 8781713131959281877052) (lf 8523735119) (lf 8523735119)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p29468 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d6e154871786ba296237fc17b03a21c7c6a982d90322161c0db81b500860a6414f8d4f1abe358c0ad80fb059a09c43b486f50eee0c2235fc5c30401150e07d827087b7093c2a18d5882f70b646ab817b07b61afc6ac46f98dfe1dba35fc1911ace150e12e825b1ccd0f6e0bd8d67049e355a0bdc6bf1ae6355c0c5871f1aa60b6473e8d6f1d12358c0bd8d5907b60094021804b1a9e35ac209815b010a15b41fc8abb1cee029c6af871701f60b4c37a876904e10f6e35f8d731cfa3a246b18d6f02f635642dc85871aae062c38f8d5305b206440dd82991abe03ec16982710eda1bf43b08af303e505ee35f8d731cfa161c6ab818b0e3e354c16c8191113606dc0dd81df053235b46af80fb02f60204049808f1aa2353c02b802d07b61d6c37c86f70ed6001c2a1827482f7354c6af80fb03163034608820103fa156c2e685c905960bcc6b882710ed61be43ad83db04be013c6a88023021612dc0bd842d01a1226e6b781910016010c02582011a9e35ac20985c907f2226c6b84e899ade161c16c8191053e06ec021804b1a9e35ac20983f9157539f66ab86bf1ae6161c16c86bb1cf93a1e1b5804b0b120e2a740c36b009616241c64e7985da184a35fcd571cf239bc38f82d91cd23a046af81910afa06dc0da80430522358c35f8e839a9e354c0ad8e831ad51afe16c8e691ad61c7c6a984710afa3a046af8191036a0a440db80431a9e358c0ad800b0ae2190c60686bf1ab2021473b83ef0bda16f41298d709d0b201c3af46bf8b8617ac10186bf04f2123c4cd4e839ade104c1fc89749d03062c38f8d5305b203ec31b82750ed21bd43c38e791cd235ac1b28571006a11c473fc3770cfa0e9c2d98d6c8e3f0b640c880470e3e35bc2c181b703760a8c73c8d729cfb17ac2de85c31ae2094c6ac4e7b836e15f4737471f8e3e39ae0748d4e8e3f011c16c81910e3e011c16c82a31ae639ac73c8e689cd735cc04e85d105b206446b5841307f239ac0db8e7983be39be33e8d6c9cd70b640d58a5a8fcb0734394c01304011c7e0dd870b8afa161c20cc56b1ad9104e20c84db08250b660c8821f043608741038d6f1ac6353c6ac8e6f0fca35ac2c482d904d206e22b5c67d1ae50fee1f3841485b31f946b58589043e35bc10d8d63043a353c1038d591cde02142dc8e6b1aa61ca46af82991ae615ac6b986ab1aa600b40ad80850b7206346078c0b181a39e437a875f03e60b6c16c83fb0bb2029c3f4852f8f9a1c7a1fdc15b06d60fbc1fd83f307160e3c26a84bf0f8a122c38585110a121f3c29789d09cf3056c3bb830e8e5300b40ad836b010a063416980fb03e61d7c37a87170e52029c08c83ef08de0e3a735c5b9031a0a5c1518d5f1ae60b4c35581f30ebe1bd43bb830a8fcb08746a782071ab2021410f8d6f0b72063410d8d630ada0fe40188e6b1cee357c16981f30ebe1bd438b87e5014e17640ad86ab1aa60a8c6b94e7780620d9414b82991aa635cc0ad8471014e0de473ac71b1ce31fe43c54e6b843a353c018821f1ade0fe42b683650436358c1038d591cde02142dc818d032209a40dc854b0b0e35cc35585d90fca1f9c37a86fd0ebe1e2c0f9837905960b4c2388d5f1cd6354a737c0850b7206340c8800d004a012c0d680471ad6354c1b2856d07f2056c05387170e361bd437e875f0f1607cc1bc82cb05a611c46af8d73065318f414641b1808e354c0218d4f004a002c1b281910a9215942c18587036235bc6b983f908e20de43c3878b0dea1bf43af871b0fce08046ac818d0b7202140f980a70bb20b2c0ad86a50652358a734c191009616240db4af3810a353c04480d71aa1226e44d825304be35646a88af3012607f2579c5c90b9a2bcc7388e691cdd39ce3fc87509ce317242e68af31ae2170c6b785511136018c0e781cd1ce2359c1258d5b03b2185c6b64e7186722b8a737c0e11ab52bce6b88c111aa210c41308aef1ace18140628af3069227ca736c56f00660682735c10305191f7e37e87df0a8939a66ab889b04ca16d412282471ccf35446b880930be7172410045ef8bde15242f94e6590361d02731c5910b5939862bd85ac9cbf18f414c86649cbb111c2d38e089cb707ac0f1857d0b59396604c84f29caf18f42bc865e9cab024c2e182049ca7166c2de86148f371fcc3cd45b59aae356c11d8d588b6716d42a385b29ca3147c23384bd0975393e28f844f07c610ba715c5211c55393602084bf02410f2e1e583c10975392e2e4860e986330c461984ba9c930bb414785590409391e2e582009c8b1a8434f85629c8738740be8151004539061cd839d039d0f6e2c681be87ab0f6c25183d48b8f0dac2428585071d17162e385c509e5125624a849309ea14ac23a8e3f8fa238f640787b29c77140423a8e3982be38de3da88010e7138d627d815f0a5638ce39b8e31901e1f423d6c3eb08691c1e38387ac9c5f1644306444d8a420e641f1844d085d38b628f84531c570e642194e298732147c229842e9c4f1a5c36246138b920812308c6130aa21842712c67506a1388e28e814d0d1605ac710c6cb1c3f1d243ec882285f7173427942f985f613c417c4e1d8266053c0be45e18af216b22edc5db0bc2158a70dc5dd0bc6158a70cc61d0c3237e270bc51709ea14b2048cd711ade186c6ad408d811a02442794e1582060a2a709c189033d) (q (ReplayFast.packedGroup 6 0x3aea29cc0911aaa00bc0c482b11aae163c0df8001014511fe0488d55031215bc0178d6303420ca63a887f90ef60c3a0aec0911aaa06241068d6f0ade082c6a7802f0412358c0d0874d100e1d6476487530fd61fdc3a887f90fce09940cb810306520a6c6b986ab1d9a05746b383f31aae11fc13e8539040a184c2ad8d710046163c02781be8a7302446aa8189041a35bc2b7820b1a9e00bc0d087510ff21f9c3a688070eb2065c00e81f91d6e162c29c858d0ac617646b683f90af635aa23fc103032e0a3c31a864f08de04821f9c19705620a3c72485530026073a0aec6ab020602446aa81890ade00bc0d087550f9a1e3c3a987eb0fee1d443fc877b0fce065c6078c0d18163044185830f05a2052c0ae812108de0de43278d6b0cfa18d429f836b08fe35b414785d90af60fbc1f9838b09aa0f043e3880f0fde18c412e8d57056e0ae425d4ecd812235542b7800b009235ac1fc85d90b6e0812194c1030412358c1068d6f0416353c76480911aaa06242b7802f03421d4c3f587f7032e0a3419485590c6a35cc355864f08de049400582049d9302446aa81890ade00bc0d087550f9a1e3c3a887f90ef60b2c18583090d56056c6b98d530536040c08f812300923b22765c09304013b266b5846f06f30d941fc83789d8f1f343c74ec58d4a17a4761c54715e53b062bb8764881b1dec1854403880610342794ebf87360f6275ec3db1aad3aee127825d1ab2184c6b84eb98b26158a75bc197012235540c482050126354402b81be9d6b359c1a782530dba35c2759c39d00453ac61b2847106ed3abe0cb85510ab2073c00a828e9d5b35c412b8d669d53065c7544eab82b639da754c0130032073c2a9828e9cf3356c0cb8d57048a16d412382431aa235c46b380931cf13a2e2bf80911aaa009401b8033005e35ac6a98d4f06d612147454ea1831215cc0ce4e778106028a2e3c4bf097505ee02485c6812339dc6ac817b1ab6024416c41b18b7a17aa048cea11cee35640bd8d5b048235c42cd809103aa35b431281b115e53a9e0ab815500453a966a8859b1d47018c0e74ea19cee05ec2da471990121c6274fc5590c191bce37980069d2f05e436e83509cef05ec73b808f012603da73bce971aae02440ea8d6d1cee05ec6ad81910c4a1afc6b74e7782f6356c1098d6f01223a5c6ab81d51ced3a760aa82fc9d2f05ec6ad8091037a07ac74b85c90486359c74dc59115e53a660c582729d2f05ec74b8d5a8def1bdc0034e97848e35c274ac6dd02f20d4a749c5cb09e53a463fc87e69d1f0dac745c40b071d39ee1b2857108e20de23bbc191008e0a740dd4769897e122a399c409080213ca384c8070ed11bf638487328be31b741a7420389da10520dac3ef1d1502463bb8d73012206d42b88d6b1cf639a20dacc0d0eee35cc10180471aa6012c6b584710be2353c0da8d6302b61bf43528091008e012c74781ad12ad3a3e52e85ef0a1e123a101c20301213a2e23784711cff0e3c6b546fd81221bf4101ce7b040539f61b5838e8dfb17c46a781b51ac61ddc6b980250096011c6b58d5306ca056c238830f0ef61bf43c58e7e9cf7084c7454e6780d212ea048ce7d1ade05ec04845f18086080c1088e8a840705ec6ad8191036e15f42c18e66836b1ddc6b98191036a010c1138e7a836b06d41488d5f053a354c3bb8d730322353c0168e8f1cd235ac1b2857108e21bd41bc83ef1d160fe46b785830b8606dc2f8800b0632080a37ac0fb0c6e063c3c386f50ed209d20dac7e31ad606d42c18d6f1d22353c20983f91d1e2aea748c1910086089c0d941b5832206d4747c20f1d151dde0c885871d161ddc6b1829f041e06d24c3c06303991dde745817b1ab606443bb82cb1d1e355c4c381cd0026018c3098d51049a35c2747c17b1ab6064412382451d1b35c46a880930c25261e0bd8d5b032215442cd82051ae2024c1268d508eef3a2c74682111a9e161c1098191130e06e415182991aa6357c0ad818f0eed261e6a78d6f009606b40238d6b0826354c1fc815b130d3a367458587032206d40db82a30532002c0218d531abe353c0ad818f1d1a1dde18487770dea1da42a14e8d83220b2c0fe4e8b9ab205ec6ad85b5047e3a2c0318d509d1735640bd8d5b032216d412081cd0b3635c2733ce671ad93a2635e86669d07201c3ac4e7d9ade05ec6ad857d1cef18946b647e38322012c2c481b88123356c31280911ada1d962c885ae8ebb1bf43ae47058eca151438287e29ccf18946b74af38dba183244dc5e90edf16fc2e084f28e3f35646ad85b5047a0ac46b341c78ac6008c0e38563004619dc385c13b058d1bfe00c81f505190b6611e8d66836316f46b7417b85b206440bd81d103621f946ac86ff1ace1c2c0db8009039a07242cb82b11ada357c38f82d31ac60a7c2b5471f85b205ec3f28d5903a21bfc6b381910e1606dc00481cd0b3635c42dd81c90562357c0218d4f010a1dbc38f8d530a861db437e876103e51bfe0bd876f03a21bfc0d847e583a206443ad81b70a8e15243f2476f83a206c416c8191031a063c6ac8d5f0eb606dc2a38549039609e40ff475b8012002c0e68551040106c616c8e691ad606440da81b103651bfe16c817b03a21bfc6b981910eb6010c73d475b8e3e0b640bd81d11cd21bfc6b9875b0522358c74185830cfa35b43b5c5970b5d) (ReplayFast.packedGroup 6 0x19fa710ce2102d11d2634587489da71a2c30086c89da30b0c160859b02760732767c4dd09be0bf2766c4611d93192c23b448b88ce196c2454ec58cda297c73fc51709f639fc2964ec38a0e192c38f4ebd868e20123d9c4770f661ee440787d90ffa207440a867f0d92185c3564ebb9c7a1ff275bc5d71cb91bfe28b84f90dfd1dd640787748f7b206c3de849c9d6b19bc33985629d5b20843d5c7f30f553a963658c0b0a59296e0a586e314c20c1c34286b30d6205842eb810d0c86192c52d4ea38a360cd43f34ea184f20aa23a4c333029a1d22294c44b0a513a3623584f29d17125c1dd4e7f8f9e206c40c86010d9d39e627d852c82bb119c0ae47db8a5a04bc3ed81690e971e143a54e318fa61cc6400873094b738c452d4c0f8a2e053429587cf103604bc1978c0e982330443a04e6f8852183a735c69b0d32158a724c46b0d321902718cd6d14b938a6291869d06921b7a6b8c0cf085d35b6233850f091535ae233848a890f0dec2434d6787ba105a6b1c467090d1f5e3ec87d69ab705846acc55d0e5d355e0a4812f083205a26aac39d0975354e0a6851d065e05a238fc11508c21c7a6a8c27905f1353e13c82fc981b146c6064c1190361f3a3a4c51b0e91303e3a08168981b14b43e7881b0e931d0440c874898171f3c579c81b1031201613c82c28fef175c52d47e78c021b323dac39907b11e3e407880c8f031f4470b477d8f66203c3cb475f90021ed23acc46108ee38fc70b47518f66203c397474982d2126c36547298f66203c3a1471f88ee1ed4400873902c11bfe358852d0b6b38c4406459f8fb21d222b5c32d02d1157640787368a731f5c3ec8804890b19d4161441982c21d0440d8734833f00dc0cf44038a1e0dec24443f387d638a21edc08f0be50cde2cf859d09750bc62e4860c821315642ae810905190bbe384874c83d316142428668833715e42d74081810239e40cd8081032e02440f48d6705623abc75482ef040a35446ac82591ae2166c0e58e9b03d90bbe03182d903da07220f4c0811ab607a411e8d5883d3066c0408d5b032e092c1248e8c833702046ad82cb0336359c0f48d5905d6358c23f874d0ea2201c3fc87810ef60c24121824b0492355c6b8859b0b920bbc19b86c70c190bbe6a88c0f029204bc0b380d50e82353c40d815b0e5a051216cc5971d4507a60408d5b05b2066e16580811ab60bb417382f105de35640cd82411ae1066e0488d630102356423f87510ff21dec18586a50e9a201c3af8c0d182207a42db85b91ade3b140cd8403045d07a604080911aaa35640cb818903e602242da871f1d49066e2db85b91ade17ac2bf8577083102060488d5501d2353c01781e9010206241ed82cb05da35640cd80850e9a1d4440387f90ebe1c6c0f985b70b7216ec6b78d7107e60fbc05243f39d8617b21edc3f307b635621f9c1e90102065c0fe81ff0032024c2e483f31aa235c412f8d5687b707a40708d5104a209646ab8d7105623abc29c435f812e13ca0f4c36303d2020455b8279158d0ade2cd85c90e52073a0f4cd670102065c0488c1107b61bfc0f4835f1ac60d8c56a8899059e35640ff81fd1d5e004c0058093065e0adc72189f086bf359c1ed86ff010215ac1af8ab68e2f170c0ff46ff8102065c0ec8ebc87b7359c04083db1ab21bfc6b180810e2d1bfe1678a5687b7359c040819703fa07fc1ed80130aa207346ab464f8b2e07642d7456b8ad635b231ac5930c7e0ad436d8678836b161433041a18b7a08da040c1b51aae068403180811ab209a40cb81cd0392166c1588eac8b1b165c0ec89868ad70a542b541a1836a355c0d080811ab2354412a82591ace35c429cc59b15e511fe0488d55031211fa0dac081036a356223fc19d1d42066c2b78d731d1635ba1c7c06109750d763f5877c834339ac2db80811ab202446aa8189005e02140d08d6f0b7a35c41ae874d100e1d7c0f982570596094c6b38d5705623aba1aec0911aaa0ae60c4819a834302046ac80850122355401785b7031215bc0d082cb03e61d843fc8751033d06860408d59012202742e88237034215642a88197051a0a3c14a8d730572359c12a824f1aa2355c4c381d91cdd0ae61588d57036b09440708d50834302446aa856f010a00bc2db8189001a040c0d0874d0ea20d7440387f90ebe1f9c0f982cb036a0c9413d8eaf1aae093c75a42b382f20d320dac0911aaa15bc2db855b0a92303435285d907de0fe40da8d6b0a220e2c25f86bd09150576284848a8103065c0488d5503120824106820b1ac635bc6a7856f005e06843a887530ff21fac3f3872b1d9205746a9815b01020acc14782890032003401080f9055e081408c85490b6e11bc0da85d90d4a197a0dac3ef07f239fa040c15b012235540c4856f005e06843a987eb0fee1d443fc871b032e152c2ac855f0c6a18f41028d7300160204355864f036a029a159c20b1a9e08246b18d5302b602446aa8189041a35bc2b7802f03421d443fc871b032e303460882b90016007404081f90dfe029c15783ef07f235ac2c2838f0716158c23e867707360f6425d85970b220acc6ab8d7104ba359a15cc20b1a9e08246b18d5302b602446aa8189041a35bc2b7802f03421d3440387590ea21fe438d81971822081430985cb1ae211fc35285391ace16346ab82b90dbe0d8c375458d832e))) (q (q (ReplayFast.packedGroup 6 0x33c52ec3e3085d206e3418ea2901f06ac0d48e7c90131e9473287dd872603143ee46f78dee1c3a403c03b007e1222400c13b0fff017c25d47f98a1e0f8c07480e1082a1044218838303611fce09a80228fd7143c1bd8487082610442bf83e50bd51f8628c8d668fbb146478847d98a3a355a38fc5010e3d1f362928e428f97118471d47c98a2e38d23e3c14d14b91f160a68ee48eb313d43ac47178666388a0cfc575033d150e0ca871686f315b41bc42b7832a0ada0c7c18f0a851d6e0ca875a8f870624736416b8a3a05aa298c5170a6109d60c7827484e7063c1394277831e09da138c18f04e107ce0c681f286eb0d941ba437786ca0dda0cec1890339108628c842088ef118423b447388c211ca365c51b0d9505be28e816e82cf14740b3416d8a3a05b2366c51b0d991b2628d86c88da3146c36844278a32109a212c5190849107e28c841e8847146421147bf8fb21efa39ec7d90e791e763ec879c8df71fe437d47118ff21c4237bc8090ded1e2640487888ef320243bc474f90121d3a3d1c7f30f451c96400872481fb200407e47a190021ffa3c9c80f0f251c0e40787028f3f203c3d0478390361e7a391c81b0e451dce40d877287c31e0c1f043978f060e5a3c8c7830f211c4e3e687128e571fac3954545900e1512379c8070de515163ee85448f831f842a244d58f9613523dfc7c909a91e7e3e284d48f271f1c26a449d8f821272393c7c309391c963df849c87c31e7c1f043978f260e5a07ec72701f91c8e39180fc8e071c9407e40078e06001a37dc6fb000d220633681bf8d160534440418b831606fa294c5170a5105a628e81688a57145c2954487897e143c24346cf8a361b3a73dc0351cf50b660c982d89d97065476549878326261a1edc19507b539560ca8e549cbf161c72f4e418326390278bc59b1c951eb629087ac8c27065430941bb832206ea0dcc19103710e1e1b58386871b0dac1c6464188d61902085c46d021506de0c881b6836706440d941cf8326073a0fec19503f907360c981cc8397064c0e541c983260722247c467091d12262338488891b119c24643ed86de0fb21c4c36b07110e2e1b5838a885f148421743a586da0e92102c195040907fe0ca81fe8403065410044318a4210c2216c521085910ce2908432886b148421a46df8a461b7a6afc0811abd0a360cb828c851f065c147428b832e0a2a144c197051138560cb8e149da70d147694e498cde39222c6c1930b191f9610387e49c3b149470e4f1586fa10420bec52502f93c4e1cd84ba9e23059c26884209e1f0e6422a83d89da3110c7688e209e1b0f8c20a4f0b8a420e6425d4f098eea1d0a783c37107a53c16152827915a93a462388cf88f173a443c54f038a0e052c18381608e5f1cbc0a2812f030227c2780c7b910291df63be83b49cf3145c73c4ec98a0e3b2277fc3d507a615e42ca85ae8a5b145c2964efd860e1a1437f4a5d825e297277dc3350fed3be63fe867e9def147409781689deb10fc7524ef3889618c234ac6950d26158a778c451081d1e6626f84f10d891e1640087988e7f1e1439f48199036146c40c86ca8edb1fe43b64eef8f9e3bb640d88191dd71a2c19887e78a361f9a76fc4fb0d16052c76f4ee988da12ea773c0eb081d359e315841f0ba2359a772c68b1dbf0ccc6064d718a4a0e6422a8d709da3033c57243ff813a0ffa762c68b0a363b7a6cec0b3004511d623084749af336746bc815b1ba93a961c983ba9c8f011c0904e218892112c2218ae315c211345724d5389be1b12380c0070f9a1c02531c4fb02921f6e28e87da94c3055c2f9c1950be5297e2bb85628ad714742b54a5982ae0f9c279456b8cd6126c2b582c294af027407b4a5384f20a9a4eac461021a11da3dcc7d90f711e9640d87a492ab1644305480d8d2e0c646a747698a3619b43b446bf832a1afa3f8c6e115d91da630086310d9e2bcc3f6476789a6131c0b0448788ce121a201c46708051d263f987f08e83119c288865b0ed11cde3c2876685831cdc406830514b2060c4aa89d5025e05245298a570e92298428382c114ba1d045314a5d8d0a19b44404a5394b220341888a5294b704540b0480d8e6e203453186e514b11d066a9874110361cd44058a5a901b1cdc3368a59030625544ea812f0292203452b8a558d16220619987f6901b1cdc52c8955030627540a4812f0cda29543a48a610d06294c13c8e470fef146c710474994b21b9c39bca5906c2255452c8a5f0e92298c3718a6109f2145c29687d1101e20344408a5714a61a1439b814b14b60c1c0b0849f0dfe1acc08686430c960abc52e8e69091e143c3fb488194b229543a48a63068219d429188810d3a1b7c52982791da11d2652f8a590a2e255427d852d0f9e206c7528a570e9205fc4ea4ea594aa297c7628a6114a619b475282791c8d3b2623081151d913b8e08e811b00453b4e292813902a605f2723c32d05f22954440833513aa149409c815305fa05f40498e469d8b297c28b895509f614b43e7881b103219b47628ed314ad3b7e19886ca9d8b255476f8ec49dc312dc25a82c29dbf1a5c52c8a5506720cd44ea815305fa09e45294edd8a221b1276dc3e309e53a9628b84f90d063a9276cc4ff0f650b0625e8ec314b90afe15f84b905813b5e39e87d910291ece341866d08c2192c3d94ed59d16) (ReplayFast.packedGroup 6 0x1b842f547eb8102110457087eb076f2024160807d098206044f889710292020421b809d015a35cc575872715ce0edc2434727901206044f8812f12e2020421b8727022a366c0a24d73912a22646af8ae706f6100c1e9839d1dc62ada6afc507022a38e476447eb901202042208ae1030227c44b88149025e10dc30180c502ce1d0c2cf8e3d10461fac3708aed0cda0cd436747eb95d61fac7648ae69aaf0cd45314ae98176033c4f88897825e05240b3489389ea192c70b8e3f08e5202657480811c423b4405d89f1025e25c43fac4fb0a5a05243e78e6502cd1fc61b9847507fa1e8c3db47e188ea38f43e8852a8efb13f41b9877d08e91e5620f862b0e0f1c1c3fa41338266008a3a7c6030fc119a640886b08cc716141c545fb87c610b224ac6030849124e334854b0cc5122e27a864b0a5638fc23b42ef8b36073a04fc5c50c1d02060408537156e2b1c177808101d6038c4b882c115d2061c27d8e351da61f3c3e887d30faa2b543d2855d1c7a1e14398874902961bc43a7814502be05840968131060a122c24c849302961e9427d8517112e224c24a8477006215c4323867d07762b8422a845b15ca2b8c1ef809f0f06107c380868f0bf61f023a7c10d022a2b9c288865b083a123c25f83711dca2b82177c0810a6e0bba39dc65b1ac50bbe55b8ac70282050c04080eb01c625c41608ae9030e145c27d8e351da61f3c3e887d30faa2b543d2855d1c7a1e143a4814b1e06057c0b08aeb060a0bbc245cae70f2a2b8432d8511112a22642d3848b0e9e15ae2478e87055d122e44a889908a22b941c983b506e2123c3f0811d0e7617fc57642ef8296118423a84770cf61c9402a83a915c2115422d82ef15ca2b8c39183df08ff0b5c3c1441d821a35ac1dbc65b156d0bbe013889711260e9c22d806f15c61c3404f86f281231c043e0408192e210742b58081030214344f88149025e2adc3f88ef70e8a1cc40a2810d022a2b9c25e848a810315ac20e89710582225444c8ae9030e13ec71a87cf0fa21f4c3d28af30aba38f43c28731158e2adc09c83b7028a126424d812d05de2b9c23385110cb6202456a814b02c20c1404080db00e201dc3e6832d06962bb434586ca8103020404882a685df11dc323867d07762b8403e8d5f08fe0bbc13a43b795d22adc56389711c6a1f4c3c281870ad6107416088951132043408a8ae70a22196c6b5848f094612fc1b88ae1076e0ef41c98d570cfa2b947438d73019e10bc155807100ee0fac13d80228ad710744b8856b030227c40a486e115da19b43f88f1b9dee3c1e2cf88231c9b18043674727825e052428e806d08c2140408a8e4d15c21fc477b87430e9638f423a8477075219ec3934e4d88c204bc28e84c10dc22bb433683351dee1d0c3a28e3d0e4a11d41c88f069b3705243968e6502d21fc619a87f0901314940a986971da613cc05d80cf07ba1084572456b8ad62b9c0c3841d0582225444c8143158e2adc32d879515c2169c404874f823a1d3a6bac57b071520262888d6b091e36a437784a50af616b4348834b0b221b7a3cac65b0a22225444c84bf1ac635ac1c0874f8dde1cee09c834b0cea1c2c3e680c71dc51cbe30b841e8ad725c420e8ae91c6a1f4471e8ab709f6045423b864d08ea00ac1b884610faa1d243e78517030e01b41608895113215ac0a0867b158e1ef41c8805507522b8403783d507a61c3c2d585a9094a1d3c3c4869505720dd439786ef094a04e41a586df058617d413d82970c5639341fc8d748e5f04e46cd86ef03aa0d2c163456b8b46169c1ea8ae0883b25c4575873b101206044f8812f1b5a2b9c0a48ab7158e0b04375841d01b601c403b807d0ad6043478e855d0e5d15ae57085a70cea12f42848149112a22646b584890c8619741b8838b077a1e543cb879b1cca1e3c40181690cfe0cb478c8ad504f21a742b58ee1057e1b7c09a8e4f0386392c011815706053c662838685060e1ac220ecab7158e02046af809108fe10743a6810d0e120a940c782cb064d36b608a8ec90ea31d440a24809958e1cec16088951132061c09c86ed069619d438582c301021fe606d80770f991cee5758971058201b40a18141158e2adc78d8f1915ce107625e8509030227c40a48aeb0a0e225444c86eb0cea107478e87350e7639943a4816702d236b405d832d15c2169c3858ee30ff22b8c2eb82610c551fe605687f88e17070438547f9901203dc3fc8ae49e3b141c44a88991e06058456a830504f21a741a382bf05fa07040ab8ee29b5b12f4575816702d20cb46d68ae30bde175c05d80c504c209545728e0d1b96181c1f982009b5b121c1bd829b19073b841e9441d990612246b583710c863c742018ae10b4e36a42f085910b2a36b420e87fb0f2a39b6736867e883b1474732816702d202ec19684330dbe2b94340841d0f053c765758ae30bde175c6d54f1992e206044f881490a0e3b2476187b10f6e1eec1838e650e921cfc56a816702d2057c13c80bb065a027477080f704ca03141308ae50c5e393c78c4f1b956e2b1c0a18aeb12e22ba40c38e3502721f442ae8f0315aa0d1413c82c30cea1bb277dc66d0d063bea78cc5d715c53c462eb862a94af02ec52b4ee58b4e0ef2736c4970769390e1ef841e9c770a5c0ea82c49c6b13ec2954e2384f20afa6b3c0490715355e1c8839315ca)) (q (ReplayFast.packedGroup 6 0x2af202ac6e31aae2be2003c08102fe122c08a808101fa10343718501000e27dc57e8149025e19b455f831f14aa2b6c19c8e470c8611dc3d88e651e9d001e08a80810dc6140423085171c2e1f3c3e887d30aba38f4398847708ea190c2b8867b00aa04b4098812f10b227ec4f5831f000e27bc19c8e46800f0d94579850108c2052c345815f0f061b24018808707e2001a02ac51701021b8c35281450f7a00ac1d4805500de1c3c3bc878906ea17dc165833906163ca418a8e4713d517de28b87b30f8a27bc0a5868b0bed1f1679487c506151ece28b89fb15be05245318f2905a217de0af83f10f05103607e848b010205fc20640078bfe17dc003440d959e140470b87d11c7a1034388c11508ed103635280811e8210343718ad2881b385c3e98731022a05143e88e3d0a0211d4015855d0f9e399428b846113da19ec0a481671e521ef402883a900de1c443e2840c81fb122c04080fd0f6605fc4fa47b381023d843d989f715f6045476487bb157e1a8439f8f0315b51ece0408e170fa21ecc0bf89f894c3169431546a1867e0c4435047c79c2e1f443d9ce3d1d9103f6245808101fa2bdc53187b3065e2b623d9c14915ee39e455e8a63159a04bc3e78e6502ce0cb4188827905f21ba406286751e8a1a7457a86df02ae181c10040fd8a02052428e8081022a3d8407e8afb1d860c1c3d98abf060a2b6c3e38afd114b09e434e8f450cea0be453086de81fb04bc08a850108c2052428e8a631cf21f3c3e887d31cca157471e873102ce057c0b0847708ea051404183650056014476488a50cf61ef41d4806f0e1a1c3c379877901fa0b341854f61959e39e43e88e3d1d922b427afcae708493d7601f8e7c9eb70dbc2794f598b0e197a7abc0c502cd3d5609582c29c6b0dc420845d389ea14aa245c081030a25e4040848b0ba61b8c4bb897309ea112c71a852a891725e42e9897712f625cc70b844b0fa6122c0a183f29e8712e40be48938b2215e42b145d38102224c2e9897712f21b8c4be896d1e8613d43e2896f100a25aa72bc5cd013208022e9c9790102224c1d3897712f6385c32587cf0fa239944b5896d100a25bc7a185d31cad201625384a5067220127a9c14d065e05aa449c9790102224c37189771c2e38d671a87ce9ea3054c4064e359cca25f47a1896d1c6a25bc19c896b101a051c7a7c3351ded391e13c880d05520a9c0808e4680f701d403d80229e9b16a42d585629e9715fc7a4c5bd0ac5224e4bb889312f51f063e08ec706e91f1e1a0833915fa1f1c56d4f4584f235a634e82fc8ba7134c0a685d2912725ac0408f4312f2385c3e88e3d0f9e399427f83a70c96224c23b8f4506e225b416081431ad225f27a3c14d1caf0cbc77b4d6981020d0427f8e3d0c9611dc086836106c635a403e8f471cae0a940ea82be9e8f07b41eb8e5f1dc135a61b083411e860aa413c807d12de0cbc6b44f458d0638d42e9c78f1c7a13fc23984770d621ab401a83090bae174c3bd8e7106e938d60a68e349e8705fc49f4f41825e05fc4f647578f221d5a79fc6090c0e158a79ec58107153cee0a481689e730e9425d4ebb9d7619fa79bc6850f053cd62bc85e11e67154c3304f319c6614b231dc63b0cc13cbe34e86de9e5b12d41ec4f2b873210b2794c14902c13c9e27784149e4b16141c647e18726390a222c4f5088a0dcc3f04f23819a008a790c38d0b02105278fc063039d35ce6b986c49823304429543e1850a1902003c3e1000d0fce3c287a107e512561c984949e3b162473e4f05854a395c1574ee58f561f5276ac43b1c853b4622d83d301ee0df405680229c7f15740af4e398f5620843674e3586663bda710c0450715366e20f8ead0d911d463a88476877b190c24783710cfa0ef26b9c4ed082d355604e841695db19d41a586de95d71a0c571c66d15c52ba600a811e95cf1eac3a34ae580c235524eac64313a92b8e2ff86c895c3176c1f2840e95ab19c413e8640958f133c3644ab780f627c61c083d28d43054c13c8ed305fa0be43508eca92e31a0c44cc66d0d91225600c811e901f154c32f4809812617ca3f9c68b0fcd10ae2e2842b07d91fae1cc842e8e4f0f9c20845bf872610821f9c64b0b4e3b521dbc57f0bd50eae1f284f281030eac571880901020b0444a8899088e10f45708ae5098201f41cc83f3076e14343938ae7158e2adc32d8d6b1dc604ec0e080cd00d50ede404808107562b8c2238ae1087a2b941f982c1098201f478785ab086e0e641e9818113e225c40a4889511322bac5638ab7076e2b9c1c086eb0cea394420ec13b0fe50fce06483f2876f0b042378ec31cfa203c182830700923c121d5c0811012142c2df83b715c206044f8897102921c9c57384bd083a1b84576866d066a04bc28e81690fee1d1426587310e4a0eac0a245bf876e2b843f58ae507c620240c089f112e20524285851f010210dc44a889915d616fc04e80d5015a02cc7278431094612a41cf83a100461bac2d38d5f0daa1b7457384f302aa040456a83271ada0c1c19785e11bd516fe57583e312e2142c28f88951132105420885810bd616fc2de842d0862128c25483a101922ba427987431c7a1e3c55b8ec915ce0e1477180231ada05543218f1915a90ede3f58ae507c620242858081086e0b04260807d07320edc787842d082a16ac2d485bd0c1a) (ReplayFast.packedGroup 6 0x287c4ee886d01f20d4a138ccf30ade06743a9835d0e9a1c2467485230a3e149413886a906b60d4c54c890d01f11aa62918525185d09c66798ce90a461494138858d859630ba138cce919ce148c29283090616052427d86a9181a0d6c54e8b8b06a6245407cc08f032a12c425982cb05da338c16282a504e2070402080f90045089626b84e509c60cb411282ff05fa09e42c68c270a42148c2928aa713b2285450e860519ee1c5c54f81e4954f1484291833516e60314553458d8a460834105858d066a2a0c40c8b5e8b1b14944ec88191421089626b82250b1a083410585231872312454788191715312619a8c390a4a276c40c8a1e98730cc4291832f0a4a27a440c8a3a8b1b0894613808f0c2633dc12ec25d195a3f441308c5a844b148429182251986095c3088cf6844b30e411282570b1a185c66a458d84ba0984655858d18ad089612b8c23044a336261cc5210a4618446228cdd04aa035c6364c1d89ae307461c8c9501d2325c7eb8241194d31067f28350987b177c2b14c3989ae30741058c9718723f446278a9f049a329a54fc5210a462a7a61cc20b187203546274c399922091464b4a9f8b923f8238bc5210a4617244aa44d783461c5c1088fd909ae0b2c54f85230a422aac29289e9018a305c0498fd10c26307c1238c44953f068c38b821109ae0b2c25784b10a4612cc29284a1153e0ccc6188c2f86b60d4254fc5210a4614944f08605150f184462246158126184a26bc7170422068c29084af0a46147c29284a109ae2acc55489e5151607dc30280c5188a305c30a859101b6038c61e8bf507b230e41d98a9e89af1c5c1088213041e068c54384e309ca135c17e851f0a4a30bc19c8186985f148c292835b06a5135e6208c2f09c6135c14c827918921b143558a80950f2a1c2908a890a4a276c07180c5182d2a1e2908a8909c2135c61c8415150d30060a484fb02bd1c5e38b8c011846319413580db184e08fc60b4c658a3e14940c34c2b8a3e14946154c018a3e14946008c2b863a061a600c7170346300260dc76d04e530065fa8c2f1846139427184b10966300414b830118560b4c542835b058629ca600c14318351c5e0d184e509c6147c113821d19a21c5c6738c6501ca30041808ce305a62a2a632c21d0e2e089c66881a318ca03946004c6599ce148427284e30602338c1698a8901d602d46778a8788762a1a600cc01052e050c63c4aa781aa316a38bc227034614847f18fe91fde2a9c7f6866d0e2e3f9407580b501aa2a1c632843b15113f9627284e31fc92a9e2908523155603ac05a80d51fd62a9a7f7c5210a4a278407580b501aa3fac4ef4fed8a4229ec07580b501aa29e47f5c43b18c93fa67f182270346148c28f8ab30cda29fc292851f13ca148c55984e509c61c5c7f28a8a9fcf19b438b4fe584f20c027f1c23f19a1258e76f89629fc3166c30a4fdf92ba3f6e54d8307150933466688fda9fbb09146554cd184563364075862719a13f6e7ec8cc3043a308a7ecc2070422309a7ebc5210a4618427eac59b130d3f4e01782b89fa314842928fcf8126018c0684fcd99d2330c12b8cf69f970cc419a89ee9f9301a4031842e9cdf16f42cd8e6e9f8f3a1c1c5803f03d93f163c8871488430e4c21f84209f87180c22184229f8318f41454bd588922f525ebc43d08822f5a5eac44308962f527dfc5bd0bd13ef61e6857b007e0e327ddc0631f193ee622185ff1f721b2424b852b1dca107a7dcc8230fae14aa7dbc1ff040a023c11c4e998c6e3a627dac5c30b06084c2f64fb38b4e2a7a7d8c211008602e27d7c5a710853eb63a487d49f5714442898e7c9f530e9c2d64a698b4e29a27d3c2af02060a3a6f4c26b000d36fe6f482cf1b7d3e9606b80ed085d3e8e005801902413e86004801502413e7e2d389169f3b245c2208928982330440b34f9b8b9207fa78fc59b1e3d164e2c98678898b108c262852a9f3313dc2954f9789ee11242954f95808e012c2444f938aaa156c30745618a9e003c2b0811f0cc235aa7c8c5910b5a3e3e2a4860e9f1b073c339859b0dbd3e2e2248c0e9f132b042eb8aba9f0f13e42954e3f9c7e1d0a267c4cf083d3e1657986c89f0715fc3304f81897a14247becd631efa35aa7bfcd6b1ac6040c7bec049023d3dee26e84df05fd3de634a863a9eef0cdc0e74f7587d6008a7b9c4ef02f9100e25f84029ee3010402284889edf01dc038802294ab010c52a4f6d894e12dc1eb4f6b874203342174f6980fa0f4a784cf0905bd3d9e3ab83749ecb053c2794f6388761fc61ef8422826704dc099472f888e0f7c39787f09ec3117c03e84c107b13d7e0a48ef69ebb175c34286b29e9f0fb42794f419ebe05ba3dfc7bf10293c6e34d86de9df739cc38d4d5b845e395411c4af98c962cf257ac0ff027906ee023858703752b6619a8331141d1da62d38768959b012473e4abd8b2a164c25d4a558b0608ac0dd48598cda2df235fc2190d7d206613382388f8b07dc2b147b38296141c18381628f033d741e8477986720c4413c8ece8bef19b4097814914a9122e6ad8144825319b43458e17066220643e741238aba1e02006c129001a048a206c597039d04b609780fd82923bea043c66d00ab0cd478d400781020614245808101fa001c57b84fb0a5a1f3c5798acd0dc62be402a8eeb15b1015602a89f50d42)))) (q (q (q (ReplayFast.packedGroup 6 0x17a280ec5c30409406e25284a7058540661ce807507ad405e2a485590cc1401e8038f82954f161c10e8aa6a02b0ac41475013a02608c27f4c1e51fd207b2809c5491f6d40462c280451cf9403e8038ffaa01b19d430986dea01718f47f850098afe160424750078a9615642f44e538a3a394a802c39d07b1400e21d8f989e47032479146cb8cda0cd4365500183ea0bfa7ffc58703713ff619a832f17613fee2bf865e9ff319b40df4ff78a420e642154ff58382008a7f9c39918813b661cc8ed89fe3161c3304fef8afe3fb67df8f1b0bd13fae291869d1cb20bfa2b5cd6b097e15aa7f4c05d039d3f965798ec49fc706441524fe18b460f52365cc390d953f760d582ae837f04bc0df4fd98c063f44383862e9fa3180c3f847b58982114c3da4fcd8fce134c77b4fb98cda2d7a7d8cb270c962c8a7c2ccf11eeb34fc30f8d469ebb068c0f14f5186da11a425d4f4589ee14a279bc0ab0162008a794c19703260b1277dc39d00d53b661ec83d30af639f275ec46109fa1e4a755c8491096008a41ac837106a008a747c66d0bfe1b3c75687f09ca7053479b4e49855e0a9431e828e90c3218443180228fd711543f54d4f8cda1a2c2ff8d9a9a93175c2d3844707be0e4c3ca44a18326128269dc5031eb92f5e2218bd69a6b15e43b24ab7897e2ada391c3471e891c0e27d8f2888cb1194381439788ca1c8a1b3c367072d348e02d8af499ef023c7d84cf3812607f2677c3451ea1067e0c4819e86f300c41bc4ce98a363b6235ac4bd0d6906ee15181ba99cf0a047244ce384de0b8c0f78235052208ca627c43308620e847ba45c78a52112c3ea87490c6510fe13c81ab0352313a215c4670b8d107e21f8393083d025627980950855337633a8ebc986330c41574cd982a6149434b851309e510861ef842099ab1a2c7dc4cd19f0a1f3a653c36b06da15542a684bf194d332e45c864b117d330e2aa854d0b5d32d625e85091ac531e61b7855b06da155422b8c78995b0dac1b7850b08ba103a655c36b06da15542a684c108be329e1e883d300fa16ba64bcf010d5d325635184f2992338246ed861b1c1531e6306842c98db183421a4c6983ba06da0b4c49b02d10bce17984f298c73edc1184aa983be2aa262dc14b0e3d315e09c82c698a7068c13381ec989f0afc0e081c31d4e391417e4c49862e31160d182a6988303241f5842e8e5f0e4c2828373022a11d43be87b10f4a1cba35ac50909111abe35784c70d690d660a483589873131c26987da98670abc2bf8c31854a18f432f4c2b808a16047474c2780c60202611c55b0401307e54b864b15353076004800b01a1305e19789fa981b0a5c17e4b73832e065418046bf811e1afa555c5cf0ac52aa62be8aa7808606da54fc1e305812a2631b8276950f170c17481fe9507053477b49e18afa078401e81b686a709e41a9496387ee25d238bc06f0b1b1c4c3aa44e5805a3aaa258c4b11c25138e15882aa89af166c0e544b38a5e1dfa138c3351715097627284e31a9d093e02e81cc839301740e4422580ba165c0e6406380c60d6c63240d780a201ba031cc651856018c04e80d70346099c1178fd704e2024c11240d79856138c27280d705fa09e41278c6505fe1484291826b04ba1844691424f8a4a093c2918a82849f0cd44ec40d798ca035c12785210a4614942c68c6309ae27844f4860504d6348c6748a9f0965135e06284d68b1b024c135861304ba348a127c523049e0cd41978a8e849f148c29289e90662276a06bcc6504d630ac031809d046a093c2c680d7199516362908523047a090c1258cab1ca63372127c5210a4633a4661824f1f9a394c65644d78a42148c28f85251552278454489631555089629085251fa208940f1427189ae0976138824b04b909c61388ce889af31b4691824919ed11fe78b81e685ab0b5423f44b3848a32d2258cefb014512860e680170ac50d663418c0c84e309341238c631fa232d210cc32f066228ea105c1d7033b017407cc59b0399035e12085210a46348c11d8e531969018e06b8317063a12bc2588523096614942508063033a018c06b80f9184e08246118255182e093c12b8c1f188a09a47ea406381f2035c18b831d0a42149411082151986082c6748255049e316c0318cac8417148c292835081f3035c18b831d01f2086429085230a4a0d44138823d0492090c10542718a421494665823f0476318c0318cb4843312bc2588523096614942508c23047a06761a88c3081f308540ce80f9188906762918525153e0d4460f82431865035e2908523033a2a1c29085230c22035c0ce84d704e208646a4862701d634ea138c265046208bc06a85210a4609c4729835918ae08ec6294359847e3f72138ccdd047e31b2112c05901a1067606b819d044a0864126835901b209c21acc61b18d109c6310861b1a69089606b819d0a4214941208247049a082e6558c5700c7018c04580d0833b035c13284d7045e03e6123824d183e3f4460b40d7895e12c4291851f0966128411280f901ae082c61883590ddd035e07c8225033a30cc6658fd71a46096406b8c62833b0d64291852518820d4a07cc5210a4a309c07c8cc31fae33dc12c8c5b011603440318253195903e61128c27183a135c10c8cf30ade06743a6870919d2148c29282710b1a0d6c07c46a980ba008a07cc5230a4a) (ReplayFast.packedGroup 6 0x2aae234846b09ce13a4555515d8af60e321c3c3c7070d456e2dc81f2a2b315f43b5458d8c6e09d2015c02b0b1a01ba703c5371c0d13c609c84d109e205f270ac29b1c29455e2bc8660a2ab0fa421a4e39887a38e2747c43d1d1d454e80e8238a2a317fc2115025933241844cb458d8b1a067a608c14909f630427e2cfc506e906ce8128235036538ce7198f028a53169c29485398a7219fa8a7c03d037315f40dc514d88da119c093514b860e34ea8a4c411082e39bc36f86e8a09b0a8c826514780a24516013806ea287024c10251419dc605726ddc243049636ea606c1e5053a303209bcf8d1f7604dc0be43bb893205041dd50a3897e428a89fc339227a09e417c82bf054a0a9c0e181c11dc6197432a81fb0ac544f619c843e8233056c08c44238f4a2bcc211513b8e6a202c7818f1921b3043486c5139805a056c0514f3981060292756c3371e712b1e2e581fe8da3040408f44d18cea1b7a211c4250846125c563449b82da05ac24c849b09a2134c2138ead0da144de1d88374a26b0ac478f51338c963bf27accf5905510ef60868143077940fe15f85530ce240fa898c13b058540f608a87d89fa310f47e843e18ce20f82813c401204d3abe2e6903c9d530ac41768ea91d5e081221fc191087d158600f85608e5f10f4397512f853218f43334169866a18040b4512d8b360bc2366c10d0eb105a63e78e6515e61b3436784d302d138c67188144a2470a0c1615035850a40d2396c72d0e6239943e99122a2570e7c2175129818a2a52883c44b220d449e19a8c38a24b1f5c2cf91238a5a132477b509b825e05b261ccc39025e19b47e6909a9fe711547f9512183460a9288fc3e701353d6e2348f5a9eb33d64152511d8b32183a88dc5a70c55446630484349fc7065c7f15117849a05b288ac3e30861444e2f386c49db716d435945218a423b6a888c3850911443e0368c52a21b0cbc3ed4e8d8ac6391474644c58e8e39943d587cf0989442e141810aa213169c2e34f3189f63cc46004ebb87ce034223bcebb08ed441e2218bb49c7317fc71c8e42a20b01241e950c7a18e1f3a881c5a30c5544061248630a1ff0cbc5a350fd8bce02d419190c2a1f70cbc53150478646411a87cc3191c8d43de04680b89d7b0fc475e4ae18a26116c03e848706f619441ea85a915c23d3287acd6b091e12fc74350f387c63daa878c44b08922eca877c5811cf943b60238126a1d707040354531889614c2874c7cf0a61439e29386ee9de7169c77946638912198c6b550e58a2602d42f390a8a1c72b542ed86c4a1c304343e450df832e064c16450dd9f5a18c286dc65b02b94366321815ca1af19441f050d583823bea869c197032a0be276ec65b1db943467b58ea6a19f19d41a38f2f05923c5c18150cd8b0215fc6b150cba01e08e2864c04102413d062208393018a3d02850c3472141431e3d29060a18b110475250c3834609a411c50c19dae1aca52ec45114b942fe1978a84a17b0cd45de50bba0f21f3a85cc5510bd542de2258443171d3d0619786031e8142d61c28410871f116c1bd841080cb01941c750b38caa2b523edc4f90fb542c602c8022a15f192c27e50ad8052384a790cf21082142ae32a8640a1530f8c22884148ad315a470950a783ea0c02852c6c70dd5428e1c088071ee23e5402647e188721f82850c2790e460be40ca8ea6a1371f3c84d87f69d9b13fc766509f816a104a84ec37b097e3acc03983d287070e0c65a509b899214b284cc4f90a591c1e31887070849425e3078f2e836b12240da8d6aa12b3b5c0b150939e66405c30744fd888e13f2848c5270de11e6e2d38a9089fb13f41b985a70f35423e0d1823895f32be45a14f138cee3c4a846c675068e3cba845c581070d41f61c887249cdb3acc1eb47fd8cb2194c2b147818732114c260878107a2161483e86c487ff08c411785d107fd1e6e23987b71c7a1e6c3fe8e6ca1131a747f5908785fe0fb62e683eca10b09e4624508386e201b4841415d897a0572841c4c10732114c1e94eb386da3aca840c5a30f0141fe25e8f7120811e06229839909821e043da507d8b0215dc1e8507b8b4e2c7283cce651e8d41de38c870ea0eb12443c950738c2608da838c4571ed541be03e906d8aee16b281dc1a304d240ea835c3df1d7941a632586b087430e84011435386020d4c17f50678ce61b7a832c13b0739418e32b85e30d893f367328af31f9938ae22a8e2aa0c310f40628fd0874310740e08071019a0e84035505f83de08ba0b7c43d018a05bc5738fd0a0bb0e6403e83d8a0b70f7c3d2878320b312447214f338a8e3cca82bc54d0abe198282ac55f0cbd407e2a3901e992b157c2ad836f1929414e2a685550b59414655e85aca09f165c2d642d983c60b640f64c6d8aaa07322abc55506da156c1b78c6c8a9f153c2ab8193032216b40f24f1d80963c72826c0470371412e1e785b2a09301f40f5504783460aba7d3cfa7054d4116081828ca08719dc3388e1aa08312f40ae86630d6940fe0e68067058540f604c8204873b0e74215503b80e207040f1503983220654117503783da3d348195035832e0a0c0e3503383da078c2cb85e0a063053434282e4a05f07bc816c26f05c540ae0d188189aeb0f1c6ba502982060bf2813c5810b8217a2812c5830371408e2e185e8a04315dc2d6901f8aa2)) (q (ReplayFast.packedGroup 6 0x23343a786e510ae04fc440818310551d3e67486e510ad0c7e008846f004204842e9873b063e1d3c08a8cab20a624642d384410e5e36a422e89228e9f1b9c2e9431f8dce214a0a0c84f0296156c2e9873b06d615543df874f0dc6182c49d868b0cda17fc571881d103e157471e8141125224c438888bb0c860c7c4518d73013a461a0a0c7850e7614648298f9f1f3a245c6a08ea507260504392474f8e76174c3df884f126e1a1418388cd1262143c49b836b06de156c2a6874f081e1044409c0b50bd51d3e283843708b63e7c48b80eb07260dac1b784170ba21acc40588130f4a1d243a749218a0e0dac1b7855d0f1e058c6aa86b28f7f213c0a5855b0a9a24841ef843d0a0a303c49d86e3126e17a418385d70f7e0d846894c0f8a321a2c8cc492d821a0454201893291530c1c454488989f61f442ae878f124622d434283070f661acc04e85d111122274495c31d211d249e6658926925312fc443c51106d6004401088870911249e38888b88eaf1d5c78c4887910e358a3f0cf971dca1f82480cee7082d239e1b5801100421ad465a88878cb6047a3dfc6850a320f7c3df45d38ba6221a466c1151e01211e3458ae28ba723242e982cb0e76156c00e8555108e0e9c2209053040a183c3018dcf1c1602041348de3047e038c6cc48b7829a3d0244fc527030d211e47d8cab113e211c0c3489f99561bba423c1390a4a32ac486855b06da155433a842b1082241489989110d22211a2e9c73b06d6156c1b685550b46169c47d8cab00fa24341eb83d5088612fc22d890511fe13d42e983df0f9e33543d289151192183c6078fc310da02ec278c34b09e11ac6358878f1df1222e1b18ce290e7303c415473b8e762402423c60f15d91cee45b88cd10e624ac44f836b0ef2201439d88731256227c4238339062a249c72381150c861b9c3ac892890e7211c47387d11c7a21cc764892690e722dc44f8873100a2332439d1a30c86227c18888e70fa61cc43d0836b0ab60074466888b06721de413c848905f208040868873028a01b462985a30cfe19b44968f93211921ce097817f10e5468e44f836b119a1de44028d6291cf211c4738e79125145ce307908c981704348c448e7908e060c3728873025a24b244fc8e7181624a442384fb113e24ac371892d1fcb19b47f2489f981624a442384fb116e239c3429099060e1f442ae878f0f661acc04e85d11116227c776c31d2055302e47388471dda249c60586e71255302e6058f009ddb211c45b88e706d632d4321865b12561b9478c892d1dda202a8a7c1e1229d44be197903c9ea3149409c8f5086b30cd41ac4c0b86d6043408a86b5124d2bfe3018bcc95f715fc2b14add8b0e44ba3f3c68b0fce302c296440d83c610340f64ad18bfe45ca560c3d907aa0df475944cf872611042ff84cf11311a4e329869293f3229c3738080914f25ec57d8ad115fe19b404088a715ba06fc0c189f8914f229c5604ad192f6466c57d497b92f646844fc8a6315a20cbc56e4ad1a342149c56851a182fe02028cfcfd5058d46763388285058535562e88d5495a327e457d912715fe2b040c38ad1114b0c4419e88a4914f020418888a9114e001c568913f0581466e3728080a0eb1a0c336843d07be2bac2ff90751b3546662ff919911311efe3df8d3aa333353c83ad0751039465e3008970a32b04546744dc78292021a266c4cd0e4936166c2823f0492371a6c2cd8d047a3612756c50114b5399e7338eaca327052438f4f6588da3d9217dc2fb060538560ed82248c7b18f470a4d599ab20512144c66f051141261369048a323116c20a4f5b803a00840ac8f5aa07b140481e4d75880e35d2710c57b1c413ac60c6808900a21bca01ac0351d612a2607d8a88a31f11c437a837898d300f46344f3d807e3cf229dc02707ea14ea8c6c6bd09253b5e29780a48eaf3b5c78143778aea0ddc3ab819e95ab186c3128d428d271a4c56a518b822a11d27f2c52d1fca1f3a098c051026205128c4c64b0eb11c4628087108cd31d7c2698668a147047485151878a0204540af51858a2213ca8bac6a50de142760d191748203460c27784df08b6100c1c781010da202b484e8ee2a30713bc26f845b06fa02cc2084d738a26179c6b9518187c611341cc841101a60f4a214c4290c2145fe37087b50c2144de89b832f066227a289bc9db066a2a3a826c5872099159e0cb8193057d14ee2b3913684eb054c34e834905fd0006002800104ea14ec0c54db39b8636cc1288d88a0cf072c26b9066a2fb15dc2f4517b8a1e0dec2074ea3866a3a8c70f8f3aa2f308bc0404a53a27a294a8bbc46b051942e685c8a0a9ceb39d405350b98c96281a258c56f096142b62a390b88ae715cc856511d8976171488e4e19a2ee38646f986171be945de6fb8dfb0c4637fa780c64b1e323c04766517584ce314c0f2805d1f1940060118ea7200145ce3d28af31c86125c36451718cda14a28b7c1f5004545b60a38054a2d7052c18387b305c2449604e905e8b6b16d47cc4747a24a208c7754491829a443216fc685060e052c16f44278e861d1c3c987ab0922109a8b4cf19021a09bc32182aa87570eac2b15167889e44528b2c235053a08ca7a1cf430dbd458e284880720814586869869d0cea0bfc3858ea68f830d943e05009a012123c6b5840b097e38828afc6dd0c21) (ReplayFast.packedGroup 6 0x199217ace2506990bce17a82f28ce319c475c489182060482447c1531ad10ca61948e128e8f0cbc3a344b1805e12c208cc02d0231067e01b819e86ef00dc1bb488d897a458a01ac5710069222631c91568fd31a7c3f447bf82761efa2abc5570041221e63c802087db0874554409981320fb2438c51321c5071e2b381c690c3136c84447818a1a1e02422c69d219d210e28c905a907310f47ec483582ae3faa3f4c67121ad1efe03a90d4871f143c1c747878a1241fa39dc1db049d182e2a881ce885304544c743e18d3e0f82211c5b9010a1e1c76387911d0a1fa439081f30bb20c1c053419f8aea3d9c0cf44218dba10a209fc50f22210086211802112220084464873b0842182c010813f0ab615540a0874b104a206c8b989148d4705940c34661830a1ba218fc27918920802010c1850c16108c09f80110abe008418f81210cc21efc43086a28f7f0c443df46a38cc20c4400880210242157c2a6865f1d42233c40988d08cc3332c45c881311750c7e09f86a30622198419e855b08460dac00e85550a9a005c18f85ad198612fc653807d04da116c07585e912562294100840d1ef6220218fc36b06da0c7c25f8ca701e20f5a18fc13f0d46198419e869d030a108c1b58555002e0c7c43884a50cea12346b181cf09be0d8c60688828fbb043c37d431f8e76108409f860b030a0c7c19e86430c16108c09f88710cd619d446885398a7239e218fc31f1f3d1a8e09f8661067a06142118847094a21c2330c185107105662ad854d02b1182e330860b109d198639d86610842211486390028cc3182c427873b0886108c429860b109e108439d86610c86192c42584870d46210a330c4231082214c305884f084242643e78af31cca04bc09f81650e7600442af8021003a153400b88350d46210c22d80d1018a206c0b38d9710ae051c33083610e451a8e42990990f9e1e94732812f0fb9182e42084210e76156c2aa812f0dca182c65586a290731ba4211c83908461cec2ad8555121a1b8448a860b0bfe14dc4438cab11f5221e1d384410b4e414c7054839884610840b2889e88471b9c3718421084624ec6e3884e8e4b052402a442388421cec37184228d47414c28c8faf10ae210c2ff866d0726133c6a0872488470c7c8938856863f04bc06287f4827f108409f873b084620e447b831f084220e40b2855b0abe1a8c374851f0a663d6a18fc6e711d2110c18f4839827e1cec21084230dca23a441c84430dc623c427c852b0f9e39940a04423827e237a210c8870842108c0bf890c910f060421144cf8f52207c2674421884605fc21048819ac60a8c2444873852e0a6424748718ab6155484b86e890df12fc4234861919e192c46b484786d60044010811f20ae1232409c1150eb11086211813f11be108429386ed116233bc4644421a1220dbc2348cd911fe1a741a481530ab61554210860f1e85108639d90030f9e1e9421d869d017610843f885f51c522bb425288cb06d60db407180db07a51efe13c8f58884720ac3df855b027e21a42aa84230dd2183c0088021003a005c846886088471cec3df88790886156c27d852b0f9e2bcc09f88690022008400e8555002e061c371836310be218443f860b100a19b42ff84230d9e221c1248875024204546cf47bf90da1efc40988751056141c39d86e510fe17fc4238cab10e23524437484786d632d4321850906de19b43418aeb103a207c3c787a10d5a19fc2e885a7081e1164437481390561b9c43e86e5232a21fa3dfc6e710f90566656881302b1174e0628d9482d705240b544c58dca23fa18fc0c50c0a0cd4262849a82b30dac1b7845d0a1610420a0c12f02923d5a09fc5d30e7604fc0a0844302b2214c27c817f10e5056622190e915e6211c371885682831cec2e9813f002200840a584fb088614ac3e787d115e6157471e884702821efc182815902420c7c38886430dc6231445682af034622420acc13f0ba613ec39d82cb088614ac3e78af3108e05043ea87490f4a156c2aa892920a61b8c305891b0726169c0ac47bf89f60dac2128161063e043428886e3091e196c462442589f6296a18fc6e31269050609f84fb0e76174c221852b0fa21e3c71e855d002200840a08121084a1a141838f190c961acc45088b90ba20c743d9809d20560c7a212c55f0a9a197c27d814b1266249c08a8161060a22a415781a3063d050639d813f0ba613ec221852b0fa21e3c0a08425060e34ec44e826b111110962a6855b028217a427d84430a561f442ae814b117e10940b1809d12f609ac495888e884b13ec45f854d0ab617a418288a90f7e223c81580eb194d050627d84430a561f442ae814b06d60dbc2878141117e10943e48161013a22a4208845b0f7f110c29587d30f0a414c48c85a71dea443c447442589f6110c29587d30f0a24b448c85a702863bd20a0c50f02961a141838140863f223c899888c82b3156c00e82050c0618c4212823f1b9d050673c89210fa104fe0a085d305960044010801d002e04fc18f8eab11ce1b94284851f08d2008400e8158863f174c09f831f0f7e1b9c49947bf8f7e174c28f82cb08d2008400e850911ce056664a818302b10c7e39d813f063e1efe37285d2863f0c1c342814b06d60c7c35a8cb50e9f04343218756863f141c28c893515d641d440e891f0a16248209fc31f0ba6))) (q (q (ReplayFast.packedGroup 6 0x6e625584ad03670b1453a4125998e30840298001192631d40ad808103462572029c0011926119c23690ed198e11b423584e909d6014c180828b05fe0ce41588ca9024a308463a815b1305049606e8cc10002324c0c881250072091462a41258002324c021846708da2ff4092892080a7331c235846d095612b41468cc500a6332416682c31601014e235846d051a076c0dc80dd0002324c25584ad058a014c5fe803d03a606ca0dcc001192612ac2568043058a06ec0ea81b883b70d6c58141bb81ba33040008c9314aa335c3128cd281cf119c254849f07ae0f642038f1c81bb039c13480011926039c10f8cd70436331c10e8c2109d2139c26c80dd19be1b1435580f5199e10541fb8aa481bb03745fe80011926413449040e781ba2ff40008c9301ce06ec49040e78002324c66f80e703b60dde0008c93008e337c0db857d0065039e0738c7483b7077c01940e781ce037606e8001192607741bb904d19be076c4f0803283b7000464981dd06ee413466f803d032213ac27484e708d2119c23684d9043a086c10f809b198e1b1466b80230d5601740ed8cd71842000464984e7095612b426c8ccd082e0fe459a8297058a2da21bbc001192600f40ee819109d6139c234846d095612b463a8377043a086c10f8c210136331c0ad802300ba0de47ff83ad85320e26162895886f3335c66384e909b2337c36286ab12d10dde0008c9318d227842c3803683b73c7474083c90829075e01f90ee81af15dc2d84003800632a2037c59103b500962bd83d28007091c66d400183320004654819300060094660806f0b2e035c62a824d0492336c66481db0462075a0edc46b08d215dc7a441d786b6020206bc59708ce261c0ed8bfd028631d447380d680df00946608cd300de075a0cfc35b199101be0378bfd004a000c0cc846701ca035e117800680df334c0128cc100060664233806d03da0b0406b822f076230ac666402586c60004654802519b6166c0c9846b08d201bc2de85630aee15fc01b406f80de000c0cc84e7095202047d2823681db16f4307406f800232a40128cdb04162ff42cd80030332183c2de83630102248c11b402581da0004654802519a6165c12781cd17fa0024027802905721d54389806f01ea03a41d38ccf12560ebc66640ed800232a40ec8cd3004b187407a8cce800700940cf8bfd000624840768cd2869f01240904003833e2ff400180011952119c2cb81d9028631d47d081cc833f03bc001c00301ca067a1a6c5370de1075e3128cd6833f249c00140d780520ae43aa8713000232a430f80d719b63f5462a40e782862ff2001c025000232a42338c21005e0ae43a687550e121c4c073819f17fa000c1d381d7199a4574024892083af00046548597005e0ae43aa8ec70a5e1d34384802502860e9c63a82a10526337c66281d706f241b466b41d786e60294002858c800701bc0a1800318ea0a841498cdf0b1a33120cfc5971842066423381db1f7a0b0466682330aee16c41d383cf033e0fd466741898d8615fc7df40e799a600940738bfd028631d4076c2a11235039e61080011952064c27584e708d211b402e80e701da333401f802301b6026a076c377075a15ba073c38918ea00bc15c87550a5e045473b80db18a900960298bfd004a31d40008ca908d6119c07381db1f7a29ac6668471069a337a073ccd31236119c8c640d383ae0892029c025124100de66f80338cfa334a012c467001900060008c21004a00cc66680370eaa1c4c0698bfd00a6062462a8245198203b4073418997fa333406c80e780de0ebc66740d381ce330412280d318a9015e0a180e517f900060128033199a00dc3aa874d0e123a0c48c8199031202741a78001060a119c00380ef045d000666383651d8e0d541c48c75000224cc2c78cde800306f425584ad058a331400080fb031e1c04165805705663152499c46b08da0b9c14a828c8b1f39ec1fa856f81e2333a1c4c46708da00ec090434f804a00cc66680370eaa1c4c3a687091d0624640de8467095612b45fe8053028601bc63a838906aa0034150829319be0b146628e9903160b2c2c7834f0dba336a1c4cbfd075e333c04e819901ea08bc54f40338332119c236856f126600cc1c4897b17f90e2623584671f7a334c1c48ccf0c4619f466b8cdf15d71aec7fd492b89ce119c26c892a8713331c274846709b20f241c48f25080a337c66b823715531b140d8c6ab114d00ce499846703622aa45fe8fbd079200cc6694aa988ce11b44bdc143024231d20d8c56f184200bc0d88933807e0124496cbfd1243050c63a41b1999e1d5438989210362334a495cf21071106c631486230c3a19f46608cd719b6337c35e857f044606c2490c4671f7a45745fe83a700a601ba2b7c4671242333c2b78cd31f7a249e5fe89238286239c63a4921808a119c6ba840719a6404448dc67d19bd15be2338c2b0c46335a019c67d1e4a337a012c02508ce15d42b78ccd19ae30ac7e98c20804b384c0128033122e31d248cccc90486096c66080e118a9022e36e86ea807300e4234846d011642c248bc46708da0482473c46708da4322467cc7f0286301a465cc7d02863012462cbfb028631ca45ccc7702862ffa456c1af054d22a61fc8d269147151c2a4860c91430fdc695489d97760dcc5e841a18c1a0bc40d0434d8af2) (ReplayFast.packedGroup 6 0xf605382cb05ba014c0cc826f054a067c12084ab095a08fc01e82c306ed00f611f80a705960b74029819904de0a94155819f032609040f78265013a0d5401e8c6b0b3606dc1198276836f11ac2348f4a807b014c0cc826f054a0d5412082ab014e0b2c0bc83510dba00f46a180e30c5234e20cfc26f095612b4162823b047e0a2a029c053036e014c13780a705ba327464d82cb033e0aac0f78265013a00f4127805d044a08cc1ab82778d7a0c9a112c5d10b7a0892127c26503da3f5411f8c4c80a709041598191014e0b74165826f03de027427584e708d211b411f827706f2014c04d8c6b0b36093c0d48ff4849f312c127814317ed014e14f826f095612b416184071a9a0d5404081a300a6261a203c3571d2d0ec60bc835086f3064423584690552346462f85870b363f542b181d50b7a34443128d1484ef0ddc13b8d191e3e317a1bbcc611e3e348213bc27718d60d542f842b3814e0b74165826f095612b4162823b047e32c4145ccb318a209de1aa82b2845314dc37641b78476323a0cfc2411949029e1378085014e067c3a68fd3036e00b407d818f031a12ac25687710df21d8c8ad81f3047e16dc2a0823b047a1c04027822519620b146598c5106aa3a52112c46b08d2064c2cd81cd0ac606ac155857f194506de04280a7033e1d347e9846b08d231f46388191053e06dc37c876322b607cc64485b703b708ec2c18c730b36158a0dbcc8d0c6e09ca0cfce850e1207cc29f8272814f09040428c8b1a3203ec0538ca51fa61d34742870903e614fc13b40a7810a11ac2348191053e353454486f90ec6456c0f98d470b6e08ec2c18563197a014e2cb867d1a8500f623584670af21af432f40338afa000427584e9095612b40198003007a077c0d188b90eee38ec14b8ce50602029c670403d800600cc000803d00a60b02092c0f507a5014e0c8806f0ae20d94042857d031a08a410f8ce519ea16ec45c829719c20b4c31b81f30ec21f7c2c585ae807b000c01980010582014c5ff8c13043600f4602405380060b0400081250286014a092c001010a15f40c8829d052e049468a8d0505a6067c2cb85911976094c6a3419f8c6e000423584690ac616dc0f98c1b0ec104962b88031000202141fc85b9007a33ec31b81250e360292092c3650afa00040c68e710fbe0dd42c583a70b61014e6448c77043600f463e400380660dc404e857d09ce119c26c826500a6105c092819f18260fe400181b715e2011c2388bf88007304c1fc809d046a45941488bf90006300a0cfc09d09b20dc4273841704ca0b0411a9165063a067c0a18c88833f0fe45494125800200cc02981d5024a050c000857d03aa068c32184e909b208ec65d8c730eee1b140d88cb0824b08ec5fd4053800200cc0c8806f00a60754092810d04762312092c1d50002049414e8c8b04a631ca092c0010482068c00084eb09d212ac2568c8b1a3238ec14b83011a0e029e1698ac480a700cc000819100de014c053829701af090464540a7832201bc00080a70ae20d9404284eb09d20c042be819108d611a425584ad0482346468382d30c6e035c2db85630b2e0b1453940d7848206340f9823f0ec208ec63587df197a162c4c3405388e2014c053c2290581014e08684671196056c4b24033800202140c889e103c200cc029821f00de035c09280a707ea000412080f11a71029e01880851cf61e443908241014e056c68c4125806233940ad81251cea39ea092c3f5209633b206bc19100a601bc4f0821f006607842b88365000202140c6812507ea067c67a8ce518ee33b42dd8297079e338406b82d30c6e162c38281f2833f0004120819e83770904000419f832201bc0f0904b1a7104960f081250001049e1208d06824b15c401880850b660e9c1ba87910e42029206ecce500af090468c40538066278404e80ef046900f61fc85710062108c1ba8037874e16ca019c9e1053a0a4411484ab095a00cc162809d09b20dc4273841703c200dc2388c8907f229e201bc1e108ce12ac2568033058a29f2019c1e10449000e37a8e7a8003119c0008c93000600cc01b89e1229e3ef41138229053e0a741488ccd1842335c66f8c75231e331201bc0011926000c01b846b08ce161c14f8e8880672ff4001800119262484233846d008e0a7409340038002324c27584e909b2331c029803d00ae0a8c14b8cdf0602000c11581a319ae1b14355812506b62a6a001c0011926014c02b82a319be00cc0008c930376067c06e8cc103220754037800283770004649805300ae0a8c66f8cc709d213645548cd6833f0004649805300ae0a8c1bb405798ea015c01e4125998a12ac2568cc905860b345a7403d8376119c0928fbd199a076c6108053198e000464984ab095a00f463a815b12ca11c466f8299033d00f60008c93037600f448b419f9c2a0e22092c001192606ec01e846708da04840ed81251842014c6638001192613ac2748c7502b600dc14c8cc50602067a0edc1bb198e308402980011926068c0e981e119a6076c63a815b05160a6448d428b895612b4162896c83b7334c0008c930546246a0ddc0530002324c0dd81a9122e24b20ddc0dd00a6000464982c1046a24b41518cdf0066000464981af01ba3304760876b0005067e4ad82cd033d04960298001192604940d68080824b119c23681210249)) (q (ReplayFast.packedGroup 6 0x3e6c10981a3036206dc0dc815b048a319c1d681888373091462f41b7848a312a0d8ccb90147189465d40538006000430a803300a6068c7cd405380a6090c1228c6080a711ac23684ab095a0b1c1478caf196232cc1668a72807b342c63f84e518c100ce00180010b920654132809d0066014c1578239007a06dc2cd81e501460a940018001059609e417681b11fa6326c638815b12b106c63a9835d0332090c68580d718fd06666588c7301af056c18440a384ca000c00081950b92014c157803d0066027411c81b70b360794053846d095612b430a8e49058e035c7e987550a5e028c1228e771962056c63940a398be312c0ad835b12b9014e001800100660c5c02982ab014611ac236828f0b92099425584ad0332079474d82c6833300cc18b800300020c8c18e861509ce12a478b834d085d028e051859b039a004c30940a388d611b414786150b9212ac25682c71d36028c637867d18cd028e1228cbf0cfa32e2029c003000200cc18e85c9032a099414a803d00a607940dc40538006000414a8033062e0c8c2cd86130026073c25584ad00a60b0a045cc8907f23202019c003000217240ca84ab095a022c05182ab00660adc16182e91f3500ce01e82650065035e6268245191d028e1758f9a8117000c00085c9032a099415282af1f3609e415b8033007b11ac2348892806707941604003800600cc06b803d011608ec11f823d014632cc2108c50814739bc1128c60811700cc01e829103de099404e8198807b00cc0cb80d703de099404e846b08d200f40458299014616f40ed40a3991a31f427484d919121b1411a81b0811731f400180d7010a07bc132809d18e20abc1178fd30e9a3a141298c8922b608fc1678c4b084231fa01ec03301ae028c0458fd30eaa14bc127803c84a716f42bf86bb0bd500f611d823f047a00f2127c0852271028e04e80030066065c06b81ef04ca119c14c8007034608d403780a3047a056c0c48d4512ca11c469484051e3906264ae867d06b63492051cd1b0cfa3442003c467000d022e04e81ef04ca08f40518c9c807b342c658913518bd000e019800305220a5401e80a7011606246518627193d06267e987550a5e0624313823b196e08f41128d1c831302142338c891a6602940cf8fbd021f050c609408b811634fc3138d30814f00bc0168c70807b00cc00182950522065c06b806f007a00b405381891a61029e0cb806f010a119c254849f011632847e987550a5e02941f783f5049e34a2045c23d0cfa349411280a680a70d5c045403d80a63212001c03301ae000c087803c849f43bc845803f07b1043e642819700de014e3148c86807b32143138c88800700f4001815b1a1e189c68a400389b20274273803d082a07bc132823512ea000c68783f71a29000e04e84d903de099401e823509ce10544ba803308ce014c08782991e3a067c6988d3d0006349a0cfc3f51141043e0168085021e0fdc89c8ca30e3639cc15c410f9a6612c464f4053847a027426c81ef04ca00f411a84e7082a25d4019810f0b4600cc06b85f504ca0abc16081e503da01740cf805307ee34720cfc2b105dd043e2d1897508ce25dc254849f05323c741e889730cfa0dcc697403d8066065c06b808500de00f4698810f0532062633e8d3c821f343c0168c9f0ad209dc3aa40a386b645e201ec033032e035c037803d02b618a4688403d832e01bc016808501461c6c739803d1a2215a464d867d049d00f6042802d01461c741ae871b1ce6027401e8629032e01bc2de810f1fa63282087c5830bd61a94187403d832e01bc2de81ef04ca11ac234822f035e158c2cd8629047632e2019c0d7007a07bc132809d08d611a463d803319f6056c0c48d01033e16f4129822f035e06440874253905a01bc3148d02833f340404e84e709b2341411a841512c5062601e80d7047a33f411f842118b9043e2b1859b047632ba019c02d010a07bc0198c991fa61d5429780a3005a07bc042803319323f4c3aa852f08ce12a424f810f0312340405283ef07ee3414877908b001e00fc03783d88313043c0f78033013a06240cf85bd0b023efc19185ec833f07bc132819984660d840404189993200b404283ef080a34143e18ed70ea9043e0f78085006632640168cff0aea384c3a687550a5e3b1c0878d09014a0fbc1fc81891a09043e1b2802d1cf60fd468080f101c6300c62e810f1d6100ce14f8d09033e33fc0198198833f067c0a18c02833f119c7de81998cfa340a093ccb104a6346206bc0d70482066206bc03d01ae049c0cf8057052a09046a6424f85320a4468d419f807a035c093819303de11ac23484670cfa067c1488d110b2e07542be80031556158c6868f1d0bbe39a20cfc03d0cfa09040cf422588d611b41739014833f064c042846b08d232946a18fd30b2e1d34742819f0b6e16e42b185771a8d067e0f982cb047a067a06bc03d01ae08f411282cb049d067e235846d033d08960ad8085044909de2979138849f11ac2368241033f341c80a8d20807b07bc27584e904de00f418282d30602093c06b803d05a613ac04e830509d207bc1378301049e3f8c154826504ee166c0cf427788ce06dc11a8006849f0c140f78265013a056c4b7822f0346256a112d13909660c220cfc23b18e5066611d8cbc814f08ec65f40538326348468f859b036d) (ReplayFast.packedGroup 6 0x12f479a81db0571163625e9007219a0ae22bac6031a9115be28585208a832c345938307130514fe2338f7121ed14be00480130171139634b8300885b0db41b7842d0041138e13f8e9c89af0dc47f0401fa24e281a007c00f003e04847f144b3866a2fc2234c4691ffa0cc452744b18a3241aa242c467230911a67fe8a28884316f471744078076047a1fbc547101d090612086d11e9d0ef619e85af0eca19cc79743b78afa16ba0e5c1cb057d0eb6711908d04f2072e2cd81ca8713430478143878d3218e436f43798aa63a7a1bbc69706bb144c88941cb8396073433a913086af116c2f3841286ab256453f8a73060e426477e91330fa229f42ae8f0321321f4c3c2864304a629e4243850f056229da1a8ce3d0e210d36004826d03521032194c3e31de10c3e2248f1085df1a7418142eb8ada0a443c585d885d3003444882a683ff080472b81ff02ae13ca173d0ff14210b767718402857332d46b3815c856f0d2444742b385323ffa148c56d00620dd2114c583043e31a4202821f1d0239a40ef83d8844b144c20a419f9d4e1074885408b8cba35aa02cc05902fe022a02cc6d70522022c112819f0452061402c404f814a013c2c64059860e1a6c34e86d506c20acc197805885670c1c0a585070d02137450488cd04a61bfc84c8a07140a190c3e887d3090e15743c28a0302c20ac622583bc855b0c1c0a58507212a3c62155c4bd1ef90a461b1808a804b00942d9428b80122ba213bc0b50829094e22485b51a75093e0e182c68247048c2124247a19a17a2120c00b1129022e36b86d3044a067c11483070296141c34c869b0d221a7427484dd0a4622c44578ec31646043c25e808b021a41140b0873f1606205c78c8d3b0c862c7c7be8383026a158c11dc337059108a634e8b0d0d3a08a40bf89fe84531a74112819f0dca2c5c73c87d11c7a3b2458a87cf1cca1a6434884ed09ba05240978ef70fea0cb405d86d5047606d48228b011dc208a211dc12f0fea02ec73c87cf1cca1a7427684a3045310d40a08b12844b08944c186e5131508964c1819f0d3a26040bf84911281085e09c83410909078683c87b083b715ec2bc8d6283630e3c8bd8487016a0eda0cfc691164e067c0bf8a0a833f1a4459386e50d2226345a186910d3a43ec58c405980b23742087c6910de1022e25e81b480b337bc120824d1b0e450c6e0403d88da45da019c19f115234ca003cfcb182e2b7a001c03d0006000402c82e906ae022c19386bd0006000402c803d05d2022c67980070066076c0fe81ff09c6004c305408b8066022c053803d064601641ab834c814f029c30d86271a71029e6a386211a6501660458033014e00f402c8323063a00cc25584e90dbe022c1258d470c4e08a469c405980b200cc0018001021e33cc124824b18d5043e019808b014d016601e831700b102a625584ad0585029e68f861b1a41022e01e80030002170c10b8ecb0006000401e808b0066029c124824d1a41029e635824b18c1022e10b8a86807b001c0198003000206542358469095212ac05485c3021e00f40458ea90b422bec157408b88d6119c57582ac807b02a400380a701160ae43aa852f0ea60d74001800103c200f463f81b11a1507860548007014e022c15c875306ba00cc00180010492092c6458d1918d606c60ad81b0836f11ac23381b683170abc35d8c32821f02a4003810f0d760aba087c577055e035e23584670cbd02a600380a701160ae43aa852f0066043c06b861b0c4e322c68c8d3902b6062c05440d784ca027411c80a708ce34546448d4702b6188469981e101ae0fbc05441e188ce25dc2358d2b033215d42bc865f0d4a0ca2087c033021e3dd20d8c309059639520c5c46707de0fe469680d78af60e1a045c00700663294045861f1941022e003808b006606c2045c00700663294001800101ae165c1238c8e800f001c04580330006000413282c10426062c7c241db83b632f41228c6a83b7091c1268c508373091c68340078346001a0dbc6bb0cbd06666448d4b08e234aa0c5c08b021f00cc56a408b8066000c000809d09ce13640db8189082e022c107829f13c2043c0cc818b028630220c5c46707f22bc423881431829043e0878c88811702740db8189006606e40ed808b033e056c0c58d2b021e078411241db806606dc0ed81b8844b119c4b283f906e634cc1e7895e83b7027426c81b709ce062420b803303b6056c645861b1911076e4b081a312e906e668a861b1a3106de00180010426001a0d8cca50c36328a0ccc61b1915062e1fc861b1a59035e0ca846b08d2035a0c4c4e708ce136478e8e81078e105206bc5c314bd028e0058204809f14bc3b840338066000c000804f041e3e6c02cc3110101013e0198003000217240ca846b08d2013c2cd8563035606bc2c384d71d423e6a027c033000600042e4819508d611a4027856300a706ac0d782c0809f00cc00180010b22014c165804f196231cc65c819902b600b43bf852f1cee314440482130145013e02985910b1600cc001800108d2013c40482c1036e06e40ad8081227a25b2027c00300020654234846d0426068c0d681f50046013c06b80590312062c64386251911062e0ad88ca831312b42558243119e0bb41c440d7859606dc0dc80d70ef61d740c540538b2200cc0018001095612b430a8053065a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c4cd814d010e0cec00f86f48677007c04386e3139e197c4e5408782fe007c4cd801f129a272c19d8515029a021c89389ce810f2124425833b0e02262200fc17f010e0e24371801f0b6a2de200fc087029a0e24371843f003e2d0221fc3390dc60c5419d81830a0a09e46a88e23101a43e40aa86430eb60ce413c87471dc2388c6a887551cf21f4c3d0866d22e219fc2d1843e8eb71f94135826d054a1d6c090443f8672355c43a8a3f13c601f421f81ec8eab39e43e78e6514961d5409787f501762abc21a81c305e1021e523814907121b8c043438982fe0e223aac14117d11d1e27684ef05f90e26374814d067614541c4874716ee053419d851507121d1c0c18e790faa1d243aa8a168e8f39e43ea87490676060c3a38b3f140e1d56531812f0bb61fd23a3c33d06223544452800f03ea07dc1d68701063e153482a438996ea291c19d8515029a04bc0a48bef126224bc59e83890e030ce413c80a90622354433a908d114a337441a85c90396107418f913d1fde0a9402088188bb711242eb862e829b05fc3808747134e05345d586e30bb51c063a3814d0676060c38089cd1f2e1f3c57986e31dd6273a380c747029a1c0437190fb02fe29223a3c14d17522fbc3718746829b1d944d3814d0ea91d963b287550efe05fc513477f8676060c3bbce790ee3175c22487d50e921f3c7328a63112e18be12482610c5d1d963aa833b0306094e18382528eab2ea43aa833b0306272c183875d9a761a0e83c880a896702ec7e8433b830a0cea043c08717e10e265f8866d0d0612cc3fb433b8eba0d843b2838907de02dc5d4833b02a61ba434b82fd16ea09e459e47658eba0fbc05b8bf11396371c523475d87de02dc1c48ba9126224bc59e836315ee2dd405a83110d3a0cf43718675211a388c13c87790e46072c305913d20760a942778ea7009245221c4c36107111d560bf8a468e3b110488d4389830a0e22376c35b0dd90e261c483ef016e2bda1c4c7550dca0fbc05b87550dc6272c5f78b3d016a09ac5568507060e1a140d18eed0e3a174408683888eab0fbc05b87468ea717447764747830a05fc5f88ff9148d1c7615782a504de141c183814b0c862b7478c880b102a1dcc39e82e3224a058a05bc0b70e0a26d40a6c17f129a053438e86e3221a273238ec9b502fe273c3a3894c8e0b060c38285270de22c8c04090fd152d1c4e73c87cf15e63bac5e94705816e1c0427d86e31cf21f442ae878f0f9e39947a3817f140e292434283070f661acc04e85d113ea3bb44f147019cf21f3c7328af31e8e05fc7758a4a8dff0c1c5e846ed86c6374224ac0c509290dde18d83768bdb19b4341860119a2426210bcaf3232d07062d18c52816f060c2f680b7134e26d437689cd038242643e78af3232e273c10b82791311070637689cd06722124425894d213204bc3e78e650cbe273c34e908d131209e440283111c46229477081cb05fa070489e8a5304ce051c0aa8ea7054a059c01d80bb1da240ca376c6ed0deb33bc4c446ed8dc6273c32fd127129902de05b8b85016e424405b85ed0cbe1b4e6778b228cbf227c05bc17f016e060c5138e790faa1d243e78e65025e1fd405d8a63028209841248ba3089a3bcc5c840b782fe02da1bcc5270dd102de2f6833906f2149c0c18e790f9e399432f82790ef20c4415f80a90ace1b4c376887514961a7433a88a5106a0eb466e87230346099c20e84ef054a02dc02491490c151bb644b80bb067209e405482bf06220be43bc86e9211a229441a83ad19ba172478b831f0346099c09a844d054a048401d90328da739e43e78af31aae465c524465f8306197c2f646c382261f7232fce790f9e399450388970176298c3ea8749003e2d0484685f50282092459b844d1de62caa1bcc5ed030605fc37183790bb72eb46ab8a2686f339e43e78e6506720c5486986970dc6144c32f8a4b126a225c0a080bb17d20f8c228842f222a3dac254839f06f214842ed80b39d4e02cc20a465f8cbe355c19c880d09de09e415f85130d260c54869887513c644f40e181c1054a176c75380490082105a32fcd57140d0d6627d83588bdb060c2f6865f21211a6e0568d9c8cbf2ddc84c87d50e921f3c732899b0cbe04bc53187f50d3609241308ef316c11a6e09787f5028202ec2268b6c8cbf05fc50b45ed96b205fc3718b79133616d66ab8a1686870cd47e64183977e060c5ef89c306862f8c0bf8d5714850d0e0c18bdf123e24741a18a43177e16d45cd86e317c213e429687cf1cca17b41828b311386225c5788de901762d94305c33d211a354439182791c4617240fa84ef02aa072c78b8f6f063e44f42f8c7eb206517b65988aa10b6a2e6c1a18a43177e0c443718be103062f7c27c852d0fa215744e1814902c2058c086809d0bda068c6198eec8bdb16d45cd8bbf114a2d922ecc14d065e3c247a345b58b6a2f840c18bdf0686124452145b58dc62efa1a1cbbf16ca2cc409c867506860b0c2da8b9b0dc62f844e1830702961a140c18bdf09f242643e787d10ee615743c787b30d66027457885d1111516d60a98bbf16620c443918b64830716d45218183177d16d60978bbf0b6a2f843728be30d063a8c4e145bb8d0a45aa2dac6e7177d0c7611c822f219a408a04cc09905e50af618e8c6285770aec15e8e668b633a1c440458f8a12) (ReplayFast.packedGroup 6 0x25623383170d3a3dfc7be815505de0254104821501ed135639c873f0ebe1352543d079227529f602789208e2f13fc834456987661c5c2b44a79842639a2535c12f0fe904f609e842a94bf046c3a049cf83ca078c2c8906e8c831a543208e1a91272f544e7454386da0dbc44941ff8b86150c34b81fe947f28fc6724a5d83aa456231cc6391fe12956033840c94a70dec73047ff80b61ffa26ec7e30cb63c72101c4dd0405292e26f8f2684a309446e24a498b220bc2523c50f03b5290e20e82c48087010c0258416947f000c6164a279a3634342388c7c942f0e9c1c54a07874e0ebc7108df08e77164439d43db84220f6a4fac3c71d0d278e2c1821f18d106760e9819c93c30d7c11747658bd245f43b249d5a17a28ba2e5c5cb2285273e5eb8bd9088e2f724e5c9a31ff226ea4e1c5a712910d7e2e18eaf06be08124dac10909e5269e3258920933728c42eb8a38853f3abc749429d853e0a7487a45eb8a9615642f547fd8a0a141c5e144d588c2248c3fe84d48da32e143258b88823f047c36890288eff11441f190d10a4116be4cd8dc70b5d106620c88968b5f16bc0c28b448b5f266c6e38b28844717fc2d742218a16088c110877e933719844cd86e702fe28224cdcb25125b0604500435786f60d5a407ce451259002600481a5101d198633086ea8cd3192c334467781fe3df2127c677049d212613c869306463b7485184bf1091262620e8ff691433dbc87588a0930f184c11a497b8c86196c409804e9267068c1918932919f0f8c2288f6b119d25de8aa917c92eb09e44044935834e08e2329c653126925ce01080cf0aad25a6321835c92cb121c596496382a205f24afc5d10c5d25366b68e86926b0a04227493385d2411a498c53707a501ee7a6845900f62b02497c695115124b63e282fe92571eac721486189de2182445c42d189d1bb6191888a8af30d843764357816a0d5a2b4c0290ad10a461fc8290836f15fc0db40d78af2035a493c2992015248e280918a9243007c4da4193832640da48fc34722c124761888a5292370c4489e486189ce218234fc45523010e0e75983d88543100c150848685f7070c15f42ab8d3e42ca11dc509097a147c2338f7f05560f841c18155026a0bec33b823a8773055c1f38e8c86ff169c1dc42958cba0dfc65a429385260a540ae49198cba0e0a481c1db0b59239e08e813e919f1a6c07b48cb8aba1e3c0b090d90d5d15be22e850908ce0f8c2b7907102aa1a6c85a8ea690931a5c3f8884888730f7c21c48c58cb6411a456c59b0e0122a61918e1b1db90bee72282fb0ac5228679b80f68b7f3c8c7154439887216fa44acea7004607d417743ab9c8a0eaa21dc43b112a3d8a44fc3810919226e23390cd11352256772852a912710bc010489181ca08e2447c37f09191d3e201874f090d1ff61b883dd081d12863fe82a6866f09e46a882bf203602a40fb83370941222e32c88ac90130c5c404487589d605f2425c047047121267898e1a905b02d46b9480f80ee1032227c3231889073622783e31f9207341cf859b0bf520260d18c490ffb2754152471f889e17ea334c5010e3e19a438847f788ba427a0c9c1930322078a3f8c13b083a3a9c85340fb8aba1dd407d47dd8bca30f23e1c65319cd125622084948f27190c388478b8a161dfe2278f0c8ecb16041ea475b82723372261c0211ea235c4261475581620132389c0cf1ee635c20ecc1d90e0319d41a58c568dff1b04378410f8cea0d2c08786de817311542268ff3017203da37aca7b14ee1f8453c462d8aa618b207dc78f01f51b4e6878d110c46345232fc355156118c685b8b93216e11045d2462d8ab2183a21fc0cf14b906fe0718412829b112431840fb85be45a478140b787be10f428286010a36052c775868b0299021e043914a809f007c5ac801f009e02dc07d86e117a619b45918cef0e4a28d207dc01f016e013c369843e816f007c0278b85016e007c5c286e117a619b40df80fa816f007c0278bcf0e26007c5e780b71cf21f44040879f164613ec316869115da0d2c09c867506461a4c22489051206197c5e383df152e068c13482c71e2e0ffa32fc6910646033c304860702fa386c3fe8d528c5b007c5e78e790f9e39947a38a348b5f10f43f8404f803e013c5ac4025804a16ba027c01f2122007c852804e8b6b460c75340b3862e4482027c04f003e2f4c5e780b301f6060c8468347120a240c591853704f214545e386070b6a0c146a887230e8e02040fa81551ed6008c79b81ad152e07d418f8269219516d60c18515178e2f444828903152e423430382790bae337425b813518820e847b785b501020c5c1348c49201e375a2dac1a904ca07b4040917d062e02c411c4515a0c20b86573814081672f4c1a38bcf120a240c59180b3075907c6355862c816709e422e850b211a0d1c34e8cdd015212dc09a813b057e070c05983e31882393c29083a11ede038406a91830352105483681ec81673c5c30782ef07ca16f4059404f803e2e1400f804f0dfe2f445e78d3b101639947a380fa809f007c5c2801f17a2013c00f8bcf01f7060451a404f803e1bfc283868502960cbc2ec8f470fb203ec3a181130aba1dd43c7816305c23c640f8804e887f007c0c3438987d2173a19dc4472235053640e88210f261eac82c40879016180c421401f830a)) (q (ReplayFast.packedGroup 6 0x461c04e836f115a386c3cc880086df0dbc26148079dde39e2400c17d0dbe031c070898687e702d41f947fd82fe439a3fcc17f21211ee64ba84b3003d1e5e321878184de0aa23afc65d023a0aba39cc3070f661a14359809d0ea51c8e2b187179cd613442e485bd04611c1689988a6853b13e414e46ff887a2b42368c0951f4d1aa604a8e488d070254850456b812a15aa334c13b21d5182e04586fe801f025400745af812a3f722c6c01f1469158604a8edc8a9f02546a8425d812a09721dcc0950e450aa604a82a8855f025415742a7812a0a9a152c09505490cde04a8fe2862f0c5c19b43118622182a120d14d0481006e00d83b88a5314242c644ff80e21fe226ac09510e10d4e04a835289430254250418b812a062a0d8c45b03610bbe1778f588967025489f448b812a30ca239c08b0f01118e1778f0488770bbc618442589ee10ea114c2291e390bae1fc82ea875b190c32d83ac883339e43e987310f0a1f4471e87cf0a2e112c2d383bb07510fee04a81ad055e010411743f38fba08e21e1ceed045e1ae41af43ad9026007a07dc0c501f5025604a82ee8753118408a89230f7a0ea40a243a5822a2542119c0b104650d3603b834c83fb33cc4b181fc86d305a470b432b9c664262193c34707590c963e680c700450c6618c8704864705242124319829610920b0c36908c60582177c36101161bc215dc10d1d9a007a150c11d097e227a14ecedb21310a4e25f888e84770ac40a18e8b0a5108b6388801e842b052420c41618d0a052c3c140fb892a2b9c7a9405f9e521aa4521405b80b6017c728408b82c20d84554808b06c2149c07d85af0dc22c9a07dc0fb012b0d8404a40fb82c2022c1b08aa4811705841b08aa906c20584496836114b603ec1b0816101160c140c086a51336287c51882092296013c40a873d1e060434446807d13b9021e21e85070d0a052c04340fb86c2296c0c083610d4a0c9c05a845d02b2142c3758161011601b44358a1f119a013c25e8293100e0a8448c8a2f01b6169c4ee8a1103460bbc19686dd01f6459c3cb90c5146508263258a8883f304540a2416186c205844c1836114b60d840b081f90dc226e418289a314a60d840b089a303f21b84193808b01ca14cc29a80f101b626e40978841107a08241508293100e24644d7899312ba0bbc36e9167116e26ca0fcc36102c21bac4e58319130505861b0808b00da0c140a482150dc208b40b0812f03f21ff4245810d111a01f453341f9860a0d840b282150dc208b419281610a1212f40fc422d86c2296c10a86e102920d84045806d060a0c9c097822d009e08ec3fe848b021a223403e8a9b150e2a1211dc3610a6614d4045830500da0524097822d009e201c14980f101b6150c07286e10542246411d890f17122eec5ae8a9b05de1b7445b9167179508ee0368149025e08b402789190a6614d4403846701e2036c2a180e501de147c14e8675100201fc2a782ef065a1b747af91670e860aec11d8a430ba20fea177c675057e0b0c0e1841d1cd60f9c85587dd08290a765a38165227639941738f5e842b0d8429382150dd508ee28388ca845b3ab408a8d588413142c3428361011601b418289a71242118427f8717101620544088e530f720f742398371041210dc22c83f3135d088655e83c307490826207822d0821022e1b0808b04421b844c18a5b0302251c4dc830513461a141048a7d0d061c5a110c36101161bac4c183191559022e293836101161b8410ac5af012b0c8c040408b830214cc29a853706c21ce4045809514b62c9a04ac215012a296c50040958ffa147c182814914b60cac5818161211a0d1c04a864314ce2c7c13485d70d5e202c40a8e650e7a225c52b8162842b296c0fcc1590d3a0c1450081610ac215bc581908d068e08520b0c04f1f62464a045c739030214cc29a853706c20c1419283270442022c51c8911121e2e245e18b5d0cea0cbc28a903d1796013c55090a31311022e1b085370a6a14cc39c8221064e0c940c083050cd2013c14e808b13ba2844436886b1462287c1348675229644ec0f681e3102a1e942cb873d12061ecc851809d131203dc2598a3281170c94193829d05261ff4182823b02c204340ae86b50116190c32a836b03f23d7c3a1878f01f61abc2eb8b8083f319d41968fef217e159c15f86750586019c09a8f3704d2070c0c982331cd607e480641618cea05243ec8161065a1cd42b38ee105860afc732813500ce225c05d85431e6e03dc13481cb086644a211dc2ef168d0886193832503020c141108a3917122d74197903d009e0a845504221864e0c9418282210cd22774508804f034609a41508a9e84430c9c05a83250476135489d8e65112e02ec07b822104d244a211dc1490a3a0c14027919304761a14368473986c21baa0b5c14902d6059c1968f5484770c142308501022a08ec0b0822d0e6a1ce43c1875f07ba2b0671a8922955f180457f433386662642556c9cb155306044a34aa5830228e24c4cff313112a8654d826903462a7e0f681e30386240a544cc971d91296e18b808084131a9418282cb064e264c1048a538eba26c2104c2a112ba09a40d18f5d206608240f644d585420c9c5428269034640cc0f681e3196a165c52942efa2763994508814b05960b9c77b423b89aa296a10ad093047508260e18a531969) (ReplayFast.packedGroup 6 0x95c11e87df1de6169451e844306150ac619587d314061e141584323828a0a6c0368c8282bf057c4ff416982d214b2185d0dd0a59057e7758a0c82533bac52840a38616007c0af81290686057c00f8e170fa61cc409781450f9e399444b813109f61f4471e847506ca1d6479880a30dc61a943ea874915e604a416584610a2e0ea433d867d0646451c3de853d11821c541b38443072d0d0e3718e170f9e0d0c214430b803e057c70b87d11c7a04a405182cb09f60c2c3ac847506ca192c45e83f08617045400f42eb816202ac0cf8f3682bf007c051812902be0c5434b86e3059604dc506860109f614b43e88e3d12461f543a4855d0f9e2bcc409864d0c8e190c3368419022a04dc42d885d0d4a226426986890ece461c4f5830b05d60d743bd8a050fbe1124530415f8252007c09b90b9102504a6051815f02520da400f8e170fa238f4165841f0dc63b241d488d311aa0c8a20fc8d911b60fc2094c01f1c2e1f4471e84fb02520f1613c84a10672153c4ba891b003a308a094c3390a4e0c9c09486e886d30da400f8137143a1b8c08a918914350da600f813709f60da413c852d0fa238f425088091236229443f4369826e0c9c4f4415f86d2057a1d6c09509c5057e05185ed078a107c1d6815e883f04dc50d43c58d8e149c374833902530eb487c4123826e27fa051c0a30dc604a4091801f078a23ac47783f187520c8a1e2c7c7003d0e9607b8375886e18ba094c01f024604dc051811523121b8c51541238252028c00f8123003e44cc37182cd826e282a094c129003e048e70b87d11c7a15743e78e650296118427d85171026298c0918897230e248c16880310ae21e0c1f88f390e3639c41d483748253028c371812882bf04dc4f689d9069a24ca094c0950296007c09b84fb22660e944098e790e0a279c32187d104d6068c2ae82af054e057c0818121013a002c8a983fa814704a4051801f059a23cc47a83c5074e0c8e70b87d30e621f4471e855d0f9e39940a48115102604bc44b91870646248a1e2c01f172e0ea6409867b08310da61b4801e8647191c0a2813101060c8c8a343978bfe2b8c315868905d50c8e018870d0e121bcc1398464859b007c1b48129814604dc51689ff003e19b409b8e17022a204c8ca84190f9e1f443ea86430c8e193451589db14422bcc2ae8e3d0e9201f44918a0f0c0204dc27d889909a61a04344815f006204a422483f913de0704315412990d221944338a230f82162c26a40a3803e028c0a584fb0a2e04a470b8edf0f9e1f443e984291182230c732855d1c7a1cc479887030eb211d4531812f112e0b3433d8031028a0ea41cb813101061bdc8a3412989f63f941e240a38146007c1bc8e170fa61cc43e88e3d0aba1f3c7328edf012a052c23084fb0a2e0454531812f0646225c8c38923075a0b441668397026200c4041836506e21e0c1f88f390e361bec492882d1155028e04a814b003e04dc0948e172266204c3e88a510c8615744f489fb230e09a40d1809d103208bc49985dd014504a6094801e878b04dc50643258aaa156c306842c832f065c0c882a68633185c6ef43059cf22c04584874f090a2c22119c4a50cde06d210bce79042e1f3a048c397012104de09b817f160604dc0bf87fd00b22bb42fa82331da602ec0678b21084a2c7c06a80cb01c604e41a481531cf21f543a487d30f0a1f3c3d288af1162149c42286f11f860a0c28983dd064a3c5418c423382fe04dc581817f026e39e43ea8749115e22c43fe805902720d2c57685f5060a2c840678e1d02fa13bc0a88d710c262c74225911b1de6299c2e88265074202040d28232860b04dc0bf8b0d026e1ff402c8aed0bea19d41a5813902fe39e43e787a5115e22c42928443060a2c7c21287e11c86020405d8b1d072238740be8a67085613fc275815104d21efc00684bb0046228479b83c5034a0132182c52702fe04dc3fe80590de22bb42fa8675069604e473c87d50e921f4c3c287cf0f4a22bc4588513060a0c645708101233e05f218cc44320f62c743158393083e17441da83dd06e22402182c3ef1cf21f442ae804f0632204c18289690101130e07883d0890b0fbc3e987850fa215745808b05060e0c6477e8f030a1e0ac2222c513087e12a4290436f96fe0c1c5dd41378ff246841b78153012a1a5c5b987fd069225ec1bb827503ee07d415b827f19de04dc3e1817f0a4a23245aa8445009e121445488610ce618247144445919202545b9811514ea11141348f6f16a63d340f5436f82fe0dbc5a391a109861fe40bf836f02962044027865b012a1a441ae85610a22119c2928b5508921e644038a7490231a4473c87d11c7a1e7c2ae809509f6204c49191870c8602741ae8b5507ea0fc453a81a304d220041ff85dd022a11145a98a7500fa0814009840c900f068c13489e0900302548614799813a438480444c386de05fc4038b5e86df0dbc0bf87f90ffa0d2c33a86910dbe1e6473c87d50e92237446f86930272468404a84c3150a068c12790471266386c020800b20e51e66321865b10262e121b7c7fd0ff239e44bd87d50e920dbc261c0950ff24684348835d069619d436f85f50272437c349817f0ac2174426188ad1151130e49490f1223623ea1b7ce790fa215743fc87fd12f60d2c09c867521be1a4436f814b0d26468404a8527009e))) (q (q (ReplayFast.packedGroup 6 0xb04013812306f2052405184fb060a06bc150814909f604bc3ed852d0fea1f543a4824904c23bcc53b42a1812a0be40fa8ecf0d3a0eb483390d321460a840788073194e2252150ceb3097e3c3c1ec8021086e038c011852b1df61f3c0958e650616059a0d7c69d075a419c04a90d308ce0a040d784a3094a129c79790990f9e1f4c7328731059a120432e892708f211f441a889701760a8407882f70a863cfa150c75505410b362528f2f0bea12fc25384a30d3a0eb4833809521a6119c16682af021a047423d8835025e051403682a0859b1a741d69067012a434c2338297035a0b34287887306d61dfc17bc30b112d0b3686990f509b63dec0fa82a101e201fc7b586f48543225c05d806b1106008a0d7c2810d3a0eb4291809521a6119c0d7865d0c7a249c18b82a10a1e239c05a8489045e0bdc16642a1825e1fd405d90d30c7a0c5c34e9067054202c407580ab0cc6150c01184db09be3dac4078673074616842fa86f4862f100c15080b101d602ac75980e507b10a86117823903ee17a20d7c09509f606bc15082af021a0c5c0368323825e38c42964317829213ec09787db0a5a1fd479887d5017602743a4823901ee17441ba42a1852e253424641af8d3a0eb404a90d3090e0a840d782af062e03c40728073045e07d46538ee2862f0c5c07580ab07050c5e117831d03ea120c73641af8542121c140869d075a148c04a90d308ce0a5c0d790f5091a3dec1b5821103ea07dc75a80231e5e2b941ce80731e7e04ac07b843718220c2e0628a7a860b1a741d6809521a616cc1de84bf035e1d7c0ed857b0aee3dec11c81f501d6039475983d2827b119c1e08ae502790b8e2ab80e306490b361c580b50e6608e2158c22f053b0274798429b8caa339a129c14115dd05ae13c82bf02d6005c636416b8a9e07dc0fa82790556058c15282a7023a046c32e81c682c7153c0fa825d012a434c0d681af083a0c5a094c40f0d7e1042091c027067209e415f80950e8e153c86980a321321f3c73283790cea2294193908d06c605ac25990850346070c72580bb0a861fac0789032804f04dc09182531436048c12982cd026e02540918253004e29147cb87cf15e6058c4538129068219d43e987310f0a112443e887b04d6279c0d18257057a17a48be8fef18a616bc036807d021a051452085a70775094e73c90bb02c7048c58c8123169e04dc0918a2b1cf21f543a48a63004e2e7c224812f0fea149c546826d0dd2229c196809511da23c40d1825712be318a091c25302461a141838163004e04dc14e85d71409094e0918163004e094c84c87d10aba1e3c09b84fb13e61ce44ef412382c6048c09b8163141e13ec09b8163004e288c84c8379068219d42eb844913de018c3ea8749012a21a443380a304d60a6c1588a210b4e446c88489db049a068c12b82bd22fa314c6c680e51ab50ac62eb844921321f543a487d10f3e1f3c3d28467097e0ac451283df0c063b541fe830f07220dc42d189db097601f47b6429b88921f543a487cf0f4a18bc7e88a2505620a6c51042b190d2219c11d89da82c7124401381630eee2c420b1d0fb1cf2009c0b1877116950a6e88d824b2211058e73c87d50e92058c3e78e6514c6176c44b42578a92154438b423b88aa0e6455b898882c70de401390990faa1d243e78e65025e1fd405d8a6311ca0d042b38675014609840a0824917323bcc5c687eb1312136c851416188920c3c7d68f86826304dc56c402782c208ec0138b4f025e2c6473c87cf1cca225c05d8a63065a1f4c39887850fa21574051850f09f606345ca8163151a30040a2826d013a01b407b845102822e9a013c23b02c20de40518027060a016473c87cf1cca225c05d8a63065a1f543a484d10bea04c40898b0e8263121c2269092804f08ec0b08027025e39e43e987310f0a1f442ae80a30a1e13ec293813116920d5413681631802051404e806d158a20040d18c530bca413c0f141319cf21f3c7328897017604bc3e987310fa2157405185270806116c0868c01028a0274036835504da03da013c23b02c20de4531832d025e39e43e98731014604c40c680268263298c73c87cf1cca225c3ea874904c2044e1248ef2804f39e43e78e65112e04bc53187d30e621f442ae80a30a1e0fbc2338113180205140988027228a41dc79c411382262b5c05a826b112e148c0a0826104aa09245c78d7b1aee42a436a835e8227225c041811311c623841f780c10d861c6c79c423b826e05841bc8a0f026e27fc0518341047612fc201837b090e116c14d8ee11ed2276a11dc13713fe39e43e987310f0a028c28784fb1442169c22583bb02c6276c0a2826d00da27bc05a88011eba314c2f281c30b59058687d8160831b12fc201837b090e116c086832282c30de409b8161059a286c09b80a30a1e0d040c684bf08060dec243845b05363b847b489e6831b39e43e987310f0a04dc0a580a309f629042d3844b0776279c13681630f92051404e806d114e3d744008c53038641b20b1c44b0b4e08ea0b0c0a30a1e04dc0b08e790e9e0ac477e41618d0a0c1c0a580a30a1e0fbc27d8e790e9e3bf4195829d0fa2190c08685d10aba058c04e90a90f020cac0a584fb060e39e43e8855d02c600b43ea87490a2e1f3c0b087731dfa19143248685053a04dc16f82e3031a02142dc80a50e36) (ReplayFast.packedGroup 6 0x67e2e885f50cea067c304823b0fba2cb419d8b32833f16f42e885f50c1e2ce480f871d12c9047e00f800d15f23b2408a87b11b4e36847328249112d02f62fa826b0ace02f40518e790faa1d24158870b020e0f8408f80c1008204bc3fa85d1018a044459d823b165d047e38585f50ace0f8406085d10b7a044408f8a02817b09ac4a08957020e09ac2fa898d21321f543a489570e16159c1f080bd018217442de8111130a047e11d8487203e183a088c44b223503062b3811f05d6048a05ec26b21321f443c787cf1cca04bc27c8831105e0b2c2b3801f001a192c8c482eb0246174435786ad0612134c3bd8167017a03040884107a126124c00c85670e16041c11d903300ee3dbc00e819e859b2c1c4bf8b09008227f2158ca6f0082275a08fc11f0162212a133c1a304ce0c844e9893b1762386c0a58eed18c602742a4892f003e0a848c38e370459095e0d1826706423bb41178d5b0bba1eb4102422d8c86196c11641178ab6095a088c11702221bea156cf4d18a50a7e14f82048543068c13382af02063e8c17490c907f64074776429d8c463752149cfe90b5a41b480941298e8e04a417c428b80ea4012143ce451d4e008c17e8287101d0a1634283070296068c04a82671dda08c404e81ef055a1ecc3218735054e1dcc8164123926a048a081c2af02060a9a119c2850e01058e1198b4c80e30ce4038816b04f2058c250801e850b42347ea8ed2850704bc3a2873103f10a06189833d0d3a0062136c5990855094e7fc893c84670cbc50c4201969a0c1c5bd41fb96860c1c58b41f180f201cc05c41cf94da255c4eb8d5714e106be06d80e501e208bc11c85431c961f7421784db0639007601d811e80330074009800b003202e20cdc5030d5904f67bf8e9d1ef9041e86981a7034a249c31c863b0fe20b0a038c285207d01060138313002e028c1bc833d0d3a434c0388267020e0a2c08f804700760044020840d03da078c11782390cea42340e18f17047641b2083c0a3004e005c1bc807106260cf41338523020e3ccc09e819b1fd23cd4444807d081a078c033839c8337405c799905721a61a742338675211a1c2c30782eb047608e4819900700ee143c3bf413da02e3ccc82b90d30d3a06947f88639124e0e1c17c874705fa17d430781f502aa3c8c7b783a10fd607c472d41078146009c00b837900e20c4c19e82670d3a041c0cd81af1e5e1294339813d091a15ec7f441af8bea1b640f881e3139e22420cdc69d0cea1c2c1f081af03da036c07880770a86066c89180b8835f42348698591035e15342bb82eb047106be391886f0b59041e0518027002e0de4038813706260cf413381a7035e04f47978107067a3cbc2fa869d014607c482481ce83e3148c7c68067073a073e84c87d50e9205243ed8a6b04923bcc5824107a29e041a09ed0d3094a19cc3378233108e137c40741078a46119c36c85910b5a12fc201848d1ad627d41e58ecf1ef6041c108813d01ed06be0d2869d0a4619d4846870b0bea066c161828301720db41b5842b091e143c45988b50b4e05820cdc4a7026a211c05c407180e2005c53240718146009c00b837906260cf413590d30d3a052433a908d03960a0c14281af00e2066c82b8f33202e3fc47c1860f0472027405880e513123cc453487db14d609240a18d5c835f047c2038047008208e42e8814909f61f6c2968a6b0faa02ec3a483a48337009c051801706f20cf484681cb05060c4c13580710bea434c0a484fb0fb614b453587d50e92066c0d7824914d237540f88de4835f12fc149831683371f8c247848d1ef612fc1ed824914d235e2091d0d3046a08e40fa81f7034a158c20e824e80e316cc1de854700e102e6869900080e30ef40cd8292802f052400b832d0fb5005e0918095004e028c23384fb0a4e434c0d7834d0dd21a741d6829d002e01b407880db00e201f42a180231d4e20d417e850f050202e44458f3f0cba16bc0868322817313ec293889303f614aa00bc29d004e149c0d786e90d3a0eb4136809521a6048c05180b903d607b47dd8f8d0356004c00b8069039e08044678fc704a63dec43982f884a7395c2f984348403048c14e84fb0a5a07ee3e78e6502822b2a0e7c26d03d601a405184bf20320f64787837b086e13ec29587d50e921f3c73281490fb6225c2ed825281730a740138527035e1ba434e83ad04da048c04a80a30172073c72d86730b223cba0e7d0530b461a7413690d31f763e342cb80130b5a15241008f7b1206129479785f50c1e233c0b08ac881730a740138527035e1ba41368123069a025405181cf03c602e405d8a6a817302e42d485ab097e1a74291809521a600840fd8efb09723cbc3078e4b0ab23dec15088810a7e0f1c07b41fb875a025486980231d4e0bf417f828103f63d320e7c5a90b56009c29386e90d3a148c13690d3014613ec7dd81cf1c82005c033842b0cde1b6471582a10a5e03dc21b852b0f9e39943d2825320c22b2a150c4670a1e04041d5429d804e149c0d786e90d3a0eb41368123069a025486981a3053a03c407280db00e2150c8b7822e853b048c0138527035e1ba434e909d034609b405181e3081a071415085ad206641b42d78eed021a0a72150c0170346078c03385a30a4e1ba4291809521a616ac1ce8eb50cd607dc158810d055e190c29c41af86c6)) (q (ReplayFast.packedGroup 6 0x2d420b0c137226d04f6038811702fe26844a1833318710306038811712fe04dc4fe8b0b1dbe2c02038c071014600440b08339027a00443718071014609ac0b08321067205fc869852705c603040e7416182c601c405180110cb60ddc288856b02361a5c2b085d1032e0584336832102fe355c73c87cf0faa218c5798749142639343008449065a276431580191ede07020b1c07102c205fc6ab89fc82c300440bf86e300e2028c34b8b0b0cb615841bb85d1143a39e43ea87490f9e39945318b6b112e048e224862e80e3004403881230672058c09ec2790cb6113c0b54123802201c4091817f12fe196c1bb866d027a132427b8055129501c600886e3003e13d40b08e170fa238f40b1897505c601c20b1c12302fe449c4a04161803e13d4091817f027b05a44a1412380221b8c4c7885710aa048c00f865b06ee271c27b8f970fa238f44d084b300e1048e42b84f51c2e1f4471e89a112ea01c2060c7e90d2e04f435d8123018203540728669096a1c2a09ec7e90d2e14447138e1b027a129c12741459efa3dfc09a82c2822f1b8c008c36102fe0042088ce3d0aba461c75e8922817b052471f8f5e816710f437f85ff0fda18aa020c2831ebd00762df802108aa10b2008c1850dd2007437280bd04d601041a08567028a004405981a3022e04445268937175e318c1978f470e8638f40b1812b02c22f6c2d380fb17d6059c5f2917d088e314c0788e0282cf02d43ee83e31ab60e7c88c4163803e1e4c1504111803a1b9405e804104d6051400880b30346141c0888a290296058a088c507034609ac0a4811102c71a1418382850ba21acc40588150ee61cf43d98f03013a0434117902f054904460a4826b0682159c0d181170022051437288e918c6044409581611726169c0b18b9d22fa111c62980f101b636446ed82491c05058e09584670ace23a40d1811718c6018c05a850f0fba356c117835f049e070c10286d5096e3d743d680f1174a18c430185d282571a64859411184d60d042b381a3022e318c00f82a10916357c1fb857f1f460274735900d045d02ce00e80410dca02f40a28ab1003a010437280bd028a279400881450dca0d0454588cd060e007c059874f0b663ecc1978dea81671d74551401184d60d042b3832707723374711854f04f220148468111034642140aa84b7038602cc78b855f002204ac09041458682159c135802701460c9c66e8e230a9e201484681110556068c84284b703863c5c095c1af2066047e22a8ca68083007437280bd023e01040958a1916f62d3410085070d0a0a142e886b3101639940b18a828257010408f86e50cbd010608f801d0dca02f450c86e511a204ac3728b7b067a434c34e83ad05023dbc629826b0346078c2cb840d1f76010414d83f316ce14545b7814520da2d8c400844701d6175c0a6cd931c0a09246ee414582c20fa43f5412b8dca29fa08fc01d0dca02f409588631436009c051829b025609ac73c87d50e920cf434e83ad0502434c0a281a31ede314c0f185a30b2e0fcc50985d708920c3c31985f50dbe0b6425a86030496093408f8a14828b2764095c027067a434c00b8a6b0176298c73c87d50e921f3c7328027067a1a741d6828104d62a0484e88d70b46050413082491ede2dc4467814d16d1047e4bb8d8e817b007405e894f023e2134427826b022226a433a834113a20cbc7a387430eea38f44b381a30e16045c15e812b02c226f407d89c9028a064c7f7857f01e2036c79f9114828b040c1538f3704de08bc0f790308257152c34c90b3057610ea08fc99d017b007405e895110a2214c4cf8341022226ac097832f1e8e1cb473287cf1c2e14c47cb801f137e06344e2411184d60c9c66e8279100a0a04188891d034612dc20e80b301b6038c083c04907a640ca05ec4f9017a42643e787d11cca38f408390990faa1d243e987310f0a1f443c783410ace19d427c801d04d604ac0d1870b022e0af42e8811f1052209c41589450d0a1ab432186490c8a040c15782a71e6e043413e8d5b02c2270c4a4844b0222171c1dd85f90bfa092c12681450a8a360c3a6857282c301f4156411f834609ac15e85d1068242643ea87490f9e399427c812f023e04bc7a389a50b4e04442e3824b222d047e0d190990fa61cc403e8c53023e06348be414784de09ec1728f3720bd04ae49e90990f9e39947a3895a820f0d042b3801d04d60c9c1dc8cdd1c46153c402908d078a068c84287b9028e13bc09584b70386392c00f86551056059c0d780bb0be102f605e81072131047e00f8c0b08c5041e3e78e6512863d1c4c840bda1321f3c3d2869d003a0cf41d6828121a609ac05e8995128620dc2d3849512b2266484e834d1ede3c8c46789972042058440085f501d6222a05ed0990f9e1e9434e801d067a0eb4869806304d6250c41b81f112b2068c84e82d9081a078c2d4806700820e7433786d907e638ac81240419f42118a00ec185003a22fc42f88bb008220ca00ec6e9059a00741a0805909a202f401381fb162e28245a186850a0e09ac7a3832f0bb21d0c3ec826f0aba1dd40a182bf0b7606746b040bd931a25044c5849113010076135834100b213442b38675017a28245a1898b025e29b4385810707c2030408f819f0fda399479d88970282092459c8f3f0476069c2bb8b2d03da169c072801d1af1) (ReplayFast.packedGroup 6 0x40e400b411f8462005a010c5471f1d001e003813d001e00842ad85550a9a17a408f85ad11f6244447f84470b4e175c70484570de1047e091811f004104f60ac81168263038405c41238246001c098813d122104c6098813f028a003c47f4145824600842ad836d0aaa183438f413f8246001c0ac8131098a048a098c123001e32ac098413d8dca221a098c905215e23ea091c007022f003c3784007800e04c40918117001e24344368d571229001e098884f1082001c41b4131822e221a091c973022f045c3718840822f1b8c370890d026e1a8c436411382221d0a007c00f002d02e611a8016815708dc00b408187ca1dbc207402784e2287a00bc0810cc2466c0138017157d020601380170d4a27e455f40278102001c55a80178156009c56780b9026e39e43e78af30102009c4f680170dc61b2c56940178102005c453402781560204003812301720204003802702262b6c04a8ff915fa0d0437188a7060e045c1978579047e3702091c17f13ed045e19780811ea63f9c3a18afd0aba1dd43c786e3114e3c0c16f8f19021a1e5a013c0810226009c19f813903f9009e0898081000e27dc56d80811f363fe457e8341004d044e05c8081000e02ac04088a50d4227dc6e38afc817302040c280b912f1040e70f849a8173001c4b640ab830a020200ac265002a006a054c51120c5028e0ca87c480e302b41f3822480c7018c6ed8de10c32378a031c0630c4618746f340638632377200dcc910c42189c70840158c3e18a4706401193760cd44a34007801e05fc003893f002a25bc00886e31ff225f2003c17f001e00443718015000e006c53189fa803705fc00884fb001e1b8c00a80070fce298c4f740118022003c4534015802a003c00886e3114d005619c800f06f20c5434b80b9003609e42a7825d0ef202a40ff82e30ac2389c48d801f0c86005200dc17f001e2b0c4f58d5712d5005636682a480230054051800f002225bc0bf806280230054051800f02fe24fc00d88a50021006e0078015014625aa00ac17f0d4a003c293801500e2003c00d4027958e134200dc8a50dd10056007896b0d4a003c0138e790faa1d2400d84bf002a42342fa89eb1572298c0898a6a8037003c73c87d50e921a9400d8abb13d6298c5358f890245006e00786a5004e0ce42b380ab0a4e1ba442386750a46159c28781451e66405c08181b5027e152c8ce801b0839040e287908d1e66405c0f483290c1d03062be8e628173003c16040ab8bde143c42385eb215a3e0c8668f7f1efa158c72281550b860c0a038c02712de018e248893e802b005410b89fa802b0d645614011a24e25f2007c063002200540bf86e3001e0304373807108d202e408b8011064209ac0bf80ab0dce01c443b8a2910f2052c34587f3103a1dd471e8103045a113a08bc063017219b439280aa8207068c81d8146817303040d180152076004487e869304d605fc371800f01561b9c0388bb1127224ec5278be71e8e099c28a87430aa2070c5f68e3d057a273c1cf822d04ae040c79b406380e20044373800f02fe1b8c0318a8b1ff22792031c0110dce01c45594015801e02e4060806300220c8413581a3002a119c288865b089e1b442a9863f05263fa425f807d1ac6078c20680670795005606081a300220c8413582a1002a1aec20682bd00fa154414940b980e20044373811701562df405c817f13c902e642c8724802b00547d086a8801f0304008832104d61b8c34b800f0d260ce413c8019075a153c17186ed03ee071c05881ad04721aec153400f8182003c008832102fe1b8c05586e700e209ac1ad86970032144432d83770ad6046c08e819710b20b8c05c8b7d0262194c0d188a91ede07140f1400f80e2004437186e704d602ac060817f16fa003c171813d001224cc1ad81a30022194c34b832104d600641d686bb1ede08c40fb8192827b2164098c72513c90306008817f0dc602ac3738071168a371c50440ab80221b9c03880ab13521b8c0bf89d31ff2253a055c0110dce01c40bf894f0dc6274c055866d133a0ce48b6880c815701c400886e7131501c609880ab0cda39fc008807101821b8c0bf8131014604f40558e790f9e2bcc0af866d1d8a196c0cb80630a22119c190826b02fe276c434816082bf0cd4055c26b00220c8403880c10dc605fc09880a3027a196c0cb80630a22119c73c87cf0ee6057c0b18a2d10fe052c4f4903b034623142278ee304de02ac776822f03de0b94340835e82c7057c531813082bf04c4008832104d603040bf86e300e2028c09e865b032e018c288846702be21fc4f48161a076068c4628ee301560f0a0afc32f02620044060817f0dc639e43ea87490f9e399403880a3027a196c0cb88f7112e2a3c87e903b03462e8408184491e6e1d4c317413d89f639e43e78e65027a057c3f38fcd13fd057e73c87cf15e60cd40af413d96363d1c506413182c204f4098801102fe01c40b189450fe6208c3eb8f9704a643f44a5416382c230e409e4161827a05fc03883350662251209ec13d002205fc371807112a626b45418e650f9e3e5c2988e17138e27041ab801e827b00440bf86e300e2254c19789ac826300440bf8071026225047fc898082631b8c4c740c1802201c40608117027a058409884fb026e1f9c5318a0e82c304dc50e84fb14c6058487e8b6b1f16)))) (q (q (q (ReplayFast.packedGroup 6 0xfe44b04089862602540028035034601ac14c819101be2a9c01c8c7719c233c462c82d30112456c3b0876d031d037e04a81ef01de02e206cc00f134500c6018856d07f2108c148406b81de339201ac19108da00d400f84e909d60c4c0028299012a01ac180800100060994614831505a6003c0d18a8480d700d41898003000a161c019806b042630fa035c46b0952127c03583d10146186c621406b879e189461d403589d213ac189800309ce136401a8c190286083a01ac313093e12a41eb83d30346064423684a9095a071c06c915900d5001600280eb032211b4254849f003e0f4a019c30b19ed007e03981c6800b0c4c04a830b074e0644254849f00660f5c06f814703060014612801f00de3ed40dd8c42800b060c18a800318ee33ac01a878d0f221cac3908119000a44e20c1cc47000633e20a3c49f095200cc092401f88ce136400f84e90d8a30fc0c18bd081bf0c4c24f84a900660f4c06f80f5028d037e13280de80670c4c01989e303320c640a380df81be000c623431988ce248218ac095147d0666189803313c6025418a80df08ce013a06fc1470006037a019c313012a0c2c274846709b21b140078033062a06640c18bd11786037c27484d9012a1b14233831917a1060e23383170d56289c0c14199987e34540ad8c8880670c4c185809509d2136436284670332060c4e68317187e000c01980f319e10c5e18b83f91a5e1aac6864317985a1aac623419986260e9c0cc831701be13a426c8313012a1b141858a2703320e9c18b86ab138a0c66001803301e6051a18bc095144e34bc6238031052215b41fc80030846051c103800081bf30642388c34813713ac273846d00e6037c04d8022862b3234623815b1a350c4e254849f0626453c2614313801e260c24f84a907a60c4c29b830e8627117c0c3430b88b60c2a188c4590de10c3e09b8b248617139c26c840f0456104215ac2b50cf10c2614b9044860b007c59141138292044c7af42f9838a3ba401141a5834a008a004c26900110a067db811e836b04f40da40a3832a028a045c08b0501065e0cb813c85ef0cdc09e425788ce095a03dc4c100f50986150826084bb434c12e42ad8cba07ea081c3350c0a040c367426f825e133477b4231834a08e210dc13712b9083e5f98bf509e5028e2c880a2837f09e400b417796b604dc4c9407f874e01fa013c219004d0566007860a826312a423585a10475032e33a82c8818f146421340ad838e03da021c0950116010c1b08b2480870d8404586f1055a0d840218095130643ec5864043808604dc04a898280870d8404a8a008027004c04586f100261b0405a8043037e010c06380cb0026086c00d86dd05ee144c04a81910a4a012c3f18023026608c40b9846d013e16442cd81ea8087004c10780b50d821af400d86dd0a2602540c88e1d015a04c413b8043082e464401187e31d0203c47be84a30cd22c0a098c4ef02fa04e45814013803609bc31683030db21b7400d86910a260644143829302b204c400980ad02ee05f427782f882ef161c0c884a7026606b47ca8664802714943098eaf0026002c0a884f3095a05aa098c615026105662c380b5003606442928153056e097414c8e5f0b320564233817701c612ec23e841282630354098430383021bc217cc0b5017203d420a426f8036114406783e3087e3dac25b86d50dba05f426f826e85ef0f8c2288f6b0036144c348844504df0544137417f816a0b7a00dc17f0035018e14382e480370604377401580c60054312801a85d708fc6e240ad815a054488f426f8a4a3d940c88023046a012c208401784de005a054c0a9002d09de13b80168013002400b4007800e005a135c26b002d0b963fb801685c7356c00b40198032005a16fc801002d0986130801684bb097400b425784ae005a129c253002d08ee11d801685bb421400b42d9a1ca005a0d0c1a1002d0b361ff8016858340ec00b41cf839e005a15ecf5d002d071e0e3801682d305a400b42bb8bbe005a158c5dd002d08ae1158016843f087c00b41a5834a005a0d6c1ad002d086e10d8016844f089c00b42ad8636005a108c211002d087610e80168427084c00b420f841e005a103c207002d0836106801683ef07dc00b40af815e005a0d1c1a3002d08e611c80168557179400b42a18bc6005a117c22f002d09a61348016816302c400b41f583ea005a149c35d002d0a1e2f38016850b0c7400b42839c7a2b0205ac0b5002d0a0628686c484e319f46fc426f83460a92051c5c902cd001e00380a284d7001c143405f800e017a133c00713110986003864084bb001c4074257800e2122129c007115101ee003807a8497001c2b7423b800e1f7211bc0070b6908d6003869a8463001c27f422d800e0b7210bc0070ce108060038f6e83ff001c7914101800e0402099c007026507f6003891e83f7001c8a041f1800e3a320f4c0070d05078e0039034839f001c82141c7800e3cda0e2c007083907060038ea6836b001c7bc41af800e3d320d3c0071e7d067e0038694833b001c7714193800e3ad20c6c0071cd5061600381c682d7001c3e64169800e386a0b3c0070ac5008e003802282c71b74451416196ba175c5aa415fa20e2ee42208bc882b338747698fc0828f33ac7488c76807b00f44da4145843a39a209fc03b220904f600788ae8247) (ReplayFast.packedGroup 6 0xe021805d1b16375c0738043000602246da8dd700ba362c01580b9225a1b741248dec8057010c02e8d8b07b60baa001c0431b6208e40018df9008601746c580e501d635946fa80510051000e02180891b6a047c11c80b1016a3c5c89680031b6200d402e8d8b0e76359402880eb1bea02540158df10af639f471081930ed63fdc1338a54812b010c5034093833e022a044c04300ba362c1228dd680bb038c0218df501aa35f40938df107ea104c00780e10172024c11c8dd7006a18840448dff1bf22a4c30a80df0b2202542be805d0249037e02180e101aa02e46eb915f1e2e037c6f641278086038406a80b9012608e46fa8dd7006a012c2c48621011237fc6fc85910b9218547258e9b024b033413541219d0e3c74053842a8233097c6ff40e7849a37fa06fc2431b6903767728f4481af09a40f640af834e3c5a014c0290ad1029e2528f2c812f194432b8166812b172474d408f811e189c14e408f9be618946e940898c4618a46eb4085811e1c9a03ac2050c263c6a037c1930dbd017e36f84d105110176058823080af025c72c4047838a0b2201cc7111c6e461a01ac191032a047a019d08709e500c64d8843d1365007e21d8492800b086c54c40038b9216f408f4001800a012c48b80050002119c78e8191003e00d40258a79185613ac236800300ba04840114003800a007c3f1803108ce00d46158315012a13ac53c800f00061a94274803306023f7a019c4ab08ce001478e8191003e11ac01a823b00020f3425485a114f21f8c04a800f00061a9427584e908da12b437586dd0071000600f8005006a29e400084671e3a0644235823b080a00c43f18095001e000c35284a9093e0f64037859701ba00cc1778a7504f23f7a019c297006500e616382ff051d00d6002803508ce011a01ac005001e000c3528467006900c600284671e3a139c25484d9093e08a40a29190803f000c352800508ce3c74254849f001e007c0ef81dd00ad007e018800f003e000c352800508ce3c742c4819108d6068c333803903d60f1c7d88cf91a96189c69e403989ce11b426c83c900ea08d420a4031801e000c352800508ce3c742c4819108d610140d182bb0cce06bc7d88cf91a8a18a469e401f801e119c0028f1d0952127c0ea81d307b211648ba8003800a119c78e84e709b2000c11381592321000e01c800301ae00142338f1d0b12064423584ab095a003c06f82870cca397c0d18d351556165c0d940038072001402584671e3a0644273846d095212ac256849f014e0f64001800f050e089411a80af05160acc02f8a74800712a424f80a707b20644236801f007200142c4846b08ce199c15184eb1e3a029c0428add09d2139c26c8415062a084c00083010062000c0448c3a806331dc6128ce102b600c2053c467000a116c78e4089800618a461b408588ce3c7427384a909b2127c114821d0829015e18883d88073021402b8089014e046426c800f08ce001478e819109ce11b41e48415007208d43df87e304f213a426c86c51fbe1b4a042c0a7023213a426c86c501ce021208cc467000a3c7410984e90526003c254849f014e10141ec8c2b0112012c2c4819109d61bac08c812181b6447a08cc2bb08d611b42558023030a017436e8130814f022402b8467000a3c74274846b08da12a424f811906120a34053822918560c54007829303463f7a053c00503120fb4007846d00ae11ac0448119051a119c26c83c7034613a436281210b22029c60f8cf88243068c1db4119800a119c0258f1d09d209e43f1800f0526037c0fe86ea81bf0844109818881373d840c3408988ce001478e84e9001e0a4c5ae405780ae003c53a800f03462c0a02bc467000a3c7402b819108d608ec025846d095612b416281c30fc604841544085801e119c00280359e3a139c26c803480af119c0028f1d09d20a4c00784e709b200d42338005008f02d478e403586221052018c2d313550016023803500620c4c0d1800f000a0a5c1518095061613ac274846715260c5c10880010602307c5428d1b05a63422023c313034600d40078a9a806b0c4c0028297034600d425584ad058a01aa01ac4e90626001404a82a309b21b14109822b032211ac0b480470952127c2cb808880630c4c0d1800f000a0a8c23380310002084c60f8d4a80630c4c00282970062014c1518095061600d467c8ce519c233c431b82d3045609cc61286f9010a1d8c0f985b70bd100d627484eb0626001414b809503de0c040d182a3008e0644254849f006a3454115805701130f5c04d83d080af01bc02b4035801e119c01a8c1f1a1100d6007803480d7003c53a4033812a049c007803309d213ac04a81ef060200d61698a84806733840dc8cae80630c4c02981a3000a0a5c151809506160e9c0c884eb09d212ac25684d9043a081c10f800106021b140198035058a00c468a8d0505a629ca01ac4a9093e165c555820b024900c600784ab095a0b140188d0d185a0fe45aa4031895612b416280350d560224018806b1851022667f806b85a62d3a01acd2f0062311a019c4a9093e0f4407983d6800b001424f84a907a600d407a88b8800b00d418980050532025427584e90066278c63b8ce519c2084c115800106023094169815b01b100ce01a8313012a0c2c0d1806b01120004103803318ee33ac6788c2502b6)) (q (ReplayFast.packedGroup 6 0x3c5c0422f801e2372116c00f136d08ae00789928453003c4d84227801e26e2112c00f1375087e007883e843b003c41d421b801e2c0a10ac00f1225083e0078946841b003c51b420b801e2842104c00f143d08160078a0083fb003c59441f9801e2e2a0f7c00f1711079e0f3800481a706cc06990710381061e00781868003119c0008e8083d3003c5e8872f1795077e1ea806683bb003c5c141d98cea04e478541cb86e6019a0b2c269016a068c15e80f71f9e039a0b1c4550732058c33a826682c712fc03c89f082bf1a7412541278d3a1b6c36c83ad003904960a9834504f2034a071c3e301973cac03340c180ce029622083930b4e125430187a90f4a1e143f683b50e3a0dc42e882e480bb060402e40838b4e11040524069834607b202ec00f0de2003c3708177001e1b8408780670b4e032c041815f00ba3e441c980050cea0d2c09c82cb00d217d405d80e30c2a1c1c701823d1b91020e00786e1021e019c2d380cb0596181c3048005010619d41a581390596033c034c17d02a201d4034408383b20304836812680d3361403482691bb101a6092808304aa01a2092c2cf04d236f2065c00f019604940c0800f02c6033c769817682c7003c0b281631e2e1c040bb4165801e043c0bb405d801e01744d941259712268c09b86e1170d032e35280ca8227190c04540cb801e0c0a063c00f2149019e007806703ba003c09789af018e2ecc0ef8bbb00ce23e428a812501962edc54380fd16fe2ef458e829b16a609e41dc8347211a06cc0ab81a720e20ab2065c00f018e2ecc4d78515024a04bc0b281df1776019c47c8b1d16a6032c13c8113065a27540d983b920e207046d681ad00da2a4415382692065044e08a851d0a0e3d7c3ec81ef0225032e00781df135e2dfc1b7912e818f003c4d781df1776019c285845d03d228bc0658bb703960dc406381f3816a1042063c1150292141c1ee83e3024a03140a08603018e08540f7c7430d4e0d42065c00f03d228bc09789af00ce077c5dd84bd150e2dfc07e8bbd0196239c58e40cb801e019c58e84bd08ce142c28f88f90d3a29641258b530cea09e40e283471cce032a0e5c00f03d228bc09789af0292019c22e811512461f2c3d887bb163a027473286fd1e8e050444b8f5f03f22dfc5a9812501760cb44ea806d04f2459c04781ca83d3060403341df801e019c4d786e1177a19b439281dd830228ba033c00f00ce1a8c5174103818a040a0e6c00f22e905663528660824b003c5da4095801e2d72002c00f012a001435189dc812b003c04a818113b9025604a8dc703bd025600781df153a0254549812515221e6c2d9844702b2142425e81cd1536175c29b80a51cba3f6c8668fbf211a29d20e6c00f0dc22a720acc00f15222a4c54b90af02b104960078a67001e2a7409281598dc22a6a092c00f03be025454981250bae142435284c102b22a140ee913b0006399486685e908be06047df85c113ba3cac894889682b3003c54e81250a12428c28f806b0cea41940f44125801e077c54e8159152d025600781df153a02543708119024a013c0078a9b02b32334542832714e9049600781df0dc22a6c08c84590982142c28f888508ce0dec243874f1dfe2a1434e8a5900e608b208cc00f14cd02560078a9d001e16cc3cd8a910a16025405a845d03de02942208a95039a3c3410680e102b1025600781df0f3616cc3708a9b1522221422e81ef014a025402184410c42082454a811914fa060436e86d50496277485f812483df003c0ef86e1152222147ed869d14ce06044ee81ef152a0b8424a41ef816a117428583e31e1a092c7908411035a062e024818a83bf003c4ae41dd801e3f7a033c00f00cd057e007815e83a7003c377419583220654017408f84d203da021c043011d00ce021803283a3010c14941238086048a054c0430151070e021826a8253010c09441bb80860b8a00cc043003106e6021825c8367010c3a341a1808613920ccc0430509063e02182e88313010c0d040b9808602e20c2c043056d060e02182cc82c7010c13a4159808636ca0a3c04303f9051602182388263010c869412780860a02092c0431bd5048602186c4823f010c6fb4119808637ea079c0431bdd02ae02180aa81d3010c08f40e7808608ba06fc04305fd034e02182fc814b010c6f9409580863752044c0431bf9020e0218d8880d3010c6e14067977204dc4d7405d826e2f22028c3e500f500d61f1912a805f010c14380b5015500b6187898280571a742e54029838a0b0a001c043012a3594001802b1bf200b46d8805d1b16014407a80291be900ae021806700060174015802d00d235942bd8df10aca35f46d8802f1b1600d41d783f51f8a451a034c04300ba362c00180d31b6a0464021805d1b16000c0698db500ce096c0b18dec80cf010c015802d0156000c02e8d8b0c9e36d40338dff14921b7412d8dec80cf010c02e825f1b1500b6021802d14ba037a016c043005a368c00180891b6a074482682711c0100b6021800301ce07448ac802d01e6082c70c402d8086000c07381d10fca45646fc8dc5005635f4016805d1b16020c68b8d6501ea37d412c83b31bfe451c07c870f00ce01a438c8789014a14ec1f781211be1039e02180df811236d204ac0ef00050226021800300ba362c1038250806b03d46fa402b81d2) (ReplayFast.packedGroup 6 0x14603c811704160cd414882d30d3a0cb414784c104360eb4030850b012e097c0a087431c7a3b240278005003202d414d8051071d025e226869f06fa07fa030c32d04160cd414882d30d3a045c03c821b075a04bc260828f0512145412f84530a6600741288dad00d601b40048ed8803b0a6c8518295034e007202fc399013500f63368102800f067c0b4812080033c7474384bf009616247d58001032201cc04b83c1014e1374328865b0b5207540b48167036a0ab40038211007a12ec030805f09de04242e786d90b260afc07282cc80bf01cc0c8804b1d0e025c05384dd03aa16a478e865102d216240b3865b036a001c1088fab078200f425f8001055a12ec030808d02f617141c480df01de017c0b540ef857e086a06fcf1d1d0e12fc1e08001055a12ec02581910db60ad408580231df605e4166406180c2068431a80de80c313bc0e081550b9e3bec36c81ff0c2100f600082ad0b1206d404681910096071410d40079e3a029c743809709ba16240c885a9055a196c0da865102d227d40b9804b1f56000403980b901ee015c003829f007a01840828022807b3c740538e87012e13742c481910b520ab432d804b1f5606d4328817302d202e400381670b9a00f40008057053e01cc4fa80f703aa0f0425f84bb01de1b84743804b032203940c340ef8b260b3c15f40a7812e012c2c48fab1d0e06440cb87e30b52067c09082b1014e085c10d40a780963a1c2c48f1d055a3eac25f8001035e0f2a04bc1910b123c740258fab1d0e12fc0b9800100e6029c35d86b701de3afc04b8171097e0f64257808d070600542e2917f029e061a0b8c171017103be05384dd1e3a196c74384bf00020efc077821b033a0ab425d419d8272026a077c65b064e19d410d40a7832216240258fab1d0e05cc03980ef014e0674090819f0b3a07ac002419d83220ac40c9832681df01cc0258f1d1d0e16247d590f501de0ab40ce84bf03223afc13082971efd067678e8e87077e10ac02585891f5612fc0d7819783460012077c191097e03ba0b9c269000903be0908691033e03bc0e9416b861e0c0c14581fd016e09ca077c5371d7d03960b581731df501ce07281ad00e603bc0a2407383ae3cf40d8803f05423eac0d6865b032e297c3a082b308ce1ae403981c7033a015c07780e683633cf401f82a11f56075c35d821b097e35ac09e81cf04ce0ac435c82ad048106be33b90f4835b3a1c03e800482e3172400a416b82e205aa0bac1af1d7d05ae0b9817502d5062e256887482cb110c21e828481a7038406a80b8812b04542808f5f017a1d0c04e828280f3198408b8227062601e4033805d05de05242d380d30486111c29b8165049a0bac0f484fd022a190c04a80050efa1f2c1c8809d18820b7c13481a305ba4074073416580f214cc29a80d306260c440028095025716c416082690332071c08d878681a706b41b8807900ba0bbc113845d0a16052418980d3049a3a0408a81650f960274790818b0829034e03c805d0a6a0254177806706260c4400280d3002f04ac473891908ba0f8c0d3832304f6046c00b41ad88ba142c0f9816580f20174177806707c6034e05282fc80f3089c18985230622130422f80790a160254069804f08ce0dec48c810111ce04ac040816703623c4c1f381c481a7089c188845f00f20c4c04a804703de0604177800501a60dc40f0892281a701f4260850b08be1a7c0b240798302025411382ef00f2090c069804f0622058c19b40d3825e052428e8461230e045401c87350f9619ec00287bd06e201f41c8831c80f3089c12182ef00f20cdc11382ef062201040278163012901060a48ef70e8638f40209083124501e61138243013a0bbc22f831306220cb404a832f0a2a07bc17e869d0a9e0ee413c839903ee13bc069842f00f206b4070876502890cde28a82fc86671464495849c8663114c03341c38262070a0f6c1ed00090cae2ca859108650ca60f28004864f14dc0e9427f84fe0a92192c45f00cd0c8e0ff843086431a44090431d8a6a24c218dc1452046039a18cc7b500cd0c5e1cc8066822719fc2e88112862b0b7400242378982019a0f1c437088e032a057c1f703ea078a029c54f211a0a6c0578e22808f19d48468347077209e42a784ef02ae08dc8c180471f923c5a009c6750696043c009805302a201d4017811680a704e41a5817d0c2a038406a80e6804f064402981ad038207c2007c00f004d00b6007802c8627003c593409b801e026a018c00f00610c46007890e82ef003c0bb430f801e260a185c00f170d0c260078a308027003c0094303801e2c3210cc00f0431058600781608023003c0084301801e2d6a17fc00f14750bf60078bca85eb003c35142ef801e28e2175c00f11390ba60078aae85cf003c47e42e5801e266a171c00f1531043e007810e85c3003c2a042d3801e0b9a167c00f07610b3600782f4858f003c1a942c5801e3ec215bc00f1f710ace0078c26855b003c63242a9801e242a151c00f120d0a76007883c8533003c4354293801e2422148c00f16bd0a3e00788c6851b003c5e2428b801e2c7a144c00f16a90a160078bc08503003c4d94275801e2f1a139c00f164109c60078bcc84d7003c519425f801e2d5a12ec00f179109660078bd284a3003c5ac424d801e2f42121c00f178508e60078b468463))) (q (q (ReplayFast.packedGroup 6 0x190c0128027919a013a012c013002e169c002805f00cd005e3708079001a00243ab810d05ee1ad41b8801702c6019a00bc7571e3220543ce8685060e141c358849702860dfa006c00d0dc200340048017005e00e4013821503f21a5c13c82d908ae0a340128259007a019c0208473065a153c0d98a491e5500f627e8643062900e600380171b8e09c2017c1fd004f371c00bc00d00260824017801300120a64003826b05b2009417f866d002d009634b850d0a3e436c32d8cb50152095c6b340178026001c13582d906121414004858d022a0c54321865909fa11dc8408066801b004c0068039002e082433080250011005e00280790072198429a853300120034012812f045e115c28f8027065a3cec3a18e3d1d92013c0b180170255009e00486750e16009c13d827d008e002c1f58c41064612a436a81a700ae02340d5803c808f01d401181a9038e00f613480e6804f3b8416182fb188204d40e282010352035c15382a5027e1782012c67508ae147c13c83b9068e423426f84ef02aa055c29a81310a9e181c30490710046009c01281bf04020c7c1348ee1020d009607c82c9096e10bc07080db004a079a01cc00d000e07740038079001200e41388347211a153c78b8e228073004c003812d04d500360038273005e0024330830300f200f41628149025e0c1401c809d001a17442eb878b051500f603c805908ae04f412581630a52163c1458eb700cd003684686090c0e01e409e8507001a0c1424981150ea20f846d7806d0232069c11d917d0b06035a017c013040900b60ec805c8027060409b8009000e09740e9800f869604e4389805c800f001c0078137030d001e00781d3001e011c016841b001e0024023810f0c5a017409c802f00f21a4433a85230526001c027826d04a5001e0078047001200f40098165050a0c2c15482a30c06012c05f80c3000e04541ef85050296248c3e587b10f6e1eec05087a510861e8c39f8e430d1e1a343b382d707fa12641ca85d50121001e0048047069619d401e8139009602ec0be815100ea137c2378461001e0a4c009828507be141420d810f0c5a008401780790616052c28c87010b3603b400386430e22316c01c87b105aa02741fc8dbf1cbe02aa025c00f008e002401e8013050a3f443d38e3d12461ebc39b830b029612c42ae805d0c06461c75683f905b60b4441c826304ca0b8c0de807d0579011e007804a807b003c20d8009007a4234010862d008e012e17a820c808f0d1c09c81530466093c0dc403d801e074a017c1cd001f00bc3308181005e01e4007803d0aea019a01ec02f00f2003c282803d08be0f7c301843d0bae3f443d387a50f3e1fb400283fd0c5601f426b403d88be002433a802f00f2003c1f7841b018a10f40438209211a0b941a380211fda381412a825b1b963c5c6dc402f800a1b84017800f0302145417f402f88361844007843d0c0614341ef83ef0a3e02dc00d8067030209a422f8ddf1a7200f4104802f1d1e381c11f80991b9900be124823d1b7636547e78dcc803719b41c985a7099e366c3ca87a10d02044a007c00f008e1982007c09508ba006c20d80470c220ba42858009050e018c0ca80b500e209dc525820309ce0f940e88585001e00bc02580550009012e28f804b040e071429a801520a2085c1e5402f83a202d4143802f01720b1c02582691ffd003e05a8287001e30bc7578d7f01e600bc05c815b04d241346d2401b8036011e0c080950dc201e4301841b00a2011c1048307119a013c3a78067088211740418f91023d011e0288299012a00240298459008e0812029c009068e1a7420d908d0042014414c80950a16019c7c885a70882117405a80831b02056c1028da904f20eb4029834f0251014604a841b018a030444b80b50982116428f87431c7a0144030800480a3002433a8051009e119c1c78ae51d7501460288710812b025403c86e1051a060401e8308812b02540c083091d921ca40a040958836013c0ac82e700120604184828b150e08c484683470042014a03dd0af00f5023e25e84670a3e163c79a8a470b5a2af40ae80ff1f0102066a4807b8dc201e2035c17502cd018603e808e80ab0a1c13480b502890146321864b00f2144c14383208013014400486e1003b007417a820a80a30074105829102920adc02a4009801200760c08176801301e40048051041605241478a63025e3bdc18080fd0e86399410d851f052238f4764825108ce142489d82390d3a0a6c22f801d08060dec52c8101000a046c040807a803b01e4105812f01fa0a44028821b02923bdc3a18e3d1d9209447328a63060244ec11c829b00120a5428490a30982147c147828902de097c1cc801d034e049c21581051c5a226c06a82df00090026028820b0012298c180400980ce082c03c800900c2097a004c0510416025403c80670512141c857821b04a2142425e85b100d6002413490410332043404e80bc812b115c028820b029201e4147850b07c6025477b82511cca1d2c412881b22760a440af823880a3082c196833505a60a4408b805100ce01e434e828f04360eb4030825f08ae025c28583e3049643cc11a8f21001201aa04bc4570d3a01e410d83ad00ce0a3c1448161215e111c027829b0a1212f42d8800504d2066405880d51116053486681a680c3180c6a480a50511) (ReplayFast.packedGroup 6 0xf7c00883910952390c3d58821002e14343368d4f113238e401084cb065a0ccc00c812f0066007c041401792e201e2008c03b001202441ef86c705d2014404b8089010e14dc29a86610d4a006c02185a30022131c34486870d16005c2e882b10d7618ac3ca89551c1e1fbc1ca811f0f3e02541fe877b0ae21f7a00bc6810b4619b404586430cfe1fec4018af322a21d2488086ce802300ec2d1866d0dfe02cc3fd85d10cfe001432180170026024a004c00900a21b1c04f85371a6e06040088083025e146c3368e4d00ae207c83e8432801314dc02886c70cda031c01b881f1046167c0c08083002204bc004909b00ae0e4421783e90c1a164402285a70ed209142cd8db6806f19b42fa86c70d923bac7268681011e004401b806680a300ec3638437088e00040c08317010604bc06380450cda01441f4805708660cac306405781061b1c05d80111e0e05b2028c03b088e10dc0f180510b22038406a82f1084202e2020c03b088e10dc2ac83e903c6014402080a301a50156012805480a702642958cb500d9013e342803b0bae066a026c581204e01040654045846e0cc418b8042800f001c022404b800e091a021c007008500ce00380328003001c0004047800e3c72020c0071f7d00fe0038acc8077001c034403981ba10e2014c6750052016201bc12500b100ce01980588033006402c40358eb60162017c2cb05c100ae769805880470b2c30940218d2e016200fc15300b1002e00f80a0800f013c003845d01ea03ac0318144800f05cc05a802f0cc2001c0c080b50041001e05a80070046002c07b802b024602a415582bb03263cbc02781ed0b223ea2015c04f0375002e05a802b016a02a41558523005e001c08b850b01b600d400581f5010a0164025846700ae01c404180fb012100d605a802f004602a415581230576064c109811701b6142c03a8f2f00ba001c05a83e3006a3dac0398411070a070a011c0b5005e1b74011402f850e02a2011c6d70a4602d408b850b0152008c1f185fb0952029c0154023816a008c015c04f01cd008e15581170a161b6c36b8523016a048c00382130056016c208808506be4234017802301ee14d403f4023a11a00bc08b86db0a46048c29a804100ca008c36d8523007600dc691807d1eee08840f240378d6a09fc249402f815a013403b81c9006e0ca2015c007016a10040538467009600fc60e80f6800f02d40b9812301520a1c15d82ab000e026c027803900d600bc2048401008e147c015866100de029c0db80ae805702d40b980a9050e198405a81730136013c035802b00a5029e179835e813702d40b98021016a016c00380e302e602a415582bb050e048c28f850b046e10440c0809b07ce01940688053814e0012023c0b502e6008603180a8800f02d4055850b046e011c02d841109de0f8c003802100a5011e05a8173009e01ac023805d80423c5c1944047816a05cc0548401005e013c05582370a163f5c15582bb0246017418b80cd01b606ec02381c10b2207c2055c0ab00ba033c0c340ab82e602d40108005004a077c027847f00d50086010862d0b22028c07680aa80b7136427384108077028401d8067015e016c0fd40af831e0282055c04f015502b660e803b01ed01963ff806501ed02a60278144814f009407b40158b0215ec00a409d8276027425d40a58c060242050c2af00cd027e300808c808b285c022831a809f065c033400d802e0032014c14703ea013c1a38028813b19d4330409b83261982018c237030d00060008030813300044d3409780020a7204ac001061902460008280811f0004115408d80020892044c001043d021e000821c81070004107407f9d5e1384273806501a2061409984ef09c2139c176911d1e5d01f61a486db068e2bd425d407387c63c341558411007e012a013c237004d01c627684570daa10c2006c00d008d01b6000822c80d703a420580e680d30004114406780020c3a031c287022d0186846805880831ffc03f401180020042013c317004e0102021c04300e6011a02fc6750a460be202ec3e300a1016600080d880ab09a40344053801a010a028c317085d013e17680ae80970e9c1c6404787b2019a021c3d100cd01061e98066807b0e04033403986f6019a017c37d00cd009e22a8066804b01f403340178b52019a009c5ab00cd00361cd80668013147413740079fae027a000c0010026061a000c013000e003400b8009000209ac2fb82708013005c330400188ae0b640098017001a052c004802500020a6417f83090a361a2c775881d0222013c32d90db000a32d408e811b04d20b0403981ff01590006004869305b2004c00680170432009c10a828d0a0a3d1c3a18e3d0002013c49180410395000622b82d9097a196c86d8cb5021a047408d8073000202f40ff888b013a228c0c480050572154403540279ff20032012c00d002e004c0fe85f70409005e3708079002e0034009800704d60cbc183903d150e09d200bc6e100f2003401380250dc201e40068685060e141c00480170c8605740868f030e7e205c359914b0ba200bc3a782e702c500be28484bd03b616cc15c817f011d005e01285a3002d00963708079001a009434283070a0e115c017864b009e05740868f030e7e205c3598173008500be22b80890a6a169c002905d00cd00963708079001a)) (q (ReplayFast.packedGroup 4 0xec004808d001601b40008457000600ec25e85090dc2012c03c85d71cba076c7d4400b807600040478009011a025c2938187069604e400584f10056062c0be8e1d0bea13bc0a887e1012200b401184a3085e001407a80eb01e219a40d280e6801700ec05d80cf00720242001c07b14f9000601d80110302020c1928017046e0024046800f00f2175c0478097000200640028025001a0c640138013009a0634020800302ce006c023803f0015006e859803d005e00a200cc00500760c9411b80790bae148c012800d0632009c009804d031a34cc6b7809d0286019c6d58049007e017c85980c9034e1eb2000c03b0bae000404880a520c21e9400280670fda440c02a40178076003c03c85d707220c5c000809107be02943ca800500ce168c02a4011822e003e01d808f00120234008806d09ee11247cb87d10f3e005c2538031021e0d2c2fa8067006a003c04883df084a02ec0be800502a209a40d180230305005e008806d00120234348808f0cea148c00b834b15da04e42fa8019012200b4067818a803300ec7cb87cf0f4a11242128e4301760e440c584ba802f061c008c0090dc20232004c03b001201b40c384491f321f3c3d28af30022005c775802a802f002400e4011807602ec06782230121002601d86c70a3e014400482e90122) (ReplayFast.packedGroup 2 0xec004808d011e0004223800b00da000c370806100f2140c8578a7d08ce12f40028575012200b40418f4708ae09a43a18e650f1e1f3c02780670c86014c0d18015000d000e01d8009011a002c03680010bea000c04080908007002404686070c12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29468 : (runProg 6 (evenMask 217) (s29468,get4 s29468 0) p29468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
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
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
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
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h12 h16 h22 h23 h28 h56 h60 h64 h72 h78 h80 h87 h120 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u60 (R u43 (R u12 Z2252 12) 43) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29468 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1091 u87 87),(R (R Z5237 u26 26) u32 32),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1975,Z5984,Z1975,Z1975⟩,⟨(R u56 (R u23 Z2796 23) 56),Z7792,(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨Z194,(R (R Z4254 u20 20) u22 22),Z194,Z194⟩,⟨Z1287,(R (R Z5361 u20 20) u27 27),Z1287,Z1287⟩,⟨Z2197,Z6206,Z2197,Z2197⟩,Z3105⟩,⟨⟨(R u65 Z437 65),(R Z4564 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1517,(R (R Z5587 u26 26) u27 27),Z1517,Z1517⟩,⟨(R u45 Z2336 45),Z6510,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3325⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5116 u26 26) u78 78),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1772,(R Z5709 u32 32),Z1772,Z1772⟩,⟨(R u113 Z2554 113),Z7022,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1135,Z5259,Z1135,Z1135⟩,⟨Z2018,Z6050,Z2018,Z2018⟩,(R u56 Z2850 56)⟩,⟨⟨Z265,(R Z4348 u22 22),Z265,Z265⟩,⟨Z1352,(R Z5391 u20 20),Z1352,Z1352⟩,⟨(R u107 Z2227 107),Z6330,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4632,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1560,(R (R Z5610 u26 26) u32 32),Z1560,Z1560⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6618,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3380⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z5137 u27 27) u78 78),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u107 Z1828 107),Z5731,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,Z7236,Z2626,Z2626⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4152 u32 32) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1152 23),Z5283,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u56 Z2055 56),Z6088,(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z2942⟩,⟨⟨(R u23 Z317 23),(R Z4465 u26 26),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R Z1408 u92 92),(R (R Z5441 u22 22) u26 26),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2273 107),Z6402,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z5060 u26 26) u78 78),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1605,(R Z5642 u26 26),Z1605,Z1605⟩,⟨(R u49 Z2500 49),Z6677,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3460⟩,⟨⟨Z970,(R Z5164 u78 78),Z970,Z970⟩,⟨Z1866,(R Z5763 u32 32),Z1866,Z1866⟩,⟨(R u113 Z2713 113),Z7597,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4206 u27 27),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1168 23),(R (R Z5325 u20 20) u22 22),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6138,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z4517,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1490,(R (R Z5464 u22 22) u32 32),Z1490,Z1490⟩,⟨(R u109 Z2319 109),Z6450,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3293 128)⟩,⟨⟨(R Z694 u16 16),(R (R Z5080 u20 20) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u128 (R u80 Z1667 80) 128),(R Z5674 u27 27),(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R u113 Z2519 113),Z6848,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3521⟩,⟨⟨Z1031,(R Z5201 u20 20),Z1031,Z1031⟩,⟨Z1913,Z5826,Z1913,Z1913⟩,⟨Z2777,Z7678,Z2777,Z2777⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1123,(R Z5242 u26 26),Z1123,Z1123⟩,⟨Z1986,Z6002,Z1986,Z1986⟩,⟨Z2830,Z7833,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z206 1),(R Z4284 u20 20),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1302,(R Z5366 u20 20),Z1302,Z1302⟩,⟨Z2203,Z6218,Z2203,Z2203⟩,(R u45 Z3119 45)⟩,⟨⟨(R u65 Z449 65),(R Z4570 u32 32),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1540 u22 22) u26 26) u32 32),(R (R Z5596 u26 26) u27 27),(R (R (R Z1540 u22 22) u26 26) u32 32),(R (R (R Z1540 u22 22) u26 26) u32 32)⟩,⟨(R u109 Z2356 109),Z6526,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3339⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5121 u26 26) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1779,(R Z5715 u32 32),Z1779,Z1779⟩,⟨(R u113 Z2558 113),Z7140,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4123 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1139,Z5263,Z1139,Z1139⟩,⟨Z2032,Z6058,Z2032,Z2032⟩,(R u56 Z2859 56)⟩,⟨⟨(R (R Z273 u8 8) u22 22),(R Z4364 u22 22),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨(R Z1356 u92 92),(R Z5398 u20 20),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2232 107),Z6350,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3167⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4656,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1570 u78 78),(R (R Z5616 u26 26) u32 32),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6634,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3412⟩,⟨⟨Z923,(R Z5143 u78 78),Z923,Z923⟩,⟨Z1841,Z5738,Z1841,Z1841⟩,⟨Z2664,Z7278,Z2664,Z2664⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4166 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1156 23),Z5301,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u56 Z2063 56),Z6096,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u60 Z2957 60)⟩,⟨⟨(R u72 Z330 72),(R (R Z4476 u27 27) u32 32),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1412,(R (R Z5446 u22 22) u27 27),Z1412,Z1412⟩,⟨(R u45 Z2301 45),Z6418,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u45 Z622 45),(R Z5064 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1614,(R Z5654 u27 27),Z1614,Z1614⟩,⟨(R u113 Z2507 113),Z6692,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3465⟩,⟨⟨(R Z983 u87 87),(R Z5173 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1876,(R Z5769 u32 32),Z1876,Z1876⟩,⟨(R u113 Z2720 113),Z7618,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4212,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u72 Z1239 72),(R (R Z5343 u20 20) u26 26),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6156,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4536,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1494,(R (R Z5468 u22 22) u32 32),Z1494,Z1494⟩,⟨(R u109 Z2323 109),Z6464,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z5086 u20 20) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5685 u27 27),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2526 49),Z6861,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3553⟩,⟨⟨(R Z1039 u92 92),(R Z5207 u20 20),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z1930 109),Z5842,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2781 u120 120),Z7708,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,(R (R Z5248 u27 27) u32 32),Z1127,Z1127⟩,⟨Z1991,Z6008,Z1991,Z1991⟩,⟨(R (R Z2837 u87 87) u120 120),Z7843,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4312 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1338,(R (R Z5373 u20 20) u32 32),Z1338,Z1338⟩,⟨(R u43 Z2216 43),Z6296,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u12 Z463 12),(R Z4584 u32 32),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1546,(R Z5600 u26 26),Z1546,Z1546⟩,⟨(R u109 Z2361 109),Z6582,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3353⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5127 u27 27) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1784,Z5719,Z1784,Z1784⟩,⟨(R u113 Z2602 113),Z7158,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4139 u26 26) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1143,(R Z5269 u32 32),Z1143,Z1143⟩,⟨Z2046,Z6070,Z2046,Z2046⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R u72 Z285 72),(R (R Z4432 u26 26) u32 32),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1397,(R Z5410 u20 20),Z1397,Z1397⟩,⟨(R u107 Z2236 107),Z6366,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4676,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u23 Z1587 23),(R Z5626 u26 26),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6654,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3434⟩,⟨⟨Z929,(R (R Z5149 u32 32) u78 78),Z929,Z929⟩,⟨Z1853,Z5746,Z1853,Z1853⟩,⟨(R Z2677 u120 120),Z7457,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4182 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1160 23),Z5312,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u72 Z2079 72),Z6114,(R u72 Z2079 72),(R u72 Z2079 72)⟩,Z2978⟩,⟨⟨(R Z352 u87 87),(R Z4496 u27 27),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1470,(R (R Z5452 u22 22) u27 27),Z1470,Z1470⟩,⟨(R u45 Z2310 45),Z6428,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3237⟩,⟨⟨(R u109 Z659 109),(R Z5071 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1622 u87 87),(R Z5662 u27 27),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2511 113),Z6742,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3491⟩,⟨⟨Z1016,(R Z5185 u78 78),Z1016,Z1016⟩,⟨Z1884,(R Z5777 u32 32),Z1884,Z1884⟩,⟨Z2734,Z7652,Z2734,Z2734⟩,Z3759⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4224,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R Z1275 u26 26) u27 27),(R (R Z5351 u20 20) u26 26),(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,⟨Z2175,Z6174,Z2175,Z2175⟩,(R u107 Z3041 107)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4548,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1505,(R Z5482 u22 22),Z1505,Z1505⟩,⟨(R u109 Z2327 109),Z6478,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨(R u80 Z751 80),(R (R (R Z5092 u22 22) u32 32) u78 78),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1731,(R Z5691 u27 27),Z1731,Z1731⟩,⟨(R u49 Z2530 49),Z6871,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3560⟩,⟨⟨(R u23 Z1056 23),(R (R Z5212 u22 22) u32 32),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1950,Z5856,Z1950,Z1950⟩,⟨Z2785,Z7778,Z2785,Z2785⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1131,(R Z5253 u27 27),Z1131,Z1131⟩,⟨Z1995,Z6034,Z1995,Z1995⟩,(R u56 Z2843 56)⟩,⟨⟨(R u65 Z239 65),(R (R Z4332 u22 22) u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1342,(R (R Z5377 u20 20) u32 32),Z1342,Z1342⟩,⟨(R u43 Z2223 43),Z6306,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z484 u26 26),Z4616,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1552,(R Z5606 u26 26),Z1552,Z1552⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6590,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3373⟩,⟨⟨Z883,(R (R Z5131 u27 27) u78 78),Z883,Z883⟩,⟨(R u107 Z1815 107),Z5725,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),Z7164,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4148 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1147,(R Z5275 u32 32),Z1147,Z1147⟩,⟨Z2050,Z6080,Z2050,Z2050⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z298 u78 78),(R Z4448 u26 26),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1401,(R (R Z5434 u22 22) u26 26),Z1401,Z1401⟩,⟨(R u107 Z2240 107),Z6382,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 Z3186 128)⟩,⟨⟨(R u107 Z557 107),Z4706,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1599,(R Z5633 u26 26),Z1599,Z1599⟩,⟨(R u49 Z2495 49),Z6662,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3454⟩,⟨⟨Z933,(R (R Z5155 u32 32) u78 78),Z933,Z933⟩,⟨(R Z1861 u44 44),(R Z5756 u32 32),(R Z1861 u44 44),(R Z1861 u44 44)⟩,⟨(R u49 Z2688 49),Z7553,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4193 u22 22),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1164 23),(R (R (R Z5317 u20 20) u22 22) u32 32),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2086,Z6122,Z2086,Z2086⟩,Z2990⟩,⟨⟨(R u72 Z383 72),(R Z4509 u27 27),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1474,(R Z5458 u22 22),Z1474,Z1474⟩,⟨(R u109 Z2314 109),Z6436,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 Z3242 128)⟩,⟨⟨(R Z665 u78 78),(R (R (R Z5076 u20 20) u27 27) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u128 Z1660 128),(R (R Z5666 u27 27) u32 32),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2515 113),Z6812,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3498⟩,⟨⟨Z1022,(R (R Z5196 u20 20) u27 27),Z1022,Z1022⟩,⟨Z1888,Z5797,Z1888,Z1888⟩,⟨(R Z2759 u22 22),Z7662,(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3763⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4236,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1281,(R (R Z5355 u20 20) u27 27),Z1281,Z1281⟩,⟨Z2193,Z6188,Z2193,Z2193⟩,(R Z3047 u124 124)⟩,⟨⟨Z406,(R Z4554 u32 32),Z406,Z406⟩,⟨Z1513,(R Z5498 u22 22),Z1513,Z1513⟩,⟨(R u45 Z2332 45),Z6486,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3320⟩,⟨⟨(R u80 Z758 80),(R (R Z5097 u22 22) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1756,(R Z5697 u27 27),Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z6977,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3599⟩,⟨⟨Z1078,(R Z5220 u22 22),Z1078,Z1078⟩,⟨Z1962,Z5962,Z1962,Z1962⟩,⟨(R u56 (R u23 Z2791 23) 56),Z7787,(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3862,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1093,(R Z5238 u26 26),Z1093,Z1093⟩,⟨Z1979,Z5986,Z1979,Z1979⟩,⟨(R u56 (R u23 Z2797 23) 56),Z7803,(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4268 u20 20) u27 27),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1292,(R (R Z5362 u20 20) u27 27),Z1292,Z1292⟩,⟨Z2199,Z6209,Z2199,Z2199⟩,(R u45 Z3108 45)⟩,⟨⟨(R u65 Z440 65),(R Z4566 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1518,(R (R (R Z5588 u26 26) u27 27) u32 32),Z1518,Z1518⟩,⟨(R u45 Z2337 45),Z6514,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3327⟩,⟨⟨(R u80 Z813 80),(R (R (R Z5117 u26 26) u32 32) u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1774,(R Z5710 u32 32),Z1774,Z1774⟩,⟨(R u113 Z2555 113),Z7074,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1136,Z5260,Z1136,Z1136⟩,⟨Z2020,Z6052,Z2020,Z2020⟩,(R u56 Z2852 56)⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R Z4352 u22 22),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1353,(R Z5392 u20 20),Z1353,Z1353⟩,⟨(R u107 Z2228 107),Z6334,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3153⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4644,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1563,(R (R Z5611 u26 26) u32 32),Z1563,Z1563⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6620,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3401⟩,⟨⟨Z920,(R (R Z5138 u32 32) u78 78),Z920,Z920⟩,⟨(R u107 Z1830 107),Z5732,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2628,Z7261,Z2628,Z2628⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4156 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1153 23),Z5286,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u56 Z2057 56),Z6090,(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z2946⟩,⟨⟨(R u23 Z319 23),(R Z4467 u26 26),(R u23 Z319 23),(R u23 Z319 23)⟩,⟨(R Z1409 u92 92),(R (R Z5442 u22 22) u26 26),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6404,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3202⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z5061 u27 27) u78 78),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1608,(R Z5645 u26 26),Z1608,Z1608⟩,⟨(R u49 Z2502 49),Z6678,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3462⟩,⟨⟨Z971,(R Z5166 u78 78),Z971,Z971⟩,⟨Z1873,(R Z5766 u32 32),Z1873,Z1873⟩,⟨(R u113 Z2714 113),Z7600,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4208 u27 27),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1174 23),(R (R Z5326 u20 20) u22 22),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6140,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4519,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1491,(R (R Z5465 u22 22) u32 32),Z1491,Z1491⟩,⟨(R u109 Z2320 109),Z6452,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 Z3294 128)⟩,⟨⟨(R Z695 u16 16),(R (R Z5081 u20 20) u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u128 (R u80 Z1671 80) 128),(R Z5675 u27 27),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u113 Z2521 113),Z6850,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3522⟩,⟨⟨(R Z1036 u92 92),(R Z5202 u20 20),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u109 Z1918 109),Z5827,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2778,Z7679,Z2778,Z2778⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1124,(R Z5245 u26 26),Z1124,Z1124⟩,⟨Z1988,Z6005,Z1988,Z1988⟩,⟨(R Z2834 u120 120),Z7834,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4288 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,(R Z5368 u20 20),Z1304,Z1304⟩,⟨Z2204,Z6222,Z2204,Z2204⟩,(R u45 Z3121 45)⟩,⟨⟨Z455,(R Z4571 u32 32),Z455,Z455⟩,⟨(R (R (R Z1541 u22 22) u26 26) u32 32),(R (R Z5597 u26 26) u27 27),(R (R (R Z1541 u22 22) u26 26) u32 32),(R (R (R Z1541 u22 22) u26 26) u32 32)⟩,⟨(R u109 Z2357 109),Z6570,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3341⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5122 u26 26) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1780,(R Z5716 u32 32),Z1780,Z1780⟩,⟨Z2575,Z7141,Z2575,Z2575⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4124 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1140,Z5266,Z1140,Z1140⟩,⟨Z2038,Z6060,Z2038,Z2038⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R u72 Z276 72),(R Z4365 u22 22),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1357 u92 92),(R Z5402 u20 20),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2233 107),Z6352,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3176⟩,⟨⟨Z512,Z4668,Z512,Z512⟩,⟨(R Z1571 u78 78),(R Z5619 u26 26),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6638,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3417⟩,⟨⟨Z924,(R Z5146 u78 78),Z924,Z924⟩,⟨Z1844,Z5741,Z1844,Z1844⟩,⟨Z2670,Z7279,Z2670,Z2670⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4168 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1157 23),Z5302,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u56 Z2066 56),Z6102,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u60 Z2958 60)⟩,⟨⟨(R u72 Z331 72),(R Z4480 u27 27),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1466,(R (R Z5447 u22 22) u27 27),Z1466,Z1466⟩,⟨(R u45 Z2307 45),Z6420,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u45 Z628 45),(R Z5065 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1617,(R Z5655 u27 27),Z1617,Z1617⟩,⟨(R u113 Z2508 113),Z6694,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3467⟩,⟨⟨(R Z984 u87 87),(R Z5178 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1877,(R Z5772 u32 32),Z1877,Z1877⟩,⟨(R u113 Z2725 113),Z7619,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3741⟩⟩,⟨⟨⟨Z139,(R Z4214 u32 32),Z139,Z139⟩,⟨(R u72 Z1241 72),(R (R Z5346 u20 20) u26 26),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6158,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2999⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4545,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1497,(R (R Z5471 u22 22) u32 32),Z1497,Z1497⟩,⟨(R u109 Z2324 109),Z6466,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5089 u22 22) u26 26) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5686 u27 27),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2527 49),Z6863,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3555⟩,⟨⟨(R Z1040 u92 92),(R (R Z5209 u22 22) u26 26),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u109 Z1931 109),Z5845,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2782 u120 120),Z7771,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,(R Z5250 u27 27),Z1128,Z1128⟩,⟨Z1992,Z6014,Z1992,Z1992⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨(R u65 Z232 65),(R (R Z4329 u22 22) u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1339,(R (R Z5374 u20 20) u32 32),Z1339,Z1339⟩,⟨(R u43 Z2218 43),Z6298,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u12 Z470 12),(R Z4586 u32 32),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1547,(R Z5601 u26 26),Z1547,Z1547⟩,⟨(R u109 Z2363 109),Z6585,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3357⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5128 u27 27) u32 32) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1789 43),Z5720,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),Z7159,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4140 u26 26) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1144,(R Z5270 u32 32),Z1144,Z1144⟩,⟨Z2047,Z6072,Z2047,Z2047⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R u72 Z286 72),(R Z4436 u26 26),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1398,(R Z5411 u20 20),Z1398,Z1398⟩,⟨(R u107 Z2237 107),Z6370,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u107 Z551 107),Z4688,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1588,(R Z5627 u26 26),Z1588,Z1588⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6658,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3439⟩,⟨⟨Z930,(R (R Z5150 u32 32) u78 78),Z930,Z930⟩,⟨Z1856,(R Z5753 u32 32),Z1856,Z1856⟩,⟨(R (R Z2679 u120 120) u124 124),Z7534,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4184 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1161 23),(R (R (R Z5314 u20 20) u22 22) u26 26),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2080,Z6116,Z2080,Z2080⟩,Z2979⟩,⟨⟨(R u72 Z380 72),(R Z4505 u27 27),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1471,(R (R Z5453 u22 22) u27 27),Z1471,Z1471⟩,⟨(R u45 Z2311 45),Z6430,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u128 Z3238 128)⟩,⟨⟨(R u109 Z660 109),(R Z5072 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1623 u87 87),(R (R Z5663 u27 27) u32 32),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2512 113),Z6758,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3493⟩,⟨⟨Z1018,(R Z5186 u78 78),Z1018,Z1018⟩,⟨Z1885,(R Z5778 u32 32),Z1885,Z1885⟩,⟨(R u56 Z2745 56),Z7654,(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3760⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4228,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R Z1276 u26 26) u27 27),(R (R Z5352 u20 20) u27 27),(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,⟨(R Z2176 u44 44),Z6178,(R Z2176 u44 44),(R Z2176 u44 44)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u72 Z398 72),Z4549,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1506,(R Z5487 u22 22),Z1506,Z1506⟩,⟨(R u109 Z2328 109),Z6480,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3317⟩,⟨⟨(R u80 Z752 80),(R (R Z5093 u22 22) u78 78),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1742,(R Z5692 u27 27),Z1742,Z1742⟩,⟨(R u49 Z2531 49),Z6872,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3589⟩,⟨⟨(R Z1067 u22 22),(R Z5214 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1953,Z5954,Z1953,Z1953⟩,⟨(R Z2786 u120 120),Z7782,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1132,(R Z5256 u27 27),Z1132,Z1132⟩,⟨Z1996,Z6036,Z1996,Z1996⟩,(R u56 Z2844 56)⟩,⟨⟨Z244,(R Z4338 u22 22),Z244,Z244⟩,⟨Z1343,(R (R Z5380 u20 20) u32 32),Z1343,Z1343⟩,⟨(R u43 Z2224 43),Z6314,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3145 109)⟩,⟨⟨Z495,Z4620,Z495,Z495⟩,⟨Z1554,(R Z5607 u26 26),Z1554,Z1554⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6594,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3375⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R (R Z5132 u27 27) u78 78),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨(R u107 Z1818 107),Z5726,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),Z7196,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4149 u32 32) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1149 23),(R Z5276 u32 32),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2051,Z6082,Z2051,Z2051⟩,(R u113 Z2924 113)⟩,⟨⟨Z300,(R Z4452 u26 26),Z300,Z300⟩,⟨Z1403,(R (R Z5435 u22 22) u26 26),Z1403,Z1403⟩,⟨(R u107 Z2241 107),Z6386,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u107 Z558 107),Z4708,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1601,(R Z5636 u26 26),Z1601,Z1601⟩,⟨(R u49 Z2496 49),Z6664,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3455⟩,⟨⟨Z934,(R (R Z5156 u32 32) u78 78),Z934,Z934⟩,⟨(R Z1862 u44 44),(R Z5759 u32 32),(R Z1862 u44 44),(R Z1862 u44 44)⟩,⟨(R u49 Z2694 49),Z7554,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4201 u26 26),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1165 23),(R (R Z5319 u20 20) u22 22),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u72 Z2088 72),Z6124,(R u72 Z2088 72),(R u72 Z2088 72)⟩,Z2991⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4511 u27 27),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1475,(R Z5459 u22 22),Z1475,Z1475⟩,⟨(R u109 Z2315 109),Z6438,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3244 128)⟩,⟨⟨Z688,(R (R Z5077 u20 20) u78 78),Z688,Z688⟩,⟨(R u128 (R u80 Z1661 80) 128),(R (R Z5667 u27 27) u32 32),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u113 Z2516 113),Z6823,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3500⟩,⟨⟨Z1025,(R Z5197 u20 20),Z1025,Z1025⟩,⟨Z1889,Z5809,Z1889,Z1889⟩,⟨Z2768,Z7673,Z2768,Z2768⟩,Z3764⟩⟩,⟨⟨⟨Z183,Z4246,Z183,Z183⟩,⟨Z1283,(R (R Z5356 u20 20) u27 27),Z1283,Z1283⟩,⟨Z2194,Z6190,Z2194,Z2194⟩,(R u60 (R u28 Z3056 28) 60)⟩,⟨⟨(R u1 Z414 1),(R Z4556 u32 32),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1514,(R Z5501 u22 22),Z1514,Z1514⟩,⟨(R u45 Z2333 45),Z6498,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3321⟩,⟨⟨Z767,(R (R Z5100 u22 22) u78 78),Z767,Z767⟩,⟨Z1768,(R Z5700 u27 27),Z1768,Z1768⟩,⟨(R u113 Z2551 113),Z6979,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3601⟩,⟨⟨Z1088,(R Z5221 u22 22),Z1088,Z1088⟩,⟨Z1963,Z5974,Z1963,Z1963⟩,⟨(R u56 Z2793 56),Z7788,(R u56 Z2793 56),(R u56 Z2793 56)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1094 u87 87),(R Z5239 u26 26),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1981,Z5994,Z1981,Z1981⟩,⟨(R u23 Z2807 23),Z7804,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4274 u20 20) u32 32),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1293,(R (R Z5363 u20 20) u32 32),Z1293,Z1293⟩,⟨Z2201,Z6210,Z2201,Z2201⟩,(R u45 Z3115 45)⟩,⟨⟨(R u65 Z443 65),(R Z4568 u32 32),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1519,(R (R Z5589 u26 26) u27 27),Z1519,Z1519⟩,⟨(R u45 Z2338 45),Z6518,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3328⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5118 u26 26) u78 78),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1775,(R Z5711 u32 32),Z1775,Z1775⟩,⟨(R u113 Z2556 113),Z7102,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3620⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨Z1137,Z5261,Z1137,Z1137⟩,⟨Z2021,Z6054,Z2021,Z2021⟩,(R u56 Z2853 56)⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z4361 u22 22),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R Z1354 u92 92),(R Z5395 u20 20),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2229 107),Z6338,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3158⟩,⟨⟨(R Z509 u76 76),Z4645,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1568 u78 78),(R (R Z5612 u26 26) u32 32),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6622,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3403⟩,⟨⟨Z921,(R Z5139 u78 78),Z921,Z921⟩,⟨Z1833,Z5733,Z1833,Z1833⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7269,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4160 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1154 23),Z5290,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2060,Z6092,Z2060,Z2060⟩,(R u60 Z2947 60)⟩,⟨⟨(R u23 Z320 23),(R Z4468 u26 26),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1410 u92 92),(R (R Z5443 u22 22) u27 27),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2299 45),Z6406,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3209⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z5062 u78 78),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1610,(R Z5646 u26 26),Z1610,Z1610⟩,⟨(R u49 Z2505 49),Z6682,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3463⟩,⟨⟨Z972,(R Z5170 u78 78),Z972,Z972⟩,⟨Z1874,(R Z5767 u32 32),Z1874,Z1874⟩,⟨(R u113 Z2718 113),Z7601,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4209,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1201,(R (R (R Z5340 u20 20) u26 26) u27 27),Z1201,Z1201⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6148,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4524,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1492,(R (R Z5466 u22 22) u32 32),Z1492,Z1492⟩,⟨(R u109 Z2321 109),Z6458,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3300 128)⟩,⟨⟨Z724,(R (R Z5082 u20 20) u78 78),Z724,Z724⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5681 u27 27),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2522,Z6852,Z2522,Z2522⟩,Z3525⟩,⟨⟨(R Z1037 u92 92),(R Z5203 u20 20),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u109 Z1924 109),Z5830,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2779,Z7680,Z2779,Z2779⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1125,(R Z5246 u26 26),Z1125,Z1125⟩,⟨Z1989,Z6006,Z1989,Z1989⟩,⟨(R (R Z2835 u87 87) u120 120),Z7837,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4292 u20 20),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1305,(R Z5371 u20 20),Z1305,Z1305⟩,⟨Z2205,Z6226,Z2205,Z2205⟩,(R u45 Z3124 45)⟩,⟨⟨Z459,(R Z4572 u32 32),Z459,Z459⟩,⟨(R (R Z1543 u22 22) u32 32),(R (R Z5598 u26 26) u32 32),(R (R Z1543 u22 22) u32 32),(R (R Z1543 u22 22) u32 32)⟩,⟨(R u109 Z2358 109),Z6574,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3351⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5125 u26 26) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1781,Z5717,Z1781,Z1781⟩,⟨(R u49 Z2579 49),Z7147,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4130 u22 22) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1141,Z5267,Z1141,Z1141⟩,⟨Z2043,Z6066,Z2043,Z2043⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨(R u72 Z277 72),(R Z4368 u22 22),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1358,(R Z5403 u20 20),Z1358,Z1358⟩,⟨(R u107 Z2234 107),Z6356,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4672,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1572,(R Z5620 u26 26),Z1572,Z1572⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6642,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3432⟩,⟨⟨Z926,(R Z5147 u78 78),Z926,Z926⟩,⟨Z1849,Z5742,Z1849,Z1849⟩,⟨(R (R Z2675 u120 120) u124 124),Z7280,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3686⟩⟩,⟨⟨⟨Z87,(R Z4170 u78 78),Z87,Z87⟩,⟨(R u23 Z1158 23),Z5305,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2076,Z6110,Z2076,Z2076⟩,(R u60 Z2960 60)⟩,⟨⟨(R u72 Z333 72),(R Z4488 u27 27),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1467,(R (R Z5448 u22 22) u27 27),Z1467,Z1467⟩,⟨(R u45 Z2308 45),Z6422,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u45 Z634 45),(R Z5067 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1619 u87 87),(R Z5658 u27 27),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2509 113),Z6702,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3488⟩,⟨⟨(R Z985 u87 87),(R Z5181 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1879,(R Z5773 u32 32),Z1879,Z1879⟩,⟨(R u113 Z2726 113),Z7620,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3756⟩⟩,⟨⟨⟨Z141,(R Z4216 u32 32),Z141,Z141⟩,⟨(R u72 Z1244 72),(R (R Z5347 u20 20) u26 26),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6160,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u72 Z395 72),Z4546,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1503,(R (R Z5472 u22 22) u32 32),Z1503,Z1503⟩,⟨(R u109 Z2325 109),Z6470,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5090 u22 22) u27 27) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5687 u27 27),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2528 49),Z6869,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3557⟩,⟨⟨(R Z1041 u92 92),(R (R Z5210 u22 22) u27 27),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1939,Z5846,Z1939,Z1939⟩,⟨(R Z2783 u120 120),Z7772,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,(R Z5251 u27 27),Z1129,Z1129⟩,⟨Z1993,Z6022,Z1993,Z1993⟩,(R Z2839 u87 87)⟩,⟨⟨(R u65 Z233 65),(R (R Z4330 u22 22) u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1340,(R (R Z5375 u20 20) u32 32),Z1340,Z1340⟩,⟨(R u43 Z2221 43),Z6300,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u12 Z472 12),(R Z4588 u32 32),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1549,(R Z5602 u26 26),Z1549,Z1549⟩,⟨(R Z2381 u78 78),Z6586,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5129 u27 27) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1801 43),Z5723,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2604 113),Z7160,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4142 u27 27) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1145,(R Z5271 u32 32),Z1145,Z1145⟩,⟨Z2048,Z6074,Z2048,Z2048⟩,Z2893⟩,⟨⟨(R u72 Z289 72),(R Z4440 u26 26),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1399,(R (R (R Z5431 u22 22) u26 26) u27 27),Z1399,Z1399⟩,⟨(R u107 Z2238 107),Z6372,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u107 Z554 107),Z4692,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u23 Z1592 23),(R Z5630 u26 26),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6660,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3451⟩,⟨⟨Z931,(R (R Z5151 u32 32) u78 78),Z931,Z931⟩,⟨(R Z1858 u44 44),(R Z5754 u32 32),(R Z1858 u44 44),(R Z1858 u44 44)⟩,⟨(R (R Z2680 u120 120) u124 124),Z7535,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4186 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u23 Z1162 23),(R (R (R Z5315 u20 20) u22 22) u27 27),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u72 Z2082 72),Z6118,(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z2982⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4507 u27 27),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1472,(R (R Z5454 u22 22) u32 32),Z1472,Z1472⟩,⟨(R u45 Z2312 45),Z6432,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 Z3239 128)⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5073 u20 20) u22 22) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u80 Z1654 80),(R (R Z5664 u27 27) u32 32),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u113 Z2513 113),Z6787,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3495⟩,⟨⟨Z1019,(R (R Z5193 u20 20) u22 22),Z1019,Z1019⟩,⟨Z1886,Z5789,Z1886,Z1886⟩,⟨(R u56 Z2746 56),Z7655,(R u56 Z2746 56),(R u56 Z2746 56)⟩,Z3761⟩⟩,⟨⟨⟨Z177,Z4232,Z177,Z177⟩,⟨(R (R Z1278 u26 26) u27 27),(R (R (R Z5353 u20 20) u27 27) u32 32),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R Z2177 u44 44),Z6182,(R Z2177 u44 44),(R Z2177 u44 44)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z4551,(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨Z1507,(R Z5488 u22 22),Z1507,Z1507⟩,⟨(R u45 Z2330 45),Z6482,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3318⟩,⟨⟨(R u80 Z753 80),(R (R Z5094 u22 22) u78 78),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1754,(R Z5693 u27 27),Z1754,Z1754⟩,⟨(R u49 Z2532 49),Z6940,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3591⟩,⟨⟨Z1076,(R Z5216 u22 22),Z1076,Z1076⟩,⟨Z1956,Z5956,Z1956,Z1956⟩,⟨Z2787,Z7783,Z2787,Z2787⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1133,(R Z5257 u27 27),Z1133,Z1133⟩,⟨Z2012,Z6044,Z2012,Z2012⟩,(R u56 Z2846 56)⟩,⟨⟨Z247,(R Z4340 u22 22),Z247,Z247⟩,⟨Z1350,(R (R Z5381 u20 20) u32 32),Z1350,Z1350⟩,⟨(R (R u43 Z2225 43) u44 44),Z6318,(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,(R u109 Z3147 109)⟩,⟨⟨Z505,Z4626,Z505,Z505⟩,⟨Z1556,(R (R Z5608 u26 26) u32 32),Z1556,Z1556⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6606,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3376⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R (R Z5133 u27 27) u78 78),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨(R u107 Z1819 107),Z5727,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),Z7233,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4150 u32 32) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1150 23),Z5278,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u56 Z2052 56),Z6084,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u23 Z314 23),(R Z4461 u26 26),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1404,(R (R Z5437 u22 22) u26 26),Z1404,Z1404⟩,⟨(R u107 Z2269 107),Z6390,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u128 Z3197 128)⟩,⟨⟨(R Z559 u76 76),(R (R Z5057 u20 20) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1602,(R Z5638 u26 26),Z1602,Z1602⟩,⟨(R u49 Z2498 49),Z6666,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3456⟩,⟨⟨Z936,(R Z5160 u78 78),Z936,Z936⟩,⟨(R Z1863 u44 44),(R Z5760 u32 32),(R Z1863 u44 44),(R Z1863 u44 44)⟩,⟨(R u113 Z2708 113),Z7573,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4203 u26 26),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1166 23),(R (R Z5321 u20 20) u22 22),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u72 Z2090 72),Z6126,(R u72 Z2090 72),(R u72 Z2090 72)⟩,Z2992⟩,⟨⟨(R u72 Z385 72),(R Z4514 u32 32),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1477,(R Z5462 u22 22),Z1477,Z1477⟩,⟨(R u109 Z2316 109),Z6440,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3246 128)⟩,⟨⟨Z691,(R (R (R Z5078 u20 20) u32 32) u78 78),Z691,Z691⟩,⟨(R u80 Z1665 80),(R (R Z5670 u27 27) u32 32),(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u113 Z2517 113),Z6824,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3501⟩,⟨⟨Z1027,(R (R Z5198 u20 20) u32 32),Z1027,Z1027⟩,⟨Z1890,Z5818,Z1890,Z1890⟩,⟨Z2769,Z7674,Z2769,Z2769⟩,Z3765⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4248,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1284,(R (R Z5357 u20 20) u27 27),Z1284,Z1284⟩,⟨Z2195,Z6198,Z2195,Z2195⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨Z429,(R Z4558 u32 32),Z429,Z429⟩,⟨Z1515,(R Z5502 u22 22),Z1515,Z1515⟩,⟨(R u45 Z2334 45),Z6502,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3322⟩,⟨⟨Z776,(R (R Z5101 u22 22) u78 78),Z776,Z776⟩,⟨Z1770,(R Z5701 u27 27),Z1770,Z1770⟩,⟨(R u113 Z2552 113),Z7005,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3602⟩,⟨⟨(R Z1089 u87 87),(R (R Z5235 u26 26) u27 27),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1964,Z5978,Z1964,Z1964⟩,⟨(R u56 (R u23 Z2794 23) 56),Z7789,(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1122,(R Z5241 u26 26),Z1122,Z1122⟩,⟨Z1982,Z5998,Z1982,Z1982⟩,⟨Z2827,Z7805,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4276 u20 20) u32 32),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1299,(R Z5365 u20 20),Z1299,Z1299⟩,⟨Z2202,Z6214,Z2202,Z2202⟩,(R u45 Z3117 45)⟩,⟨⟨(R u65 Z446 65),(R Z4569 u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1529,(R (R Z5593 u26 26) u27 27),Z1529,Z1529⟩,⟨(R u45 Z2339 45),Z6522,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3337⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z5119 u26 26) u78 78),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1778,(R Z5712 u32 32),Z1778,Z1778⟩,⟨(R u113 Z2557 113),Z7137,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4121 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1138,Z5262,Z1138,Z1138⟩,⟨Z2022,Z6056,Z2022,Z2022⟩,(R u56 Z2856 56)⟩,⟨⟨(R Z272 u22 22),(R Z4362 u22 22),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1355 u92 92),(R Z5396 u20 20),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2230 107),Z6340,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3165⟩,⟨⟨(R Z510 u78 78),Z4652,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1569 u78 78),(R (R Z5615 u26 26) u32 32),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨Z2435,Z6630,Z2435,Z2435⟩,Z3405⟩,⟨⟨Z922,(R Z5142 u78 78),Z922,Z922⟩,⟨Z1837,Z5736,Z1837,Z1837⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7270,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4164 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1155 23),Z5298,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u56 Z2061 56),Z6094,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u60 Z2949 60)⟩,⟨⟨(R u72 Z328 72),(R (R Z4474 u27 27) u32 32),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1411 u92 92),(R (R (R Z5444 u22 22) u27 27) u32 32),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2300 45),Z6414,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3211⟩,⟨⟨Z618,(R (R Z5063 u32 32) u78 78),Z618,Z618⟩,⟨Z1611,(R (R Z5653 u27 27) u32 32),Z1611,Z1611⟩,⟨(R u113 Z2506 113),Z6690,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3464⟩,⟨⟨Z982,(R Z5171 u78 78),Z982,Z982⟩,⟨Z1875,(R Z5768 u32 32),Z1875,Z1875⟩,⟨(R u113 Z2719 113),Z7607,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4210,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1238,(R (R (R Z5342 u20 20) u26 26) u32 32),Z1238,Z1238⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6150,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2997⟩,⟨⟨(R u72 Z391 72),Z4528,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1493,(R (R Z5467 u22 22) u32 32),Z1493,Z1493⟩,⟨(R u109 Z2322 109),Z6460,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3306 128)⟩,⟨⟨(R Z746 u16 16),(R (R Z5083 u20 20) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5682 u27 27),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2525 49),Z6857,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3543⟩,⟨⟨Z1038,(R Z5206 u20 20),Z1038,Z1038⟩,⟨(R u109 Z1925 109),Z5831,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2780,Z7682,Z2780,Z2780⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1126,(R Z5247 u27 27),Z1126,Z1126⟩,⟨Z1990,Z6007,Z1990,Z1990⟩,⟨(R (R Z2836 u87 87) u120 120),Z7840,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4308 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1306,(R Z5372 u20 20),Z1306,Z1306⟩,⟨Z2206,Z6294,Z2206,Z2206⟩,(R u45 Z3125 45)⟩,⟨⟨(R u12 Z460 12),(R Z4582 u32 32),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R (R Z1545 u22 22) u26 26) u32 32),(R Z5599 u26 26),(R (R (R Z1545 u22 22) u26 26) u32 32),(R (R (R Z1545 u22 22) u26 26) u32 32)⟩,⟨(R u109 Z2360 109),Z6578,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5126 u26 26) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1782,Z5718,Z1782,Z1782⟩,⟨(R u49 Z2588 49),Z7148,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4137 u26 26) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1142,(R Z5268 u32 32),Z1142,Z1142⟩,⟨Z2044,Z6068,Z2044,Z2044⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z283,(R (R Z4430 u26 26) u32 32),Z283,Z283⟩,⟨(R Z1359 u92 92),(R Z5407 u20 20),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2235 107),Z6358,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4674,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u23 Z1586 23),(R Z5623 u26 26),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6646,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3433⟩,⟨⟨Z927,(R (R Z5148 u32 32) u78 78),Z927,Z927⟩,⟨Z1850,Z5745,Z1850,Z1850⟩,⟨(R (R Z2676 u120 120) u124 124),Z7288,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3688⟩⟩,⟨⟨⟨Z88,(R Z4172 u78 78),Z88,Z88⟩,⟨(R u23 Z1159 23),Z5306,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2077,Z6112,Z2077,Z2077⟩,(R Z2971 u26 26)⟩,⟨⟨(R u72 Z335 72),(R Z4492 u27 27),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1468,(R (R Z5449 u22 22) u27 27),Z1468,Z1468⟩,⟨(R u45 Z2309 45),Z6426,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u109 Z657 109),(R Z5068 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1620 u87 87),(R Z5661 u27 27),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2510 113),Z6725,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3489⟩,⟨⟨(R Z988 u87 87),(R Z5182 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1882,(R Z5774 u32 32),Z1882,Z1882⟩,⟨Z2731,Z7624,Z2731,Z2731⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4220,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1254,(R (R Z5350 u20 20) u26 26),Z1254,Z1254⟩,⟨Z2155,Z6162,Z2155,Z2155⟩,(R u107 Z3037 107)⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4547,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1504,(R Z5481 u22 22),Z1504,Z1504⟩,⟨(R u109 Z2326 109),Z6472,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z750,(R (R Z5091 u22 22) u78 78),Z750,Z750⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5688 u27 27),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2529 49),Z6870,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3559⟩,⟨⟨Z1042,(R Z5211 u22 22),Z1042,Z1042⟩,⟨Z1943,Z5855,Z1943,Z1943⟩,⟨(R Z2784 u120 120),Z7773,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1130,(R Z5252 u27 27),Z1130,Z1130⟩,⟨Z1994,Z6032,Z1994,Z1994⟩,(R u56 Z2841 56)⟩,⟨⟨(R u65 Z237 65),(R (R Z4331 u22 22) u32 32),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,(R (R Z5376 u20 20) u32 32),Z1341,Z1341⟩,⟨(R u43 Z2222 43),Z6304,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u12 Z474 12),Z4604,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1550,(R Z5603 u26 26),Z1550,Z1550⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6588,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3372⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5130 u27 27) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1807,Z5724,Z1807,Z1807⟩,⟨(R u113 Z2605 113),Z7161,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4144 u27 27) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1146,(R Z5272 u32 32),Z1146,Z1146⟩,⟨Z2049,Z6078,Z2049,Z2049⟩,(R u49 Z2902 49)⟩,⟨⟨Z292,(R Z4444 u26 26),Z292,Z292⟩,⟨Z1400,(R (R (R Z5433 u22 22) u26 26) u32 32),Z1400,Z1400⟩,⟨(R u107 Z2239 107),Z6378,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 Z3185 128)⟩,⟨⟨(R u107 Z556 107),Z4704,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1595 u27 27) u32 32),(R Z5632 u26 26),(R (R Z1595 u27 27) u32 32),(R (R Z1595 u27 27) u32 32)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6661,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3452⟩,⟨⟨Z932,(R (R Z5152 u32 32) u78 78),Z932,Z932⟩,⟨(R Z1859 u44 44),(R Z5755 u32 32),(R Z1859 u44 44),(R Z1859 u44 44)⟩,⟨Z2681,Z7552,Z2681,Z2681⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4188 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u23 Z1163 23),(R (R Z5316 u20 20) u22 22),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u72 Z2084 72),Z6120,(R u72 Z2084 72),(R u72 Z2084 72)⟩,Z2989⟩,⟨⟨(R u72 Z382 72),(R Z4508 u27 27),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1473,(R Z5455 u22 22),Z1473,Z1473⟩,⟨(R u109 Z2313 109),Z6434,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5075 u20 20) u26 26) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u128 Z1655 128),(R (R Z5665 u27 27) u32 32),(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u113 Z2514 113),Z6800,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3496⟩,⟨⟨Z1021,(R (R Z5195 u20 20) u26 26),Z1021,Z1021⟩,⟨Z1887,Z5791,Z1887,Z1887⟩,⟨(R u56 Z2748 56),Z7656,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3762⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4234,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1279 u26 26),(R (R Z5354 u20 20) u27 27),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2178 u44 44),Z6186,(R Z2178 u44 44),(R Z2178 u44 44)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u72 Z402 72),Z4552,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1509,(R Z5494 u22 22),Z1509,Z1509⟩,⟨(R u45 Z2331 45),Z6484,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3319⟩,⟨⟨(R u80 Z755 80),(R (R Z5096 u22 22) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1755,(R Z5696 u27 27),Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z6959,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3598⟩,⟨⟨Z1077,(R Z5217 u22 22),Z1077,Z1077⟩,⟨Z1959,Z5958,Z1959,Z1959⟩,⟨(R u56 Z2789 56),Z7784,(R u56 Z2789 56),(R u56 Z2789 56)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,(R Z5258 u32 32),Z1134,Z1134⟩,⟨Z2017,Z6048,Z2017,Z2017⟩,(R u56 Z2847 56)⟩,⟨⟨Z256,(R Z4344 u22 22),Z256,Z256⟩,⟨Z1351,(R Z5385 u20 20),Z1351,Z1351⟩,⟨(R u107 Z2226 107),Z6326,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4628,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1558,(R (R Z5609 u26 26) u32 32),Z1558,Z1558⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6614,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3378⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R Z5136 u27 27) u78 78),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u107 Z1827 107),Z5730,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),Z7235,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4151 u32 32) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1151 23),Z5279,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2054,Z6086,Z2054,Z2054⟩,(R u113 Z2934 113)⟩,⟨⟨(R u23 Z316 23),(R Z4464 u26 26),(R u23 Z316 23),(R u23 Z316 23)⟩,⟨(R Z1407 u92 92),(R (R Z5438 u22 22) u26 26),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2270 107),Z6394,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z5058 u22 22) u78 78),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1604,(R Z5641 u26 26),Z1604,Z1604⟩,⟨(R u49 Z2499 49),Z6674,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3458⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z5163 u78 78),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1864,(R Z5762 u32 32),Z1864,Z1864⟩,⟨(R u113 Z2712 113),Z7584,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4204 u26 26),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1167 23),(R (R Z5322 u20 20) u22 22),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u72 Z2093 72),Z6134,(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u72 Z386 72),(R Z4516 u32 32),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1489,(R Z5463 u22 22),Z1489,Z1489⟩,⟨(R u109 Z2317 109),Z6442,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3263⟩,⟨⟨(R Z693 u16 16),(R (R Z5079 u20 20) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u128 Z1666 128),(R (R Z5671 u27 27) u32 32),(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u113 Z2518 113),Z6833,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3517⟩,⟨⟨Z1028,(R Z5200 u20 20),Z1028,Z1028⟩,⟨(R u45 Z1892 45),Z5823,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2770,Z7675,Z2770,Z2770⟩,Z3769⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4252,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1286,(R (R Z5358 u20 20) u27 27),Z1286,Z1286⟩,⟨Z2196,Z6202,Z2196,Z2196⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4560 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1516,(R Z5508 u22 22),Z1516,Z1516⟩,⟨(R u45 Z2335 45),Z6506,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3324⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R (R Z5115 u26 26) u27 27) u78 78),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1771,(R Z5708 u32 32),Z1771,Z1771⟩,⟨(R u113 Z2553 113),Z7013,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3603⟩,⟨⟨(R Z1090 u87 87),(R Z5236 u26 26),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1967,Z5982,Z1967,Z1967⟩,⟨(R u56 Z2795 56),Z7791,(R u56 Z2795 56),(R u56 Z2795 56)⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29468 ok29468)
