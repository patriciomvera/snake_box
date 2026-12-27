import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s30301 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 792710504258076684) (lf 57349)) (node (lf 10773096719422698307588) (lf 819734300642885648) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4362592313) (lf 94566456082476) (lf 4362592313) (lf 4362592313)) (node (lf 7315693637) (lf 129757338665068) (lf 7315693637) (lf 7315693637))) (node (node (lf 79791760605869319544422404) (lf 3309941) (lf 792714902036152340) (lf 79791760605869319544422404)) (node (lf 59926672416811) (lf 8264961083723387158552) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893197963) (lf 1117005965339246638) (lf 13893197963) (lf 13893197963)) (node (lf 8523735119) (lf 116010288382000) (lf 8523735119) (lf 8523735119))) (node (node (lf 26939175837705) (lf 136352529055772) (lf 8707655926492527198244) (lf 26939175837705)) (node (lf 35737416622097) (lf 100064014286876) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974726248130400632852) (lf 9150593976835685220424) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 1062977069569114216) (lf 2039929) (lf 2039929))) (node (node (lf 10330573028832560988168) (lf 105564056043584) (lf 1062946276330930224) (lf 10330573028832560988168)) (node (lf 66524279021593) (lf 1116979577060163614) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827019) (lf 1004407179904008204) (lf 1827019) (lf 1827019)) (node (lf 3457297) (lf 936823494652919816) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3539273) (lf 1044912086343712780) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 9150485859658302554128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 7600923344060025405484) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1004407181514620964) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885804043) (lf 3539327) (lf 1044926383753330726) (lf 2885804043)) (node (lf 59927477723149) (lf 83571340050456) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364644900102929465358) (lf 927841587252805686) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909361) (lf 950363986925699122) (lf 909361) (lf 909361))) (node (node (lf 114909770817679) (lf 13086605352) (lf 765703200144965670) (lf 114909770817679)) (node (lf 105564995944592) (lf 1117005965339246620) (lf 105564995944592) (lf 105564995944592)) (node (lf 103367511432038938879508502) (lf 9150593983432754987092) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2056435) (lf 7010393326728413020168) (lf 2056435) (lf 2056435))) (node (node (lf 12550660251) (lf 1008919579315667022) (lf 134148203708472) (lf 12550660251)) (node (lf 138001528610987) (lf 1008900880973791272) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241755165) (lf 1004399483456716814) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 9002947931467330224136) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3539285) (lf 1071944681774759950) (lf 11074084997)) (node (lf 57727112241161) (lf 819738698689249304) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503843527) (lf 9150512896649229615148) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 1004407181648838694) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 80999653353768227677749252) (lf 1116999919636250640) (lf 114359947362360) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 100059182333980) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510223439) (lf 927843786276061242) (lf 6510223439) (lf 6510223439)) (node (lf 8255332403) (lf 129756532932664) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403094675) (lf 109964249595950) (lf 8560226090190170095654) (lf 10403094675)) (node (lf 16443138213) (lf 86869874638878) (lf 16443138213) (lf 16443138213)) (node (lf 1777753) (lf 1004399483054063624) (lf 1777753) (lf 1777753)) (node (lf 115457101795695841518534718) (lf 87970057519112) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86441664369572064459407374) (lf 9150269686876188377104) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244511) (lf 1116994970222805032) (lf 35738356244511) (lf 35738356244511)) (node (lf 8302034753247350751392) (lf 950350790772703252) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227943) (lf 765699906978791436) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208302727) (lf 3228003) (lf 8781505941087655018510) (lf 11208302727)) (node (lf 90068884532267570048622626) (lf 1116976278524985368) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128107668906181) (lf 1008908577555300398) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846282987) (lf 122606955495466) (lf 16846282987) (lf 16846282987))) (node (node (lf 81605370723237347941498886) (lf 89620399243288) (lf 6494001601647080685604) (lf 81605370723237347941498886)) (node (lf 61026049810447) (lf 927836086473162780) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709085524113) (lf 927847084810944576) (lf 123709085524113) (lf 123709085524113)) (node (lf 2040053) (lf 130856849883196) (lf 2040053) (lf 2040053))) (node (node (lf 3691192343) (lf 107214866579514) (lf 1044928579018129450) (lf 3691192343)) (node (lf 100617327796375) (lf 86869874688030) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272217) (lf 1071972718918615048) (lf 15101272217) (lf 15101272217)) (node (lf 3293443) (lf 765686707202113544) (lf 3293443) (lf 3293443))) (node (node (lf 123708011454617) (lf 774698303698042896) (lf 123708011454617) (lf 123708011454617)) (node (lf 69823216672799) (lf 1117005965339246632) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876163) (lf 1062972117538930708) (lf 1876163) (lf 1876163)) (node (lf 3162419) (lf 8560027917512914272268) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 8781442889593360089100) (lf 155655)) (node (lf 10773348923200854310916) (lf 79173293293584) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362543153) (lf 7600878308063751618604) (lf 4362543153) (lf 4362543153)) (node (lf 6778560549) (lf 950350791846445092) (lf 6778560549) (lf 6778560549))) (node (node (lf 84122371432581) (lf 3449251) (lf 855765297222058004) (lf 84122371432581)) (node (lf 33538124898317) (lf 9150422813661565763608) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388872717) (lf 116556688949294) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344877774) (lf 1004410480854859824) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10035244958226898321416) (lf 107212987285534) (lf 1062939679261130788) (lf 10035244958226898321416)) (node (lf 35737416605713) (lf 1116994970222805020) (lf 35737416605713) (lf 35737416605713)) (node (lf 8117540287063797563540) (lf 1008919572671742028) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121032761) (lf 1099005866588143720) (lf 8121032761) (lf 8121032761))) (node (node (lf 119307817394313) (lf 954873083104755784) (lf 8781587024572645507120) (lf 119307817394313)) (node (lf 11511308769138242289688) (lf 9150539910550412492830) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 2056403) (lf 1062972117002059788) (lf 2056403) (lf 2056403)) (node (lf 3227925) (lf 1098953083654176776) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3440973) (lf 7231979437793722482700) (lf 1089541)) (node (lf 126455045701766) (lf 1116971880478769168) (lf 126455045701766) (lf 126455045701766)) (node (lf 97926681115943859833552900) (lf 864785694911365164) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 1044957720103157796) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 774708755769425936) (lf 801734202898137130) (lf 11476787339)) (node (lf 130304007577771) (lf 9150539907251877609496) (lf 130304007577771) (lf 130304007577771)) (node (lf 8191291231262545068174) (lf 1008906380545622070) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315726385) (lf 1044957721042681906) (lf 7315726385) (lf 7315726385))) (node (node (lf 97317584773261) (lf 10939777064) (lf 7674638259462424887334) (lf 97317584773261)) (node (lf 11289668611578869858322) (lf 116556688949276) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 2023641) (lf 14965956668) (lf 2023641) (lf 2023641)) (node (lf 16846250171) (lf 639585917903945736) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537051025421) (lf 1008922877850550356) (lf 1071961172301299772) (lf 33537051025421)) (node (lf 1126004372998013082) (lf 102258474074152) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826911) (lf 116008006680590) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 8781289767206029213708) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 8781397854696597929998) (lf 13221601413)) (node (lf 31338833158153) (lf 83571339657240) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259986953) (lf 954857687458938924) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080093924) (lf 1044957720237375526) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 774698310208405636) (lf 878288798956634136) (lf 114359947362364) (lf 774698310208405636)) (node (lf 61026184060971) (lf 5100601372) (lf 61026184060971) (lf 61026184060971)) (node (lf 5436448841) (lf 9150593969139103825978) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 134154579509304) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 136352529055790) (lf 8560081977201117233194) (lf 1220629)) (node (lf 16376021156) (lf 7084324430306089467934) (lf 16376021156) (lf 16376021156)) (node (lf 5973385241) (lf 122604673761288) (lf 5973385241) (lf 5973385241)) (node (lf 1040481) (lf 1071944681372106760) (lf 1040481) (lf 1040481))) (node (node (lf 8191210140627843104918) (lf 79167924437008) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823350956087) (lf 1008911876090232872) (lf 69823350956087) (lf 69823350956087)) (node (lf 843877) (lf 950357387842568212) (lf 843877) (lf 843877)) (node (lf 3195179) (lf 936836692819181580) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 87970862792724) (lf 13355835527)) (node (lf 102815948431499) (lf 7084324427007554584600) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107132035209) (lf 1008911876090232878) (lf 128107132035209) (lf 128107132035209)) (node (lf 15772246187) (lf 950373881993625642) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124972175) (lf 100066497314844) (lf 8560036937906308562980) (lf 113810124972175)) (node (lf 61027123585039) (lf 94566456066076) (lf 61027123585039) (lf 61027123585039)) (node (lf 1008921229322158224) (lf 9150593972437638709312) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007269) (lf 1044951124778221630) (lf 2007269) (lf 2007269))) (node (node (lf 10268893319) (lf 1008913531397734458) (lf 7231979454286396899370) (lf 10268893319)) (node (lf 1107989974220161190) (lf 7084387480700872769566) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778333) (lf 1004384090159480844) (lf 778333) (lf 778333)) (node (lf 3227913) (lf 7674611221371986198536) (lf 3227913) (lf 3227913))) (node (node (lf 1008911880453079192) (lf 1008885487810969616) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691372703) (lf 116556688949288) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892547) (lf 122606553661476) (lf 1892547) (lf 1892547)) (node (lf 3359031) (lf 747674507715854348) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 8560090967907697573900) (lf 1204357)) (node (lf 1368103) (lf 9150422809263519252496) (lf 1368103) (lf 1368103)) (node (lf 12953567408) (lf 819749698637578284) (lf 12953567408) (lf 12953567408)) (node (lf 15638241445) (lf 1004399484933111844) (lf 15638241445) (lf 15638241445))) (node (node (lf 900799099506311300) (lf 3219847) (lf 90170691387428) (lf 900799099506311300)) (node (lf 26941055082509) (lf 864774699795087384) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 837769594705231926) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040902862) (lf 1062972119417978928) (lf 16040902862) (lf 16040902862))) (node (node (lf 79724190736521) (lf 107212987531294) (lf 1044925280483246116) (lf 79724190736521)) (node (lf 3288670225) (lf 105561572507676) (lf 3288670225) (lf 3288670225)) (node (lf 778329) (lf 116556688949324) (lf 778329) (lf 778329)) (node (lf 1121531563521933528) (lf 720652915320127496) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 972865490711134344) (lf 113262784528460) (lf 8781713125362212110384) (lf 972865490711134344)) (node (lf 67624193466427) (lf 1116979577463177246) (lf 67624193466427) (lf 67624193466427)) (node (lf 2056347) (lf 1004384090293698574) (lf 2056347) (lf 2056347)) (node (lf 3408153) (lf 1062924286098374664) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3408207) (lf 9002866868873060663308) (lf 1409392645)) (node (lf 31338833174565) (lf 8265096187314162008080) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026930679425286276) (lf 900814491930394668) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 950352991003951142) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 878304191582781456) (lf 936842191719497770) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 1116976278928293912) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 864793391492759610) (lf 1712209) (lf 1712209)) (node (lf 860241) (lf 14160461880) (lf 860241) (lf 860241))) (node (node (lf 114909770817673) (lf 1008900885470511148) (lf 1044926379994841126) (lf 114909770817673)) (node (lf 12550856883) (lf 774706000279437342) (lf 12550856883) (lf 12550856883)) (node (lf 1728663) (lf 950340894362599432) (lf 1728663) (lf 1728663)) (node (lf 16779215084) (lf 7231790284410349322248) (lf 16779215084) (lf 16779215084))) (node (node (lf 10478164998020038606868) (lf 1117015863829921888) (lf 1062963868517138492) (lf 10478164998020038606868)) (node (lf 35738221912093) (lf 136347495284776) (lf 35738221912093) (lf 35738221912093)) (node (lf 778271) (lf 1004417075643023374) (lf 778271) (lf 778271)) (node (lf 3178789) (lf 6567707499954620760076) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3318163) (lf 7010564466812788293646) (lf 1105927)) (node (lf 57728186064937) (lf 9150296712871999160344) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135164195684672269221896) (lf 837769590141796398) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925227) (lf 1071979318001647654) (lf 1925227) (lf 1925227))) (node (node (lf 94567463469188) (lf 878301993096364056) (lf 134151156957244) (lf 94567463469188)) (node (lf 34637904994319) (lf 136347495235612) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436448785) (lf 9150485886046581620800) (lf 5436448785) (lf 5436448785)) (node (lf 1675403390463279188) (lf 122608700391484) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10182981046451145187332) (lf 107214598144054) (lf 93462515351594) (lf 10182981046451145187332)) (node (lf 34638441930803) (lf 9150359766565317345310) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973286937) (lf 1004407179635572744) (lf 5973286937) (lf 5973286937)) (node (lf 991297) (lf 8707601867903835865096) (lf 991297) (lf 991297))) (node (node (lf 88521357598865) (lf 1116971880478375952) (lf 88521357598865) (lf 88521357598865)) (node (lf 34638576148527) (lf 1008916274136809512) (lf 34638576148527) (lf 34638576148527)) (node (lf 876647) (lf 950363984912433172) (lf 876647) (lf 876647)) (node (lf 3326251) (lf 1098966279404814348) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13745036271623) (lf 3441009) (lf 1071944682177413140) (lf 13745036271623)) (node (lf 1053944578930204834) (lf 7822194189957278826520) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8560226109437932765320) (lf 1117002666804314158) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429720636300764741676) (lf 1062972119015325738) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 927828394321764490) (lf 107215269134364) (lf 7674611236765148987428) (lf 927828394321764490)) (node (lf 1450033) (lf 116553870065692) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 954873077803089992) (lf 1745107) (lf 1745107)) (node (lf 8121147447) (lf 1071979319612260414) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 900827140743299136) (lf 9003083058147849257002) (lf 12282159239)) (node (lf 35737953558569) (lf 837756400565698590) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007691) (lf 950352989259120652) (lf 1007691) (lf 1007691)) (node (lf 3244301) (lf 792708304966385672) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 6715389541134645952528) (lf 319523) (lf 319523)) (node (lf 105565935583390) (lf 819749693805674540) (lf 105565935583390) (lf 105565935583390)) (node (lf 1990851) (lf 122606956314666) (lf 1990851) (lf 1990851)) (node (lf 3227961) (lf 765688906493804556) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 1098955282677432332) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 864770301748576272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 581699) (lf 9150422824656682041388) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 122606552809508) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3408255) (lf 765703206855852070) (lf 1138699)) (node (lf 59926672416781) (lf 927825091357147160) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 900819989488533558) (lf 1695823) (lf 1695823)) (node (lf 7449976881) (lf 116010422566962) (lf 7449976881) (lf 7449976881))) (node (node (lf 88520417992841) (lf 1008913529518686238) (lf 8560226089090658467876) (lf 88520417992841)) (node (lf 12886352044) (lf 116553870311452) (lf 12886352044) (lf 12886352044)) (node (lf 680007) (lf 9150539936938691559502) (lf 680007) (lf 680007)) (node (lf 136905708339416) (lf 6493884492663606050824) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 3959660571) (lf 136352529055820) (lf 114354578489400) (lf 3959660571)) (node (lf 34638576115755) (lf 864785690750451752) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321741) (lf 950350790370050062) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 8560172030501967134728) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 9003056020057410568204) (lf 4630683653)) (node (lf 26940786663433) (lf 1008885489824694288) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302198343) (lf 1116987273641558060) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 116009617260582) (lf 1908841) (lf 1908841))) (node (node (lf 24740957921293) (lf 927848735286345744) (lf 96767761154096) (lf 24740957921293)) (node (lf 792728653582860428) (lf 1116979577059786780) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535523155985) (lf 927843783054819386) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577299093589848621104) (lf 116011630624824) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 1204243) (lf 107213927465004) (lf 1044926379994873894) (lf 1204243)) (node (lf 16308986035) (lf 864777994169024542) (lf 16308986035) (lf 16308986035)) (node (lf 2023623) (lf 950350789967396872) (lf 2023623) (lf 2023623)) (node (lf 16376496348) (lf 747685508200841224) (lf 16376496348) (lf 16376496348))) (node (node (lf 10551960965571011592206) (lf 136350381621368) (lf 1099005860212703292) (lf 10551960965571011592206)) (node (lf 1423172670715166748) (lf 1116992771199516712) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1843297) (lf 1071972719321268238) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 8707529812508821061644) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617368583) (lf 3473761) (lf 936826793187835918) (lf 2617368583)) (node (lf 89464347826477860678565896) (lf 900803493189976088) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107132035271) (lf 100064014286894) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 950357389318963242) (lf 16040960235) (lf 16040960235))) (node (node (lf 43432789811215) (lf 927848735823216664) (lf 1098992669026058320) (lf 43432789811215)) (node (lf 25841409253391) (lf 837764092583575580) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223377) (lf 1116998268757835840) (lf 6510223377) (lf 6510223377)) (node (lf 16443662549) (lf 127558314950716) (lf 16443662549) (lf 16443662549))) (node (node (lf 14295441557) (lf 1116999922186387510) (lf 1098971775351849002) (lf 14295441557)) (node (lf 93696104730989123407757334) (lf 864777994169073694) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885013) (lf 1044951121154342920) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 7674593206973476683784) (lf 3187075) (lf 3187075))) (node (node (lf 123705863954577) (lf 711647909048991760) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823216705583) (lf 123151745384488) (lf 69823216705583) (lf 69823216705583)) (node (lf 106994141370981130044981282) (lf 1004417076045676564) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178801) (lf 738667308461096972) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40134926082057) (lf 3178869) (lf 765693304540315668) (lf 40134926082057)) (node (lf 1417261) (lf 954846689523777560) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 136347495530542) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 950357389721616432) (lf 1957999) (lf 1957999))) (node (node (lf 9346855575561) (lf 116559171977244) (lf 792723698129174564) (lf 9346855575561)) (node (lf 3288719405) (lf 837769590141796380) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 8265069196502723313736) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 1044957723055947856) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428896601853558792) (lf 1008911880586788928) (lf 855780690384879664) (lf 10330428896601853558792)) (node (lf 66524279136297) (lf 8265042151815214858270) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810643) (lf 122604942196748) (lf 1810643) (lf 1810643)) (node (lf 3162383) (lf 801715504489578504) (lf 3162383) (lf 3162383))) (node (node (lf 1368227) (lf 7822194185559232315408) (lf 1368227) (lf 1368227)) (node (lf 35738356260921) (lf 94563100639276) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315726437) (lf 14966587448) (lf 7315726437) (lf 7315726437)) (node (lf 3195197) (lf 8707628891700623392780) (lf 3195197) (lf 3195197)))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 7231916387398939181068) (lf 90117)) (node (lf 10773348923201055662114) (lf 837748699420803088) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 35738222010417) (lf 7084369473998944649260) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315693605) (lf 130852622024787) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760605869320014209030) (lf 3252619) (lf 792714902304587796) (lf 79791760605869320014209030)) (node (lf 33538124898341) (lf 9150404799263056248856) (lf 33538124898341) (lf 33538124898341)) (node (lf 1053955576127045770) (lf 113258154016814) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8523735087) (lf 122607358148656) (lf 8523735087) (lf 8523735087))) (node (node (lf 44531361882121) (lf 13087260700) (lf 8781442902787499622436) (lf 44531361882121)) (node (lf 4362477615) (lf 102259682131996) (lf 4362477615) (lf 4362477615)) (node (lf 102762974708232082422267924) (lf 1008916276150272072) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121131113) (lf 1062977070374420584) (lf 8121131113) (lf 8121131113))) (node (node (lf 10330573028832560971784) (lf 107215269642304) (lf 1071953475719888944) (lf 10330573028832560971784)) (node (lf 11511056563710617518104) (lf 86869874933790) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2056415) (lf 1004410478438940684) (lf 2056415) (lf 2056415)) (node (lf 3522833) (lf 1044909887320424456) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3244363) (lf 1062926485121630220) (lf 1335443)) (node (lf 127005875298439) (lf 900799098767605776) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412161093) (lf 7822284272944942678060) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 1004410480049553444) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 878285499884830736) (lf 1062940782262845478) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 7822347312344609701912) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929432590) (lf 8265096208204882935862) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449747505) (lf 1004407182454145074) (lf 7449747505) (lf 7449747505))) (node (node (lf 114910844559503) (lf 107215269134376) (lf 792724797640802342) (lf 114910844559503)) (node (lf 1466419) (lf 113258154016796) (lf 1466419) (lf 1466419)) (node (lf 1777875) (lf 1008922873220038740) (lf 1777875) (lf 1777875)) (node (lf 2056427) (lf 7674476113383164837896) (lf 2056427) (lf 2056427))) (node (node (lf 12550627475) (lf 1117005970372755534) (lf 1044939574134423608) (lf 12550627475)) (node (lf 855786745484361882) (lf 1116987273641295912) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305045) (lf 950357387439915022) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 8781695088973470040072) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 738668408241160206) (lf 13221568645)) (node (lf 31339370061861) (lf 954846689523630104) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646665) (lf 927836089694666796) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 950367284655325222) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81000834017446539126980612) (lf 89619862372368) (lf 127554087092280) (lf 81000834017446539126980612)) (node (lf 26941189349415) (lf 102258474024988) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750412305) (lf 8265096210403906191418) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 129757338239032) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 123156241842222) (lf 792726996932493354) (lf 12013707411)) (node (lf 16443138197) (lf 774706000413687838) (lf 16443138197) (lf 16443138197)) (node (lf 6510288981) (lf 950357387037261832) (lf 6510288981) (lf 6510288981)) (node (lf 1040505) (lf 936836692550746120) (lf 1040505) (lf 1040505))) (node (node (lf 105014166282383) (lf 684626316653428752) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956091) (lf 102263037575208) (lf 69823350956091) (lf 69823350956091)) (node (lf 1013431976714764448) (lf 950352989795991572) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309863) (lf 87970325921804) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 9003056021156922195982) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 83571339755544) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 1116994970222805038) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 950363986388828202) (lf 16040943819) (lf 16040943819))) (node (node (lf 87420906365067) (lf 107212585287704) (lf 747687701855387684) (lf 87420906365067)) (node (lf 34637770711055) (lf 954857684640038940) (lf 34637770711055) (lf 34637770711055)) (node (lf 123159329751240) (lf 8265096213702441074752) (lf 123159329751240) (lf 123159329751240)) (node (lf 16712114405) (lf 134154579509308) (lf 16712114405) (lf 16712114405))) (node (node (lf 3691241495) (lf 927848738104918074) (lf 1062942977796046890) (lf 3691241495)) (node (lf 105015642742935) (lf 6863008537417445982238) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885001) (lf 1071979315988381704) (lf 16711885001) (lf 16711885001)) (node (lf 3350935) (lf 765686707470549000) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454609) (lf 79167924535312) (lf 123708011454609) (lf 123708011454609)) (node (lf 69823216607263) (lf 113258154016808) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876131) (lf 1071972719723921428) (lf 1876131) (lf 1876131)) (node (lf 3195187) (lf 8707601870102859120652) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 9002803818478277361676) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 9150404794865009737744) (lf 11611185285) (lf 11611185285)) (node (lf 11806208975238779568176) (lf 7822239236948668891180) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 1004393987374891044) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187435657) (lf 3473785) (lf 747687708834709540) (lf 110511187435657)) (node (lf 59927477723179) (lf 837753102030815256) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928820162573) (lf 1117015860944044078) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040935654) (lf 950373882396278832) (lf 16040935654) (lf 16040935654))) (node (node (lf 10035389090457605750796) (lf 878304192522305566) (lf 1098968476816965668) (lf 10035389090457605750796)) (node (lf 4362477613) (lf 102263037575196) (lf 4362477613) (lf 4362477613)) (node (lf 9003002018649834406036) (lf 113258154016844) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 113643491687329514818043960) (lf 1071986468652433516) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 720660063086346376) (lf 954873085252239432) (lf 8707908134668730171440) (lf 720660063086346376)) (node (lf 1531963) (lf 954849990877544478) (lf 1531963) (lf 1531963)) (node (lf 1728667) (lf 1071979316256817164) (lf 1728667) (lf 1728667)) (node (lf 3277077) (lf 855758700152324104) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3457357) (lf 7674701295563557027852) (lf 872488965)) (node (lf 1035927981061849222) (lf 79173293539344) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 7822320301741961707564) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 1062972118612672548) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 878296495001272336) (lf 93469226237994) (lf 13624270987)) (node (lf 95119232770189) (lf 954846692342661144) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297806) (lf 1116992771602710582) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 893009) (lf 1062965522482430002) (lf 893009) (lf 893009))) (node (node (lf 114909770817677) (lf 13087260712) (lf 8560081975002093977638) (lf 114909770817677)) (node (lf 11289920815357227327522) (lf 1117015860944044060) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1777815) (lf 1004379691844468744) (lf 1777815) (lf 1777815)) (node (lf 16846332141) (lf 7674485120582419595272) (lf 16846332141) (lf 16846332141))) (node (node (lf 33537050976269) (lf 1117009268907638868) (lf 936856480001851452) (lf 33537050976269)) (node (lf 1126002723126591642) (lf 105557411610664) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794719) (lf 122605076447246) (lf 794719) (lf 794719)) (node (lf 3473695) (lf 720657313635139596) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 765690006005432334) (lf 11074183301)) (node (lf 57728185999397) (lf 711652306692849688) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 9150593961442522431532) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542600) (lf 1062965521677123622) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 79174300680324) (lf 774708756306296856) (lf 127554087092284) (lf 79174300680324)) (node (lf 34637904994343) (lf 113254932480028) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388905489) (lf 1008908579568877626) (lf 44535388905489) (lf 44535388905489)) (node (lf 66528306045013) (lf 116011227922492) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 46731190542357) (lf 10939777070) (lf 8707655929791062081578) (lf 46731190542357)) (node (lf 16376021140) (lf 774706002426953758) (lf 16376021140) (lf 16376021140)) (node (lf 8120967257) (lf 116007604027400) (lf 8120967257) (lf 8120967257)) (node (lf 1040449) (lf 738665109706276872) (lf 1040449) (lf 1040449))) (node (node (lf 8191210140627843104910) (lf 837748699420655632) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356146207) (lf 1116998268757737512) (lf 35738356146207) (lf 35738356146207)) (node (lf 876645) (lf 116008409301012) (lf 876645) (lf 876645)) (node (lf 3244331) (lf 1044923083876270092) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 87970862825492) (lf 11208417415)) (node (lf 129205167038635) (lf 7379472332187444281368) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668906121) (lf 1116998268757737518) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444023324234301610) (lf 1044951123436044330) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 711647915559436422) (lf 100060054863900) (lf 8707610890496253411364) (lf 711647915559436422)) (node (lf 91276186993368266130636814) (lf 100059182383132) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123159329702032) (lf 1008911878103760960) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007253) (lf 1044957721847988286) (lf 2007253) (lf 2007253))) (node (node (lf 12282175639) (lf 1116999922454822970) (lf 9002866885365735079978) (lf 12282175639)) (node (lf 1107989974220161174) (lf 7379535385880762466334) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761931) (lf 122606285062156) (lf 761931) (lf 761931)) (node (lf 3293449) (lf 8560054936911655288840) (lf 3293449) (lf 3293449))) (node (node (lf 1008911880453079184) (lf 1116971880478474256) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 105015911309471) (lf 1117015860944044072) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990891) (lf 116009618112550) (lf 1990891) (lf 1990891)) (node (lf 3424567) (lf 747674507984289804) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 76969840934924) (lf 1335429)) (node (lf 30239724216359) (lf 837748703984304144) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953567392) (lf 7084387488397454164012) (lf 12953567392) (lf 12953567392)) (node (lf 16443613413) (lf 950357388916310052) (lf 16443613413) (lf 16443613413))) (node (node (lf 900803497552822404) (lf 3416479) (lf 936838893184614436) (lf 900803497552822404)) (node (lf 59926672416805) (lf 8265042148516679974936) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827885064449117683724) (lf 8265006136212335362102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131407344877774) (lf 1071972721602969648) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 88520417992845) (lf 927848736225869854) (lf 1062939679261163556) (lf 88520417992845)) (node (lf 4362477585) (lf 1008916274136809500) (lf 4362477585) (lf 4362477585)) (node (lf 729159) (lf 1117015860944044108) (lf 729159) (lf 729159)) (node (lf 136905708437736) (lf 6051162634893771505672) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 972865490711117960) (lf 116559171977292) (lf 1044932977064607794) (lf 972865490711117960)) (node (lf 33539064487979) (lf 94561087356968) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956932425629850) (lf 122606285078542) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3424537) (lf 1071931485487333384) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3440975) (lf 8560226075896518934540) (lf 2483134469)) (node (lf 22542605918217) (lf 9150539902853831098384) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 927836086473424940) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 1004396186532397094) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 864780748316999696) (lf 1044928582776586282) (lf 1155085)) (node (lf 130304007577765) (lf 774706000279355420) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523156041) (lf 7822320309438543102010) (lf 44535523156041) (lf 44535523156041)) (node (lf 860209) (lf 14965768248) (lf 860209) (lf 860209))) (node (node (lf 114910844559497) (lf 1008900880973979692) (lf 1062940778772758566) (lf 114910844559497)) (node (lf 12282388627) (lf 86864505929758) (lf 12282388627) (lf 12282388627)) (node (lf 1827015) (lf 122606285029384) (lf 1827015) (lf 1827015)) (node (lf 16779215068) (lf 7674512142180183867400) (lf 16779215068) (lf 16779215068))) (node (node (lf 10478164998020038606860) (lf 1117015865977405536) (lf 1071971067906097212) (lf 10478164998020038606860)) (node (lf 11658630518499585654812) (lf 8456093736) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1843423) (lf 1044951121556996110) (lf 1843423) (lf 1843423)) (node (lf 3195173) (lf 666609714691473420) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 78069352562702) (lf 1006706695)) (node (lf 57727649128457) (lf 711652312464211992) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877768) (lf 864791188308672558) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449976939) (lf 1098994318696153126) (lf 7449976939) (lf 7449976939))) (node (node (lf 94567664820356) (lf 878304192119652376) (lf 1071964474192019524) (lf 94567664820356)) (node (lf 61027123601455) (lf 8456044572) (lf 61027123601455) (lf 61027123601455)) (node (lf 6510223433) (lf 900825487046672448) (lf 6510223433) (lf 6510223433)) (node (lf 1675405039932047444) (lf 116012436029500) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 10268876947) (lf 927848737836482614) (lf 882798990016839722) (lf 10268876947)) (node (lf 31339772796967) (lf 774706005782396958) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 950367282642059272) (lf 8120901657) (lf 8120901657)) (node (lf 8120967233) (lf 6494001586253917896712) (lf 8120967233) (lf 8120967233))) (node (node (lf 106113677910169) (lf 79173293146128) (lf 106113677910169) (lf 106113677910169)) (node (lf 34638576148511) (lf 1117002666804314152) (lf 34638576148511) (lf 34638576148511)) (node (lf 942183) (lf 1004407180440879124) (lf 942183) (lf 942183)) (node (lf 3375405) (lf 6125057699778824273932) (lf 3375405) (lf 3375405)))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 6494001592850987663380) (lf 22541666230281)) (node (lf 1053936882281627786) (lf 8264916047727113371672) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262138234951729288) (lf 109959619084334) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726061) (lf 1071972721200316458) (lf 15906726061) (lf 15906726061))) (node (node (lf 927828394321764486) (lf 109964249595932) (lf 8560054952304818077732) (lf 927828394321764486)) (node (lf 26941189365801) (lf 123151745138716) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728707) (lf 1008916274136842312) (lf 1728707) (lf 1728707)) (node (lf 8523800631) (lf 1098994320306765886) (lf 8523800631) (lf 8523800631))) (node (node (lf 6715326495144419672198) (lf 107215269232704) (lf 96761050234928) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 8265006123018195828766) (lf 35737953558553) (lf 35737953558553)) (node (lf 614427) (lf 1004396184787566604) (lf 614427) (lf 614427)) (node (lf 3260685) (lf 792708305234821128) (lf 3260685) (lf 3260685))) (node (node (lf 352291) (lf 6862963493724590800912) (lf 352291) (lf 352291)) (node (lf 105565935550622) (lf 837764092583591980) (lf 105565935550622) (lf 105565935550622)) (node (lf 1597603) (lf 122607358967856) (lf 1597603) (lf 1597603)) (node (lf 3277113) (lf 7231889365801174908940) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597575) (lf 3408201) (lf 855760899175579660) (lf 1597575)) (node (lf 88859811120685952419553314) (lf 900799095412162576) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 837764097147093036) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 116009483075620) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 3441023) (lf 91270202982438) (lf 1006739467)) (node (lf 33538124849165) (lf 954846689524023320) (lf 33538124849165) (lf 33538124849165)) (node (lf 61028331806735) (lf 954863182198439990) (lf 61028331806735) (lf 61028331806735)) (node (lf 909417) (lf 122607492333618) (lf 909417) (lf 909417))) (node (node (lf 97316511015049) (lf 1116999920575774750) (lf 8781587017975575740452) (lf 97316511015049)) (node (lf 11879678096) (lf 123151745384476) (lf 11879678096) (lf 11879678096)) (node (lf 974919) (lf 954876379156611150) (lf 974919) (lf 974919)) (node (lf 136905574121688) (lf 6567671468958578475016) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 3959676955) (lf 13087260748) (lf 127550328635448) (lf 3959676955)) (node (lf 94905178124558541550600218) (lf 900814488306286632) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321693) (lf 1004393985898496014) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 8560226073697495678984) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 720657313769357326) (lf 4630814725)) (node (lf 57727649128487) (lf 1116971880881782800) (lf 57727649128487) (lf 57727649128487)) (node (lf 98531217785703672605851654) (lf 94566456328236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032777) (lf 122606687027238) (lf 8121032777) (lf 8121032777))) (node (node (lf 42333143965709) (lf 954852740864573456) (lf 1071953479075741744) (lf 42333143965709)) (node (lf 1062946280693907620) (lf 86869874556956) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750412361) (lf 954865381221695546) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 122609505796152) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 100060054863918) (lf 1062940778772791334) (lf 3422724115)) (node (lf 133603213631667) (lf 927828389891735582) (lf 133603213631667) (lf 133603213631667)) (node (lf 1630359) (lf 1004393985495842824) (lf 1630359) (lf 1630359)) (node (lf 8523833455) (lf 765699906710355976) (lf 8523833455) (lf 8523833455))) (node (node (lf 10551960982613777399830) (lf 136352529105016) (lf 1071986461069115452) (lf 10551960982613777399830)) (node (lf 1564735) (lf 100064014286888) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 1071979316391034894) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326245) (lf 8781316788803793485836) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 1044913185855340558) (lf 4765048839)) (node (lf 1400875) (lf 83567984312344) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 864793387331960878) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 116009885696042) (lf 16846266603) (lf 16846266603))) (node (node (lf 43433863553039) (lf 954870333587488792) (lf 1062977066146562152) (lf 43433863553039)) (node (lf 61026049810471) (lf 864785690750451740) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709085573321) (lf 105561572606016) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007283) (lf 129756532932668) (lf 2007283) (lf 2007283))) (node (node (lf 14295408773) (lf 100066497904694) (lf 855777391849996330) (lf 14295408773)) (node (lf 93696104730988573316399126) (lf 927828389891784734) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564368537) (lf 1044957718224109576) (lf 14564368537) (lf 14564368537)) (node (lf 3219847) (lf 8560036922513145774088) (lf 3219847) (lf 3219847))) (node (node (lf 123708011454623) (lf 6715326490739862650896) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823216705567) (lf 136347495530536) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892581) (lf 1044951121959649300) (lf 1892581) (lf 1892581)) (node (lf 3211569) (lf 738667308729532428) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79790579942186610048679940) (lf 3195253) (lf 7010528441314304147476) (lf 79790579942186610048679940)) (node (lf 26941055131685) (lf 1008889885857529880) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302231115) (lf 8456339502) (lf 5302231115) (lf 5302231115)) (node (lf 8523735147) (lf 1004400585250062384) (lf 8523735147) (lf 8523735147))) (node (node (lf 26939175854093) (lf 116561319460892) (lf 792723698397610020) (lf 26939175854093)) (node (lf 35737416622121) (lf 954863182198259740) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327135043605) (lf 8265096218100487585864) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 1062972121565462608) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573011789929414664) (lf 1008913531800387648) (lf 882802288551755824) (lf 10330573011789929414664)) (node (lf 66524279136281) (lf 900806795349000222) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810635) (lf 116007872462860) (lf 1810635) (lf 1810635)) (node (lf 3375377) (lf 7674647250169005228040) (lf 3375377) (lf 3375377))) (node (node (lf 1400995) (lf 8264916043329066860560) (lf 1400995) (lf 1400995)) (node (lf 35738356260913) (lf 927836086473179180) (lf 35738356260913) (lf 35738356260913)) (node (lf 7047258181) (lf 14966587452) (lf 7047258181) (lf 7047258181)) (node (lf 3244349) (lf 8781415867995595816972) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 8560081960708442816524) (lf 155653)) (node (lf 88255274378863047984037892) (lf 1008885487811018768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575929) (lf 7379517379178834346028) (lf 4362575929) (lf 4362575929)) (node (lf 7852564549) (lf 130856044986478) (lf 7852564549) (lf 7852564549))) (node (node (lf 79791760605869320014209028) (lf 3375481) (lf 8560081965106489327636) (lf 79791760605869320014209028)) (node (lf 24741897609229) (lf 819738703521300504) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 1008922871206674478) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 1004407182319927344) (lf 7449731119) (lf 7449731119))) (node (node (lf 44533509398541) (lf 774706000279396382) (lf 90163980468260) (lf 44533509398541)) (node (lf 3288719377) (lf 927843783054671900) (lf 3288719377) (lf 3288719377)) (node (lf 134704470204565) (lf 1117002667207360584) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131065) (lf 1071984268823871592) (lf 8121131065) (lf 8121131065))) (node (node (lf 88520954929289) (lf 109964249628744) (lf 1098975073886765104) (lf 88520954929289)) (node (lf 11511308769138242404392) (lf 7822347315643144585246) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1826971) (lf 1004417075508805644) (lf 1826971) (lf 1826971)) (node (lf 3391763) (lf 1062924286098341896) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1597587) (lf 3375437) (lf 1071933684510588940) (lf 1597587)) (node (lf 100066766635142) (lf 927820693310636048) (lf 100066766635142) (lf 100066766635142)) (node (lf 97926681079912863791333380) (lf 8265006130714777223212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 1004417077119418404) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 107212047613968) (lf 1071947981517602854) (lf 11476770955)) (node (lf 97318390292645) (lf 927825094578389016) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967695) (lf 954863185017077814) (lf 131405666967695) (lf 131405666967695)) (node (lf 893033) (lf 950373882530496562) (lf 893033) (lf 893033))) (node (node (lf 88520417976457) (lf 123156241842216) (lf 792724797909237798) (lf 88520417976457)) (node (lf 32439284424723) (lf 1008922871206674460) (lf 32439284424723) (lf 32439284424723)) (node (lf 1827033) (lf 1117009264277127252) (lf 1827033) (lf 1827033)) (node (lf 2056379) (lf 8707493781512778776584) (lf 2056379) (lf 2056379))) (node (node (lf 12550627467) (lf 113262784921678) (lf 936853181466918972) (lf 12550627467)) (node (lf 1126004372998078634) (lf 94566456066088) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843421) (lf 116008006647822) (lf 1843421) (lf 1843421)) (node (lf 3359007) (lf 6493893502061884063756) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 747675607495917582) (lf 10000375941)) (node (lf 26940786647049) (lf 1008889885857382424) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259987013) (lf 8265096202707324796972) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 950373881725190182) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000834017453136196747268) (lf 107212048416784) (lf 129753110380600) (lf 81000834017453136196747268)) (node (lf 34637904994347) (lf 105557411561500) (lf 34637904994347) (lf 34637904994347)) (node (lf 5436465169) (lf 9150539925943575281722) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 130856044576824) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 123158389325870) (lf 7231916403891613597738) (lf 12013756563)) (node (lf 16443023509) (lf 6715389548831227346974) (lf 16443023509) (lf 16443023509)) (node (lf 5973385289) (lf 1004400582565707784) (lf 5973385289) (lf 5973385289)) (node (lf 8523817057) (lf 1044923083607834632) (lf 8523817057) (lf 8523817057))) (node (node (lf 105014031999119) (lf 79167521783824) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356211759) (lf 900825483422728232) (lf 35738356211759) (lf 35738356211759)) (node (lf 1013431976714698912) (lf 950356288330924052) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457321) (lf 87970325954572) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10134610055) (lf 3342691) (lf 747685509006147604) (lf 10134610055)) (node (lf 90068884532266470469812234) (lf 774702701878804504) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107668971721) (lf 102263037575214) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040943787) (lf 1004407181917274154) (lf 16040943787) (lf 16040943787))) (node (node (lf 113809185431691) (lf 107212987154460) (lf 747687702123823140) (lf 113809185431691)) (node (lf 61027123585063) (lf 1008900880973791260) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912791167120) (lf 9150539929242110165056) (lf 114912791167120) (lf 114912791167120)) (node (lf 16712114389) (lf 950367286265937982) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893331) (lf 954865386523361338) (lf 1071950177185005610) (lf 10268893331)) (node (lf 135802505322663) (lf 7084369466302363254814) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564270233) (lf 1004380791624548364) (lf 14564270233) (lf 14564270233)) (node (lf 3547567) (lf 7010528434717234380808) (lf 3547567) (lf 3547567))) (node (node (lf 864779649745617040) (lf 79169937801232) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115691405495) (lf 1008922871206674472) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925351) (lf 1098994317488193556) (lf 1925351) (lf 1925351)) (node (lf 3227955) (lf 8781388846397831544844) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 801717703244398604) (lf 1106053)) (node (lf 15369347237) (lf 819734305474789392) (lf 15369347237) (lf 15369347237)) (node (lf 106115691323553) (lf 8264961094718503436332) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443580645) (lf 950352990869733412) (lf 16443580645) (lf 16443580645))) (node (node (lf 684626317392527492) (lf 3539321) (lf 765702107344224292) (lf 684626317392527492)) (node (lf 59926403964941) (lf 8265006119719660945432) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 123153758814254) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877774) (lf 1004417077924724784) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10035389090457605750792) (lf 878307491057238046) (lf 855774093315112996) (lf 10035389090457605750792)) (node (lf 3288702993) (lf 1008911876090232860) (lf 3288702993) (lf 3288702993)) (node (lf 9002984002601856041108) (lf 1008922871206674508) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775554793) (lf 1099008066416705644) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 972865490711134356) (lf 1117002671837872200) (lf 8781695110963702595632) (lf 972865490711134356)) (node (lf 34638710399027) (lf 9150593953745941037086) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056395) (lf 1099000914021089292) (lf 2056395) (lf 2056395)) (node (lf 3326229) (lf 936823494652952584) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 8560145011103226118156) (lf 2483101701)) (node (lf 1035927981061849222) (lf 8265069165716397735952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026937276696404162) (lf 8265042159511796252716) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257831) (lf 1071972720797663268) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476885643) (lf 107212047761424) (lf 93469226270762) (lf 11476885643)) (node (lf 130303739125925) (lf 9150593950447406153752) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125265038) (lf 8265006138411358617658) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 892977) (lf 1071972721737187378) (lf 892977) (lf 892977))) (node (node (lf 114910844559501) (lf 94568939356204) (lf 8781442903887011250214) (lf 114910844559501)) (node (lf 11289920813158002606098) (lf 123153758814236) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728711) (lf 950337595827666952) (lf 1728711) (lf 1728711)) (node (lf 16443613405) (lf 720657313366704136) (lf 16443613405) (lf 16443613405))) (node (node (lf 10478020865789331144716) (lf 116559172321364) (lf 1062957271447273532) (lf 10478020865789331144716)) (node (lf 35738222026781) (lf 113254932529192) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 950363984509779982) (lf 778319) (lf 778319)) (node (lf 3490079) (lf 6272559594774731063308) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 792711603769704462) (lf 13221666949)) (node (lf 57727112224777) (lf 6346391613663047041048) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 1008900882987483180) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080093896) (lf 1062972118746890278) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 774698310208405636) (lf 878296495538143256) (lf 129753110380604) (lf 774698310208405636)) (node (lf 26941189316623) (lf 116553870016540) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510223437) (lf 1116994970625966138) (lf 6510223437) (lf 6510223437)) (node (lf 1675405039932162148) (lf 122608297689148) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10182728842672787832836) (lf 13087260718) (lf 8781442906086034505770) (lf 10182728842672787832836)) (node (lf 16375906452) (lf 7822194193255813709854) (lf 16375906452) (lf 16375906452)) (node (lf 6510288921) (lf 122604673794056) (lf 6510288921) (lf 6510288921)) (node (lf 8523620417) (lf 7674584199774221926408) (lf 8523620417) (lf 8523620417))) (node (node (lf 8191210140627843072142) (lf 864770297587531792) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823350956079) (lf 105561572507688) (lf 69823350956079) (lf 69823350956079)) (node (lf 942181) (lf 122605479067668) (lf 942181) (lf 942181)) (node (lf 3260715) (lf 1062937482385784844) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 1044923084413141012) (lf 13356032135)) (node (lf 129205167022219) (lf 774702703892070424) (lf 129205167022219) (lf 129205167022219)) (node (lf 8560262142083443769540) (lf 105561572507694) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 1044957720505810986) (lf 1941613) (lf 1941613))) (node (node (lf 7600770206283894702214) (lf 107214597963804) (lf 6494019616045590200356) (lf 7600770206283894702214)) (node (lf 91277957943850287122169894) (lf 102258474074140) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 696403) (lf 1116998269160849472) (lf 696403) (lf 696403)) (node (lf 2023543) (lf 1062972120357503038) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 102265521160250) (lf 8781532978078582079530) (lf 12282159251)) (node (lf 1107986125593821334) (lf 7822257243650597011486) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007709) (lf 1004392886252634124) (lf 1007709) (lf 1007709)) (node (lf 3326217) (lf 8707628889501600137224) (lf 3326217) (lf 3326217))) (node (node (lf 1008911880453030032) (lf 79173293244432) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 864796144299327646) (lf 123153758814248) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925315) (lf 122606687879206) (lf 1925315) (lf 1925315)) (node (lf 3178809) (lf 6494019602851450667020) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1044912086343680012) (lf 1597573)) (node (lf 30239724199943) (lf 8265006115321614434320) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953452704) (lf 837764093791649836) (lf 12953452704) (lf 12953452704)) (node (lf 15906676933) (lf 1004400584444756004) (lf 15906676933) (lf 15906676933))) (node (node (lf 900803498022609030) (lf 3359103) (lf 1044925284241702948) (lf 900803498022609030)) (node (lf 33538393350157) (lf 9150485864056349065240) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947084) (lf 9150449851752004452406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976937) (lf 1071979318672736304) (lf 7449976937) (lf 7449976937))) (node (node (lf 97316511015053) (lf 954852741804097566) (lf 1071946878650122276) (lf 97316511015053)) (node (lf 91880723694654925561987088) (lf 1117002666804314140) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 974937) (lf 123153758814284) (lf 974937) (lf 974937)) (node (lf 136905708437720) (lf 6124949611188743929864) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1269787) (lf 116561319460940) (lf 1098976173398360114) (lf 1269787)) (node (lf 33539064487963) (lf 819749693805658152) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810525) (lf 950349690858405902) (lf 1810525) (lf 1810525)) (node (lf 3473689) (lf 7674701293364533772296) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 8781587004781436207116) (lf 4630618117)) (node (lf 57727112241189) (lf 954842294296150032) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026937276495052932) (lf 954857684640301100) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 1004399485067329574) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559947) (lf 878307490117713936) (lf 1062942981286101034) (lf 15944059559947)) (node (lf 130304007577741) (lf 819741997224149020) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412365) (lf 9150485882748046737466) (lf 53331750412365) (lf 53331750412365)) (node (lf 7047094321) (lf 116011227922488) (lf 7047094321) (lf 7047094321))) (node (node (lf 114910844690577) (lf 1008913530458210348) (lf 855775192826740774) (lf 114910844690577)) (node (lf 16308953267) (lf 819741997224230942) (lf 16308953267) (lf 16308953267)) (node (lf 2023647) (lf 950349690455752712) (lf 2023647) (lf 2023647)) (node (lf 16779149532) (lf 8559955857719852957704) (lf 16779149532) (lf 16779149532))) (node (node (lf 10478164998020038557708) (lf 123156242088032) (lf 1062977062656868412) (lf 10478164998020038557708)) (node (lf 1423172670715281452) (lf 837769590141796392) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1827023) (lf 1044957718626762766) (lf 1827023) (lf 1827023)) (node (lf 3227941) (lf 7010429357724455305228) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 855761998687174670) (lf 2617319431)) (node (lf 57728185999369) (lf 774702701744554008) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485861384) (lf 1008906378532012078) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742763) (lf 950356289807319082) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 878307490654584856) (lf 1062963872007028816) (lf 1171471)) (node (lf 61026184060943) (lf 94561087356956) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750363153) (lf 954868679756578880) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712114419) (lf 122609505796156) (lf 16712114419) (lf 16712114419))) (node (node (lf 14295408787) (lf 954870335600754742) (lf 936842186350592042) (lf 14295408787)) (node (lf 34638441930791) (lf 819741997224280094) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272277) (lf 950373879711924232) (lf 15101272277) (lf 15101272277)) (node (lf 794689) (lf 747672308692598792) (lf 794689) (lf 794689))) (node (node (lf 123705863954585) (lf 711647908646338576) (lf 123705863954585) (lf 123705863954585)) (node (lf 69823216705591) (lf 109959619084328) (lf 69823216705591) (lf 69823216705591)) (node (lf 942187) (lf 950367283447365652) (lf 942187) (lf 942187)) (node (lf 3506477) (lf 6272631652368769122316) (lf 3506477) (lf 3506477)))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 6494019607249497178132) (lf 40133852274697)) (node (lf 8633913990596238000266) (lf 9150359763266782461976) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769480) (lf 116553870311470) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676909) (lf 1071979318270083114) (lf 15906676909) (lf 15906676909))) (node (node (lf 927828394254614662) (lf 13086851100) (lf 8707628904894762926116) (lf 927828394254614662)) (node (lf 35737416622125) (lf 136347495284764) (lf 35737416622125) (lf 35737416622125)) (node (lf 1990867) (lf 1117002666804346952) (lf 1990867) (lf 1990867)) (node (lf 16712130803) (lf 1044951125180874820) (lf 16712130803) (lf 16712130803))) (node (node (lf 1253401) (lf 927848738507571264) (lf 1044931877552980016) (lf 1253401)) (node (lf 66524816023607) (lf 9150449838557864919070) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608356753915930) (lf 1004399483322499084) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3293453) (lf 7674638242969750470664) (lf 3293453) (lf 3293453))) (node (node (lf 417827) (lf 7084324422609508073488) (lf 417827) (lf 417827)) (node (lf 105015844192414) (lf 864785690750468140) (lf 105015844192414) (lf 105015844192414)) (node (lf 8929278100447367282850) (lf 116010423418930) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359035) (lf 7674611223571009454092) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3424585) (lf 882782497342455820) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 7600959357463881646096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 7379562415175108132908) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 122606552842276) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885787659) (lf 3473791) (lf 91270203015206) (lf 2885787659)) (node (lf 59927477723173) (lf 1008889885857775640) (lf 59927477723173) (lf 59927477723173)) (node (lf 100949364644900102929465414) (lf 100064014467126) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449944113) (lf 116010422599730) (lf 7449944113) (lf 7449944113))) (node (node (lf 114908697059465) (lf 89620801896478) (lf 8707908128071660404772) (lf 114908697059465)) (node (lf 105564995944592) (lf 136347495530524) (lf 105564995944592) (lf 105564995944592)) (node (lf 581655) (lf 9150593980134220103758) (lf 581655) (lf 581655)) (node (lf 2056315) (lf 630578718380752904) (lf 2056315) (lf 2056315))) (node (node (lf 10671579283) (lf 954876381639639118) (lf 129749620326456) (lf 10671579283)) (node (lf 105015911276715) (lf 94563100622888) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820749) (lf 950352989393338382) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 8707800026287440527368) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3424597) (lf 6493920524759159963662) (lf 9463472261)) (node (lf 31338833174537) (lf 83565568294936) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893181639) (lf 7822347323339725979692) (lf 13893181639) (lf 13893181639)) (node (lf 8121032745) (lf 116009617293350) (lf 8121032745) (lf 8121032745))) (node (node (lf 42334217707533) (lf 954870333050617872) (lf 10737909816) (lf 42334217707533)) (node (lf 1062946280693907596) (lf 94560953106460) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465225) (lf 102263037722682) (lf 5436465225) (lf 5436465225)) (node (lf 8255348851) (lf 127557509644344) (lf 8255348851) (lf 8255348851))) (node (node (lf 3422773267) (lf 107214866432046) (lf 1071947978161750054) (lf 3422773267)) (node (lf 8929061901273685835922) (lf 1008893184392364062) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023575) (lf 950352988990685192) (lf 2023575) (lf 2023575)) (node (lf 8523833407) (lf 801728703729385480) (lf 8523833407) (lf 8523833407))) (node (node (lf 10551960982613777399822) (lf 684626310882066448) (lf 8560226106682844512324) (lf 10551960982613777399822)) (node (lf 35738356244535) (lf 864793387331960872) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709890896033) (lf 950349691261059092) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162407) (lf 738678309214519308) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 1062927584633257998) (lf 9597689991)) (node (lf 32438747504683) (lf 954846689523728408) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035269) (lf 927843783054671918) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 122606955462698) (lf 15906726091) (lf 15906726091))) (node (node (lf 43433863667727) (lf 1008913529116033048) (lf 1071984265401319528) (lf 43433863667727)) (node (lf 34637770743823) (lf 900814488306286620) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858284177) (lf 8265069192104676802624) (lf 114912858284177) (lf 114912858284177)) (node (lf 16712114405) (lf 129757338239036) (lf 16712114405) (lf 16712114405))) (node (node (lf 954846693886673028) (lf 107214598553654) (lf 882798990016872490) (lf 954846693886673028)) (node (lf 105015642841255) (lf 1008893184392413214) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272265) (lf 1062965519663857672) (lf 15101272265) (lf 15101272265)) (node (lf 3227907) (lf 8707610875103090622472) (lf 3227907) (lf 3227907))) (node (node (lf 106113677861009) (lf 9150296708473952649232) (lf 106113677861009) (lf 106113677861009)) (node (lf 34638307647519) (lf 8456339496) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925349) (lf 1044957719029415956) (lf 1925349) (lf 1925349)) (node (lf 3244337) (lf 7010501415318493364236) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79791760533807327459983364) (lf 3228021) (lf 8781415872393642328084) (lf 79791760533807327459983364)) (node (lf 33538393350187) (lf 1116976278525034520) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302214667) (lf 954876376337989678) (lf 5302214667) (lf 5302214667)) (node (lf 8523735143) (lf 116010288349232) (lf 8523735143) (lf 8523735143))) (node (node (lf 26939175854089) (lf 123156241842204) (lf 7674638258362913259556) (lf 26939175854089)) (node (lf 26941189333009) (lf 1008906378532012060) (lf 26941189333009) (lf 26941189333009)) (node (lf 102762974726248130400632900) (lf 9150539933640156676168) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781943) (lf 1071972723750453328) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573028832560988180) (lf 1116998271643877440) (lf 936845484885508144) (lf 10330573028832560988180)) (node (lf 35737953443865) (lf 954849988058906654) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056413) (lf 122604942229516) (lf 2056413) (lf 2056413)) (node (lf 3408145) (lf 74770817679368) (lf 3408145) (lf 3408145))) (node (node (lf 1466531) (lf 9150359758868735950864) (lf 1466531) (lf 1466531)) (node (lf 4362592317) (lf 1008900880973807660) (lf 4362592317) (lf 4362592317)) (node (lf 7047258149) (lf 122608298491966) (lf 7047258149) (lf 7047258149)) (node (lf 3277117) (lf 9002776796880513089548) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 90119) (lf 3440961) (lf 8707655913298387664908) (lf 90119)) (node (lf 10773348921001831055364) (lf 1116971880478523408) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4362575921) (lf 819749695282135084) (lf 4362575921) (lf 4362575921)) (node (lf 7852564517) (lf 130856850292846) (lf 7852564517) (lf 7852564517))) (node (node (lf 84122371432583) (lf 3408249) (lf 8781442893991406600212) (lf 84122371432583)) (node (lf 59926403964965) (lf 7822257240352062128152) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 1117009263874179118) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438094895) (lf 950367285326413872) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 44533509398537) (lf 774706001822973982) (lf 1044925280483213348) (lf 44533509398537)) (node (lf 35737416605737) (lf 1008908577555300380) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406084) (lf 954876376337989708) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528306077753) (lf 1071984269629177960) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88520954912905) (lf 927851487487967304) (lf 8781532981377116962864) (lf 88520954912905)) (node (lf 11511308769138242404376) (lf 8265096195010743402526) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1728715) (lf 1044957718492545036) (lf 1728715) (lf 1728715)) (node (lf 3178773) (lf 1071931485487300616) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 1098955282677465100) (lf 7158066364012550996100)) (node (lf 126456052375714) (lf 1008885487811264528) (lf 126456052375714) (lf 126456052375714)) (node (lf 97926681115941660810297348) (lf 9150449846254446313516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 1044951123033391140) (lf 16040927463) (lf 16040927463))) (node (node (lf 10403045515) (lf 878288798419763216) (lf 792727003643379754) (lf 10403045515)) (node (lf 97318390292621) (lf 8265096191712208519192) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297862) (lf 9150593966940080570422) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315726417) (lf 1044951123972915250) (lf 7315726417) (lf 7315726417))) (node (node (lf 97316510998665) (lf 123158389325864) (lf 7231916401692590342182) (lf 97316510998665)) (node (lf 63225878470707) (lf 1117009263874179100) (lf 63225878470707) (lf 63225878470707)) (node (lf 1777863) (lf 1117015861346893920) (lf 1777863) (lf 1777863)) (node (lf 16846315707) (lf 639585917635510280) (lf 16846315707) (lf 16846315707))) (node (node (lf 837756402512576650) (lf 1008922875703066708) (lf 1062953972912341052) (lf 837756402512576650)) (node (lf 1126004372998078618) (lf 100059182383144) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810645) (lf 122605076414478) (lf 1810645) (lf 1810645)) (node (lf 3408159) (lf 639588116927201292) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074117765) (lf 3473751) (lf 7010510423617259749390) (lf 11074117765)) (node (lf 57727649128485) (lf 1116976278524887064) (lf 57727649128485) (lf 57727649128485)) (node (lf 40136939708425) (lf 9150539918246993887276) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 1044951123167608870) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 95117487743115) (lf 107212584484888) (lf 107762877497404) (lf 95117487743115)) (node (lf 26941189349391) (lf 109955994943516) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750395977) (lf 954865384040333370) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 130856849883192) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 136350381572142) (lf 7674638261661448142890) (lf 7748434236364146507923)) (node (lf 11946721428) (lf 6862963501421172195358) (lf 11946721428) (lf 11946721428)) (node (lf 8120901717) (lf 116007603994632) (lf 8120901717) (lf 8120901717)) (node (lf 8523817025) (lf 1062937482117349384) (lf 8523817025) (lf 8523817025))) (node (node (lf 8191075032088930599054) (lf 774698303697944592) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356211743) (lf 927847081589604392) (lf 35738356211743) (lf 35738356211743)) (node (lf 1013431976446263456) (lf 1004399483859370004) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162411) (lf 882793497290637324) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3342697) (lf 765699907515662356) (lf 11208351879)) (node (lf 90068884532267569981440010) (lf 6715389545532692463640) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311039013001) (lf 927847081589604398) (lf 119311039013001) (lf 119311039013001)) (node (lf 16846250155) (lf 950367284923760682) (lf 16846250155) (lf 16846250155))) (node (node (lf 113809185431687) (lf 13086556188) (lf 7674593222366639472676) (lf 113809185431687)) (node (lf 61026049777679) (lf 1116987273641295900) (lf 61026049777679) (lf 61026049777679)) (node (lf 123159329751184) (lf 954868682575216704) (lf 123159329751184) (lf 123159329751184)) (node (lf 16443547861) (lf 1004417078864248894) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671562903) (lf 954870335869190202) (lf 1098971775351881770) (lf 10671562903)) (node (lf 855784546461073558) (lf 819742002056183838) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711884953) (lf 950340894631034892) (lf 16711884953) (lf 16711884953)) (node (lf 3178761) (lf 7231889363602151653384) (lf 3178761) (lf 3178761))) (node (node (lf 1008894837821472912) (lf 927820693310341136) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 106115691405471) (lf 1117009263874179112) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990887) (lf 116009483894820) (lf 1990887) (lf 1990887)) (node (lf 3309875) (lf 6494001588452941152268) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 801717703512834060) (lf 1138821)) (node (lf 1026915284114751620) (lf 837748700628860944) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115624206496) (lf 9150404810258172526636) (lf 106115624206496) (lf 106115624206496)) (node (lf 15638241477) (lf 1004396186398179364) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379382255801213173892) (lf 3187075) (lf 90170691354660) (lf 7379382255801213173892)) (node (lf 33538393350181) (lf 9150449835259330035736) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947140) (lf 136347898544174) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040935630) (lf 1044957720908464176) (lf 16040935630) (lf 16040935630))) (node (node (lf 10035389090457605734408) (lf 900827138461597726) (lf 936838887815741476) (lf 10035389090457605734408)) (node (lf 35737416572945) (lf 1116998268757737500) (lf 35737416572945) (lf 35737416572945)) (node (lf 9003002017000365523092) (lf 1117009263874179148) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641238745) (lf 5460866824533992112136) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 972861642219094152) (lf 109964250038344) (lf 9003056039848619868208) (lf 972861642219094152)) (node (lf 34638710399019) (lf 1008893186406088734) (lf 34638710399019) (lf 34638710399019)) (node (lf 1663131) (lf 950340894765252622) (lf 1663131) (lf 1663131)) (node (lf 3375385) (lf 1044909887320457224) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 8707718963693170966540) (lf 4630585349)) (node (lf 26940786663461) (lf 9150512881256066826256) (lf 26940786663461) (lf 26940786663461)) (node (lf 954873085387358340) (lf 9150485875051465343020) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911047) (lf 1071979317867429924) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 878301992559493136) (lf 882798996190953514) (lf 13624500363)) (node (lf 130303739125901) (lf 1008889887871205400) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092016033906830) (lf 9150449853951027707962) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315529777) (lf 1071979318806954034) (lf 7315529777) (lf 7315529777))) (node (node (lf 97317584773257) (lf 1008900880973791267) (lf 91263492096038) (lf 97317584773257)) (node (lf 11289920815357025861650) (lf 136347898544156) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 2023635) (lf 1004380791356112904) (lf 2023635) (lf 2023635)) (node (lf 137455329968348) (lf 6272559592575707807752) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10478164980977407000588) (lf 116561319805012) (lf 1044949469739221052) (lf 10478164980977407000588)) (node (lf 33539064438813) (lf 123151745138728) (lf 33539064438813) (lf 33539064438813)) (node (lf 1040479) (lf 1004407180038225934) (lf 1040479) (lf 1040479)) (node (lf 3522847) (lf 6493920523659648335884) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221798021) (lf 3539291) (lf 7674638246268285353998) (lf 13221798021)) (node (lf 31339370061833) (lf 7822131139562495524888) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754527527676485877828) (lf 1116987274044571692) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136355080077512) (lf 1071972720931880998) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 94567664820362) (lf 107212584632344) (lf 130852622024764) (lf 94567664820362)) (node (lf 61026184060967) (lf 123151745089564) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750395921) (lf 8265042170506912530496) (lf 53331750395921) (lf 53331750395921)) (node (lf 13724918087124272316500) (lf 116011630624828) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10182981046450943836164) (lf 878307492667850806) (lf 9002803834970951778346) (lf 10182981046450943836164)) (node (lf 1499191) (lf 8264916051025648255006) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 950363984107126792) (lf 8120901705) (lf 8120901705)) (node (lf 991329) (lf 8560027915313891016712) (lf 991329) (lf 991329))) (node (node (lf 8191210140077751713934) (lf 1008885487810871312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823350956063) (lf 109956263641128) (lf 69823350956063) (lf 69823350956063)) (node (lf 827427) (lf 116008409333780) (lf 827427) (lf 827427)) (node (lf 3309867) (lf 1071944681640542220) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3285391) (lf 1062937482922655764) (lf 1122313)) (node (lf 837764100167843978) (lf 7600833261072361553944) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7969930299079227113608) (lf 1008916274136809518) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315497005) (lf 1062965521945559082) (lf 7315497005) (lf 7315497005))) (node (node (lf 927820697673220230) (lf 107214866432028) (lf 765702100633337892) (lf 927820697673220230)) (node (lf 91277957943850287122137102) (lf 5100650524) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 679955) (lf 927851479636213832) (lf 679955) (lf 679955)) (node (lf 8523817079) (lf 1071972722542493758) (lf 8523817079) (lf 8523817079))) (node (node (lf 12282224791) (lf 107214866989114) (lf 8707908131370195288106) (lf 12282224791)) (node (lf 1107989974220062870) (lf 9150422816960100646942) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761883) (lf 1004393985764278284) (lf 761883) (lf 761883)) (node (lf 3178765) (lf 9002776794681489833992) (lf 3178765) (lf 3178765))) (node (node (lf 303139) (lf 774698303832293392) (lf 303139) (lf 303139)) (node (lf 864796144299327646) (lf 136347898544168) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925283) (lf 116009886548010) (lf 1925283) (lf 1925283)) (node (lf 3211577) (lf 765688906225369100) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 1062926485121597452) (lf 1138823)) (node (lf 56628540203047) (lf 9150449830861283524624) (lf 56628540203047) (lf 56628540203047)) (node (lf 565315) (lf 8264979109117012951084) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 116009483042852) (lf 15906676901) (lf 15906676901))) (node (node (lf 900803498022609028) (lf 3383707) (lf 1062939682751217700) (lf 900803498022609028)) (node (lf 59927477755949) (lf 900803496814116888) (lf 59927477755949) (lf 59927477755949)) (node (lf 100344827939109294114897932) (lf 864791192469504054) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909421) (lf 1099000916437008432) (lf 909421) (lf 909421))) (node (node (lf 114908697059469) (lf 954870333990141982) (lf 8707718976887310499876) (lf 114908697059469)) (node (lf 106114751766673) (lf 109959619084316) (lf 106114751766673) (lf 106114751766673)) (node (lf 729111) (lf 136347898544204) (lf 729111) (lf 729111)) (node (lf 1121531563521933528) (lf 6272523563778688778248) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2080612379) (lf 123158389325900) (lf 9003056040948131495986) (lf 2080612379)) (node (lf 67624059232307) (lf 837764092583575592) (lf 67624059232307) (lf 67624059232307)) (node (lf 6510321749) (lf 1004392886386851854) (lf 6510321749) (lf 6510321749)) (node (lf 3522841) (lf 7674728314962298044424) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483200005) (lf 3539279) (lf 8707908114877520871436) (lf 2483200005)) (node (lf 31339370061863) (lf 9150593946049359642640) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630279) (lf 1008900880974053420) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 950357389050527782) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944059559941) (lf 107212048007184) (lf 1098971778305130538) (lf 15944059559941)) (node (lf 130303739076749) (lf 1008893184392282140) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465229) (lf 900822188511789114) (lf 5436465229) (lf 5436465229)) (node (lf 663601) (lf 122608297689144) (lf 663601) (lf 663601))) (node (node (lf 7674638247921714299016) (lf 94568939765804) (lf 936839987327369254) (lf 7674638247921714299016)) (node (lf 12550824083) (lf 837756396002148382) (lf 12550824083) (lf 12550824083)) (node (lf 1826967) (lf 1004392885984198664) (lf 1826967) (lf 1826967)) (node (lf 137455329968348) (lf 738678308946083848) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1302559) (lf 123158389571680) (lf 1071984262045827132) (lf 1302559)) (node (lf 1423172670715281436) (lf 1008906378532012072) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1826975) (lf 1062972117136277518) (lf 1826975) (lf 1826975)) (node (lf 3260709) (lf 7674512144379207122956) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 855761998687207438) (lf 4764803079)) (node (lf 89464347826477860678582280) (lf 837753097467265048) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595147973) (lf 1116992771199516718) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960491) (lf 1004399485335765034) (lf 7449960491) (lf 7449960491))) (node (node (lf 25840603766799) (lf 107212584878104) (lf 1071971071261786192) (lf 25840603766799)) (node (lf 34637770743847) (lf 819749693805658140) (lf 34637770743847) (lf 34637770743847)) (node (lf 5436416017) (lf 1008911876090331200) (lf 5436416017) (lf 5436416017)) (node (lf 16712114419) (lf 127557509644348) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268876933) (lf 1008913531129298998) (lf 1044928579018096682) (lf 10268876933)) (node (lf 93696104730989123407855638) (lf 837756396002197534) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564368585) (lf 1004417075240370184) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 747672308961034248) (lf 3162371) (lf 3162371))) (node (node (lf 106113677910161) (lf 6346391609265000529936) (lf 106113677910161) (lf 106113677910161)) (node (lf 34638576082975) (lf 113254932774952) (lf 34638576082975) (lf 34638576082975)) (node (lf 942115) (lf 950373880517230612) (lf 942115) (lf 942115)) (node (lf 3457327) (lf 6493992581253686394892) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40134926016521) (lf 3506545) (lf 765693304271880212) (lf 40134926016521)) (node (lf 1053944578863022218) (lf 774702707247513624) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262142083443753096) (lf 123151745384494) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 130307833233580) (lf 1098994318964588586) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1187857) (lf 113262784528412) (lf 8781415881189735350308) (lf 1187857)) (node (lf 26941189365777) (lf 8456093724) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728659) (lf 109959619117128) (lf 1728659) (lf 1728659)) (node (lf 16712130791) (lf 1062972120760156228) (lf 16712130791) (lf 16712130791))) (node (node (lf 31337759285257) (lf 954870336271843392) (lf 1098975073886732336) (lf 31337759285257)) (node (lf 31339772715033) (lf 864777998329970718) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827037) (lf 1004400582834143244) (lf 1827037) (lf 1827037)) (node (lf 3326221) (lf 8560081958509419560968) (lf 3326221) (lf 3326221))) (node (node (lf 1351843) (lf 774698305845559312) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 900814488306303020) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 14161281080) (lf 1876069) (lf 1876069)) (node (lf 3178813) (lf 8560054939110678544396) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1335435) (lf 3457353) (lf 936825693676208140) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 8265042144118633463824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 864785691555921964) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 950363985986175012) (lf 1892455) (lf 1892455))) (node (node (lf 5033271307) (lf 3506559) (lf 936839992696242214) (lf 5033271307)) (node (lf 59926403915789) (lf 1116976278525280280) (lf 59926403915789) (lf 59926403915789)) (node (lf 100948774286038799349235726) (lf 7822347328837284118582) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 909393) (lf 122607492366386) (lf 909393) (lf 909393))) (node (node (lf 97317584773263) (lf 107212987940894) (lf 9003056033251550101540) (lf 97317584773263)) (node (lf 12886352016) (lf 8456339484) (lf 12886352016) (lf 12886352016)) (node (lf 974871) (lf 1117005965742243918) (lf 974871) (lf 974871)) (node (lf 8523833403) (lf 630578718649188360) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671579275) (lf 954876383787122766) (lf 130849266171960) (lf 10671579275)) (node (lf 105015911211163) (lf 927836086473162792) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820701) (lf 1004396184921784334) (lf 6241820701) (lf 6241820701)) (node (lf 3473693) (lf 8781587002582412951560) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3473749) (lf 936836692953399310) (lf 10000343173)) (node (lf 57728185999399) (lf 774702701744455704) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503794375) (lf 8265069181109560524844) (lf 15503794375) (lf 15503794375)) (node (lf 7047028777) (lf 122606687060006) (lf 7047028777) (lf 7047028777))) (node (node (lf 42334217805837) (lf 1008913528579162128) (lf 104464342564920) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 3087335452) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523123217) (lf 7822347331036307374138) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679219) (lf 127558314950712) (lf 7852679219) (lf 7852679219))) (node (node (lf 82814444134824463330082835) (lf 107215269134382) (lf 8781532975879558823974) (lf 82814444134824463330082835)) (node (lf 12013838485) (lf 1116979577059868702) (lf 12013838485) (lf 12013838485)) (node (lf 9076798002143725928598) (lf 1004396184519131144) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523735103) (lf 87970057486344) (lf 8523735103) (lf 8523735103))) (node (node (lf 10551960982613777367054) (lf 6346364587667236257808) (lf 9002947964452679057476) (lf 10551960982613777367054)) (node (lf 35738356244527) (lf 1008908577555300392) (lf 35738356244527) (lf 35738356244527)) (node (lf 1013431976714764496) (lf 1004392886789505044) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211559) (lf 747685508469276684) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 1071934784022216718) (lf 10134560903)) (node (lf 90067113590792198824411146) (lf 1008889885857480728) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455598217) (lf 954865381221548078) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 116009885728810) (lf 15906726059) (lf 15906726059))) (node (node (lf 81604190059559036492267526) (lf 1116999920173121560) (lf 1071986464424575084) (lf 81604190059559036492267526)) (node (lf 61027123585067) (lf 94563100622876) (lf 61027123585067) (lf 61027123585067)) (node (lf 123709085573265) (lf 9150512907644345892928) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712114389) (lf 130856044576828) (lf 16712114389) (lf 16712114389))) (node (node (lf 2080579607) (lf 878307492936286266) (lf 936842186350624810) (lf 2080579607)) (node (lf 105015642841239) (lf 1116979577059917854) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711950553) (lf 1062972116733624328) (lf 16711950553) (lf 16711950553)) (node (lf 3252619) (lf 6567806576947399835656) (lf 3252619) (lf 3252619))) (node (node (lf 123705863905425) (lf 711647914417700880) (lf 123705863905425) (lf 123705863905425)) (node (lf 69823216672815) (lf 1008919572671741992) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990885) (lf 1062965520469164052) (lf 1990885) (lf 1990885)) (node (lf 3309873) (lf 7674584201973245181964) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760605864921497911300) (lf 3277173) (lf 9002776801278559600660) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 83571339804696) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 1008919572671741998) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927727) (lf 122607358115888) (lf 7449927727) (lf 7449927727))) (node (node (lf 44533509398543) (lf 123158389325852) (lf 8560081973902582349860) (lf 44533509398543)) (node (lf 3288719401) (lf 1116992771199516700) (lf 3288719401) (lf 3288719401)) (node (lf 102762089264516544363790356) (lf 954873080621727816) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1117028513516142774) (lf 1071979320820219984) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 84628054252196339615170568) (lf 1116999922857476160) (lf 1044931877553012784) (lf 84628054252196339615170568)) (node (lf 66524816023577) (lf 1008893184392658974) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810587) (lf 950363984375562252) (lf 1810587) (lf 1810587)) (node (lf 3440913) (lf 855758700152291336) (lf 3440913) (lf 3440913))) (node (node (lf 1351717) (lf 774698309201002512) (lf 1351717) (lf 1351717)) (node (lf 35738356228145) (lf 1116987273641312300) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852630117) (lf 127558315409512) (lf 7852630117) (lf 7852630117)) (node (lf 3309885) (lf 792710503989641228) (lf 3309885) (lf 3309885)))))))
set_option maxRecDepth 524288 in
private def p30301 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x186c7d0814f00d230cc308847124523e047cd87070bee176c9088f69247e3e5c01c841703ee089c114805100ce3cac050923b243a3e541ae8f7b02761afc00586cf246a1d5a91dc34f06ea3ccc30d8fa1029e01a4619861108e248a47c08f9b0e0e17dc91f83b71f2a0d7491d521183ee48f410785db0bba484291fc14f03ee07cc0fa8f691ef648f410785db0bba089c1988270a47b003400782290bca09ca91bc14f03ee0e2c90e8f6904e209bc2ee9236a43b0e3c7c643b7829e01a40fb83b7001e005c10785db04510ede1db8047243948ee7bd86bf24621b3c3f09235911e21e290ecf430252032a902d20507690ede79183751e66053c0348c331f2e48d47d084fb0c0a3e047c683f9243a06ac30b83b70ff61d7c43e86d30e021c1c7cd92398c5a192291ac3751e66053c7c081f70c36083c007804706823c8c7bd8f8d035604ec1c6835107f20ca43f087590fee0ecc15082891f3a3da4919c65f04e501a60348f8ca46304ec194520d85ae48347b4522186823dea034c14f1eb201a49188f6906ea3ccc9198f23035648d40a792211f42186c0fb9237801e083a91ac1f71f2a4834139865f1f3a0a8456a520d85ca0b8c9065233829e48847d0861b245f07dc9175231829e3e040348f9507f23d649108fa10c3607c41ba8f3303ee0b5c1c79231245706ac04e82890766481612f892da4461fda034d2211f4248147c68f9d00d23da414586551eb207c41ba8f331f020d047bd813b06a60e4c19487e50ebe1f2c496826480d348847d092051f1a186c7ac814f03ee083c7ce81f7001e011c02782731e463e5c332848d054201a47cf52059f1a48847d0861b029e07dc6aa8d57245648147b4828924633c8c917c047041d48ae0a792211f4248240fb8d551aae48ac7b492058cbe09c4139872d0e560e7c902522b84da3d640a7921b1e560b645fa522186ea3ccc0a781f71f1a48ac7cd86111866083c7cb804709f63c8c0d59220a45b488c3b7461d8836013c30e8430a457053c91586a51f3948ae30b86770cb21a6c7cf522989f213ec7cb92278836013c30e8432a44b106c027861d0869486e90d8f42a43b3c8c79981ab243a3e5a911c88f0f8d48867c686051f02482438286d310fa1d7c3fd83b905420a247ce8f69243f197c33b521d9f3a12341508adea437047c18e4375829e07dc02583751f3a185c10747e391221f8a1bac04b029e3e040fb83751e460cfc1a28f8d1ef63e840fa86bf0bfe083c2ed85dd0c223e6c38386cd10f21d643de87e108ee3d6490d832b07160e4c7b480a504e9486e1a78226a42f07d40048051065a0d3c115447783ea08fc1a98476a42704a47a1437586ea3da4025814f1f1a0a84619921288ef11dc004832ca427053c0fb8f97091a083c0a78f8103ee176c2ee86111f362e7411f8f59242308a4434c01704e50dd604e828d06ea3e323c3c1c303c9053e4348f970c3a0acc7ce8f8d05623c8c1528f690416027432a827906ea3ccc0a78f7b068235543c3477590a21dd23c3c41b086210d42ab85a70a15053e01881ab083602740f98393027609943e387590f0e053c27c843486eb19540f9833f068a3e047bd8fa1072617fc35f82650f8e1f2c3ac875f0fee21e43f283b50d9a0dd4195486985623c8c1528f69013a0acc7ce865503e63e3413c8601091a48447bd839304ca21a43e35211806a105c19f83411e663e840d584fb018a10a4907c771101b220c40648698eb221a43384c3383ee013c30e820e925b0284795809d1e4604541588099008e0332136c40d1e8501a65fc892d05b60b9c7b48f2b00d202a413740698cca3e7c3348d5704da2fe490892171eb2483c1728f751f2a0e747bd921b180e484c61d80690d0e129c619521b86a63e0290cc8830f69484e1f5921301d5485e332866917f248442f2892d242b019c1145213823e3d0a908cf9f1aae12ac6198687187521863af88610bb1483e7ac892d05e22fe432782cd059e48367958f9f01521994139520b83e6016416c821ca40f1dec079c8970f4903c6078801701e5287650e84d70992481a50ed20b240e12dc50e520b89a2131467752099f1a10147c05207944a12f450d5205815e164a7c4c7090e063e22901c5250a46029c0558592a40302a432f8276a3ff18c432c8692a3fb21d440f464f9eb23dd41618f688c9b193c2ed864ca3f716cc27885550a7d47762d9855f0b8511862da91dc88af118422b853ea3f319943464e879d123a1c29f4d7f9afe360429f51f7873a0cf42f58276a3eb0fcc71046618cc21a228f9c3ab0e531ca439385f488ef188410f447188ee149c23851f18836141430c84348cc3198c3308592a3df15940c751ed8aca06428f5c893107547a62cf84ff035e479e41e91e591121e728f1c59b035e16ec3cd889310a9478623d8490a3b715742d984db23b615ec2df51df8c4e1a2a8eec43d0959476e21e85b309b612a28eccf3f1e720d4c79e4f539ea63dc411f8f768d23199413b468f8d22179434751d7830247563d288970f1d0e962b3819083271eb442d889e8317064c295818a87470e942c883a2a3a7083c0078272a3a30c4c26891cf8176042a8e6c5b1032e15a28e5c6730cea17d28e4c1a1039115a61e391c68a2313b428885690a01471e0b181baa38b3e7c7ce86991ee9470e0f982df071e09828e0c1ef0409) (ReplayFast.packedGroup 6 0x8ac79182b524ce3e723fbc2db0fed499e0278f4d03de3e047c686030462080c3d8888f0f7a1f1c38d8f951e8604a492ac40d063d1fde31187f69f2f48241da471b86aa495a001cf81009e3d341158f231f1a0ad47ce86030ca217944358f6904f207bc7cb82090006470c7ca83f9071e1c6a8e1c1fd06ba089a7cbcf8d0ca209e40278f4d03de1ec444787c7238609941c58f96a3871ed444187fb1f023e342f2827903fa02847958067045a0d747ca83f9071e0ed27cbc651009e3d340f78265071e49547ca422b8ca221ac7b48279009e3d340f78033013a3e5c7ce86591f1a3e7c11587b1111e1f1c132826323860e2c16d8f951eb249561ae9236845709e47c0804f1e9a07bc10482010bfa08c47cd822b1eb13e5e435804f016619b415f4787823e1e1a799c5a30a1521ae435887f854e3c8c7c68f33035609e41548f9d009e3d340f7860300663e3410487b511061fec90483b890d7013c7a681ef04f20aa47ce8603054e3c8c0198f8d0412499c3da888310d607f41a18fa11f2e21fa8fbc1fd06ba0cf48fb85e7002e08b243fc143009e3d340f7860300663e0410487b710de21fc0ae84f924a93e5e0278f4d0c06003c0268f97091a19c43288276a4cf013c7a681ef0c0600cc7c082090f6a220c3fd838b073a3e541fc83b4a4cb02a413952638b4e1cca930c7bd0f8e495a39cc73901d5497e91187b0a4bb0034075481190a2204292dc04f1e9a0a6c7c65259846a3d62924c29b05060a747918f691f3a029432f9248a4af0b5c1c7826104be17440038220a4930a9c13a52478f6e21bc43f86cc884f105c27d84268b9b0b1c05085cca46f07f42f285eb045a006419e521d9f3e3e548e1c657238547060d5875a9aab005c00e822d0bce0cf221ac613009e3d34014803b006e3e5c799841b0a0a10d23afc1ef0c0e080a3adc09b01f603022fbc7b511061fec1da45cd83de09ec12f4361813a013c7a68f9503de0d8490e825e86c31f2c3af87e506c23d643e4875b0f7e1ec40278f4d00663e540278f4d03de17348e085c904360d547c045cd809e3d341188f8088af155c29f43618f62013c7a680331f2a48dc7cd85cd1ef608ae31681f9009e3d340f78d551aae08242fb86070c123e847cb86490c961c3422b836100d608aa2e6c7b1009e3d3401981ef073208242e6832b06a23e0291bc7b1009e3d3401985fd2382092c7c0523180da08aa8f8c04d23e11c6e92482648e271c4c294871aa44306940d1802690db07cc1c783fb24551fde0f987bd0f8e087400382628fc317ac34547d98cb219da3abc75700151e5e07d83148ecb1ef444787d906291d6644187fa8e73070c7a141c5838a03aa214c4170c0a13ec21440698aae142a027c0691eea07dc02782790e72083c0238f23052a3e3239cc04f04f201a47ba86171f3a0a641408f231ed2011c398c0a501a11b4644787e08bff06042e7c7650f2d013e0278f80876f1cc42be8738809f3e349108fa100d23dd420185ff1e4648dc02785cb0b9e18147cb8c33055a3da4436809d04c61f1c3ac87f70da23ccc19f83b68da33c8c7c681ab0771013e91b86170bfe3c8c0348f751f1a100c9108fa1076e013c91882ad067e3da44368f3303e602740d583b90fee1fec3ac875f0f8e21f413185d5248e1b42027c5ff1e4601a47ba8f8d080648847d0804f00963e5c79981ab09f60ee43fd875f10fa495638286d2876f48847bd83b72462012c1a543b783ea48dc0348f751f1a100c1568f6910da0eda91bc069246d494e3568f9ca4a3189c325524f8c4e1922926c80f249721bc43f45ff80d23dd47c68403008e48c41558f6910da07cc2ff8f33067e3dec1dbc393076e492649683b48bff011c91892211f4208342ff924789f213ec7cb887b883610d22ffc0691eea3e34201804724620adc10682ab1ed221b443d8251046e3e6c7ac862d24423e847ce85ff0caa07cc0fb86490e021b4c43c87590f8e098c05092151e5521ee9108fa11f3a17fc32a81f3008e01a47ba86a9238a3e6c31386490e021b4c43c887b0eb21d6c3e387db04c60c5404c80f7019548c60348f7503ee083c30886171f361aa47ce52219f1a48840349231055a48da922c8910fb5490e7ac9241844a089c00b85e504ed48fe113923d8c5a3e6a918d2210c3601a47ba81f7041e0d141a0800f008e3ccc7c08f7b1e4606ac20181f5247e0ecc3fb8759247a1f847ac8353246148fe0fb838b04dd488630d80691eea07dc7b481f310da488410783450682011c7998f811ef63e347918403072648aa910c069246e3da47c6923f0726488291fc2b71e463e344368f6903e601a47ba83451e663e04201922a90db3da40348f750c9e0b1c43680671e5521b67b480691eea07dc32782c9045218c47cf47638ec621b291dc88f0f7948de7ce86ad1ee91f063af87c0a46b1f44432c5d90ec62192914c65b0cba164a1dbc27900d20edc7ba46cf8bea009c11185f5004e1bf40b8836e876f0edc1308f230caa0adc7ce43b7813a09fc12f43758f7e053e44887c880d3053c0fb806924223da41db8f950d9e083c006822506ba3dec1ba83931f190dd60a7806924223da41db8f9503ee1b3c107800d045218c47cf8657044a0d747bd80471e4602741a7923f06ea3ccc91887e51f1a1d7c14487cb04c90ede034923f246e0eda367c3751e66)) (q (ReplayFast.packedGroup 6 0xf5c934526ba4d61e92942c54d0b56066c04b81baa5070b848c1528181d212a293fc4f10a15141e2788506a4fb06641d681b0a4f71e6c3c85279832e057c7b481ba812f47540be4095812a003404b52778b4a1cca93ac60b0c9549ce2ca85a517422e7426787f69f2f052c2768f96a4e30cc41d1526f86620e9a936c567031949ae44b8852a4d31e940dd52618b6e0fa40b781c8833f067c07181c6a3ef152427691f6a4b7225c44a525381f206ba924c33106d5491e1f5816f2391490e5d0923f8b663e7a918c5b10782066c0dd521b88aa20ee41d920d9126206a7cac5671f2920f6444883ca3ef14040be91c59076224c3c84fa19076224c3d34f9f8abe3e027cbc501107a22243ce81b09f2b074c0b3818c8dbb1b5436e85f49f1b216c3d6479b91261e6a7c0c5a50b853dd60cb91cd1ed306c47acc7a5112e1e62795c5a70ab2142a5c9c5590e291fde2a685ba840b00ec10247ef8c6a18cc29f47c78cca1a2a3dec1f90c6a48c238dc5ef0bca0184114464f808a034221ac6d10f610e1e305864884db183432440d38c1619da001c04f086a3d647cb83870f62223c3e387bd1f023d340f787ef1ed2000c7ca871b1f19000e21a8f591f2e0e1c3d8888f1f02013c7a680031eea090c3f78f6904da3e7c3278b930f7a07bc15d865901a6087430f868a8e73158c38a40d381a63cac7c0804f1e9a000c7ba8243086a3e5c3f7864f17260e1c20482b901461ecc44887db062a03dc02887388fdf034c3f78f2a81a710d47ac80d31f2e0e1c3d8888f0f7a3e040278f4d00063dd412181fd03de0b342e580591ed208743118f9f0d22029479184090fed3e5e0018f75009e3d341478f8c8fef3e040278f4d00063dd412187f6886b000c7ba843500063dd4929863110d7196434547f7852203ec1c387b506291fbe069800303fa02a4900869123891ed692287b281a73e040278f4d00063dd41c580d31f2a0ffc7c6828f0bee0e1a21ac6a11f3d0e1e7c0804f1e9a000c7ba82430869034e1c5839d1f02013c7a68f8d00063dd47b4827b0806090c9064003809e3d340698f2300663e840f780030716496c10087b511061fec7cb8f8c800707f47c687ef1f4210d43d8888f0f7a47dc7b4804f1e9a1fdc7ac85cb1e560e1c0018f43081a486a3fbc1fd1f1a1fbc7d084350f62223c3de91f71ed21fdc7cf838706ba099c43547f7870e3e8432b87f71eb2099c34d8f9aa3ef3e841c3800303fa013c7a681ef04de09c400e80a90bd6199419e91f71e563e7c1a78f5905ce016410c5213815a164a6aac1fd1aa921ae7cd8631045a00644354fa1870e3e040278f4d0462092c7ac82671f352fd63098732870f0e1c92d8f2301a7000c90980cf819e003c0694387870e0cc45fa47598eb21ed25facbf507ee0e1c1c58fa11f1a48362fb8434a413158c29f52058ace063a7d0cf8103fa013c7a68231049648fc7ac4bf5870e3e540018f811f1a0fe41988c0317ea0f7c61448698c621994434822c90ff197c13843879f2a000c7c081fd009e3d3443f823104960e1c7ac8f9b1ed248f479582dd1f1a1fbc1c78bf29f3b1b1438a487f9f2a000c0fe887f1ed23e343f7838f172d21fe7ca800303fa013c7a6887f04de09c4052865f1e460a7c7ce487f800607f45c9826f04e2483400b85e504523d621c3c0031f0207f40278f4d046209c47ac85e5070d1fbe02792491e991e1e3059238870f09bc00b822884cf07f41ae862d044d000e1338f6904f20aa47ce82a71e46000c0ba83870f0e3e821c3c04f1e9a07bc7c08f8d0c0600cc10487b511061fec3d988910fde07f49048705076a0e241c3838b04620d3c921478784ce3da41a1887e84db195c3fb426784f23e347c0804f1e9a099c7ac8231086a1ecc44887ef000605d413682db0f0e3e7a8e1c659057d1e1e20283890e021c143848fa11f36183492743618e862eca136c04f1e9a3e041189261241209b45d542679f02013c7a68f8d04f207f40f7826704963e6c316923d23863cac7ca80a105ba4812133c00302ea09e421a87b10f66223c44887c70fde1e1c0fe804f1e9a07bc1b082270032019c2f38631067a3cac7cf838b0142195c1708266a43b195c17080a104c521ae02781fd067a1b0c1a68f89248d1e1e7c0834f06ba0e0c1fc8f9480071e1c7ac800300ce21ac7b482791f1a0d861b084350f62223c3e381fd04520894318835d243948f6316921486c33e040fe804f1e9a092c91e822880071e1c7ac800310d63da4795836105c23e7c318868a86c321ac7b480a10f0e3d6413c804f1e9a07bc7c6926906c210d43d8888f0f8e098c32b8f9f0c62470a21ac04f1e9a07bc21a436184f2013c7a681ef1f2a0e3c12f87cb0f8e220c44787b506c2080c7918603056a3e72934cf81009e3d347c687871eb221ac7b4827903de092c7cd862d23863e54902c3f9071e48123c3c86b1ed209e47c0804f1e9a08c493087871e56172e02c82d903de172c10e85c90ba2080c92f822a8b9707bc3de87bf111e22443d887c90406172c1155261809e3d34118827903de3e541aa8f8d24c2223c3d8843584061d7c10086031f4210d47ce478784da1e1c7a147fd90de1ff2923c14303fa013c7a6833d0d761b0c7d08607248e1d7a933c1ef0bfa1c2410183850f6622443f7422b81420b64131400384f221ac7b480031eb2) (ReplayFast.packedGroup 6 0x223c3ab4779911e1de22ecc85f0bb1211643185d88aeb213c2ba4823909a15d240ac8490ae91e1642585748a43211c290475d908a148223fc82308fd10ee40a843a827f1e1409f400b8eba002a971c621043f07c410f52df82c606ee2d881baa5bb15342ddc5ab0b7507260b381c88ad316c42b452db8ace4bda214c039085148760f9921ca4cb07ec932521583f24852900c1fb240147e631891f88d2307ec348442d883610b2219c41b08651b1e27a86c6828f13dc0a3420f83ee083a116c1f9045909be0fd826e8b8b16cc2e245c38b66170a2e0c5b30b8116fe2d985be845307e4114422783f2089a112c1f90449143e278850e8a1313c4284450d89e21432241c41f090510be20d842e8863106c21844a98b6a12a22e3c5b30b8d09de0fd827684e307ec138427583f609d2139c1fb04e512ae2da84aa894f16d425344ad8b6a12b2257c5b5095d3d360278f4c9ef7000c7bd433d83fa0cf21d2c16b074907362db81cc838f16dc0e341c98b6e07220e5c5b70395491e1f59246a47b07e491e5211854a4842952c6dd0e25073e2db81cea53b0eec4fa520d887e14fa7cfc1b90ae6127a3fbc1610a9a16ac0c0928f0fed30a601e808c984f04c404a4c258bce19220cfc5b7033d308e22d853e98430ddc0b091f6905b216c4164c1f887247842288c1da41a209a609c83b089d2e7e5cf870a902f205c21d4c0383aa3e02534c6390cda1ae24fac5b102be06ea44ac59f029649f240fc74b0ea2313a40ec7230e4217d2404c889103913fe276814b24fa479c27f47e5a5ca102a3d1c8090f451e9644187e48f271bb461387a514d2308c61285b30b4a157c2df84b10f26138426d8c1f019e27d41908c210b4202ec23d80730622043c78c877d08d2224c80288270d4a12523c9c6ed183a1e946138c23184a4b7c6098c290f26168460f47938b663e7c2af92f90e3e16bc31f8a6900f215442d285b30b7e12c40cc83d506ee1bcc0b092a50f1e1e4c3ca8897111221d442488950efe207c3a092e308a6115435081d90a3227d42ba8c03021d308e3d28a69184e1bb42d5859b0a9a4b6c2ac8563184630740a5807909a618fc3fb8857111220743c9929ca5b71bb461387a514d24be42a6859b0b560ddc0b092a50f26222442b87f7099a307a601c485183d2d262b392ce8f4b309c2b392df0dda30a43a48c250b6616947cf85bf255a077c5a489f506224b7460e807725a2304c61492ad169216cc7cf81df13ea159c2d285bf0962066460191c70f4a225c96d52f9a5a2300a97bc6f90e314bd63708712a5e702ec7e452818b6e10f426e9280a5e3108c22a450b8ab6142a977c0b309294bb627684fea5d702ec0d952e9829647da96fd2c90b4a4acc96f52e58f36201296fd2e5189e1d4496f5085a10a40140d5917ea5cf2074444877ea5cb1d2c96f52e394d216cc2e185bf03ca12c427084df183a308403c92e18872114a96fd2c90b4a4acc61352dd896216c426d8c1f18421a0406c847b25524b6425052db8ef6043c05d8c1ea5b320bc3bd4c2798521d0c61343698b420da25cacb9502fa31140a48f2aa5a7185c1db52c9a5924b4c96bc74b18994b562b38714a5a71d5496452d18df24b3e3708714a59b07dc1a452cb8846113a964d2c918494aee1a492bb06954b263a48c28a58f1ea43f583588ec3002c42887608a171bac28552c58c1617d2961c15f02f94b060398180a57f27fc05d8c3a980f27c405d8c06a38f16c41f091c6a57b13b40a48500a577012c10752b98b620f748e352b78f361df295ac75116911e0e4048782905f225c41752b38e4a4ac63708732a55f00fc04652338e4a49ba0c1c1fb246505e60c1851702f14a7e1ef929ea55b16945ccc5b303aa2e62955c5170a2a0d62954c0bb0972042a439c87510e54a9e295853d0e294a960be81810292052c03c8c23183a01a627885a70dd601a2951c21322454a862a48b948a1713c42d3850a81c7059c2db81d1038e06440c680e325413d4e89582551ea53cae3708f2aa543054c5ce529f84260d623ebc8750fad4a5e0a581b0a52b13c4285527382f6498e2d080bb23cb1e4c8f281aea48f16dc0b781a1039d0da605d81ae86cf0d9c29e8368a48b167c0a5815f23ed1f263e492450629490e2be857f074d3e062db9246974b16cc5cc4ba3894a03c25d0c08b23d92e7e8f58886973b02240438026973713b421184fc8fd3225c3f44b998ac2170a421c8971086148241ac87510691bb63768ba4972f1bac9314b95829605f2598c5b31f011bb637687431745142e0ac850a957b0cc41a54a558c5a192a4f0c7210e651eb637c87148ddb2e942d792430dc22e6494b8ba10abe1c5437c8b95157a076c598819707c2471c3d6885b113e1e9444b88530dee1bb40f189e10e2616cc94a8a5524e616fc9438b970e3e1d0434b8681173e136c5cd80950c962e7406780750c1602ec792529d88a64a6e28e817aa4874a5c921529980ea05ea94bc749174947262db91c8a52b2e945cc929703c24a5294bcba50dc2159c38a85351f3e4a563a48ba0a52714d429e91c987ce4722795c4f11e553cce2788f328f5f20243d74b9997321d2c5d252918b221cca3f5c8890fd54a3e42b928d91121e4a945c6f70dea17d2944c5a5250f1c94399487d910621f2942c16107a64a12934c5ab033616ec429889702be))) (q (q (ReplayFast.packedGroup 6 0x4ccc60c4c21832e15742df8c3909b602ec9838c40972b03647ac484582be065c2a4814b0b4a167c0f1930d257e30ec0d7886708461e6461880f309b64da40dc467d83c627fa192c325188a19ee3a48c48864b0c9423fd387108910ee340867d0cf610ec23f4933890a2052422d37b18950c9655993630f260c949d08325108a4e5a497c3e5082121163a48a7716a61b8437c859f0e261c542958563273e30c460d84d310b63002192c59f172a075c9428a73181a052c192832798421bb2192cc4d03ae27ec6068933125e1b24389937f182e016e9d183d50e3e066437985af02c2052c2cf84ed02fa1e3c3c887e924b6210c3cd91eb06ae0d643a081af25da0c94193805b0c4a19ec05b80b50c0a21129bfd39d26cb182c1db52858e9227fc53b8c1109b205849788857251a4e8c9504b958dc2079c07b928514e62d3c6069365032e4e6c3d4928d27462e52942c74914ee1c4c9bf814b25094e962698c30a50b30445a98c1b250a4e8e1bb86eca6ff1c9494383b718222d4c2bf860b032e19dc61d865f099a0ea497883bb26fd4e86370816f0df20fa41b787130e2a158c3169275076d4e5e5398b4f0dc2057c0a58c4d0df21c4c38a852b0ac630b49cf8c1726461ea4946939702f54e7e1f283b706de182c52a539d8e4a06841f383a9243e0eda9cdd1c718990436182810ca7331994139539780f21bb29cad31b09454b061c092c0a727133c9c8cc3b0e8a30e29c7cbff0e8a30029c6c0a504e54e2e3f4878e985301846145389883e164a9bbc0dd03711116222870aa5e3165c2dd4ae18a4e129a559c79326ee28fc5598ae295bb1b249434ab395662b9c56bc74315d12ace0ed8ab303c6271c2af8ae915ba4b4456b4add8b4a4c3425885490de60f849598ad926461c7c3d48f8d1012227c3a0869b0d022b8426d8add15be01d497853878e9e1d2462753858e9e311a9c1c6270c1a17d29c0c3dd01ae06fa9bfc85301e64b7a9becae50e9e2b9a9bdc74318994926295852907ca49229bcc3d703794dde57293758e922ba29b9c1a124654dc60799322a6df184c9b6c6590be94dae90883a2a663036499884a0a6d30364621536781b206e2991c19b26454d960b0815f13e2075c5a25363a6c629c42a68c44a6c715242a18a72a6c301cc3fb535f8c2a10c29aed32b10614d6e268847b01b206e43d387ab104e20d424a869709414d660cb91c6a6af065c0dd530781b24c1a989c0d926254d5627e9303092d4d4e2ce91e1260613f29a8c79901e620bc99ad33503714d3e954869909294bfe27685b102c6471c3d392ff0f514d3630c842ca69710f425353498ae212529a3c47b10294d1637a86c6a68703640de52178872485a073c0e7004d4d063928736a67f49ac2dd472f8cda1cba19dc33b0d8d4cf629e8190a677059c0c85337a66e140299cd2ed266f47ac42a85baa66b147424f533387a6066c96f53318ae606e2997c43d09cd4cb62d29320a6571e6c0d753298e4a1cd2947d28f23e94c6605d9318a64f01bc084532582c20dec950521b8846167490d92eca6470f6c4fa488982be03640bd928d1111033605180cca38b4714280529b88aa114c27d929aa64315742e1531f892a4c76415879ea63720d43d552bd8d924af298cc5a10f36209c0d7857309214c5e02280c8a62b1bec19a86c6a5fb06840e7483b88aa20ec27e416d82da4bf2444c7a910662222989c439093d4c46021842ea61f028c068489182e22242986c55f0b7d4c2e0af819703714c2642980f303714c1e0d78f599eb206e2982c42325da123c981c82b107d304e2ce842318264bb2980c555166130762278c1d091d4bfe8f5875d088e4bb297ec333028d4bee2d285c4a5f31a1425152f78ae6127a94fc6eb0a0d49e6287861d069949a633683b6872f0e5c40a4f9f8b42052c95084231f3d21163b088448007000c0278348a4cf15742df52578c1e10c2920c695093947168e2817aa457168c2aa85bea42f11ec24e51f58b364b728f4c33106cd478e0268430a3a7169c2834f9fa38a4bb27cbc68109392b6e307842c912f002c3b847938f262b6a3fbc3770fed224e01f80430a11018e031853e912305b4013488f891e12744178824911316b47cf48838b6249e243fc59f1f2d21d60f8925690df092c933486d83f2485a434c1f32455219e27691e88b5716ac8f14863862e474a42fc6f3253d216e2a6926890a30b14436484f8b6e47d2102c609040921360fc887e909707ec920484983f621fa115c1f10455211e0fd8868837b16c40de421983e20862196c1f506590cae0fa832a865f07d4197432983ea0ca210ec1f1043908860f88220843707c410d426383e6098a12fc1f304bd09960f9826484c307cc1304425882e1092281c4ed0a05080e0f78202841307bc104449f8b5a127a280c4ed0a0113f627684fc838316c40e041b98b6206e20dfc5b1037d1d062d78740894716b4251449d8b5a1272250c5ad0941081e0f78206840307bc10047a190b61e8221dc8830875002e441800a8f13220c3c4476991061da23f8c8830fe11fe644887f88f6722443d9482b90ea20aa3c0c8750f011f1643a87c48ebb22243ae478591261e1209fc893027d209e4498826902b225c40a47f5912e1fd2400c80110cd204e40088128ed721443b547f390de1fca3c5c86f0f15176644785d88eaf) (ReplayFast.packedGroup 6 0x16d42db82c505a239d46dd93f78152019c07a53f3a7e63afc73f82471c314fd62b38718a7e74fcc747824b1c214fce12182511c514fc67428e5705be3a525a3c3d907c62d1a049c5630ace024a9f7c06d00ce12a2932c65f05524992537ca6f04c51db6409876ca7db02741618262a7d7171c0998414a7d31a1426084a0a7cf26544c9802699df133467753e5896e12f46794cef8982134c67752698ab2169c36f850688c7118c30780430865479e28091e706d105062a29268814f05040538026a2530b541739128a4d7144c28e85bb24d606ea385c6f10c821c2a9f1d00121f60a7c8c053e184e209dc05282c0a7bf010c307846308614f7632f8617055a19da7a7d3dd220e43a411e8f4ea7bb4f7411882491eb54f767c18233226103462d3887a803f004c00f80d0a7b7185430c83b6a7b318f456353d78c762b1a92ed25d019545268a49161222209ec8bf5149a29209f414790f2a29343fc1419148a00b40148889021052245fa802d3d7200a0a3c7f053d785360a5487f53d5807e024a7efcfdf221e0a1480f53d384f20c6a7efc28905063f7a7fad15f1fea0a6c87853d1869a4f3e0a1833ca79b13ec5f35193a79a464c7f882871fb5464e1469192a79b408c889828522c54f2e9e58289053643d29e5cff905063f8a9e4c0cb057d0076007801d02b90066006801902b930561a486e90ced2b6611a823b21f527ce4f98ad9017630529e3c18701194f1602093c38c2e083a9e0d1af0d4a46c299bc543266d4efe3c1885c93af150c4eb53bd8176043a9ddc31708214ee60f08b309397272c507c0bf0172283a9dbcc190c91465e0a5843aa32b3f041418fbc9397272c05e8b02a3270a7c8774a6b94d61e9a808c2132135403633282708adf15bc8cb8705232515be3848703232906d68068709202106b60d6856f03694ed631486fea76712849d8c56b0b754ebe2f485ed0d194eb699587a6a7571e9c05d85a126554ea62a9817ca74f472c39a457d8afa15fc1d44521906a1482947d28f2541072e0d081caa74714ac29d8472a73f49941d4539d87ce072a9cdc4cd017e16aa9cbc5430b361e9c079879b23d6214c0d792ed091216ea21dc5430b3e133c05d85bb0b5621542b9882723d6125421d8500a72b1294273538788f612829bfc743155d4dee3a18a38a60b1c941d34f97899211ec21c8f96a483132423d92412609025e0a58549032e025a9b4c4df0b894d963439040a6b71d0c52453559a361a14644530790121c0c22752ff8aba13842e352e98e0614025cfc547173e140295fc59f02c24ba294ec19713e917ae2f58676a50b4e540e052698b3a108c9aa409782c6025c96f525388722222628cc5124d2494c8a1829b1fd949a613d8291051e3fc2929c283050a4002628cc5121f63f5c14490ec98a331447ea829521dd48ce13d8293051e458a8a7c283050e4602628c27f04fa3f6a446d18520160a248a74887910e22341f183d916c522365aa83db18a1221e2a583d507c22d5a2a5c3dd07a20f7c5b844498e86332a222c54b246505fe2768445107221048f588430b9e221c0bf84490e1522160af809713e91446026887a8a071d0c54244478e862aaa222c4ed0a22140c223817f0f1e173c421888d0889111e223844d10862214385488980ea2222919c5470aa62a9a8fbc46508b214fa8f2c62b0c5214fa815c4c924353e36554854d1a41312e0af8096987b306440e4c2b8b3a1254981850098431d0c6544c198c1a4d92607c6070eb3080c3ac83b8981716dc1fa4c098dde1bc45064c0782c205f2602c42325d92e5637786f119512d36007827295670abc0c14a6f829e1f6a535c79b0365299e0af93230f521c1494692a093f30f841f18bf093e315fc1f2923293af49ac97849bf870201cc0bc4907a06a1cfc8154905899e02ec2d548458e8a27f2192c07902f5016e94e841080af2acc3c9832500ae29c402d8c0b18921d0c44f8c4680b716940ed8b4d02be078c4fc805b1856154403a8c4926b21ea494693a30301016e0cb855d0b7e30d426d85a101764d6c61e40578f260c940ed81e31566015c422874300b6227c53a405b80b62d4444fc55f25a1016e2a4814b0b4a167c0af889f0cfa1b2494387a3183230849918c2f00b61ea244fc1970a92052c2cf89fd0f461b24280883901e627d41f189ee908b167c0ed81e314ee27fc5a9814b0cfa065c0af8845189e1c1495087910f364afc0d747a38abe1eb233ec15f032e15240a5859f238a140441c884101e61e8c92981b880b74a3494c40578b3e076c0f185a500ae299c4df8a4d02c629dc9ac87a7104e47ac02d8a6b09ae151453680bb084613f424b843b8d9249a2193c5452609016e0cb855d0b7e29b426d80bb26b629ba02bc5a50b3e076c0f1814b0cfa1d0c02b8b4513ae2d4419392b3168e241c482854900b5015e2a4814b0b4a167c0cb815f00ae27c45ca8c0500ea301c8f2817a80af057c0cb85af0a92052c2cf84ed0de60f848e387a70f523e343d7879b23d64a343ae889f035e1404976817b08321b2497f80570e661c742ba8741013e121421d467d83b62d4c2d2867d1822057c0a5859f06f64c948fb878f0d9203cc943933318352e560af81970aba16fc60384db035e2e54604467d82be15240a585a50b3e19f44228c0f184230bc03a91c502f61b243c7928701e6)) (q (ReplayFast.packedGroup 6 0x1f9c6fd8e831b5607a40f582d5031e24845ce47e78b6616dc7438e7b1be6371c6d0813b065207ac01881ab01361f9c07b93ff8eea0302743c4031b4e373416a81ab157d2f2e7708e871d292ce65df85b50b0a160c29a85370b6e2ce45e68bc717960d041d583a717560fcc06e868706da4fdca028dba979716cc5e48525179a14d45e54bbf977e4ac25e5c7450e2a2f2a958c5b317922f342c185770e8a4ac45e54bbf977a2efc77d93fea82b3acc2048e82a8270d041b653ff9d9a0eb42d98f0d959e1d345694bbf8b662efc3a68bc2977b16dc5de85b71e1a2ce41ed8bcc9e1b16dc1e083c31681316e2db8c5b16b20f6c6364efb8b6e0fc2757c055284135be17482e51b424fdc71a4d6985aa0b3c6d793f71c812f161eb83d916ed1abe31882288ba316d42db811b01e117362d985b7025e07aa2e5c35504350efe8ff8e40855f16dc1e683cb077e2dc2003c5b51ad23c342da868f000d07be2038ecc800f09e40f78d690b96001c01682010f6248ec3d987db178a488c2e682af0d5a3c2a2e6c2f104f20aec15c86af27fe1734a0f85b50b6616dc7708e5100aa086410e834f0ba209841c5838f1de20fbc1fb831501ee041ca0945cd8b6a16dc6b785b71df63b846dd80fd0b9a0c541c58393071e0fdc7578ef106ba0fba9ffd41f1ce91abe2da85b71b6e028c07a80f100ce044c6f682c31be1172e6b481ef05e2001c5e286af0b960ae26dbc5b51b6e47fc9ff8d9f0586366a9ffc2c7059a38ca6dbce75058e36ea2e5d41f1cea358c6db82791dee36ec2e58e51007a16d42d993ff1e0e1ad4a09c4e71dfd4ffe030809108d23bfc07f93fe9def16d42db8ef69df716d48ff46af9ad21abc157941f1b151abe6b481ef05e22f1435782c09d0f100c7634e018b6a16dc02e80f48d5f1abca0f8d631b6f049470346af8b6a16cca0f8d631e161aa43578f071dfe362623484e88d471a646af85b50b661a6434e86a309d211a478143ff87f60ffc75946a38d461a6477d4d738cae098a6b7c067014603d26b4c6a103df001c29985350a6e149470081ef1ad21ec491d8d7305520a9c6c48d7f1b6e35bca0286971b1536de15385b51b6e35947438f0d8d1e362a743c05905ce50826dbc2a70b6a16dc05480f101ea0c5c02883f30d1e0d3c6c58623043d35ce00381ef1ad21ec49118e0104f216d42db8d731b023994a0f8ef1243a213c6d74d73800e35a43d892230b6a16dc6ba8317081a03c46b9868f1c0d35ce13c8d73243a359415a86971b6d35ce6b982b50d2e39c26bac5b728360fca0f7c00704f216d42db8d751d0e395c0f787b12476488ca0f8e95243a368405180f500ce014471a82db28413bde08880f09d0f35d40038279055e3a1a74bc061004d3a1e7418e971d22180c10187b70ffa02947418e871d221a4434b8e949d2f101473f4e8787160ed2700c5850b060eec6f083a706622e9e5d38e011d0e0f8c5dd4e879c0216dc59a4e018b6e0f7c1ee8b40974f16dc599cba716660f845d94de19bc22f0c70083e31b1938066f085b7166d37866f083d91b1937866f085b7168137861ed83d717651d7e1e98c64840b1a3c74a41ef83de14cc29a85370a4a0814100875f1d0e00dc74b91f11b8d36362db8d8397522ecc1ed8b329ad307bc13c82050402080c01680370bfa181c3018e011bc20ad46c18d2b1ad2504c6c64bbd977a2cdc1e78bc29bc3357c6f08f0d1dee504e28284629c033c0c15a8d86909f04540784007978a35b470085b72846504c7088e1d000e0fec4275413a84616d4a0994150d1e38baa09c5370a4a04a409381912825505670e8e0f0b6a16dc078941d1b2e5054170940907e2280c1c78e20a847383c2da85b707ee001c18b80f10d1e365c71780c785c250044f140079c1e09e42da85b30b6e3844a0f8e2f0cae0b2400380f11b2e028453780ff09ce3892003c2c90cae09e42da85b701ee031c5378315000e02843ee8d970f8203d40338e0b2843188c10e541f8b6a1a3aa0ece0f0b6a16dc0788d9728320b74427ce21109e506ea0483f0a83316d42db8b611906036450454178cae29baa0ac5850b0616dc42783f30752221e2db8886940716d42db8b5718ba036450154138b6616dc0f48de8a80b16d48fc520b8b6a199431386929c032f146b682af280536160548690978b2f146bbc2ad28052f5e0cb859b035d2f16a028d7d1aee35cc70082790b6a16cc2db8bc507ee2f5c0f380f7062e04646ba82bd1aca02841638a6f062a174432b87dd1b161f0490591ff1add2f5e70094051aee35f45e285b50b6607745eb84e71b092f5e2da93ff2826130c2678bd6a82716d42d98bdf09722f625e2c5b50b6616dc0f481eb011604c40978d791b0a35d42018bc9178e12ec5e24d77a80a35dca08c5830aee1cca6bbcd7d1a5635cc2c285830a6e14941a08345031e35e41d58d771ad205dc1c98a56a81f063c0f4540d8b0615dca03540b90a64bc2a04c5850b065022978c54325e1502619883aaa80f0d0439b5405856e500e2c185770e6950062da85b7166603645d653ff8b6a16cc4f489e7096a2792155c2ab1cae0ac46b942ab854a0aac6ba53fd858e29be53783149c0335ac15582b7056237c47008df30d32381c6f993fd1bf637e4201841517554ff616382c31b2637b49fdc63124294fe60198200a7ef16d42db93f685a3) (ReplayFast.packedGroup 6 0x36c434b8e4c9b630b9c6d38d918462365a110ce511d8e08c4717420598a6001c6d08e7f1c6a08fc747820505ce0b6474a920b1cad08162da820518a6368471a80591cfe001c3fc83f704f2160c2bb86230442487472b8d8d855a1cd2110c7cb0f9a1f043fe8221076a0d3c1aa838b18163a12629c0070b6a16dc06a80f1062e2da471a8e7f047a314a2fbc5350a6e0dba1dfce83077e17dc7594d8980ce08926adc5830a6a16dc98a86c706720fd262dc11908292da62da85b716d2368407892150c5a3a3c73f825518a7350408c8df296d32d845b48db50c5a08a40308da7049e34ba5b4c2511b4d2d862da85b701e248543168b61023237fc5b2c2511bf12d865b08d891ab52d86129824f1d7d2d5e74285850b06395c1d4838f16ab2d54157c2af16ad2d562db83c916d20f8c65843c98b6e31b462d8d2907910f362db8b55079a0f641f183df16d234a45b24b558b6e2d545bb82af078a34a45b34b558b6a0f2c06e8ce087932d845ac83c916a92d861e783e118a52d5e2db8b6118ca0f3c5ab4b618b6e0f041e18b6096b716d42db83171406506434783db16b61a04770838f1ce91d7e2db888716c21d7c62c4d8984a2094c6a44d6f9d0a3adc11b824f04a235a63608e409a5316142c1926e97bf2f7c12a82491c512f7e6ad824b1a6d2f2e01881ab27fd2eb61ae86c093cf18b449049e39a660e5c6ff47f9a7e6279c4f18e7f046209243fc49e7a7e6384470c8237049e382c1cb8d3693c708bc12182451c760e5c6a447f9a7e638d41cb8d408f6b018411446c1844e089431680611ab51a4603082248bef08dc71f43bf9d063acc12782511a9a3b641cbc061027b18b411440c7868a5042003c007018e0e5c09e8691179616d42d983bf0d1e3a5435687491e162ebc1568db6877f16d45d686c1176504f6063813d082a001c0638397077e17dc09087f9000e031c1cb85830aee1ed40d587dd1b8e1adc6ec47f9818e3a0c35b8ed48fbb0d1439943bf8b6a16dc07b83bf01e21a466d59411068a1a446c840c7818e04f42da85b7062e103407885f71b260efe1df94008bef16d434785b701e227b44f189d513ce2eb406e8dba872f031c09e83f7000e02cc13c85b50b6e0b0415c839701e2480405480f51c0203dc1c5839d0bee1f7418a868f0d82381c09086b71dfd1b062da86c08fbb014407b83f70fba1f6c90c87690ff24fe470e8d37076600ac03d807f035605d46f48dbf024200641a48e250a0a112c71145f780a203dc1fb8e111d06350401993f90f6e1ee43fe876b076601ec03f81ab02ea37cc6e3812100320d24746850508963a221cbc007027a09e42da85f7179634a434783f70b6a16cc2db83970e922cf406e8bde9a5309e42fb8bcb0b6a2eb25e5c5b50b6e2d045f180dd17652eb63418681175917de1fb8d971b424fe43d987db179617dc6da941f0d3a36ea5e5c5b5062a1a3c6dd86c18d0a1b022fbc5b50b6603dc08081051a5e36246d84397872e3a52063c13d07ee001c13c85850b06031c1c583a706622e9c7668bcb0356374c19f8e210bee4fe25e5c5830b0a031c1d38331174e3b341d4838b027a0fdc00382790aee0ecc3fd921927f238845dec2ad280d2cee3a28ace966b03e4029807a8fcf1f9c5a083dd17751f9e1f183df16691a460d587b48327064c3a040c79bc204f42da85b7018e1a449dd80f113c650046d746919bc216d42db86911b5e1f9c1df8b3b1682275434383171de23a14a0282cd1c811f9e2da80d701ba4eec4f346918b6a16dc07880a9062e1a445e58ef0877f16d42db80db01ae2cea063c13d0b6a16dc1df831701e21a3c0638d8d0fce367c1748e748fcf0b7c16e8dba818f16dc2da80f11cca36bc0638ef0877f04f41fb8007016609e42da85b7057a2ef46948e65077e1f9c07b940101e236ba1dfc5b505920b0c1df8ef09a5316d46c682c505960b4c71991ff1ce92ef62da8e851cae363416b93f123fe38d23f3ce65013a29bc32b941f1de11ed629a85b30a4a2b4c5678745259e2b421ffc5830aee0fe61a08732872f38bc6dd93f90f6a1e5a199c353158107be29a853706d60ccc19a86ce827b04f400380b30fce0e5c15c8933256207bc1ff8e8307f239fa499c5b7073a0fc21cbd41b1aea16142c183a9177a0e5c4998dfc97972f2c1698d6e979735a474243979d0e37f209ec13d25610e561ca8396827b16142c18bbf1d0e04f45e583a7126634a40f74e9f8c0e1afc3664d298b6e34a45b1c3cf07920f0c5b14d298b6e34a464883c116cd34a62db83bd078e2dc20f7c1ef1d0924ce2da8135023e2ef43478ef11dce36bc24d8bad0d831a0c5f1413d8d8214d429b813d06d51b0674f84051d3516a63d886d1065504f62db83f1071635d41a78bbf0fce001c13c85a90a6a14dc1a3834906da05249fb8e8701ee508c70e8d291b5600cc9fc809b0f621ee4368877506560ca406180c10d8204f42d081b123e21e644998ed0a847506ca0ec405080e39faa0dc5830aee0aa439a4e878b6616dc0f54bcb8b6e0fca3f3c7e728212efe6fd84051bf1021e2d985370b6e14940f481eb010e063a59cc5850b0614d429b85b7074e0db41f949218452006c2fa47e796722efc1c581f7000e09e42c285830a6a14dc2db8341068a0eac1d382a504d20fcc1a7836d27ee50145e585850a6e051c2d985b70a4a)))) (q (q (q (ReplayFast.packedGroup 6 0xabe5ef82af1c310b4616887b885a7122c56f42d18ed601ea162c2c51d9a101475b42c587fa100475942af9a92093475f42ab8ed61ee2135c5e50ced07be01891c082db11a404841398db617d2063d41d2829025e1bb8096814318b4116408780c208b2003c0c70142021c1788007027235bc16982cb058a05b471d8e511c6609449058e4882db0b4c11582d08273028460581ef282216142c185770271031e05081ef0b0a160c2bb80c71816504409cc3411b1a0eaa063c007010e07bc05082f10b0a160c2bb8d6f0ebe0e9c5de83a8814307bc6bb8007010e04e4157826b07720f3415582f1077e2da41e48b6107ee07bc1058279018e0fe41278e5d0cae028413187cd0ffa0ed41c783931d6e0d7474d40c783ee16142c08061045202342f481250162009c063816c87f334fc32b80a104c61f343fe83b5071e0e4c6a8835d1a890f362da85830aee47fc39a43c985aa0b1c15594050c623974114824f00c234fa155cec70556093c32943b9800e021c1578df904a2093c4f142af83de14dc29a83ff06d909ae0f785830a6a14dc2bb826b07f20db2135c007010e14dc292826b032201bc5b289e285573c1c1288ec684d707bc2c185770fba04e40ee8007010e0bc41df8b6907ee07bc10581f704f2161429b852502da063c0378061045217a43168631004e026413582b70556094476386951d850aae3518f0684d709ac1288f071b0e377416a80fb03562722135cdcd1af200c40d580fb077104e6003808702720bc4a0e83be82730abc1a781ef041a082c0fb808705e2001c13c85b7077e0aac1f88d7512660e2c134826b076a1fec3d281390446248436d8d5a827308a42f4862d004e04e41948e9b04a23aa2155c5350a6e34a41b582ab066a3adc128824f1dd6354438d89e6855f14d429b836f06da24cc6ba41ef810e0bc43fc8006810f14d429b81ef055e0f246ba893306da50140438e7f1d8e0aa434b8ec2810f07bc1e48d75055e14dc29a893306da50140fd85b707e209ac1e6820d054a0ab474a8e91086a08a44908d5b068a021c6f944358c5a1a5474743cd879a07bc1e48d75055e14dc29a893306da50140fd85b707e209ac00387f9069238bc1548e2b0db610d431686951c5110d6114892100c218345ef43cd855e14dc29a81ef079235d4499836d03f616dc1f8826b04d20e2c1a7800704f207fc12582490ff20d1c1a482a9054e0f345ef8d5f1a8a34ac316860d0c0600cc49082090d7616a21e6c061007e08a42f4862d004e3c0c6c38ea90272180c0198329086a08221e4c2af03de001c29a85371a5214cc1b782ab1d6e388412582491dd60e5c6a842af83de001c13c85850b0616dc1f982af0a661954155838b07520aa4153876307fa0f241da83cd0ff648643608e191d8635e4301803304111b063608d970ba24fdc69b823d1c151b06118824b04921b046cd85d11a751d8e7598e1d0462092c12486c11c7d195675b8e210462092c1248d688a670abc0f782790b0a160c15282b105660ea41558ecd1d6e399420285350a4a14cc29b8d7f013a3bb432a8ecd281a3a8c1c983b5125a0992157c1ef000e16142c185771d061fe47428b57055a0aaca0383a6855716dc1578b55178a0f22115c631044d0816647874f191907be00385b50b66314c0f78dab1d060c5c3478ee1040a39841708dba840b16d43478ee11d6609e415282a9054e387411582311c7d07be62983f7000e09e410281ef1b421fe473f941f1d2a0aac74782551a82018411287631cae0ab434a8e90855707bca0f8e95000e1fe41068c531b4208141fb82790a6a14943168227045201846a087630556026c01580f9077206ac6e383450e2a19221dcc3b901822d6e3ba87fe8ec748743e687fd076a0e3c1c98e8506ba39ea0f7c20503f2314c00385b50b0a160418b868f28361d8c5ad8ec71c5e082c15881ef01623c1c12a8d6300c20894114808d0bd2009c0a9816c96b7314c1028763000e506c18b8bad0c5a089ca0481ef1c1e08841708b5b140638841c982671c2907be31682290036005c00682270b6a1a3c0fc85830b02083415986490cd61b744908d5b03dd2eb662982050ec62eb415994029a5f10346f84bad8d3638a23b1c007283616d4347831703fe088433887631a5e092c1248e6d0d820b84a048b5b14063bac1c98bad1d5134be34d8ebe8ec7001c2da868f0ce20c5c3168227045250240308763049239741708b5b14063adc1c982671d351d8e18b8d3f05c22d6c5018d510726099c6a246719d8e092c1248f070ca70e5c6b1422b8b6a16cc1158ec31af2194c301803304121eec3b186710916139c75d422b8b6a16cc125824904560184114862d1b0e3c0c01986530c0608243dd87630ce2122c2738ef8845716d42d98d2b1abe00cc329860304121eec3b186710916139c6ab42219b4e365c12582491b6a0e5c697420598a6001c2da8205062e1a3c6d8822b054a08846df8da71b22366a115c0070b6a1a3c6d8831704f208ac6df8da71b3e195c6e98d9b046235941588d969ba70fdc04e82630f9a1ff41da838f1b2610346d74dbf8b6a16cc6ddd4190d021d2463f422b87ee09e46dd8e511cea08841598f0b0caa08ac3e687fd076a381c1c7840d1de136c66d88db71b76394416c8e749b6f36dc17382db1b3d36de6cd82e11c6536c615282a90442) (ReplayFast.packedGroup 6 0x13bc09f44198832205a282c6190a09306e313838687d70fac9b9484d8552213260ac2a91091302e2a1859726712eb60b38bac8a1315542844bdf8ac24ee25e2c5a526192efe3928b96977b07849804bad83a6472222bc4f108ad223e23d888e974f06840e3410d80ea04325b4c1d102ce06440cf8b9c96cb1b841db4b618bd217843244b578aaa168c2834b55883e17b420e85e909be2d52236c41b083a17a42f0855d09c219242364b558d16129a5a3c68b095d16462c88734968b1a1459cc68112992b7e20d841d0aca11ca559d3a323d9280e7ef8ff493f30c5c20a49e3a6e220e24ebc1ff23260a749e5439f873e164a4c2d3e1057524b6392859290ff0f6c9a144bb897612d426389868977264425d89848ea7106c20e808b0aca11ba351c6a30ea6218e3a689ba8d4725fc3a289828b0317d42e885810eaa1d244c185f5125a26ec4d789030d46247c0cb886325e2214c07989d70776104c43f841093af27d496f88e312ba27262b392d090ff1b841db840d018e27244b792b30ec615f2351c903135e009435181d303ae238c462814b10fd1a8e3708413082a0fa41f3833d0d464aea4e4c59725e2214c079933312ba221c471885b129924ce0cd85f6925b106c93489ba8a6b066429a48878ace13cc20e86f902d614fa43fc43b1335218e266899a8bef275c0dd45818bea17dc2c047dd883649a23b1c2a90ced17de2e889b30bee25ec3b181dd03a6246445f89b711fe0054010801b132e032c05d89450d1603ac34180d71f511d8e4db86e1076e23fc20d92691352005401288dd02ba052c1a6867705662514345892705fe1a0c84345818bea16043afc97b0bef1d2c4db45818bea10542fb85d113660094010801b082626dc370875f0e260c5c3458267124e192c4a285630d064b44967833d12ae4a4c109891901d61604824475f8dc219dc1db45f7882a17d42e889b30bee24d4351c6e1069219c615983b68bef09e437092ba8ba31d3c3a189b68b03107c20e80d501ba12bc4d0454b92e6108c4bb448181ca12042544537887216842a8842302964bb46098839105e4902284c5a30a11141628284328a6b152443f449b81524e621ffc04907f3185443d42e98e92306a157c06f021d08861428d7c818f001c17485850b06031c1dd83a907fe17dc15781f90a6a14dc1b583350b0237841fc82210936397470782490d46092c69f8e6d0e36182c4f3449b8b0a160c1dd83a91bc20b74a0f849b00c208a4316854b05060e3c1448a03024e35b22a5ceb31db2092c70e449b89360a0c6a682491d65126e2da8e1d1c5e0e3c632868118b90fe617485850b06031c1dd83a91bc2001c1ff85f70a6a14dc1b585810aee0efc1a083f90b9a083a1fcc04700820fe424d854b04aa3acc1448d788a9734ac1448d4c8937361c1448ed887f334fc73682551cb90abe2e88de107f2485491e85db041e0aba1ffc5b7110e1d7c3b1854b07ae32421fcc5b50b6e003400780f485d3031c24d82e9018e0fe46ba840d07fe1f746c943ff87fe35ac1448dfa87ff001c6c98df90ba234cc3768255047a37fc91e8dec87f316d42db8daf01e2047c6fe42e985d2031c00383f9283e0ffc170849b9cca34bc6ba43ff9cea3b8414482830516362c71785a91e150fe62c185b30aee1ccc3708205840a1d243a18c8a85d3031c00385b305d230043a48bfc85d303542da85350a4a507c17482e11b6e39741fc87191cda1c246208687189d0fe631683bf04521bb47078061049234fa174ce7505b2394417483bf1c5e19c437643bf8c5a1844107800d04510ba676385b50a6a16dc2928f070e321c2462080dd16a1031e00380c72806499432f941f04e209cc6948017001e02949e182e91c423b346d78ef11b020a6c1df82e7044a39021dfd41f1de216d45fd868118010ba600394030cbe031c139800f27860294932858110c60ba46cb829b1ac90ba6a01941f000e197c13980a5018e003c9e1858110c60fe417483be87f3362c14d8e2e877f031c2c080072806197c1388273001e4f0c05280171a5216d439f94191906126c1df8ba7044a04bc09a83f907fe3892431d41f24ca36ac77088630e7e16d4a0c8c83093637ec09a8ed490c70ba41718ee1280a38fa2c0c0070b6e16045a18c0113f20f6c6948bf28b03001c2db886316a616046948b4690c7001c1f183d707ba306c6948c108ec716dc3af854b110e2d9a2c0c5b716a62d0c1ef8b4487e31a1c66f426f84de09c40078580818f031c20680070631031ea0183f12422001c06388490cbe09cc00b80a5044a0f943b143f987f23aca1f8c00706360fc400388632806212432f839d1829218ea01884f83f6185c32f886287e316dc1f8893316711f762da85b7109d1d8e1df87928d83029455946bb83fa07ec1d546a38d4639841438edc8d470a0c14e8e708d2b19ac2fa4655824e30a2329c061011918362f282728b9b185c39b45a9808e4f0a2c0c5dd041d14ce024887a886b184491743ff849208c469d43f99af20a6c70c43bf9ad637a414d8dfa858b18b411340c7818e2efc1fb85cd177e0fdc16283f90b0615dc1df83ff06861cca1ffc3f70b0a160c77d83490756001c2c185770e6a1ba490f43f98b0a160c743812f077e0cfc77d83ab24222ce21e6c19b13e90f2630883b8877f16cc29b85b70a4a503a1dcc041041d)) (q (ReplayFast.packedGroup 6 0xbaa824cebd0e0a3c22775c19b02c60f4c0e0429385263baa5f9c5170a3a114a533c55b2529278e2a4859f14ce278c71d46678f26078c0f08ad513de299402b922b09621bac9438dff16ae2fcc0a4842126461e9c98c8bf88b9708dc2e542758cce09d2815c3e90825196e32f865b0751402e00b8228818300c40d580c09feb026c0614fe380b20b3410e4fdfa1f2441c11d90e285270a4c7ef828f0522408a7efc293200e0a6c9f14293853a0a7c14990009dd73f7c7758fd705424f8a775c2971dd53f7e8808fe3052a444a754c66704e1364641780f31d51128623d84b901b612842c7d2d9255114ee6c88aa0821b135c08640e981d2163c0ec857b0afe12a429d81c69fb711ec25c80d90b4202ec0cb81b91cca1e9c3d588270f024d3a2fcc02b0bf2123422684249f531c94943857f0d760edc2b387150e2614f437b8c191f52077420680cf0cee17b432f91f318a20f2419f818e9f5314f47cfc41517430c6c5d0864a9f37169c36f92869f331d0c60040e381c606745b446698cd209ca75fc14b11093a8e0a588829bfb1d246734c978e92325a43dc82f01e63afa289c7ab1d4620d428984a28e1737f43d543cf879e21ea2c7c1d90b1d1bee2a7870a86771bec19d4c058a8a30126aac35d073a355491b827682ff15440bf4f8d8aa24a6a799c59f23cd3c2e0f193ea9077151441d4f078a923e7a781c5492389307e2598c1e8a6f12dc29b4eff8dee3bee32287108a37146c3a04ef98ab21b7c3d64ef18eaa1d2450c4eed8c621f1a0dfc4c3037e502a732c0d91cca12820dfc4c3037d3bae14c8fda9dcf191438c4ed98e9233b242fc37710bd3b563a48ab09da31d2468f418180e60602766c4d926c13b1e37c83490e261c54308852b0ac629541b647f780f21fda0c0c377030106fe41780f301b206fc0de851d25ed120626e84809d8713cc9c44d6b83fa35aa75fc0d9266214742514ebb81ae043274dc19b1d35216e2cc885a9d6f1eac079883510a64ec424f4eb388f63aa606c93349d471eac079883510a64eca74dc0d726f13a567cd911904664502748c4410a7d3a3e8f286489d1b14a499e4e89875e1e4a71dc14b0a012d8e1d78e3a890b12144764287850e42b2282c423154d054e0268504828f054c0a343cf879e2d8a743c6eb1bfd3a1611c8eae9adb169c6b64e7f876238ea73dd1fd10b139d6033822c9ce3185430985069cdb058c1ee92b904264b1a022c04502b9399641b87af0371395e25e843901ba395a72ec3d718d9395e1eb86852509394621c92f89c9b057c8eb81b89c9301740134e41a5ca06ca71fc0bb0846219a0d1c02d040d051e0d181468ad715ac0d94e3b8b4202fc0d94dfb9bf606f271ac5fd041138ce13483aa90ff066c43f4e2f817206ca715c06701d537862118de11c5312cc90b4e2588f64c742484e238c7a18ec5e74e2181b211ec9a881b29c2b02ec98f8d3a9bc3378470a4e198f06210270ac5470b3a13f2708c6fd2419383e23c84ae82731ba409c4e0b89924b2a6f9c55d1be5120e33484829c0f12e48f04e01a356123480f44cb899611ec9894dff8aaa3cca21ec55d087a136c2374d4180ea35026fec0d70f0204326fdd207021537e62d8847b01b212e46af81b90a321e143d34df389b616fa6f8c47b11d937b61e783c719511f0e3b087c29acb12dc06e8d649bd312dc06e81c1263635926f0c835107d377641a88229bb3376465683cf199537661e083db19d51bfe2f485f10dfe35426e9c5e10bd2191a5a3c5e9083a17b420f8b469b9b0fd42094dc780ba03aa6dfc0771f3110b69ed842c9b7717742f286489b6f11a43264db5a7a20d226d8c0a301d536be31e90c28bdf1bf437d91ca8bc7178c2f786769b570894113806b0fdd224e22f8893086117ae2ef85ea892f197c13a4493892615ac24b4d6d8dd635b26d3c5290a560db26d0c45d24ad367e154857c9b37035c182810a9b2f14a4295836a9b2701740464d919556108c54b4d8b9b1643126c6c61b056248ba6c5d06f02ee3d1a30cc35d067914ce30c85329b0f057c9b34c538a4a164a073c6c918a5039607280e69b0336041ed83e318c1360666583d7191935fe2da843d08ad35f61eb8a7e9af311cc99784708a2318542884481887a12026bbc061012135d625584af087a13aa6b6cd6d24fd35be1f2833108220d9c9b583469adb155c93c4d6b83ee0d1a6b4c0d703790e6e12e839a96c70f1c1e08c9090f72d8c43d8b709acb1a149c34d63801a003c0754d5f88f603640dc8d5ba636127a2b6c56d2691355e8808c292295354620e84f30a7d35269ec864127ad35161c3860b04d5051e19b814682cb402c27d8fae828f05940a34b618a4614c40c64adfa2f6461427d908293e7022c5b08ade90f70f044f9447588ea11bc307887a945b134426684b7145923b6276859d0f0923a647c88fb004d021647688e9004d020e041800101093506264863b1a5d34fe1a683470d860cf22e0c55d09b617022c7c4df0b82149c29584a90b1e071a602c59d1809296631e863b14b127ce1de83c316cd24860fc892093cf07e44f3470b86f21c2a4e5c9cb13e534ee2d092ea9a6f154c9604d338a8a40aa697c5452435304e2a28c128ec7197c3b14d2b84fe4fb2694c4c127c9317601f93c698a7165c99b4c2984f6453a40bc4451f1913be0b19380827f) (ReplayFast.packedGroup 6 0x16855866d050e4234064844323e642bc3009315216e09e47e090ad008e10d414b820f2166429c2ed8707101e419c19f90a90d7e1b3443c888124761b4440884772132435c2128005005e479c79d834f010d435e33691f3215e09e47e090ad052e429c24390d6901f10d48598039101d4c5613c861b041e011c7e044278072109a8f9c287211a09e461940c9850e42343368279019242cc21a8fc081930a1c846866d01920d141db40c981923cec143908d04f230cc857844d005e47cc33690671f82203e61990af0c02363485b84fb084e203c92593150da547ce853829721590326143908d04f20f2485980c90d52429a064c287211a09e4020866d1f82049c8f980c8a62705dc85550d7a1ae42c27e0d3131f8a3f041458fcca63f423484b828b2121068e303844d049a068c3db87bb2496200436685d30c8542d685a8287853a0a1a85ad0b5050643326c8cd91211a0a6c8564d9185120a1484840bd9b2202e405e8b1ca63b42cc14490caa62b1c1c8555313a62642d414490cca6270a8414690aca61b1c1438190c29b2328a405f89d08ad709e4067430981b2065c05c830902161dec3be8d910f3615aa972c06701dd1d5e9728c048baf167c0a583c1075a220a09fc4170c0a1094405880f24961b342eb86bf027e1d5a782c6990d523c1297cc7212629495e17b925685eb0ec417a840aa5ef052c97652eb8dc61652972c839105e38a2942c1e323b949fe2cf8e3a8a0f157c2d1922b0dca49fc283815b25094b7e2b98c2aa5b31bac5ab4f338296152479952cb82923a1a963c1db239214ac94952c1802e032a0d7c59f029606ba958c6c925114a6e95b81aca52b1574949c1db1661381e2d080bb1c0d4a166d08712a4f3077c91f5273a3962d920e8c16703a22e9a937c06f23dd038e2b380e2a417077c90552678dee1bd48e551ab81ae46aa533c6e514cd46ae1f181bc833f059c0e8819f23562e72710c197017612e471052578172043a6b4c3cb1ad1493632d867680b7065c02d5209894a1a3a59bcb3707ae0f645a04b37966e0f8c5e14e8f8c223a3a22dc53f08b606421b3c1fd03f20d9a873c2e50e7e2eca7ccc5d3043d2ffe8b0913905b2416a5fecbfd21ce090474a4bfd83fe093474a458f88f6163c24f4bfb97f22d0c5a74bf98dd6169c5ab83b70e661854391867696871d245a94169a41e0312031c16900c5068e30381a28ccf2ff43338b4314c92fde2d285be968730047cc81e113df1d2c3c9466797fa199c3c9874b1801199e0ba8f9907ee078c0ed805713de2d0c56a922b02be2fdc3338bff17f63e6456a81db1686065c0af81e313de154403a927317f12fee0ba8f9907ee015c0a486e51bfd2fde5fb84db17f63f6c5fc466782ea3e647d483f700ae076c5a185a30cce30027d4c7510f253e6691f8f9917fd30a62d28ba496bb192c32486f9241128d651a92331852450a51ad0fb22260a0487745958ab2169c31443358d86322c3708a35066a19c419a8baf081a2ff41e483bf15e647dc2ca909d047a3d0241dc3e707d20cf219ac3350b2a2ff441d8a358e2628d219acb5d066a1c4c64586c58e121b1219ac83b0692099c5ae8335175e46e44a1831b1f520edc8e3cc191a6546e6124823d21c93ea68dc82311eae3ea489e51b99e9644547d4c1330d3e2e4a699c6270cb216025c9d1370462443a5aecb5d17fa10348fb8af296bb2ebc206883b0e2636bc645483b907628d63618c8a90770d245d78335069a052431c894512862d948e586f70c8a31dc5c992d518de321453d80791a6516563618c8b04f22bcc1d78c6107ce0f945df8fa9250e32345ae8c55190a29ec2ca8197029631dc8e380bf27591b0e3a18c8c866b1b0c64585e70bbe10345d786490c7a430c1bc833518a91b1638291b88d871b0c36285e70bbe1c542b1864b0e251ca6211883a8daf17d4324872906731b5c19c93449467076c9ce4a3182ce07545d348bd84e60eaa45dc8bd117649020e6ca35039a28c445e88bb24821d0c51952418abe16945b286e10dc618a20e6c7491469029e05381cca46f076c91f521d899a16ea1cdc199075e0e6a90dc5a52565485e03682288c531ccc38987150c5220720bec16106f605f2371c6e30c161c4a8fbd0bd23ee423c14e82830536431485586c11f8547de90b906903563f0c02391f6a42f012c8fbc20f0bba185c862828b054242ac9c68fc29d130eb4744469589e613d42c385890d29183e30291f68867183c219520d890e112c212520b8ac2171a8ffc2790ced47de27d8427249a1b4a86fd1f70c99435e09680ce99d333a43a8874f0e8633aa86ad0d50d3e1aac86f50d5a1ae1a5c86a51f3802e003c0485193a17208bc84e4fd5a3264f2c150828b1fa9479e35f832c840f17f410351e18462081a603c373180d475e0ec92fea38b138493351c183be2e928d5c11d033a071a8c2c1e117493ace41780f3032e3aca712c5a11bfe2d5c0a484211c4a06b2074c4df01d1356e06e83cb037a49ac6ad414d827605326bcced91af213aa76cc5630abe13aa674cce90e961d546934ce99db233a28bdcb8d0e862e3a8a7c5970b32166c58c4f59832e3d645eb514183ba27e287cc76d17d61d245f7476d8e9e1d0c5f645fba77e042a041c5fb089a020c3b68424a10f097c1ba821a814f159c0c8818d00ba00fc05350838726))) (q (q (ReplayFast.packedGroup 6 0x27e42c7455b8e16252a0c6c55b02b206320cfc1d702ce15840c8819f241521960eb8414903f07c4311886490333d2c11c90e48e171d0c4a34667a17a41ac0bb8f408b1f1b845b286e3257512fe1f38412897b1c2c277449f846245d223fc6db25f1106606c83131fb614742c74217904a125210ac4190e8608542d28217083230c42ae9321238a11fc2df89ff09b61d44621879317be29dc4408ad708a3057c7ed421788321c0440f821508a205d449b821688a308542d2893508321c0410a91851155085e10a82170b4a08545d28934842f08542d282150b8a10643a182152602085c20c8ae91892310c0a584df13fe350423f4217887210642a782150b7222a410b84bd097e01d42288819105e199c06d84a3093e1a1c23d8c3a897b085c45484390832153c10a888915d227fc3a8863b097a1e4c22781e310364c048f58c491876232e0a58c0491131d0c20c42178832085c4668419042a27bc10a89ff099716948e04217919622a420c854f042a22240a489350ac227dc57485a10176381c60f882500de20bc0c784cb042d24d620c88cd8e8629da444c419042a22244669301126a29dc526874703b61e4a49ac215260210645de81d52569233625f88cb115210e420c854f126a27dc57488cd189127de20c821513df1d1c5ef8792926b12fc46588a9087210642a78a71147e233660980bb0e064d4a444c8a911122334465c8cb14d923362658831104e47ac7038c0515c5222644488cb14ed222610a93012456168c25f88a908321d1c4448793099646144189319147d22a610a842125b222a2444c8cb096210e420c854f042a1d1c3c981db03c629b45a5888913ed232e10a8419119607847d448cb98520852454c4191d46108c23fd08d0833106423f82151152076c455c81f0f2522a620c8215255a106423f881f042a16e4333841908fe29d410a9301188e169449a9321185e22a44fe84b115ce0c1442f8c38915303a46208c390a6e2b9a23fc47f13de48dc10a441993f6232c466879314e622ac454841894e708542d29284919b1d2c23f48cb919605d407b8215247e2fe446645198b42065c2d7847b0972357c9b38e650a321e9c39d8784919b07941fb8056919711fc3a5879314e62334465841894e72f7c10a49fb96a208544fd8bf9188d29ae2a8929893f730e4627821509f21d2c3c98bdf00ae16949908c2f126a29d457384230a92065c0a5853710ce310405d84df13f924e61e58ebe8383057c783410d82be035c08681c0926f2fe402b4935842a48ac02b85c49263167c94b45698b4202ec0cb8a6b0ad1221675f84050c1d217e0a58075180a38649de467b832e035c6fd447f927224dc20cd2410429085e0b38b52842b106410a92c908fe074c0ee885f26fa085c33d8197110a4e3c06b893125e2214c42e80f30f0606f41dd841105e2473c9c84931a592217c20c821508fe07749c9867a910b217c10a850b270a106242fc4190e92085437092d50dea1bdc29c92c916ca1b8c95392f51392159c23f81dd03a6142c20c8939126e31245748b5313fe304431485f502c615ec32c8c3b1fb610ec6218149094e48143aec46909d511fe3ae86e108fd1d7623f83b7042a105497a92d5254e1b8c37b8ba0883308544988935189a1064606875d08fe159c57286e116ca4b3c97a92a70bd61b8c29c86f71a6618a42bd8f9f186e074c0ee8b4f13f6058c0cb93591fb61e9c61f879b094e0da4422c4eb029211a48f7475d93de313220cc215139211fa174d0a10496422a133c16110bd085610a879325ae085498a4217910a2d4210ac3f7042a015c37583b704ce24e449b821684cf1d241fb821500ae24c449a86eb076e085e975847e842b0ba44228a7302c2313437985af126a24c420983bb069e0fdc23f86e116ca1c4c95386e30bd634cc2ca8c4526c613b495d826716860e2c8e48667169e2b943418c370c1e052c0cb9359214a37a41da87a70f52085410b87fd23d61d74602841896874f3c19e834d0022083a422c47f05d21bb43708713266e0d3c1bb82c520221d24600467b908a27fa174cc172662305c1748b4307ee0fa433d8057082519ee27c867a982f0ba41fb8c0d169e40ac02b8ef908fd0ba61748c0d182e2b92086d2070219305e1fb847f1df2015c5398c45189a4cd460b83db0826105419a82f126c6057c2cf814b26ae1e9c3d487ab23d64a3443992d10dc22d9497b817b0ac61c4c3368c2d0c721a0c22586b885d34cc4174867b88fe3be433d42e987ee13e402b847f05d24cde3a48a7685d3104c1dd933505d2066c0af83cd0bee1e9c8f593370d921eb42b1874927494cde2cb85431c764dd299ac3e508254cc63a48c10938f07744e3532f8b36065c99f92b8a62b1d543c9530786e64c52419d30710654c560b08f87912a49ec9504dfb860a02ec6fd4f279f0e3d841708f26a3e744c41239122a3cf46e47ab50d78372214c28b85baa153449482682d922853afe0cb85491d7d429e2a6818182c2060284cc021004a069c7614d2f80f2052c697508d8e8630ea751c74318912fee2679360910b2d4c3a28b4e91030fdc02b81db17f521e60f19368901f01cc0cd8e4c8c1f167c7514477832e2212143c3010d0e128203ec17500f903261c5833c800b19b4143931f1f82032400240398072183a064c28b04f210d4043c6a52195) (ReplayFast.packedGroup 6 0x13b42ce923f03b6078c47280cb114e06640a584b901760da47db87990b7a205438e90989227157c94988c8916f05fc0388085072a157c9498910872b24344b9838b0dca25dc27688d511e2052c2cf81990abe250c01285f1067a00540ae85ad004211ec2c788b5019612e405d83691f621e641ca8e150cda2d922c7c1d9247d01c6042817f083601c493485a50b1e23544bb88b7116a4714478853712e122de20d926912ee16740cd84a30e3e260a2c7d23f0b4a106c934819b036e16cc1c581e321321c742c788b711b222ec2d084a2916f11ec0cd85ad0b3a23b425187a7264623122c7c47b033616b446d88a311c623b43d3887e8947057c6fc4071810a48fc038847d92e6078c45b4071978a12c42d2841b24d2066c0db85b30e020e2c0bf85ad002a0094010801b11ae4f9c0af84ed0a924d9c84c88f50f4e1ea438e859f0cfa052c8f5928d0f0a4bdc929817b08fa00bc03843c18f5e22843d588350d020f6c28d84a2810b163c3a9855f0782021496888d0810b0f043a985b312a6244c0bf841b002a0094010801b110e49a493c808512aa22bc1d6859f1c4225421e0c17f0b1e254c489875312ea0d3c1fb838b24f20fbc2d9838b0b4a006c01080ed004a069c1e0817f09e617a43a58661118a03645a2906092eb066c2d6841b24d2236c47193330e3e1e9c6f888d692a7163c4a989638e96238a4a9c5ed0be217cc2f485e10b02251e0ea923e91731e6c73f458f8be217cc2f085ed0bd2251c2c086e512a6258c2dc874b120622e42c749638e9626ba4a9c5b902c21d2c2c749478e96244c47b85d71205244e3a5891e91ef106c93489ae91d3106c474458f936e25740b7858e91d349a44d448d9883600540128021003649a447448b986e63e1a372c41b0dca2d5a2c7c6f90b1d135639284d48a131564372850c82ff05fc4ba874b134913562db81a11d8505fe0bf872509aa268c4a388d912c6254c1bd8987133e14244c886c9117226842d98ec311ee068492289128a1313544d189a50b4a14224c8d28702fd261e5df817e92c705fc20d89f124924a7c0bf8947002a00940ae8d6e928f269426a89a317be14263a289a082ff269426a89a3117226845ef88d90aa6251c4a9816106f6169437880250be20cf44b180150b5e0f5447b850908ee244c0ed93012642267c0ae898702fe1b241a54947928e22e44d0494797be23644b184d5134623dc49b899f134a278c48981db205524de20d92d8917313544d287451345163e2d9855f1aa113a685a931e89ab135437087a3134a1d244d044d589aa244c47b89ef0fba267c00a85f1004a254c19e86e1069605240ae8bdf134a26844a3899089ab27bc3ee84d5004a17c419e80150be61b845b28db5069605740e984150566163a26ac9f7117216dc00a801b0df2221c0b783e9126e23641b5855f0ac60c8c4d08987011e01d426a84e91ef527de4f788a983ae40ac45449efa56616943a9494b83ae12fa4a3c197272e4d624a1c6f9126f16dc0b78d508ea717b42f885f30bd217842c044bb89621d4c25d4509883605240a58509133d24d60cb93ab26ad160e2c485830a7d23362bb857923c917ee2fd85ba91570ebc71745918afe1642385c7250e15219e670868518d9210e61e87348e17490c39a46c3a2ea1c148c74541817e02e45154437a0321c2481c419f8256033a0c8c1910e061c148ba9107052240520c8c191033e1c2488582912031067e88f8291207106468c7870922ed04fe30985f4816f104420a81190386371a05ac3e707d20eec0c8854103b6074c0e1819f18aa250c6308945191a28145798a7b0e3e16bc379819902c21d0c6458b650dc21b8c2ca8c8509da167c2a480b50e8219e43408c7f016e1e644218815086e383a05bc14b06d231da05ac89911364a348f5879b191625144a18b650dc21b8c2ca8c850b3e052c0d7854906d24bb42808a6b02f602dc05a807180e204fa0cfc19f0d861d2457b8a7f09b2166c9b08bb28d871d24504454190ce15043a786c28a831504433870b19161d24647470b90ce1b7c934841b27b616544a58749128515064338541191a32243858867191a165c2a18191141213641f48c590b7621743c1841516ca1b8417886e3254e2bdc455857f038e31ec06a91ce915725344a586290ac6159c6398a7f0fee2eca2a0c7490a82219e99688ab10ce1d0c63948ab90ce48fc94a8c7090cf23340c88a091156219c63d8bdf14fe156c57b48cd90ce22ac91f8bdf0e8606445038a7d18f2156c57a48aba60232243a1923f190d219e1f38c651662157c3a18c6290cb3cec79e83931e81156e0cc8551084602ec0a588668a830cd420a45219fce3ffc1188fd6832306444328521191a03a49498c830aba15546398c8918f614dc57b452190ca156c0eb92ff260203a40c883e9247e4a4c2a085af0e86315c6388c791902321c0b086f308723e5c2768520832321940c881d714fe29ec91f874314f921960eb83e907ce22a44fc88650322075c10a874f14fa2ec457a837723ed22a63708b6513f21b8c2f588899686220696692ba90cb0fa40cfc74918b106460cf87490322067c385c74f191d067e0cf855b866a21920cfc55b0322059c1f485b70ac21bfc0cf455b8ab60646385894b0e92059c0eb870b0ace064478589428e17075c0b3926d07ce0fa407185f1279e)) (q (ReplayFast.packedGroup 6 0x1d4407640cb9346244447280ed0e0205fc25a80ef121e11b445380bb002a008406584f90bda00942f48bdf11920574344866081df1d5c0a58bdf119103b6077807101da0a1c48540ed81ea06544c181950b7a1d4c0768903247e2f7c2d2928711ee078c47186c90cfa23120cac7530b4a06520dcc1e325fd065623e80f501da1d4c2af817f0b7e14644bb81952382138446a88f112e214dc4b9419581ea11f43a980ed0abe16fc258851912ee16f42d980ef02fe22d406c83ed08320654443894f02c606e44b945198fba03b223ec0ed0ea605fc94291850dca11f445d88db02be23ec28c899488fb03b43a9855f0b7e12c48c2928502fe11f446388a511ea1a040bf847b02be1d4c2de8e65032a0fb223ec75301da47742de80f502fe1a3423e9285230a228c0a5854902be167c0cb84ed0b5a11ec34987a726b24d5c45787a30d9238ec41c873d10291a4e8f58add0a0106e623d85ad03721e9c3d588ed106a1cec9c3468d8b3e1d4c07691850abe16fc25885bd02fe1a3423d8eb30176209424a866d26511a3646b8add0cf916f607a80ed0ea616cc077807102fe257c477819717be234c37289670b3e1694942909911621c74251896089771e9c9ac40f581da1d4c44f80f48833079491f43ed8b66107c27985a5125903d607a874b12b90f1e0cb81bc81eb1d4c076807101ea486c49e40f5803617a4116802101de03d41e383f702fe17c401280dd050e0cf41f69051208e0d4c82a42878ea6486c076419387c21bcc0c9935881df25d40bf84bb01de106445f89b711fe265c1438944883303bc038874b12de0c062d284d481df12ec07687530abe4a4c038895f0b7a106446a88b5002a0094010801b11e21b944bb815d029603bc18045bd916a05fc262807112be0054012802103aa2354372815d11e225dc0a580cb12e602ec2de8fb68cc3052c7dd44bb81da12ec289d23f0ea512ee0ec8752896b247c34389088833059c010801b01de2e9a180c17f20764ebc06d8b3920e107b61dd935683bf18fc97041cb8296301a076c1cb00e225ac0f689b30b661584076891b02ce074660186fe81db03b40ef817f00e225ac4a481d10bda00842f4801b036e03d4346899083db2404038896b039607b448d81970042006c0bf807112d603b44cc81cb129207b407a891b0b3212ec2dc81d108f6356c4bf81dd207e27cc27141ed975a0c020e8c0d501ba074448d41cb82fe266423d80ed00e225ac46f81ed136612d448091f510a603cc41784191292130c48d93e901aa072c1f383008987057c0cb93768833237c4cc817f01da07b44d984b5120247d442980f30832075c48d815f032e06e406e8948883305fc07681ed13660c06431897e83db240446f899908da263429b8937135503b6038896b02fe005401088c10602237c48080ed12fe13140f689990196106405d891b1f0225641b98fc283db0c0407681e500e225ac0f684c30aba144c2dec5bd09a9144e20d8015083a006c046846e8987240446089990176005401080cb02fe0c0426288df0036263404784e513ad03b60f6801b0042130c0768071258e25aa261c17f00e225ac46081ed0602237c48084c31236057c46c44c3834228ca0f6c1ed02fe230406d894883db008400d80ef00e225ac289891b248e2564180817f098619840f683e713761a4c4a444c39366240418088df02fe230426191f510a620bc33c938713311a4e34383df20c1198682089490d0e26ea289c8c10602237c4d9817f098603640af8901032e4c248fa430182fe1984180891b118226cc26180d91202065c289869311b326ec28c89988d27145c28e8eb7037a1cfc4dd45138b36065c26180d90a2621ec86b43019182198448d817f01b2006c01080ed12921a4c0f0897f12020c040cb8d690f561e0495489988d2725240bf80d90bda17a44dd869326c91986038896b0042006c33089b301de28c2330c9bb00e225ac5d6874d12fd01c62f685f10be617a42f0858102fe01c446c89430cc2246c4dd86810bda17a4344929303b615744c693011356106c86984231331198603888d9120217b42f885f30bd217842c08021004a06dc1c581a7128601c446c817f002a13cc2f485b317be24dc2d288df1356057433089bb02961a0499190710782078c460498f83c64c0246cc94300e205fc2e88bdf0e86240c49b8743002a00940ae85a511c626bc0a588d92642374c4c7863b20d923660a5855303b6078c48f88c50cfa23643828c4a93af01d479149a583ba10524aad26112a9268e49b891692331d1448c49a1a2ca453414790f6933f457c8a3828f21e12646342904093171d1c4db49878836169c94f49758b721d4a4aac1670dfd250e4a1807112aa1d2c4dd49558ea2250a4a9c42309fd203e2a98381101d251e0cd8e56928701c4489c97f11d31d0c4c143c181b21c7c26283c091b3066c6c3451fa4b6147c3a048b7842a275c7ea4575a67e4d5a042c08511fe167c474407180e21d4a1cac41b24d2262a042c59b0b2e2362038c08502fe01c41ca857524f222d22bac575128e24322bac5b3110e253c1c585ad083606dc0cd80d91dd61ebc93485a511e242644bb871d09da167c2ba847b12e50e565ef80718abe02140bf8071072a1b9445b9293122d22de0bf8071010a0e5445b891308f60054372802502ba16cc1c585ad0042) (q (ReplayFast.packedGroup 6 0x1dac01b86090c06181c2fe8e671cde39dc73583ff08c635c469e803300aa020403f807b088605dc0a98dc28147047c6f74037846200a43dc876b006e399c01d83291ae210cc1a98e5903fa0b443c78d3d00aa045c05180011bde070c92e42d1865235c4168842f024a37ba217cdef005210cc1a98e5909ea0d3c27b833d1cbe0e2c3db87fd085e3954201828f076910be014800108660d4c72c84f5069e13dc19e8e5f07161edc3fe842e85a300a401b8e670076367402c800108660d4c72c84f5069e13dc19e8e5f07160ca46b887b90ed61edc3fe8d3d0b920b4407e8def1caa10be206831d04f21d5a168c23105a210bc03d45c9846213c427b80f705a201ec6e18175008910ce2198e5e822f03dc08b807f089639a2219cdef065235c401487b70fe61ec491d8001046210141c181750dfe370c6b581771a7a04943c78d9d00b2086416692551ca90ca66f7832903fe10cc27b834d007e13c439d443383fe08c41948e5f053610cc72c83431b8606ac2028758886708442c5858909e213dc297853106460db41d584331b8600fc2ccc15d030e37ba219c4f7029234fa194c029006e399c01d87b90ed61dd400082311a7a0154040807f1bde34f42258e69010202cc01d81ff09e2397c14d8329026a047c0e68d9d08463fd2194c2b90dd9012615f8214806f1ee43b580371ae20ca42788049086634f422fc45f262110ce0198001046213c427b805501020b4403d8dc302ea0572040c0f901010ca600082310086013469e8dc300aa05dc1688599010304046ce8def023e3952024c0371ae200cc1188e690092010c0268d3d1b86015408182d0809339a46b887b90ed601243588e6a809313c423184331a7a110c02a8646806f1eec40087b90ed608c42788049065239a401b8e6b08c610cc69e8443005a01540408301860210be0ba832b8dfe370a194c04909e236847358533085e188473b84430e0e190a01bc4f107fe1a9c7374029805208c42788328800308c427880010f7e1ecc01b83298c12180c7338e6f07fe35c49fc829b1cbd00de00087bf0f6600a68f08029005a00dc69e8dc3040f1d1c6f740019cc60d5411884f106521b443d8800125c6087c73585c923c200ec0168e6708c634f2000c23109e2000402a91e1040e34f43048e6b08c6399a194ce5f1cc60d54297853104220dbc118858b0b1213d427b83a9067a39641c68329065600247cc478f807a13cc27b80a31c911d5e20283b48e8f13c427b873b830e0572393c29d050639ba37fc4f109ee0112378cdd102ee353a377cdcf02ee352a367c52318a50b46119802d02ee0b448f046a384fa408a146c6a3051a3fb41459000851b0a8414691428d47401c8a58289230119863308cda8d27176c2ee868a8d1b41243848ec88043006c01080ea8d1315145cd467b8cf613442668a1e8cf7286c26c8cf28cd3134433d46618ea2345a1d0c68b0f8e470a08fc40d023e0c7a155c02d04020aac04043758cae0b6c757837504c50e7e1d0839e8c8f040c03f45d1a04a445414f91ba8b53050c0ae416582ca400a252c4a5231a1a948c844a58d2e1a6c8c5449f8ea6008400d84b5093e03ac252893f03b648fc0388753083a107c2f685e90d16129c26d8941093e22b42d488cf00ea006c00a808f004212d407584a5127e076c2f089490c8e16f631d8f448b531d4c2528bdf127d12963a5894c83a30c340e840c9870a0ed41a780c88107028c08b84a525c900be01780828b3300ac59a45758b322fea2b0c54925ed1466300920c89ab152493f44278c0a109a25acb4700e1127e5aa807089070ac421a447d856e16a2057c0af090511b6057866888330d9c36743278b3a0c9a1f6c6f70c5a4fd21bfc59b0ae90d661d88e2e86771c9c19d429385260d5e1608214860305dc040426180c21aba0bfc65705921f24130417da20e1c0c88540f581ea05f47a98251049e3d6a0bec0f51eaa448c129913081eb03d40be823904763e0a0bec0f51ee209048ba40f5846e08fc11e8f7681df03d40778fdf046e08fc87f40f581ea47cc121824b225503d687190e104a243a2077c22f046a127a076c5df1849032e2b381d3267501c607a817d01da17b42f4868901de01c43a1890280e3169403880cb01da05fc5d28015004a24dc0ae8301130623544bb8681029641c2180c015126e00940ae85a5250e35bc364874312ba238c4d7837b24890a1e3a5890282fb03bc0be88e901d905f6076874f02f9074605c810a82fb01c439280cb02fa26dc2d28bdf03c6240c399893711c62314364867d135d05f63a180ec81eb1744076407180e203d407640cb81da01c406580f58e8625ba065c0f503a20a1c06580ed060225ec1f588ff11ba0dfc0ca89a90296154c4ab86f102c205f43c787e9128a0f141ac8213124d0c0607680f503a20a1c46e80cb032a23fc4d4814b07d6255c1bd816103421c941f383a7064626dc377855302fa1e3c3f4835707be2512143c3010195074606585b701da1c040b3828707da15840e843ed81960a1c5d680f501da262c4bd4287819603d4038896900e225bc07682870e8e257a143c5b70ac2075438089550afe461207ac0f5019506562d384d481eb03b438086a301da1d14038896f01da1d145d6890311c6252c26a899b118a169c8cb89ae819703b40658919123d032e065890d01df) (ReplayFast.packedGroup 6 0x2742c58589067e0eac01783931cf23ab4164865704c61f2c3e7880d0eea1094061844301ee02540c38df4805f09e430286c9006a02742c3852d005e110c2348425094e202c4098cb924461ddc13280c30cae131477e402f8a5e148c017405583ee00b415982790c0a105c30881f31b9e3a0476f833f0592195c74e82630d7e1f2c4068861084a187c221864a806f1b2408b402f8e2a1932005c48d005d00062c485790e6a002c000847d1c19002e01b800b1caa396c02a807b046e0e5c718407b806e13c402a84631cce396c6b88e5f0002383429785310146370c0d58acd09f639dc1a0807b1cb1028e0008e0d006e0104103407b872e38c41b6833280ab00047068037008213c427b85990016395472d8e6b04a235c472f852f0a46370c0d587190e122b4201bcd711a7a00ac0058e55020200dc1fb8e5f052a000470684f109ee14bc29180a3057a082c72d824f00f60d1419f8e771cb2015473587170e0e37bc4f581dd02b901560058e55049e0004706820d03ee03fc380802d1ce60154718862d000238340fb802d1ce6002c72a824f01fe1c0435f84f509e613c42fa86510c9648942218e67082e18140a687670fda01fc1c28051069e02820a6c1f50da221b42ec807f0ed61f7c33f831480f734f40058e551cb6093c72f8d710a62148c6e1818f035605dc51e40558016395402a923b0085015602a800b1caa093c0008e0d0ece1fb403d838502ee0d4c0d18dc281ff002c72a8c1b247239cc7188043059e1d92051c00b1caa1bb41278e5a809304646c940379cbe35c401b8dc30356002c72a8295000238340fb8e5b08061e4c15e8ac504a208dc7358e310c5a028c3508e72806f00047068589068a15e4399400b8002383401b82b30b1215e439b8e5b001634f40008e0d006e0ac46b8802b1cbe09e42988523068a370c0c781ab02ee28f41a0823d04aa39647188e6b029a48f43c58d9d0ee603e40244037801634f40008e0d0a62148c01b83451b86363472f8d710356396c0c7817701fe28f201bc00b1cee00dc0a941a3867e396201bc0011c1a012c73b8d3d0a5a14bc2918c33041e399c72d86111cd61c5c239870704aa00da0a9ce5b0016370c2988523031e002c69e8177000238342788c331cce13ec52e80ff847a095471883bf1cd5002e0008e0d03ee13c429785231cb6002c3c78d7102a6370c07f83b9079230cc30b861b1cd61c5c7338e6f1cee1c1c27d848d1a1d03fe005805d00023834020811b011a054c5b0811f1cc6370c0fb878f1ae2396c2c585890a5e14c472f83a9035603fc1a08e5906d60d441c68af881ff000407f8e0c82a7002c02e811b18ba37ba005c0011c1a16242bc800b068a054c2e683b882a70004706800b068a03fe2c4857905661cda005cd9d1cb60004706804103ee162c2c384f309e213dc29785311b8603fc13c82b1056635c40588e5f1cde026c01881ab004e01440308e3103e2045c1a0836d1cb20d4c09d8ac111d6002c11f87711cd60314231848d1ccd045e2c485790e6d03fe6e18e5b00023834278852f0a460ee41e48c330bb6186c7358e671cee1c5c27d870717ce08fc3da8e30810718847f1404981360302021c2cf1d0900b631380a2805313ec2468c348003396c0ff80011c6207e472f802d1caa100c1478243005218b402187b30fb6020c18a923d1b3a0b547398049014713d4279860b26d9020e72a8083247a3672041c0f701f603f407f8d711a7a39a401e806102d9010e0168e550486397c14782010406010c3018e6e805300b472a8e5f051e07fc014804985760852014c0291bdd010e278803b0066399c1ff8d708053012469e84f10052010c1fc4029809234f40168e551cbe0a3c73581ff1cce00a4040c2b9042900a60008e3100c200b472a82431cbe0a3c2fe82030f6e1fcc01e81250e8e370c0408443011e05d40144081805a39541218e5f051e17f410187b91022000471881f909ea13cc34e84271ce639dc318936e809339ac0168e550486397c14781ff09e21bb404082b9089a0ffc733402d800238c40fc84f509e6028c739863104c234f401686590bea182c30986151cd639dc7338707034500b60a983f7000238c40518e7304c234f4124802d1cbe07fc39382010f6e1fcc0248083022e0b12041c1ff000238c40518e7304c234f4016824902a6397c393820100921edc92587fd0fe60fdc27a84f71cd6020c73382ab1cee1c1c74f80c91cb10aae27885328107000471880a31ce6098469e802d0492397c39382010f721dac4088e6f089a17e428c8d711cd2020c6ce80530555054e72f8405000238c40518e7304c234f431881f909ea13cc296852f0a46054c32c85f50c16184c30a8e6b1cee1c5c73384730e0e113466842ab86020aaa0a9c5890af21cd208bc34f070605d40bb832a814719e40008e310b0e14b405184af247a045a051c0a3000238c4297852302a61ed43168e6b0e32092c3848bee82a734f41248be30d0a2eca08bc69b1cd5028e08b81531cbe0004718840501460b4431687b51a7a09245d58687178d0b4629785231cd61c6438483f118d5028e33c85870a5a028c25741538e7e398c2068dee822f1cfc7314081805a090c10087b90ed60004718869d010239cc9fd8d9c8103014c07e807e806f11345e940298e1210241c44001800208c427880290f72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x246f18e4f03560b0c11b8abe801300a402a834104b613c434e807b1ca6391c004816880f709fc0148055005e100c164809d01461a743e587c1006e082c12d84f509ee188c11b804304360314a10834f01ee0414028833d071621a46ed807b02da375a017c34104fe027412d84f11c7a3b7c7718eb1046e00bc1ba8ed71a9600242318ece80ab09fc12d82f101660202014c07d00523a7402a817f04fe027476f8eb11c36028c92f807e82ff0d0477140558052096c27886b300aa3b5c0048153a44a3b3a02ac6c9069900be34e8ede805301f401484031b963a642018ec50356100c13f809d04b60bc405984f10592028c3e7877501820414080802f068248946a38ec91d720104024402f85722b52014c07d005218b401780551bc500be4288153071605fc017869d1d4d05fe27a84f703e1054e12d858b0b1205fc43483ab06620b241638d891b7100a62c5807d04b61624014815307160eac198886905920b1c11680671b7107c675686191ddd054e13f809d005e3ab405187cf0eea030408087b51a8500be428827f013a096c27a84f109ee0cf41ae8eb51dde028c3e587cf24321dd403f80c10d3a387c0808ee90682353c9128ef3005e3b92014c07d09ea13dc6e48153067a00a41ae838f1ba1054e03e8dc90662089a014c09d04fe378c05187cb243201f46e4825b09e2372c03f869d1b7a376c1a08de5005200242318dd480fb09fc04e825b0b161624191807d07260eac0bf8dcb03e2378c16480a30f961f040a9869d1b82376c31687b5005107c603e83930b1602cc2c4825b06460eac0bf8dcb1ad60d2c13f809d05e207c430f86270c62376c6e0825105860d4c84341f1829e068e15e821482ff09fc04e81ab158605fc17e82fb01822d6c1d9417f84fe027412f88690f9e0c3c5e5407d80fa07fc1918346829f13d4279936e80fb386c758832304fe096c17880b309ea13cc298852303ee01f40a7817f06963b7c30d86310bea1ed432c818f0dde0af4532417f858e3b7c9fd8da882a33b5c3548eda829f053c1618e3c829f3ac4191852f0a620db403e8e3d029e0d4c13f825b05e202cc15e8bf0829f0d4c0fb84f509e6185c76f86590bea187c0a887bf0fc6053c69585d5065a04ec6e7407d9d6209fc04e82c901461f2c3e0807d02a638f20b4d2251c85054e11b83530c46086a0a8c23706a6086a03ec09d04fe028c3e7867902a2083410581530c5a01f20a9c1f7013a096c0f984f10d2a0fe46e78ecf006204ec20b876100a208a20a8c27f0dda09441278ed70792352a0a6d2251d7103fe11d8e26819318c42fa407f8066090c100407d8d3a3b5a02ac69d1bb500a620185310a46063c0148d611a620b24434402984fe04041278a5702fe05dc6f14009805e184400084f105e209fc00480291aba123402a820f186a012c27d8d3080ab02cc15e40298166000413f82f1057a13c410786ed0096093c6e580291d8100de13f8214801307dc016800104fe00bc3028035082e027430881f309e213dc01b80551a8e372c7588ec50202012c19f865701463a643e583930d7e1e943b48861065e187c004864b088601f40ae4055805e000413f81f7005a00dc04e805500f6040403f833f1b9e378c20180c480ff00bc0fb802d000200dc13f805500f604043028035082e02742c58589075603242018edf1d3a028c1ba86bf0f9638f43d287690c5a21b493a844300fd032630881f709ea13cc2978531018a3b7c75683930d7e032432885f50c5a0db472783531769032606281f304ca29bc9fe87cb058636e44308e4f0c3e4852062c2c9282d01ee000858b0b1235846988d4b05920cfc1d58d4307262ea202ac1f7005a09fc302809d0c22093c11b8d611a6234e4051833f0c5a1f2c6a1864910fa1afc38086cc806f1b2427d85230a6205240c7827f013a13c41a58037035621445668a4300aa351c7628101014648b4060405589e2093c378823706ee34e41ae8afa806f148c298818f09e23ac46a586ef049e2972017c605000202740fb8041079209e401b82b3005a00bc27d805500f612240248edf1da6028c6db87cb0e0221f4369404989f600d4000809d09e206ac0248813084e110c06280c10ee21dbc3c4922302a2028c0ba8efd184e3812062cacd05fa2bc2024c09d0eee1e343e8875b02a2028c7028db902ea012203dc035013a10a4405881324461ddc05180c503563b7a02ac6c9006a3a040d5805502d210a202ac52f0a46122402a8e8a805f07dc01b802d07920acc13c8605082e000404e81f3005e122403d8e931d0237147458657067e11a473c927507261afc30f923504c901ee1e482790d92000404e81f300f6195c05187cb0192373c769833f08d23a7493a86bf0c3e2182064c001013a0f2413c80a30f9a1ff43e587f1008213d427b80ff067e372c6eb840308d236dc93a87010c5a370411b80c881ff000404e839701461f2c3e087d10cae0b240f980ff0ba61afc74c8e371d4a100c11b846914de087407b8051012103fe430881f0c3e3914234927480f707dc016852f0a463bf402ac7151b6d00be0fb8037005a0f2415982790082181401a8001013a0154017807a81470b246b9407b806a02746f18dc50592195c13187cb0f9e20343ba84250186110c07b80fb012201746c7402f83ee00dc01683c9056609e430280350002) (ReplayFast.packedGroup 6 0x1edc3fe800b00120e2c03d805080130024000800b005a00dc01880330086080432f87b90eea480413b8099009203ec06080518d423b7a024c00b0d4236e2021c03100161a847164037809200c62bc80310b121cd2018c00927ba0002016c009000200c40218037005a08bc11b8e16808700b411782371c2e00b411b800b0086372c7628ec103560b3c01480531d71010e01682371d6100c6016823705323b0413c802d047208bc11b8e17278a351a016c02d00620a5471e4031805a00c4725800b0d32393a018c0310012000401bc2ad042900c60168e09048638e2013c1fb09ea13cc013402d805a00c431680370086389a01bc243048e3af2018c02d0f6a00c469a824f1c2d00c612182451a8d00be70d82431d6100b601787b5005a352c016824f1d6100b60048001005e00dc016800b03f606ac018900b00a235846ae8d4704a2356491e80291a5a354c16a8053891a2bba028c4f309ee010474b4031806e093c129811703560a5401883411d323af40fa813b247a00a46d28eb90136014c3ad8417112d00de0fd84f509e6197c30b85f4805f18b4017824f04a63af2017c62d005e35641288d46805f18b42ed80090002010410782ad005e3c041288ec0805f18b40058f04805b00b43168ddb04a2372a016c7b51a62093c6e540278cbe4b12005c0270016372a013c00b1d6200bc0d58407004e002400081fb05e2126c0598d85058200b4005803304f20e2c028803700b20ecc02a87fa80b308bc07f4037806e382410087b70ffa101c1d940518c62053c1a64037a7f601f2017c051035600dc02c80270012000417880b300fe0b04017407f83f600b41a6814f0c6201f670482471c8d016614a80270066002c6d2875b0ee2015690c93f91c2d00de0058679004e00cc14a8009000207ec02a822f04021ecc3ed87b90eea1ec491d8779006e369202ac29505e202cc6ca875b0ee21f0402a8e270476020a02ac02d06ad01460058eb0806f026c07d82cd00b23f8c3ad80c30f2e086406f80e10c4a473423d84b726361272013c00b1d62002c0138eb51b96002400082f109e20a540d583fb006e126c3c98da5081e03ec4e38056806f07ec33280511d7a13d4279820d0bea18c471c823b05962afa013c009000207ec332805100163af46e58eb1052a06ac01382ad0d523b02013c66503f613d4279849b201a2b546d2839d059a0d2c71c861b0191002e00480010cca07ec2978531006e002c13c829509360144013900d04e60e7400b80991b9e36a476b8e9d0d5e00c412881f5027638f41b682cd00b2020c1a9893b0f85009e0048001006e002c13c858b0b12009c1a083a72019014627a84f30c4e18442fa40278a5e14c40048001001609e414a802704220dbc178852308121c547718ecb08221c141aa8c94804f0d2c71e900d0662211a005c0370012000433281fb09ea13cc00586310bea083430d822b157a4032005c0370012000433281fb09ea13cc00585f5041a184403f86ec801700dc00480010c4e01f41c5800b1c7a3704723809d035600c43ff87750eb6366424d82ad0145002e03e86270c3e00dc10a807f001200040fd84f309ee0ab41058269004e014402a805d0102053427881ab1dae3b6c6a586ef0202002c0a940818a4614c40c7852f157e28f416586f1073a0db456083531b9205dc6a14055871605340a8808103561fec3ff8abf0f821dd4165821f00aa0d3c1ce80ee80fb189c03f80370012000429785311b0a403415680c5029a05440d58abf059a36cc03e834106da03ba0a6cddb0d52377a077cac1157e0d4c1668da2818b391c051c6a91c9501fe11b82511c8d01567658dd103de36b201bc009000219940fd82f1016600bc13c834d058200dc0a7861f0c6203bc02a8347001200041c58331073a028c03f8e1b1b7a382470f81ab06aa2b02051c7b10f6e48ec3fe809d01463b2c0408dd081470b2c2e5409d9c7a3704040c40300f706ac1d9405585e2002400081fb0cca0d3401b802f01660b040a7863101de187c13c803309ee361469f834f00aa01fc3d887b924761dd403d8fe30eb638f40d58dc080f736a46d9840310dd015670d8dbd1b2a38240d582cd157d00be00480010cca07ec1788347069a40341988847006e00bc024c291052a386a01bc4f509e64e0a017c0ef0dd9002601781fd001209fc12d82f1016600dc0d1802d0d66376a01bc0550166012401781fd0012096c17884f509e613c41a08037041a0af432c802d0bea18c403d81ab00fa3c247238237159a13ec9128ef480fb148c297871704a22b44383868c80f7148c297871709e23b8c0148ed71d9e1c1c12893cc809300bc0fe800904b60bc40598037057a00b43598ebc806700cc0188dbc8087094470b402f801201f413f825b05e202cc6e48e9d035600bc7528043042a0ae40fb802d0d6a3a9a021cea501663aac15e82d2805f01f46e480091d3a214475081ab006209fc04e825b05e202cc01780c10ee2068c12d82f100863a9c01681f70572178a021d219008638d470940438cb213d427981f70c2e17d43188e37058608ec55f402f81ee03ec6d18df503862e8a014c4f12449002603e80090d423ab2004c055005209fc04e825b09e20d0401b820b005e00246e58ec51c723b2405187cb0f9e1f043ba80430182351c0828049029900260148055005e)) (q (ReplayFast.packedGroup 6 0x11445c543f18e862e221a8c19703322db2132c36b04ca0d44553426584ca1c9421381a107ce0ea41f8840906a90fc6132842707ce1c940d083a907e21024690442780ae109c196842906c215341a984cd265d10a61328427084a0d52213cb8707e234842138d2319464d643d487eb190a099c5f2442784ca10961f2832888132d9420886e30ec5101e6ba84e6880b32242618d1a84cb09941b5c36b16490996132832b0811099620483510812101402b826511524e840e683610aea1d245f442658812101402b826506c20cb41e9840684cb0ca496883bb0ac61d241324409880a330c2048d232742328c1ea88a9154e073402b80bb16ca1b8c37089a9134e1344212867325164b3c2b18ed919f601d404a8002884b085406783af061a3f1480d840d200110265c384091946348c38f81930d06321220bc4af081f15ec2c6873288132a9c02b8d2326461eac43986e116ca4b44389866d0ac6321431c8be519f61a0c17f84c90d71101e2668144830306049c58266880b0d54201c3f11a410fee0cc8b6287f31e7494689be87e31d0c69143a5874a2e221d9c44715510eae1e0887e874f267492043a58e862e2a1cfc7431a350e6e67f830f19110e5e1bc8e6c87130fa420841ad835a0e1695b810e870733f41878c8686eb1d0c593436b8e922ca21b3c08b0c950d960cc88aa86c31d24652435783ce10521aac74f0e9234921a9c74919110d463a48aaa86670f441cd432b8e92331a06ec0dd1ca10c8e1958322865f12bc038432d8e922e2a195c74d1bf90ca637092a703a10c8e3aa8ce6862b02e40d641d18df24b443708b650e260dbc2b186e314a9036615a831a80af015c68687491a21015e1918cd51a22169402b81cd250a0c5202bc32b16fa0ca454d805719e22c641878c7480af0ca454d832b16fa0c8c0af8d110b4a26544c9855d1be64c845fb8b191a0e12c40cb80d926ce1a0443d83c11cca1dec3a18cbb0ae207446879329250e064c02b86d5193617bc77391ca865734441958d0f0abe4a4c3a58cd486571d0c688432997be3354191c74b1a210c563a18d0e861f135c06b8ebb0603481c98542fb85f60c0488882a11fc10c0614e829f20410bee81b911d053646d2174c0af073d077e2a8807903bd0b5636e83b685831c94943857f075509ee4cf82c1050609ea160c2c1221d0b4e092841485a3459416a904a859b3ebc78c81771ffd0b2e39283aa80731c0c01c42c1933e09f487e427ba2be09ec8be42b9883a107c2538070852f085451a82b9058209f414b90f48583440414590ec857328d4919829d1aad097e12f821484eb09d439a42ab8e4a3aa214cd33326b22a2a148cb4d041d07b60af84d51072104407981ec851b167434440238b4e1c8436c87328027004c011815d1ad50a0664283e31a4509ae7d0929c84d30ebc29a426599fe2e2c68884c70289098e4468263204e09fc8b34263852a09f47fe425f851a097c131827f0d45098e12f9163052a3fe212fc29705320a047f8425b859a4482121ca630e8a298210fc9f9042908761b2835d0d8e279a10dc36712b5086628a8740841b4a2c38a420b8992108c24942078b4e143a101c65923bd08063a78b9083ff0f8c63141f38e8a2bca0f7c745160d072621184c71815071631687b503dd06960d282e9213506960d290c3046242520d2c235047e423a0a2c15f0a9a0dfa04ec3170392104c0a283e9062e02744ea8bdf247e292c0e28b3e813b0c5c04e89ed17be48fc53181c517dd0276209814507ca02743a1923f178102760d2819b03e646ac3d583c10f0248fc3a18be117b62f7c04e84d114c23aec5e94145840207fc0f98413062e06943a181450b4a461499085c523ba12c459f8a6117a612f45dc41458e861a0c2d28b990b864c842e291dd012a14ac5308bd3177201d47a48169045648248ec81c7028a20ea100c1ff03e6104c18b89ed040216944f68b9926424774531814d17dd08061dd8b4117ba19a456941ff862e07260e481f593da1d244f441c98eda07d40e4831704f20fdc3a48925124e2fac5b286e105660ad4371867317b24a2c9678ed92192424c86c92f3181d07d63b6892912562fb45f784d916ca1b8415986e30ce60d342ca8bdd251605245f492cf1816158c2118bd483e72ecc3a48151247e2eba0f8d23d06dd07be0b583a523da19320acc1590315072626c84d117b107163a1932d029b0254326814c834b0c5c0d289e902fe48fc4f541a5862e1d244f641a3856636d20bfc74313d905b63a18b4082d3179c3f04153966e360a0a8c3611761053e3f38b32829b2f5403a85bc81130774044818a814f074c0b380a7039104ee8f584d4822f0f940ee841281ff052c93192a081df390420540e18fca0d6206fc27308da09c40d28592819345643819156818b2d5c8f18dfe806b180401a842481830a141448e1a8147176c135409d8b4a170204cc6110c95019603281c48107184432440818ac611ba03fc817088a150c2a48aac80fb3e2c7b183991ef101ee35686972175016606b880e80ab06647b48e9a80a701d49de405189a61fda024c3d70cd1010e8e281e4806f0b64170913c80670ae4628821480630aec51a8214805b3dcc120917e8017159c3d64009806200dc17880b306ae002c004840700a1002600580090d42378a004c02d006200cc01b80430402) (ReplayFast.packedGroup 6 0x2aba0d1c74b06721b843aa8c8d136e2abc1e281cb06e63454946839b100e340c17a8563042a3bfc939410f8cea18a2077c5a50dc2486c5a492f50dee03bc1d68733183225bc4b6881c81df2d2437a92ad2436227c1e783f707de1b84077821516ca068c8bc40ef8dc24a9c956921b113e0f3c5e284b10b3e02e40d6819906ca03bc3cc879f01e61e04087806f240a05241838b6724620c2428b8ca109b6327471f8c98860f167c7ba8371168106b61fd8b710f4e065c3cd835881c3169418986e101c20eb41518733076e1c840d640e1913e1b842d2855f062603845b287330cea1c840d68315060e25744ad8628862b066444a8d3b15410c1e3ce928d0396238c4708628835b19cc90d83071515038644f8bc509620c4c10a80b901c22a140a581ad00e62eea070c21524360c4c2cf8315151606641de80e106e2298a18ac14b039649ec18a43078cea486c3708bc50962157c4b7896d197a472c945885f0e22191465b41b1910a0ff40cb859f03621e749468549110610049614147828e2d2437a86f71392332c51c89b5136e32a41d680e324e60ef45c78215239a03cc401830717d9051e5a486f50dee27242b3921b028e26d44db8ca907e249cc8e68d15032e085445c87a6861f284c506930713850a665e284b10b4a167c27c84ed0b1e138426f83cf0806066418785b10bae2a84542853b154a0a6423d87a70f0a209c38e872f091d0c3e5298b83061e2d9a201ca8b110a2dc21fdcb71239a32421f8ca39136a26dc5b48b8e86731c9419c43b382f6040c0d743ab89a2151403b863f08464ef49738454874f4af41a343a58a7e1fbc90b431585460c5410a439f941a47344ef417182e222449108e32839715240e5439b82c20dcc783433381764a6c8e84307860e0cca1caca0b077a28421c1c3030626281a1bac37325624afa1b5c14b18150d9e83590c709f643421b0d04d2506450a1aac57b0cd50aee81e907505b241ca10bc4b9042d0a5e15d829686a72a041b88a5e86a31aac8be433386e2102a157c14903560abc902432da2721a9489d430f82c20dcc7838f8716d506ce0cc83ad0365099620588050f360992151c3b10429010e021932084cb34ec02b421f843e09943a58d2484cb1d4410fc07b19ca1d0c67341df843e12a20e8cd652636130a053c1df00f217fc410407b814e01ec5ef836a814f01ec0538265175a0cb42dc8bad00ae07441aa836125ea159c95986e116ca4b3c14081630af64a9c3368539039a02ec267821706a60c3c10180d7094e21147ac428183ba0a020e8c16b07ca07441aa426580f6029c5d68bdf170e0a8c0e6826500ad0cae204857c854701ec0ee8bdf08060a062b38b65259e27e497a80a30dc60d9c7464265990a0a04334415783a640aa044c1570111029e03d80a717be0cac66140a780f609940e9805703320a8c0e684d117be0ccc38f87430e9234844d389a92056029c65183bb016a1bcc34183050e8222744398b6514d24bd2199c4d10176348c4d789ad06aa029c7ca80cb016a05240378305070a0da2151c07b04ca0a8c5ef87430e9222a469042a384ca01ec5ef8d2311520d52132c26500f60a8c5ef8350854701ec1518bdf06650a8e02b82a3039a099403d874900922f7c64243518e92330a199c32d170d0a8e03d81dd04ca0a8c4e48dcc85472f7c3a487431a4109966638265039a015c5c580491911099603d81dd17be015c6448d23099a0d544e489f9194a312412ec0bf075e19bc12e82f905461f4c3ea87f5105a15b4199407b80f62ca403d826511f223ec9208374843f0354079930a81bb0034960407b80f60994963826500ae169406e8a4f1556087c0e68a7906030f8c33442178176168423d8eb3042d087e942874315510376132807b00ae03740e6821f17161d0c90d8b88843f134405d83011912486c10f40dd8b4a078c97f8879250a4bec2588351084e0e7c06e8e29043e20dc3d784c307e10d469aa86810d0631f2180c0d70602366a187cc7d085e0f7464f414d87ba19a206ecb8b1912101498d80dc80f7099418781db247e0eac132830f03b648fc2d29321084e0ecc97d84b100ae01ec0e68075029a193404a8f450e8618fc5f3421f8e86321a0a6c4270766073403a80bb1a4a322431d8305021e1dfc404928d17e634dc0a6407b80ae076c91f80e9073e11ec2d6868f03324bec2d0821f00f61c7c3408e291c06377203dc47b0b5a12c464486851c523f3c7018831106a04b4411882700f615b210fc1db017e087a187c2650b4a0d441c18a8716da32fc1fd8df3039a32cc1878c5e87070d4413285a500ae0e0c5278aa310f207340248a7887070d4413285a500ae0fec0e68383074e37cc1ca8915122e49021cacbc509620e6c38f83db26461ea43d587af10121e0445083a513120e5492043a58aa201d49de86b30d42146c22943838b4a0e7c6f983a5039a015c0248c890e860e0a213ccff0e8633f21fdc5a5250a21e41cfc39f1a310d4613285a500ae0d445438b6d02be3f6c0e69285075733143a18cc686a309942d28351149e0ecc5559285075607321a8c49900e20d4413280570b420fec0e684270e3e10a4251891524810fee02b82650b4a078c94292ff08660fc499187a70f360fec10f4433971633fc0af894719110e9e03883a6885f2e143348c7c88531c7c25183f0884f))) (q (q (ReplayFast.packedGroup 6 0x45ca22ecf0d15890ba6481874d11e106160c481850a7d07ce57a81f315ed0b1e5688b3b15a50b0e09589f884ef02bc174827681fb1d0c57b404f81fa013a123c247045e08ec8884247a1ca091c89c42bd8d5a1adc8d842738c22493a12dc6ad0d6646d2083c0050429041600b82728203040482582c320890406163825a81fb041c080901e81530104329405f80be02340c28414801300246bd406581520192027cf1f020a013a07dc0fd1e3e03ec794425f857a097a07ec0fd02023e9a22dc1011f25024636e928b0e32149c31b4063812202542b3806284a7094c11c913888a708dc7be4451849e44ba168c2d11f1e093c8cd42d184a609447be42c985a20b24163905e848b09147a582532221091612382451f1d113e40c8245045e3d5a223c44723021a5c8c144478d5a1a848dd40df90921c9406f4445854a199414842a78cca0a9a19dc7870c5a07e4305865f109a248416286dd06750a9e153938c88672e5c912442f825a0362215c45d0c39109e23484268817136420544298c2e0acc1dc440b899a102a213c13309d5102e2698a1a880b271451e8075158d100e01e8d92864309e419044019a5233e42648d0887fb132451343fb999632a41e88c8c87e72a742828a9287e32bdc3428b2287df2c7c2118b16879f2e0c5c5842316f509de909827687973eac7e384fb1fa10f160218cd919a214dc66f4005800a4332077d0cd01de42421dec7f907490ec688a9025050a45921d6d2290ced0e9e5d7830513d10e7e31f8f4487371a0c3408c66872b433c16d90ac870722446bf4373848e4242199cf7301f24132197c64100ee095a189cde1106638a2181c139076d010e3a8804285eb167c1cd42a380323172132c6eb0189048e0919394806b123401a41e58b3e1582087c56508b502de36f859480af02a405b40558bd60eda029c06f17f9010e02a8043043e142c02b8bbf021e48ac25885a300861bac7438b570292108415193190efa014c6f9826506060792029c74b00a505c63a58ab080af142c17a8bbf021e4c040b8804300ae07645088395138228a41d683730b420e0c20588050f364b2c93e4057977e010c02b8303875a1d2c66642f582e2010c3a58caa85471d2c68b41e58176043c2aa85a30b7e12c40f242658e96347a029c0431a0a2ac418984d100a505c60218055043e1d2c0878555130e13c42d285b3008609941d682a30dd63a1c23f815b16ae26e4666833102e24d02132c26500af1d2c285810f00863a1c0a48b911a2e16845588057191d09963a5804305ea099468b42f580860eb41f58ccc84cb1684021874b021e323c2858ab10aaa169437583eb1d0e2d5c6668149084249f43cf878110560c0c2df8b310962076451d8333277a381c06a80751a3e476c6824171a6be1c940b882f483cb1bac71241cb8b6a1bf474841b1883a107c197410f8086072a053d19f22a20b8482940578796220a021c1b10a0e06c444f81b104ca0154021839f0b4a157c90d8057075a0a8c4b2896716ca1b840874057a4f207343a58ca50ad2015a021c1b1178a169491f826500aa0fdc0f2804309be0e7c5e284b10e9632945558cff1a36058c1b98551014e2fa21cfc74b171506c602a826503610d66339928a83631d540d88ef906b106c61fb83590b4e142c0f483651bda4acc1f781b1217d0d963a58b8e86b31d2c691435380e63cfa0d8c1b106a5099602a836506b2141c44f921b255a07343a58ca51556331c18983bd04c90e6e2d0805686b31d2c1ac43759cf6113a132c199075a0dcc13243718856143218ec19506390d963a5858f06b301543aa88f71a4626d418a8ccb0a1634542d08f2b029249f43cd88050f3a4a343cc87e9075a156455792d11952301c1de83732556102c0bc823917d90c7639281a10d760c562db85a7034213c47959269009a1b7c2ac833926824d7c9148e7125163bec2fa41eb895201c20d8c37306fa2eda02ac74b03d60c5402a81b109962e4451d8c8f079619a468b41b18e960c5402a8b9103622ac218ac31503d601541fb85a5255a0d643a58ccd156228ec64783ad029615243308333063a036c6f98d1e86b31d2c0f58055255a2ac41ba83eb19550c560f580e923ae0c5218ec0550b3e0fdc6668ab10cc2254c682431583d601541fb92ad0e962ac43308d1f0a6e3412187c5ad268d0c262bf9290860f0e9c1a44299832e06645b741eb80aa072e1fb8ce883670ae494541b1829606c2077c29f1f8903866548bed0426323202ac05501c2072c3a58b490dea1bdc44f921b24f2167c07788c5073e284c46187a724e61e6c10a8541036503be18980ee839748fc1fb81e50dc2227c90d874b0531038602a874b2436227c2c792ad01c20c3a0d6ce7d1b56448a0d1c0bb1a29051e3a581ca80ab1d540d1859f035a1d2c37083f7191a2e3c1838ccb075a051c95380f700aa07ac0a4926c860f26dc4da86e10ace0fdc4e483f30e2a4acc1db86e3251615fc32d41ad83461d2c370856707ee26d464689b70606038c51c87150dee1bd49398215063a0ec405c80cf2001068e0d1874b0359068e0d1874b03961d545c7893906fa2fb20e5c7551919068e0d181cb0e9606b42cf85490eaa32a466592d109fe158c68184231a290bd670891ca83971d2c3aa8aaf260e332a0d1c72503421aec0d1874b07d61d5465441ad8eaa) (ReplayFast.packedGroup 6 0x449456c917e83e707cc2279124820f041c2708104828f134468a4107806e04160a3852c813744f488a8231233d018e08981048063184404382c4800b041c002809b05ba00c422382510476184492884dd00c647e412f424d85a6034209cc00d008204f407c409b800a041c09c825f1dda111a018c09b000a041c7768030848b0b241b04139820e0af404d410580ce070c6d840f985a245fc8b982551ee5034612290fb1ee609348bf409b800a111a031c2c3086900be1de802f1d01001608380051dda018a043c62d027a01b42ba4063810e3b6c76e81070a6e18b409e82c500da01ac0314087820e00147768537020e0b1409e806b00da18b434b85611dbe018e60c8b5c806b18b49db40298bb617740828228800b041c031802904c23e4400291b516ca150412a90f8800b00a476d8edd020e001415f862d010602642b18139045604f437c806b074900a616a8035000a0afc08380630c624fec115822900da01ac13c825b283e00a42828135010d00d60838005057e018c18f863127f608ac114806d00d60b5413c825b283e00a400d800d04c207e41db861b06821a2c347881d0cc603449f784eb08e6365c2068086805302641818443005236a46bd8ecf006a026c07c802b091a0b5a12dc107000a0afc0318631045201ac036822b04c235346a5825b060718445ae42d5820e001415f80630c6208a400d800d03f20b5410742e581261c62171c3b90bb61ed2031c0630a6d0b562ee8302827307e43168611247a06c40418843103a0d5416a4063820e48f40d88005057e184431681f9076e210c40e83550271005e031800a800b161c08380050caa14cc3da86910aca05ac31a86330b061cd42bb8016800b001427f8b6521f10af631880dd045108b696d83ed0459047e7b18f9305be047a00bc5790fdd001615e8483020e001410a8317027a003400b93c8800b00149e942bd863e04b4094850681a3034439a40fb81f60cca12dc6a51f1d047e7c5811f1e8108ee15e83512301040608090a8830b3a0c7408184820f041c11d825184b611bc8c0423b96ca041c2238627276d08e689c8251225d08de11d82372335018e386870f00c508be11790fa80c7308c031402d805a08ec11c8f8e85b344942288f5685af483c0614185830a42e2120c2410472114a120cf73047a45ca117c231045e45ca0f9c44f092643ea091c3b90c360eda083c3a105ca0a9416e8317076e0b8c0838241084e1b8429b8541065a43e4091823f05b207cc8104241876e162417182dd05ca0c5c1d083b7054a041c3708469048210340f984b902460b5a0f9c51b03e602ec63c82738e8631ea120c56904e60902172c3a105c60edc370861b042a041c18d81351f82111414882e50a6d11a67f59013047a3c7a1d0c2dd07420b8c1db831709d6163c23482350b110e8610a810705c6132c18d42e3876e121c08382e3097a0e84313850485c70edc17184878dc2146428282e58bca020a171c215020e122c2678487057e0b9417185d089170edc16e840d0916027424d861b097a1b8492790cb213a08fc85e449ba122427411890bc89170b7420683b7020e126c619861b068a122c1dc818b0cce2a843a48a9c8937041c26d82dc85cb11b434787c70936143a171d0e70e7e0b941718c7a89b7136c10a424184820cb2296cc6d0e9231a2283d0c90d56433216ec3b70dc233a2120d0cb04823d02083c107054e141c09684bc820f141c09482dd062e041a16ec507024e04a416e82b10a5a117216ec2dd0a0f0edc2c483b706360ac437085070d26493c11a458f8a1a162637090f888bb11740218bc90e922f322c3cd8d076d15fe89b9199047e46ba2bac06b16b9141e28385368ae30fb42b6c7190aa3158c04a42e3846a143421393df05c614c216cc2d9065914de29b85508ad3433434b90ce8ac33b7434b8ee08aa346d434b91b68a0f12f46db850685b32ffc352916305b241722a0d19d0d4a466a29bc69b0d4a46ea299c127007a35da298cb93233114be27586451af114b684e8f410466424228dca070e9e281228cc4bd23be1412287c62f0951135e26b867a8a1b14348f3912e8a1b143411991b9220914367a582311ef9141e2838697222644ec1198f908a0f44f488a82331f2514169e086ab0d6246d225ec4bd23661a5c8d844bd8d3e1aac8dd4235897a08d48cd82312221128e8828233225d12264f28bcf00ea296a173c4a3226d0b8e17391ad05ce122216bc2d70a090b76094810685af0b7482282d720950b7617182dd2241141682b913505b2456a11ac23509790016094800489ff13fc8888f4b04aa441227fc4ff0492092c7c744ffa33609347be44f9a36e4584170905a846b08fc11a910489ef089c11285db001a083a27ad0251fd60b6c7f844f3806e138625c811f0729122e17391b10916408a244c4892045136e20680ee899f44348d3829f853e406a265c13501dd131e1128227002e1832243c4872275130e7b18f9305c23ca21cac395213912e626184b9227a0b5c8b244c3a2b646a416d9134897b44e4872824b225d12e617282df2241122e24491ac890f3fac14f90e4857f0afc45b42e79c02122c243901c806f00dc89e912105c2411201bc2e7006e0b6c82f42e7a2ca0b9c82544a3a3660b9c82c41e983d242e2249c2331ee511be352917e86670ccc8004463847e)) (q (ReplayFast.packedGroup 6 0x15b2000c027005e00d413081b100c204f438d80050852000418d82a900ba43e4102808709f2092c0534035804e00bc03087b5027a18c4120402f80da00040138005006a0af405680d9000a00040368027006a0af401790f8815b03ec18d80af21f101b6002802700024bd4316860b027a0b14325800d003601b477c8563015a080c339811308e902be15984fe80bb07e437192a5251615c2017c0fb08fa0342000c005004e0004017812d024e0174057847d01be040627f90f881bf0014013802f000204b4093805d25ea02be0fc862d0c1604f4325878700da020405b83fe805f000400286c108fa009c25a8169048a04141428205049a18b4305813d058a192c03586f90ac600ba04dc3732195000604d81870362009c002800119d211743718319020a0aa41598673014e02b427c824b010f021c88a40ad83f218b4050c64b0ac60402000c09b030e009c0028317042a00043c390f9040a0284427884d098e13fc0979334814313e405382550496130c17183b1010f410c17090ee8003026c18b81870362009c002800103f2197c19d818308da02b406f4001804e026c18b80af000a1b8c10a80a1000204c404392f4826338741108e60815f0efc97a40a181360c5c01380050146089a04dc09b19d200140c3802725ea1b8c0d881f90c5a192c2b181010ce6197c96880a0813710542088187004e001409c81eb0362197c6aa809b27ba43e41a493f309fe1cb439587b502621a4431a8633095a0d8c0578277005e162c36741eb800a06c432f84111aaa4bd404dc1f90c5a182c1c3809b0ced04e620881b1004e07e400282450066081414286170272083c33992f50dc218b4162881d04390286019820f001a028412041b381f243e206fc6e30e264a2c39680df0e31061e013863110d6001204dd28b0dba026a0b4c1f90cb218c434981690be9024604888fc820f102c1fe867a8207158c96741018dba083206fc72b0d9d026e40e86c7239500b66778400804f00b497a80050406009a016c027000a306c67490f9013600b406f8c5b000a009c60d90f9013608ec30b802d0082083c15682ce81bf00140138c1b21f2026c11d8617005a010410782ad08fa33a415e82cf272a364c20a81870afe040c26884d91635026e674865901360c5c051868a813743e460d831b056608d2048c04312f1017620e841f03d500de32f80de804f009c120809b006e001493281b1004e197c0fd8091109e017411a90f8813700dc00292650362009c32f81fb00ba081401b800524ca0aa4013811301820b9a048c037000a49940d880270cbe07ec674805d8dc60172032cef1142a1d2c51c404f8c2e013a02ec0910e25013e32f8290804f00dc00293dd004e0174027806504a60b7204cc3e504e101760328027000a017401b82a908ba0b74098825a80cb009c002805d006e0aa43ae82dc80bb0014305921f006d009e04c804f03e6017400280370cbe07ec16e802705ba00143058415024206c494586e10e2a149c232841709c5009e00286c10c16197c0fd81f501f613ac2738ed90c8a11642da8027023a14fc03284108133013c0f9845c80bb013c0f990f8809f001401b865f0552034a01bc03725ea001404d8037009e10a402e861703ee0f243398415013204c416e40998eba0ae494592cf16921542027c03725ea0264027805d046e105416e812102020a12027c099000a026c01b81070ce6001423e861703ee08dc0fa804f08563b6429792cf023b1bd42c04107800a026c23e805d006e185c10a820f0586012c20a86e108224a9c05a920503cd0266002809b00ba00dc30b82b3041e30cc370804b24d201ec04c831b026a0d9a04cc2b301460264066c563010214e4967409380820b92016c02d019a449202ec03725ea001412386730136041c12880370c2e07dc0d982d90082017408e80930dc20ae410641b3800a091c339810704a200dc04d861703ee0b640208d930eba06cc5a44247820e094404d821505a2091a16cc107046e117216bc0430e961d545964047a04a1a7c80f4037806e011c120424785860412023c04701360f24003800508fa010401b8ce9059e316c6c9805f082a061c16b80091d01090612091830d3645fa120c6a10d6646da066c02d0481011e023803719d20b3c066841502420b6a023c03701360af41678047019a1a8422d9024819b00dc1238204808f001402382b70199094e09884148483094c7ab42399f66407427d9026846f090416c4103820608dc11c4103a24a118c842404f809e3dcc800810322f90b0e12384f504fe0b0a168c047261d00de1688036865b4dfc5564037806e0812181c2b306350b6e18182da859f040410242c3a2420b3c8b242bd85860af216ec2dd06071a7c35b918285bb45f416dc6a123650b46270820481831ac434f91b6800300040608d7a8227101c089857b0b1a2fd202ac6d500a9044e33b865d080d026e04d82d100660b6c089828485b70b4404d8285048e0a1418281f485a3026c2798285975e1d245d9422fa2224084142916081370b4404d86a1045d0b5e1c3864d08d6479216acd911f890b46168823485a715f439942d18a1a026c213869f0a610b263a78ed485871d243a78a3a857b4dec51b425ba326424202ec05d04a30404082422f845e4492089c10102260e52123d12522860b6c8c1423b848e) (q (ReplayFast.packedGroup 6 0x6642dc80df00b7085403d85b90e921d3c0808081057a0c5c8a082c90296345c9cb805a81031d24040856722822314461811281031d242dc80810262270a040c0130e9201ec2a1831708220eec08185630352052c94e814502be07b43d387a909621b248f5928d0e2a07940bd8539084201bc04041a991c6044e97a8b65259e30641ac4103862e10441dd874900f6166c081814b253a05149cb84d319ed040e18b841107761d242a18113152e4bd4978926b0c7214ec1ba410180f603445c889df123a03648a08b8314a613341b540e380aa2d0a06cc91f25ea30645b28b530ce60f3c945810281a30344065810081a3036406887490196010c4c0811881b31d24065804319ce038c0658749008613642cd85430b7621743c180d902ce16e4636830500020abc21d8cda81c703643a480cb0086260c4c080e3143103463a480d10196010c658411d8bd217b434582b881a3032c021811d01a204740c6c6e1021d061e21182ff0426449a0abce890001047606585b900023a2406580d90b7233a497a8b651692306433986f70239043e0fe92cc81cf4c9c0c540cb821e02d4065818701ee055c06c81d302ce16dc2dc818d00f6039c34881b1063602740d982b10312000410981a103523efa0d9c1a501da37dc6f382311bd506c60d880d881cf03dc5d681d302ce062c8f681490c9a06c418d809d0342069411385e71b6a136407341b183a61052076c0ed0c99043e06c81d3082503b607693b5021d06a60d59064830f032c2dc8187057906861a28670830f03645d680cb03a627e42dc81870221032e0ab80d9175a074c2b380cb082a4b3c5b286e10dea10a46da415782ae03620c4c7490e9e32aa0c3c0df042904463a4811081f71d2450940d981b203ec080c5b919d1036606c818701f62d9433a818906460c7477c81008313010c0ca85b9029606242b192d1192e0584266928f06ee11720cac74919b506263a48cdb0392334a0c3c0fb0b7233a406c80fb0632061c1f580430f2616e43708105192e11741db82f304260ddc05182272245036607d804301b1061e07d80430f26061c1d780430e9232c20c3c5b9000103ee2dc80fa812703dc04941858b3a1ca2053c4b3014d05c62a28e0a82d3224c22f4077896601da09ec0f709ad04e618883aa823f07141624119832a0c52088c74f1999040637080230b4e15644c38db503ee18a207dc111023200043a787490202047c07d8131060a136409e83e703421c941d4813908122fba09ec59b027a32ac7668bee827b166c26c92dd10aa209c3cd830516ca19b409c813d0ae606640d48495197904f65b286e317ba24a449580bb016e06bc03d41398b364b7442e878310ae4a348538073277a3272098c2bd118a230c5b286e30ce604e207dc1010e921d3c000854d0b36085417c83af027a136407d92dd01aa21743c1925700e62f0c5df83e725fa01ec295853d02964b3c098413d857a284c3708b65254e0f9c0d0872525fa196c9cf411f8e921d3c2cd93a107120af417884d925ba21745f78783023d04063a4859b040a4e840804139945602dc945807b259e052c2b181c9144504c621d8d16823f01cc9de8d1682331d3c4a588a903ae00043a48ccd075e27e462741118232166c16487490dc24bd45b288e111c629fc08889c3081e18e460c82030cda136405b807b0a864bc442c88730d721a145528aa11aea02ec06a85fa8233252c45482c882271334550411194fe0c144e1410198b228247668bb281f7166c05c84d90bf503e61f3841081bf0ebc00040db8e922dda06cc749152103463a7897c8183324c0218afc806b0f0c01a40af86ca2dca056c15b0aae0dc2055c4d500f502a618284a0814f108c2a28439062501de211859d00ed026e9a68adb0e25024e0ba80730809021e0b88a8e80ef10e4447406d965e1d2c5874067860231aa031c74315750186669874319a1017e3a18a8a80bb18fc79a405781b631aa023c549029605ea01ecb2f16120f6c55c403587b60f645ac402f8736219a013c4810705005e00b807300ee2a5200bca2100f22702004cb1500f2291a002c2a900521d8a000c0010012005c08d831f004e00040048017023600bc3da86350d2209840029265247a081401e804707d2030401a91a4808f03c471580ab094d00f601380010012005c08d802f000a43e40338691008e1ed4214923d09ce13ac233803d0395011e0b7816b1ac6023201eced71c36092c7584017802e33a40138001247a4bd201ad1b305be457a00bc0170002009c91e8101004e002400092150c664fec6c48017000a499491e92db0e3213fc2b18285006a0c6c0fa82b509d6047c24484050176011a01ac3170145005e01380010012001415980a3242900260138001000a015c0048035242a17a438d8067027a3624674845d002e4b6c0199201007a046402e403d9f02026c0f44035a42a18cc033813d012633a2004d2151b12019c20a811918ba00d431986350bb611f402083b9015235dc02f8189030a001c0048e10802f044420181f90f1e00f477b806102d6005c96d40618222100c1f68e7480af009c0008067027a015c07c845c80af015c013800100ce001490a8d89027a18cc0d9871307121c64395872d240603aa02bc02700024fec20a812105b900d62088057082a018c019402f8f6a18cc030813d045a) (ReplayFast.packedGroup 6 0xab42d29321012a0d4c0fe8ebf0679053613b814d03b62eb40f9414d839200140a68bdf048a140c07d8743062505360028121029a058213bcbbf0e9e0724002809d097e0ab45ef85a526421934216809504ed0ab6090820502c22e541568c2083930af45ef81c884ef29643a1827683130624653432b87b60caa161c2c31afa2a2a086c3d91572066c08691aa80b309140fe874300b10c065588a7d153e294418089c0867b1d0c4ef410d833604341e08b151be62c8219dd28d1a6e07aa199c749066505363a7874302990cce3a183011a250cc65b286750dc2043c97a85a5248217a40388df30c950cbe159831e865b306452a414d995234540a68c8c85e7063c1794049965e323c66680491a2d016602c8ad2865728241eb8a1284db20749d341f583ea0e9a041c26d01060d3218fc9e11b6902ae36486eb01550c765568a510196291a18cc9d101a228da18ac2b1165d0c4e550814d14fd068620983e7205610543708b6502624bd408781a10cea19cc6da80a18bce17c4050430393a6016c51c42fd9f363be41fa42af97b2108c5e8422b86ee01e410980951eaa212c1158d891e4d03e607c8356831f0abc4ec83df031d0bce50689df07ba28220a1c34d02860d22173c749156d0b962cf814b09aa3c0c28f8838808f01cc02341ad85fe06b2171c4a31ef90b861c0837714150b7e37b85631dcd0b760a583f9035d0b6e1fd83d507b2315202ccaf715762cbc02c8b0a85b3158c58b42d182be1ea4946804685733cfc15c9068859f006404642c394a629fc3348aa085730064957409d813a1052158cd17147632ac0a68c8e855f0f840c742ad832e0e5a148c7431a050a1633991cb25163bea0b0c16122f509de29d8dbf152d09c6509874314210986088825282271bec44587c50225096e0af8d3723aa06ea12ac39f1969094e2248cc884a31d0c54b424d8e862c0207fc36901fe091e0a48e8700f509169ad8a4684831d244e7423b999a1d2466442378e862c2a0f7cb0b03de2c2211acaf704262c02116c3db07aa2ad2112c22115d60f64580422184420f441ef8b0a84432bb41ea8af6843b1d242668b1e841b29143a48a48840312a425584410f8d07f64e981f98e8627420fac2ff062228120f9c2c9065907ae568874315a507a6530874314c5072e4ee8a07145e074451441c98e86270a0e2d2871b3e0eda0dfcad30e922b3a0d9c43f088213920d8c549030106a60bf89ea80d7089c11287bd0c66006403591fa831f28041f189da831b133458e416397d6016c568412182422cbc3a48b2a82431d3c3a18b2c81f71d0c5294021804212d2040c4b50242047202dc0d10102058c0b0805b00f6150c2cd85b909b24bc4429885501e647ac07d818909de08120b1c0810222020402d807b031a16e41028e9b01e6214c0b1418d81a202040b0416389b24bc20b0c7490401045e96a9267076d036696a871318324a2a040c07b00b603640b08149087602042b38117032e150c19c86e125ea4acc4e4810f254e23340c683bb09b216ac2fb80b902c608544a89272831b0cac95941618102036402d80f70b72063a040c05b022e01ec0b0843b0b72034402d80f703ce036403d86e125ea2d9420a8131081e0c2460c820308261d8c1dd82cb037e02042d48a991ac635d208bc0d100b603dc06c818d00f616e408b818f8ace0ce437092f52566043c1a692a7119a063c1e4875d023a49ca0c6c05b01ee01ec06885b903ce04c408bc14908761d245c1410393921b845a486f51b6a1bdc953810f0696481419e83c9004a49ca040c1970a86057c04089f481b3034406c86e125ea27240878b49020630641fa86f508224f3c08b8db481b301ec2a180d9032e016c0c68905035102060408144835316e4068805b01ee079c03d86e125ea2d940988413081e080c1dd83f5037e4b4476385270b52358c25784d9028a2a620c6c0d102920584081c9c907ea040a0b0c14900b603dc06885b903ce04c63708b65069a0c0c20a40d981b2016c07b80d10b720fd4370841303ce4b5408186f5279e1c4c0c68db50822306408bc1a12575040e2b386e125ea2d94967834d0696104460c86f505662d0a06cc05b00f603442dc8117029606343a484d90206302c06f80d8822f27243a48a5282270de417e8213065d02060a587a70f521e6c94683b280b7016c2dc8081057903ee19883e523d249c418392110821020602d80fb00f6150c3a48081022e06242dc820501a21d3c100932f099a345a040c0d10402065c3a78ab1191e052c002818925724e5c68b4041841e1ba4969400586620f948f49271125e0014385403f808200fc1a6405b81a203ec02d8113032e4acc4f892f518321b841848b6500f6150c3a48081141a28ac33b8163099a196c1dd837e82271d244ef405b850203ec03d8113084a065c3a4808100b604c40b187490a861b8497a8b650612103c60c82030cee196c1dd837f0962130426684d31a164d2c67b41318a862a140a5939b1939044e07d807b05021094068874914a62d9c0b08b83099a4a3c1bb8b40820307f40fb830681f7040408880fb00f6150c06885b90e922dc44b6819725ea2d943708081081e01548e3811302620a04545413181a22dc40818c91265e3192089c4b10982134c660934b196d040e37080d116e21eb41948563077632dc26981448203))))) (q (q (q (ReplayFast.packedGroup 6 0x4f6c20c82a9056a03140588df301e1011e03f803b00b22f7c2d28093012e0a6403d8301008e01245af8b6f07b22e42024c04907b607fa049c03b00fe09c44ee832b0125032601080590b4a01fc20883f508fe03242aa922b0dd63a1c5cb8b5702b6043c1db93db0bde472c06281b31b42160c6f983630d1e18da064c07f007601645ef85a508220eec0498097053201ec18080478296011c5af8b81167e0c1426880bb06d201cc1c2404782964a740af87a9126a4a340238bda812f2c245978245021a2bd2049c0590b4a2f7c01d81fd13ba270494e87a723d602ac1db8675039628a46f980c51442232c03d408380b216945ef803b00fe105404e84132642373400b80950c9a3cfc7a2823f04963ce479b835d054a219412a4059807601fc02c8319024203446938cc90e3e0814341808307b20e241f4816f205643e40e981f300e6024c36486eb05ca01ea049c47f136226cc1db85ef23960acc15a8d1306de0d3405d822318ba3c82041c03b00b20484068820500fe062404181d303e6349c0c486f319920f5438f86830e82226c3f5826721f1020e01d80590242034469386f300fe33241ea871f0002105404e841305e20cd410986830e82226444d889d23d61fac3eb826705de0bb40f980d50726142c0b3835b00f6071c28b859f033a164418482b30db620ec183405980760af40908161040a01640f3850b00b60ccc693405980b2058415e820501ae01fc01d812105320084000841508260bc41dd81bd0f4e1eac3d7879b23d61e0445080830d921bac055807b00b607cc2cf8d271992025c280871f0d060862041c4150826027415e847f0076001c08783b7056617bc8e58349069a0d7c1ae8149034a0da4326862b1a26115c02d4059807601fc0908161031208ec6e681e70a16016c693871f03261a0c102403f93aa27140f689bc8077020c2d28bdf00fe001c01f929303b6148c294852b0aaa157420a809d082640ac97d90df00f602d402c80630d92024c01d850302260942049c59f03923024170814b0c7a2e7a031c32f076d016604a81fd26b6024c6a483811f0500fe04185a517be0164031833d01f605b41c080730192037401dc2f100e60e042a9807f04f201ec073859f029626fc3c8879523d61f14055850103ca0edc38186cb05520acc12b8259063e0c1c1a6803b04120d3c2d487b1007e48ec9118f7d10ea3d82064c5a517be0e0403980c901bb155491586eb1d0e474c0ad93db02d236847c48f82819301cc1c0807b029626fc3c891eb01560c447b89081007e0b3a041c20502420af404181f300b20584068807f21f207d41c0807301ba032407385a70dd60edc18482b31ada0c7c0ad83e902de3dfc6c981ce81cf01ec0a582b9081a3dfc1519088819301640b0812101a2081487c81f5010607cc1c082bd00e6037403f84490332000400383bb05b60e3c1e883d9043605bc4db80e700f613c437583b7055217bc0a380c921be4552073c1a305b903761c48f7118421a44951408380b2058409080d1000e074c0b38415013a104c815833518420de41098daf023e38e4076405981ce020c2d28bdf036e01fc02c80f903d205440a98553253a035c06e87a70e0a1c248f5867d015601ec1db922b1d0e056c5ab867523c636846f980f120c503e60418bdf00fe06dc02c80e701f2065c2a9815f1a6e0e0403987911c9a1e6c06b80ff04e503e63a182c281cf020c03f81fd04e207242a9832b01ba0e040bf40dd9d7e091c23b408380fe06dc07381e70a161d3c224812100f6167c2a382bd000200841028d8101ae3a6c3d387ab23d61e043eb810101060bc420690f9055a05ac06e86c90e061c141db9055234617bc0f840dd8b3e151c28084fd029206ac0858109089601bc8f782908107079c285807b0a8e04842cf8101040a008403f874f08920af4000841107ea11fc04185ef239603740a686c90a0206ac07c821106ba0c1c0fa82b705d60e4c0da414d840a0534108835d0ade07d4841414d8b3e151c07c81f503564ba436140dd82d6167c316862b06da053406e87330d920d0c28081ab03ea1934937810881bb03742c1414d919a03762b2864c8107142c03d81210b3e000403f83b70d9214040a481ab010603e406e863103ea129206ec1f50452485406e8fa481f30af487c81f5264e03d2041c16b0106179437e862d28262612073c121032e0af400081b700fe001c20a809d08260bc41dd83f5040a096c06b81f3078e142c0b587a70f5601ec8f587810a8e167c04b85010d924c3438283b7070e19346fb856523c9025e0a481ab01cd01fe07c8bbf000a025c0a681b7175a4b1c18e807f0242081402d90f91a4e0604653414d812e2efc03d80f9000a05345ef85a525124ca4364866d02ea2ae45288b81017613442a4814b25be3cca0bac005177e03e404b814d25121b245ef807b062a05d433e830082eb09140f58aff03622bd20a6c121040a058419982b0812f2efc03d80f9000a07f415e8a3b14162f7c963818f1382277404b89ea81f305345df800500f603e496392890d9205d41268063015621042e793250e862d9a126c67d02be093407e84ef06761ea20bac1fd067a0bcc13580aa81f309dc5df874f00f605340ba80050242079c61080f907ce0dec95f86c9038909de5df874f00f605340ba8005013a104c25f83810776) (ReplayFast.packedGroup 6 0x197c16083370612196c08780b7042a0114628840d002d006600a86e116ca4bd430580030cee197c16083090cb60084392810f016e01ec02d866d254e0f24219833f240a00643a48b1e803316e400183c900020eec2cb8543042a13342dd885310aa03cc413820d004a00742b992ef003100962dc820d13ea011a010c00307ce493200dc015076e1b8c2d2855f0c5100563a98937002a006c3a1899a8037014c4cc40158bc217a402985f30be217b42c080150102010c489401580e216946f980150bda00942f0801b0006085443c8bdf0cee19bc047815d0b224ca401081db24c2127c08e8d8b11a212c4463825d11a5014e3a9805300e2137c5e2405380c6014c02e896311a90176031806900ba01bc040c28711e101be0a4841b0086052c284897680d3229402188b480bb018c02980710836005401285e90bc2006c046806911e2239c1be807302f24a3442b806f0dca10f40ae88f30c960172037c75f010a153426c85ba80d3006c00a8053011a018c2f685f10be617a42f08043124601cc2c0806300a601c420d8015004a1b9421e815d12e2152c7984063804248dc3a940538a2600840ea81d30ebe0344174405199ae010c58d403180a63a5492c8f4c8027004c2dc803100b6272409040318a16004a015c003019d009e013829d05363f32013cfbd0542425a00cc5b90002000c10a820700b601ec028820c8027001400182150b720004013802b1df24e8419492d10dc22d9497a807b0776148c29285270ac6103c42482030b2e011c106815f0026006491383c90062369c19f801d082a014409584a719de4b742fb8853033620bc5768b031aca2c12028c26300760b34024c27d1f5a13ec7f9403b852a0a2483a84fb2289007600183c9081a120c1e582892156419c0bb8f3a8033000c10a8143069a0114019840d1b224652009c5b916ca4bd410186e30dc2103c0098003042a079c01d81312576007400c9317067e03ac6c8840709b23f22015c0270b720482013c005000608542dc805b01be3be408840179b22465416a4007844a088457c400380060c5c00b8411077627e40eb9141009201bc003802b1df201ec5b292f508fe4b4433a867313ce080c2b1809b00a2025494e8ebf004e1e9c8f581e5055e093c03c823d18de340c341912c80a32abc52f8a7b07e60bfc34191868057000c00b89f903ae0c5c2089141009201bc003808100a20bf41c5807b05ea2d9497a80130cea19cc16282030dae0b7c04d80630b5e01a40158095967a2dfc0358b78805701240a584ed00060c5c00b841107761c0407b827907ee065c94e860f03da009c3d383b500fe47ac3fd87ff0056079443e87750c0a1b3435e80830f0a027c06140699502297c53d83f304261a0c89f401780de001c0348c8b17d6001c03780690092000c8a08aad062e10441dd89f903ae2e3494e87a723d602ac1db8d1303a234743d788a10f524a340af81970b6226c44d98095194e00142f78d2719921c7c34180830e82087c28a8d6d002e05241928d00812b4a743d487eb04ce349a034c003062e10441dd89f903ae4504024806f02c207cc10290f90aa6025417f863d0702087c23b9175029201a4326409583da1c1475f405180060c5c4fc841103ae0fd2024c06f000e000c18b8049012a1b845b292f5115201448a08411021e2c6c33a86730c722adc03d8a4511fe2c1c1dd83cd25161e9c3d492cf23d62024946856316260a342648f8d00f22b3a024c06f000e000c18b88ff11fa02547cd92f5067249cc002807b0c8a2b6c3168048812b0484037c00303c627e2003c003062e16e4003874f228227e420881d70776025402d86eb00a2043c14c82c902c227d42a6814502be35b43d387a9096205240ad81550f364a345eb817b016601bc09b808101ca1304768409580060c5c20883bb13f2075c8a085b9000e0254028807b008e08340af8749161608744994095800627e40eb91410e9e001c04b40518dd6043c2d38b6524d2156433a841b0c51001e0038bbf00b5001e3a4809500060c5c52480070e9e2cbc7cd8005229e01445694097948e2ae45848af5163a063442d4095a282000a049c22d16020f4c55d4083a3d61e6c0d7848503c901fe0cb93ad253901ae264863f1a5d0146580806b00a20b62035cb0115ee292411a83770359018e6468d031a2a03845f6842305fe449a024cb13159e2bf457981871635009e168929c802f02b40134003802e01243708b6525ea06849d0810f0cea19cc00182b3081a0d241a681c501424f3a001c049002e06840e98b650ce619d4370840f021e4e8497a9237082202d40e18203096a101c05b928b259e0b142b1809500b2000c03181f5209e44a48c44063819608340df80730075016609e81068093005c198801716ca19cc33a86e1081e043c97a80210406045c05b928b03ce1c5404e81310a4e158c76c832d00324f542538a1d213e430411e8f42808f0b9c55d403b84820c0a00bc0590b4a2f7c01d807f000e011c94981db0a4614a429585550aba105404e841325f640ac86f807b0026025400b80b500c61b6c37480490106052c79f8f451e5a08fc0358f3881072bfc1158b1480932a0c55888df152a084c13686830c7e3e8c3188f5a808f01642d2807f0042020c064840d008e008c3758e87172e2d5c0ad83b7081e0c2403181550e46)) (q (ReplayFast.packedGroup 6 0xd1410a801300022f7c2d28039081a4c847a0906b217a19340bb8053263900e65ef8003000e1bac03d861b07721b841a086c9042a0e8c0048039007e02e413885350392270201fc3a3139607f4122807300f9004e01b800d0006001c1a08345042a0a24009803f075e06ac833840d03c60e8c507403f807e004c5ef80070dc20024122804983d601cc0fe403f8026000c10a8289054200dc00680070c360ee43708341068a3cec7b08f2f1eda10340ed81ab1eca0e8c01e870900923daa009c003042a0a2401b800d000e186c1dc86e106820d140098f3b1e5e3d7c20681ab1eca0e8c1c681ee8027000c10a8289006e003400386e106820d14009803f2626419a009c003042a0a2401b80070c360ee43708345009e062c83390ab0356291c5228a3d06f2004c520404f806e003400386e1068200fe206803b8746012a01bc003000e186c107800f006e169401d8183265100e60f580b9035100de00692110006001c30d820f001e0ee41a08345042a000401f80370542060c385840d031643147a3906f0072428a01bc003000e00fc0069211018e0d04027840d260a490c385858b006d013e00180070c3648bc1dc834503163f0c7888fab1f7e00e611e8038807f000c137403b892e09d201cc0070dd601ec3708345058e052c040400d8072105400386e1001a076c025400d8072000c003861b041e48bc01d84150dd601ec00683b90dc20d14364804b03c200246a2803f01ea028c114403f800608540a881eb03d200fc17b80b90599012e0018069042900ee01c8003000e186c917826f04bd00e600180070c36083c00783b90dc20d041a28d6f09ee00e42c89329011216946dd80f521f100e60018215000e186c107800f0822060c37586e106820b2c1a28d6f09ee0f9c20a807b002200341dc86c900720784004817301d600ec07a81eb03d200fc0a8814b05ee0aea01dc5850b1619342ae8e8e8073000c00386e10c360d146b784f7077243e46a280f4800f000c6198215076e185c23e820f1102003c0258207000e104403d803b073a125a003c003000e002418d401980be2a22003c003076e185c10a8c3308fa083c025800f009e125c103807b010a000400387211112004c440808b0119001e1db8617000622040278215186611f4107804b001e125c103807b010a022c20683b924ee00043ec8019011a016c00988890bce0e1c003902d1f6a40a47909031089a00e2046c003042a04841d7825281171034001832901c50066206820700060854144808b20f641fc83e90770e7e1c1400c805b01be332a00ccb2d00322cba045c20700f6000c10a82890356022c8ac8f6f22d645c40bb873f165a2c2c524801303a6024a045c4fb22d23d9c8a9916d02ee1c1439f8b2f1492040c97a404f800630cc1db8617041e012c103847d042a1c9403d804f010a1034169404f8006013c1db40898e4a000c45e408586ce0f2c14490af20ce13ec85b403b84c600ec56f823904fe41e427d915c809336ec33b403b807601240b2408194be016c7958242802b00541424079802a045a03bc01501b101c600a928a80df00549204063802a18a2020c015016d00260dc806300821a3c004898f03c648fc97d842d025a04cc037923f0c9a000c10a90dd21a63d247e7844d017e388c67a406f8c9a1a6c865869b0c9a000c10a8fcb0d2e0a6c98e90db27ba4252029ca59152a18fc530404183c601c2004c1e300e201dc0dc806f00c6078c020868f247e4bec3268053026601e4341874300123e8a03cc0fd15e901de0378abf0d0606e4563898f00f6078c0018215159219bc03b8acb00e3137c97d406f8372263c03d8041149215240318ad305e2078c0018215162e01e431f8b1f07de1674264866f08aa206c404882710e2123c35c84790cf20fc426f8ae10b8d018e0f18414808301045ef828121f10106140804080bb0a8488490eb047a3d4202ac29d00aa3e141188f5c80ab09241199132808f011c14e8f250492405a023cf131fa608f47ec404180aa07740ac808900822f7c0008081076e011c0c591f100b9011e0ee805517be01bc0ac8089134a010432682c5276e1594023862b00e1017600182151566017417d873100c502060ee805517be01bc0c581590082000c28880a31a8a2acc113805d1e9d01be0018215266a01a609080df04c1010604480030081011e023806923723d2c1188f5680d3000c10a8069049208f47e982a11a8a43aa034c003042a01a414d82a11a8a3d42034cf1304623c52023c003042a0b8c023806f00d23c72038c12d08e901be0018215008e01a47ec82331fd101a6001821505363514884406380c64474141916e80c70a7414590f280bb014c02d863f0c7a340202ac9a5024e0774001821500aa048c0124055802a000c2f185eb0146015432e813f081d01564d280030bc610a4099920b03ba104c08d808b024e0154309805d182a0e741a4405d802a0c244d2811b024e02c40a18b9c80ab000c10a87d90ec612ac0168a0280a7352431f8b14808f0a741508fd8806b00d472e8b76808b43dc14d8ffa804b009c0774021945a008426084c5144d00865168a2509b2342200ec29b21e5006600980030dc24bd45b280550c1622245b292f50c16000c10a86770cbe006400e8281019e0c6c628401d802a1b8400c834d16ca4bd430580030cee) (ReplayFast.packedGroup 6 0x11e40ef4029893200bc01a80870062010c67485a5238a33641e2821f260207645ba81d118d5003e0178035010e33a401880430b4a33b4014821f260248ac01e800f003e47140ec84df19b201845ba8cdf0b423e5c0cb935c801f00c401780430066003c66f4033806a00c4674802f008633b40438029043e48ac258803b0066336201ed2cb19d1003e01a803119d200bc0218ced010e00a410f800f0b4a37cc13240338b42010c23d8495104a20bc02b938680531694021814b0a9200f40408df3238a337c0148cd9003a11ec61580330d92066493b8725195d00f60a580430112336201dc031008600bc676868318d500d60178031008633b467492ad16ea16948e0801d00ce3362018c06d005f1d0c3a88b110e861c046748751005e18ec66986610b4a37cc670847b238a286438187090d621a6c35282170b4202ec5bb8495255a20944148a91105e4a3441e849d09aa147410f92cb275100be3a187510e0233a42d28031238a2c443308df314323384636802f015100ce0a584ed0b420da479987990d920c3c38e927680631d0c38086610ea22c4467485a500c21324018803319ce10b4211803524ee1c94658803b007a007c8e081d909be2a445bb91bf0e0a070201ec7430ea21c04588866100c200cc6738139179900ee2e28ba509be2a442ad8a18806b1d443a1803319ce1c040308661084633a42168031099200d400f84df0c9a46f201ac7430e0219843a880610066339c364828d107e47f40b8851d105620e407984c9030a108c58885a119d2169405d807502821244548866d0ae62e649948b77196200d40dd40338e02021467440318e021d440308743162219842d08ce90b4a3384018821f260248ac27291c103b22a445bb81d118d900c621c847b0a9e132421180a70d2e3072016c6eb043d00a650b84c519bd008602c802105420a747ee4021853e443200fca19003b0074032801d003e1d2c459806e803f00743a58743142d0076004801d00062d941db86c90dd607340fc82bd0b4a4ca43a189c104d2284200ecbdf057a005e5b28009800e000c00e8029002e00fc0108009003e1a7c501813527a500a6004802100650076305861700420024001801d0d36023400f4021805200ec20880170062103c32f802d005200ec0eb81db0012000c024808b0e2600f493280530f8e00842038906807b2cbc0688d26805b005c01481d70cbe0024001803d017a4f748ff860b0c2600b201ec03b081100a601480030b4a0264018c65f011e000a014c0170052079c32f81fb0012000c02993dd23fe182c3098031008a1f1c01e8077017900f60018041200900c632f800323fe184c30593dd00a6002493280930dc600b405e87c7080e008481a869b206500b602a808b053605f43828709223d00a632f80170012000c01886170c16184c30a803d00520114932812f026a024c02a808b011a0804238829b005a027a022c191000500f632f86e3006347fc00140298cbe005c30a86130c16185c2ef800301260114932812f026a00f4014847104024a1c01685a70062058a022c41100be0d241ce8db480831a6c02e403b80060f9c01e40178006005c32f91ff0c264f74001841306920e7401e401f803e0ec200bc0070006002400b401f808a0a241418fe48013000c004856b024a049c20a400988fa1b04001801f00121054027803b0141007e004800300a615ac2178129070e0254358809a8013000c2b5801f0dc60104049803f07fe0024000809d085e04a408a84ab0006026c066802c813b000c20a804f04f61a7c35b809c814309ec3589148813f446434d911a813b26841419102812b02548654059a22e40bc14d91a6804312c4010846100b1026e85890c90506424a04ad31d21663f2c141847d21290076117801d0512025204cd2870079025e00180090ad502561418fe081271974207808f8c2647fa046c693007d022e04590390e0a4052045c703086d01768128fe5051e402202ac6c523361c0c8d0401d803a3fda023c04700aa0172044cc052606082a02fc05f000502160078264810333440218b1480fb0c2c1868a1501a2273203dc4cd09a22852008c011042901e613c82aa801b003410a407384f2055a034c0790429000e0018214805309e4014405f84f2026202dc279098d007e13c801e80a709e4051404f84f2067a024c27901a500fe13c87d8807b09e4424403b84f2351201cc279079100de13c8880803309e432740158ce60852009c67504290046390872b0019003e9ed86e716ad003633a8014800f000c003861b245e0ee41a2800d00260044007840d1f863c440bb8faa801f003c01b80070dc20d0401d4011801e00dc00386e1068200ec00180070c36003420686e107720d140c581f3001f004c0068003000e186c91783b90dc20d145ef85a5001e10347e18f111f564c84326817700a63f2a007c5a517be00e400980370006001c00680c70dd601ec30d820f0022003c91783b90dc20d041a2821508260e8c0ed81a7007a09141d78018807b00fc78d8f171e1e3c841c9814b046e00f201fc0090006085401f828b009e052c024404f9f72359c1d6403f9fde05dc7d64039802600dc0068003000e186c91783b90dc20d041a280011f8a3fc480790131f663c7c5ef840d02ee0e8c80d83990031004e01b800d0006001c30d83b90dc2))) (q (q (ReplayFast.packedGroup 4 0x6c021800f19c6169c53380430036003c0058ce301222a34006800f003a49a48f18f2a803b4f6c934400d803e00345df8dd8801b168479581490dbe156403f80bf076e008c006400b801e1b84021801d003600a45468091003e003c034800b0182010c67592f5254e00b40a484bb017e167c0cb932a805b481401c834c8053007c00e801b0086003c26685430e922a44370800b192e4cbc082401d803a007e00d8043032a014200ec14b032e16c400d8043001e00743d393970f3647ac0418ceb012206bc60284d50e3e02fc66786c9195a158c1db8339001900760a581970b62010c007929d077600743cd91eb010624c40d78c0509aa1c741c8873d017e1b24658898119a61ccc1db856324863e74006401da53a15242cf801b0086215490e8ceb07c631a200dc00f0dc200740fb801a803b003c2d2855f25a21b84944831e801f00bc6748031008633b42d28035010e003c33683b70e6a1b243928caf003a007c016802919bd00b602180e909be2dd49159323043e04ec3d3401d805e00d40438031008633a42d2800f0cda1cd43928caf03320edc3648cd91e6600b2007c02f0062010c676800f0066007405d8cd8806700bc01a808719d200c402185a5238a01840148cdf01d2137c5ba922b0b7e087c293814b19b2132460283271072) (ReplayFast.packedGroup 3 0x1c40088739199d004600d8043001a003c048800b0022338c00f8a8d00d6117200ecb65001d00462ac92690b4e3cac00e804d08620edc00887328017006c021800d0122002c057800f00e632b408c8ce3003e02fc33785a10046103c1f580290f4220b41058495199e15cc23d8cdd250215ac03e802f02ce4bd4016845d0642306401b833f058a1482017c043035e2a32014c01b001a010c007801f0cde008c67588770e2618e463482f90d061ae2011c00b003600340578043003e132403d84b7199e33742079280801b002c02180d101b5002e021800f0016003419187490ab21b7c93485a713024f6c031400d8016)) (q (ReplayFast.packedGroup 2 0x341ce800300320d1a002c005001d005600480030b4a1cd403c8009000e025c15f401380064f4c003802b00230024149400f857e000c02d8047029e009c2068020801b005c025400b85ae00343a4800b16210036586800b801e1b8400d800d0122003c00580690016010c00d800d0122003c00e80150026) (q (ReplayFast.packedGroup 1 0xe0058001800e00240098015001e000c0008129025a13a415390d480030054007800300020034009894b004a04bc002400f882200440048297014a) (ReplayFast.packedGroup 0 0x180010035)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30301 : (runProg 6 (evenMask 217) (s30301,get4 s30301 0) p30301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h84 h87 h90 h92 h94 h102 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30301 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R Z6973 u94 94),(R u1 Z3 1)⟩,⟨(R Z904 u26 26),(R Z4814 u87 87),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u64 Z1632 64),(R (R Z5430 u87 87) u127 127),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2528 49),(R Z6280 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z165,Z3848,(R Z7228 u92 92),Z165⟩,⟨Z1099,Z4997,Z1099,Z1099⟩,⟨(R u109 Z1931 109),(R Z5569 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2795 56),(R Z6458 u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z365,(R Z4180 u78 78),Z7430,Z365⟩,⟨Z1209,(R (R Z5137 u78 78) u127 127),Z1209,Z1209⟩,⟨Z2178,Z5808,Z2178,Z2178⟩,⟨Z3052,Z6674,Z3052,Z3052⟩⟩,⟨⟨(R Z590 u16 16),(R Z4586 u127 127),(R Z7656 u94 94),(R Z590 u16 16)⟩,⟨Z1433,(R Z5289 u102 102),Z1433,Z1433⟩,⟨(R u109 Z2319 109),Z6072,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3395,(R Z6842 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3660,(R Z7004 u94 94),(R u65 Z30 65)⟩,⟨Z962,Z4873,Z962,Z962⟩,⟨Z1731,Z5466,Z1731,Z1731⟩,⟨(R u49 Z2579 49),Z6320,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3886,(R Z7315 u16 16),(R u1 Z206 1)⟩,⟨Z1115,(R (R Z5035 u102 102) u127 127),Z1115,Z1115⟩,⟨Z2020,(R Z5692 u127 127),Z2020,Z2020⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6502,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z388,(R (R Z4260 u84 84) u87 87),(R Z7492 u94 94),Z388⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5175 u78 78),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u43 Z2225 43),Z5854,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6723,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u109 Z660 109),Z4656,(R (R Z7739 u92 92) u94 94),(R u109 Z660 109)⟩,⟨Z1507,(R Z5322 u84 84),Z1507,Z1507⟩,⟨(R u45 Z2338 45),Z6124,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3456,Z6872,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R Z7065 u16 16),(R u65 Z64 65)⟩,⟨Z999,(R Z4909 u78 78),Z999,Z999⟩,⟨(R u107 Z1827 107),Z5491,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2648,Z6372,Z2648,Z2648⟩⟩,⟨⟨Z268,Z4040,(R (R Z7356 u16 16) u92 92),Z268⟩,⟨(R Z1147 u94 94),(R (R Z5076 u78 78) u84 84),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u56 Z2057 56),(R Z5737 u127 127),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u49 Z2911 49),(R Z6554 u92 92),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4388 u87 87),Z7552,(R u65 Z437 65)⟩,⟨(R u90 Z1342 90),(R (R Z5207 u84 84) u127 127),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2242,Z5984,Z2242,Z2242⟩,⟨Z3237,(R (R Z6770 u16 16) u94 94),Z3237,Z3237⟩⟩,⟨⟨Z750,Z4748,Z750,Z750⟩,⟨Z1575,(R Z5370 u84 84),Z1575,Z1575⟩,⟨Z2483,Z6178,Z2483,Z2483⟩,⟨Z3501,(R Z6919 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,Z7149,(R u65 Z117 65)⟩,⟨Z1064,(R Z4949 u84 84),Z1064,Z1064⟩,⟨Z1877,(R Z5537 u87 87),Z1877,Z1877⟩,⟨(R u113 Z2718 113),(R Z6416 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z323,(R Z4118 u127 127),Z7399,Z323⟩,⟨Z1164,(R Z5095 u78 78),Z1164,Z1164⟩,⟨Z2093,(R Z5773 u127 127),Z2093,Z2093⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z6592 u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4524 u102 102),(R Z7600 u94 94),(R u43 Z522 43)⟩,⟨Z1400,(R (R Z5234 u87 87) u127 127),Z1400,Z1400⟩,⟨(R u107 Z2275 107),Z6018,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3325,(R Z6808 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z822,(R Z4784 u84 84),Z822,Z822⟩,⟨Z1591,(R Z5400 u84 84),Z1591,Z1591⟩,⟨(R u113 Z2509 113),Z6220,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3553,Z6941,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3620,Z6979,(R u1 Z9 1)⟩,⟨(R Z908 u26 26),(R (R Z4825 u87 87) u127 127),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u64 Z1643 64),Z5447,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2532 49),Z6294,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z178,Z3861,(R Z7249 u92 92),Z178⟩,⟨Z1103,Z5009,Z1103,Z1103⟩,⟨Z1956,(R (R Z5576 u87 87) u127 127),Z1956,Z1956⟩,⟨(R (R Z2834 u120 120) u127 127),Z6468,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4200 u87 87),(R Z7449 u92 92),(R Z374 u16 16)⟩,⟨Z1215,(R Z5145 u78 78),Z1215,Z1215⟩,⟨Z2203,(R Z5818 u102 102),Z2203,Z2203⟩,⟨(R u64 Z3070 64),Z6682,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z609,Z4598,Z7675,Z609⟩,⟨(R Z1439 u26 26),Z5300,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u109 Z2323 109),Z6088,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3415,(R Z6846 u92 92),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3674,Z7009,Z35⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4880 u102 102),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1756,(R Z5472 u127 127),Z1756,Z1756⟩,⟨(R u113 Z2603 113),Z6332,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3990,(R Z7321 u16 16),(R u65 Z232 65)⟩,⟨Z1125,Z5044,Z1125,Z1125⟩,⟨Z2044,(R Z5701 u127 127),Z2044,Z2044⟩,⟨(R u56 Z2853 56),Z6516,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z393,(R (R Z4310 u84 84) u127 127),Z7506,Z393⟩,⟨(R Z1275 u26 26),(R (R Z5182 u78 78) u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2229 107),(R Z5918 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3151 109),(R Z6739 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z679,Z4676,(R Z7773 u94 94),Z679⟩,⟨(R Z1516 u94 94),(R (R Z5329 u84 84) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2382,(R Z6134 u94 94),Z2382,Z2382⟩,⟨Z3463,Z6898,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,Z7092,(R u65 Z68 65)⟩,⟨Z1003,(R (R Z4920 u78 78) u127 127),Z1003,Z1003⟩,⟨Z1847,(R Z5498 u127 127),Z1847,Z1847⟩,⟨(R (R Z2676 u84 84) u120 120),Z6384,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4056,(R (R Z7364 u16 16) u94 94),(R Z294 u78 78)⟩,⟨Z1152,(R (R (R Z5080 u78 78) u84 84) u102 102),Z1152,Z1152⟩,⟨(R u56 Z2061 56),Z5744,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2946,(R Z6562 u92 92),Z2946,Z2946⟩⟩,⟨⟨Z459,(R Z4412 u87 87),Z7573,Z459⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z5212,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u43 Z2246 43),(R Z5992 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R Z6776 u16 16),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨Z773,(R (R Z4754 u78 78) u87 87),Z773,Z773⟩,⟨Z1579,(R Z5377 u84 84),Z1579,Z1579⟩,⟨(R u49 Z2490 49),Z6190,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3519,(R Z6926 u16 16),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R (R Z7178 u16 16) u92 92),(R u65 Z127 65)⟩,⟨Z1076,Z4956,Z1076,Z1076⟩,⟨Z1882,(R Z5546 u87 87),Z1882,Z1882⟩,⟨(R u113 Z2726 113),Z6426,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z335,(R Z4142 u78 78),Z7406,Z335⟩,⟨Z1168,(R (R Z5101 u78 78) u127 127),Z1168,Z1168⟩,⟨(R Z2100 u120 120),Z5780,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u126 (R u90 Z2990 90) 126),Z6610,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u107 Z547 107),Z4536,Z7605,(R u107 Z547 107)⟩,⟨(R Z1408 u92 92),Z5258,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2297 45),Z6036,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3353,Z6812,Z3353,Z3353⟩⟩,⟨⟨(R Z826 u78 78),(R Z4794 u84 84),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1604,(R (R Z5407 u84 84) u127 127),Z1604,Z1604⟩,⟨(R u113 Z2513 113),(R Z6236 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3572,(R Z6949 u92 92),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,Z6987,(R u65 Z21 65)⟩,⟨Z936,Z4856,Z936,Z936⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R Z5453 u127 127),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2552 113),Z6304,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3868,(R (R Z7298 u16 16) u94 94),(R Z190 u84 84)⟩,⟨Z1107,(R Z5020 u127 127),Z1107,Z1107⟩,⟨Z1965,(R Z5662 u127 127),Z1965,Z1965⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),Z6480,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z380,(R Z4224 u102 102),(R Z7456 u94 94),Z380⟩,⟨(R u56 Z1220 56),(R (R Z5156 u78 78) u127 127),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u43 Z2211 43),(R (R Z5827 u102 102) u127 127),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z3099 u128 128),(R Z6715 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4624 u102 102),Z7682,(R Z616 u92 92)⟩,⟨Z1470,(R Z5311 u127 127),Z1470,Z1470⟩,⟨(R u109 Z2327 109),Z6104,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3433,(R Z6852 u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3682,Z7014,(R u1 Z40 1)⟩,⟨Z991,Z4889,Z991,Z991⟩,⟨(R Z1780 u102 102),(R Z5480 u127 127),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2614 113),Z6350,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z244,Z4008,(R Z7326 u16 16),Z244⟩,⟨Z1133,(R Z5055 u127 127),Z1133,Z1133⟩,⟨Z2049,(R Z5716 u127 127),Z2049,Z2049⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (R Z6534 u92 92) u94 94),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z397,Z4350,(R Z7526 u92 92),Z397⟩,⟨(R u90 Z1281 90),(R Z5193 u84 84),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2234 107),Z5962,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),Z6757,(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4698,(R Z7783 u94 94),(R Z694 u16 16)⟩,⟨Z1533,(R (R Z5337 u84 84) u87 87),Z1533,Z1533⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6148,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3488,Z6906,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z7120,Z88⟩,⟨Z1007,Z4934,Z1007,Z1007⟩,⟨Z1859,(R Z5521 u87 87),Z1859,Z1859⟩,⟨Z2681,Z6392,Z2681,Z2681⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4076,(R (R Z7368 u16 16) u94 94),(R (R Z298 u78 78) u102 102)⟩,⟨Z1156,(R (R Z5085 u78 78) u84 84),Z1156,Z1156⟩,⟨(R u56 Z2065 56),Z5758,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z6576 u94 94),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4484 u102 102),(R (R Z7588 u92 92) u94 94),(R Z485 u26 26)⟩,⟨Z1361,Z5219,Z1361,Z1361⟩,⟨(R u43 Z2251 43),Z6000,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 (R u56 Z3282 56) 64),Z6789,(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩,⟨⟨Z808,(R Z4765 u78 78),Z808,Z808⟩,⟨Z1583,(R Z5385 u84 84),Z1583,Z1583⟩,⟨(R u49 Z2495 49),Z6202,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3525,(R Z6930 u16 16),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z146,Z3828,(R Z7185 u16 16),Z146⟩,⟨(R Z1090 u87 87),Z4960,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1886,(R Z5556 u87 87),Z1886,Z1886⟩,⟨(R Z2759 u62 62),Z6436,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4152 u78 78),Z7417,(R Z350 u87 87)⟩,⟨Z1201,(R (R Z5109 u78 78) u87 87),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5790 u102 102),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3009 43),Z6620,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z558 107),Z4556,Z7630,(R u107 Z558 107)⟩,⟨Z1418,(R Z5267 u127 127),Z1418,Z1418⟩,⟨(R u45 Z2309 45),Z6050,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3375,(R Z6819 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4801,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5419 u87 87),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2518 113),(R Z6244 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3583,(R Z6962 u94 94),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R Z6999 u92 92),(R u65 Z25 65)⟩,⟨Z957,(R Z4867 u127 127),Z957,Z957⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5461,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6312 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,Z3882,(R Z7307 u16 16),Z194⟩,⟨Z1111,(R Z5029 u102 102),Z1111,Z1111⟩,⟨Z1996,(R Z5679 u127 127),Z1996,Z1996⟩,⟨(R u56 Z2844 56),(R Z6494 u92 92),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z384,Z4236,Z7474,Z384⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R Z5166 u78 78) u102 102),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨(R u43 Z2216 43),Z5840,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z3103 u92 92) u128 128),Z6719,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4640 u102 102),(R (R Z7735 u92 92) u94 94),(R u45 Z628 45)⟩,⟨Z1477,(R Z5317 u84 84),Z1477,Z1477⟩,⟨(R u45 Z2331 45),Z6114,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3451,Z6864,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,Z7029,(R u1 Z44 1)⟩,⟨Z995,(R Z4897 u127 127),Z995,Z995⟩,⟨(R u43 Z1789 43),(R Z5485 u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2628,(R Z6362 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z261,Z4024,(R (R Z7334 u16 16) u94 94),Z261⟩,⟨(R Z1142 u94 94),(R Z5070 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2053,(R Z5725 u102 102),Z2053,Z2053⟩,⟨(R u56 Z2863 56),(R Z6542 u92 92),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z406,(R Z4368 u127 127),(R Z7534 u94 94),Z406⟩,⟨(R u90 Z1287 90),(R Z5198 u84 84),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2238 107),Z5974,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6765 u16 16),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4726 u127 127),(R Z7789 u94 94),(R Z746 u16 16)⟩,⟨(R (R Z1545 u26 26) u62 62),(R Z5360 u84 84),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨Z2435,Z6158,Z2435,Z2435⟩,⟨Z3495,Z6913,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3761,(R Z7139 u94 94),(R u1 Z100 1)⟩,⟨Z1015,(R Z4943 u84 84),Z1015,Z1015⟩,⟨Z1869,(R (R Z5531 u87 87) u127 127),Z1869,Z1869⟩,⟨(R u113 Z2708 113),Z6406,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z309,Z4096,(R Z7386 u16 16),Z309⟩,⟨Z1160,(R Z5091 u78 78),Z1160,Z1160⟩,⟨(R u56 Z2069 56),(R Z5765 u102 102),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u126 Z2978 126),(R Z6584 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u90 Z501 90),Z4504,(R Z7595 u92 92),(R u90 Z501 90)⟩,⟨Z1385,(R Z5225 u87 87),Z1385,Z1385⟩,⟨(R u107 Z2271 107),Z6010,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3318,Z6800,Z3318,Z3318⟩⟩,⟨⟨Z812,(R Z4770 u87 87),Z812,Z812⟩,⟨Z1587,(R (R Z5392 u84 84) u102 102),Z1587,Z1587⟩,⟨(R u49 Z2505 49),Z6212,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3545,(R Z6936 u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z161,Z3842,(R Z7218 u94 94),Z161⟩,⟨Z1095,(R Z4973 u87 87),Z1095,Z1095⟩,⟨Z1890,(R (R Z5563 u87 87) u102 102),Z1890,Z1890⟩,⟨Z2787,Z6450,Z2787,Z2787⟩⟩,⟨⟨Z354,(R Z4166 u78 78),(R Z7424 u92 92),Z354⟩,⟨(R u56 Z1205 56),(R Z5127 u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2155,Z5797,Z2155,Z2155⟩,⟨(R u107 Z3035 107),Z6656,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z586 u16 16),Z4570,(R Z7652 u94 94),(R Z586 u16 16)⟩,⟨Z1422,Z5280,Z1422,Z1422⟩,⟨(R u109 Z2314 109),(R Z6064 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3382,(R Z6830 u94 94),Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4807,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1626,(R (R Z5423 u87 87) u102 102),Z1626,Z1626⟩,⟨(R u49 Z2523 49),(R (R Z6256 u16 16) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3599,Z6967,Z3599,Z3599⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,Z6975,(R u1 Z4 1)⟩,⟨(R Z905 u26 26),(R Z4815 u87 87),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1636,Z5444,Z1636,Z1636⟩,⟨(R u49 Z2529 49),(R Z6281 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z166,Z3854,(R Z7229 u94 94),Z166⟩,⟨Z1100,Z4999,Z1100,Z1100⟩,⟨(R Z1939 u102 102),(R (R Z5571 u87 87) u127 127),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u56 Z2796 56),(R Z6460 u94 94),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z366,(R (R Z4188 u78 78) u127 127),Z7431,Z366⟩,⟨(R u56 Z1210 56),(R (R Z5140 u78 78) u102 102),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2179,(R Z5810 u127 127),Z2179,Z2179⟩,⟨(R u64 Z3063 64),Z6676,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4588 u127 127),(R Z7657 u94 94),(R Z591 u16 16)⟩,⟨(R Z1434 u26 26),(R (R Z5291 u102 102) u127 127),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 Z2320 109),Z6076,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3399,(R Z6843 u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R Z7005 u94 94),(R u65 Z31 65)⟩,⟨Z982,(R Z4875 u127 127),Z982,Z982⟩,⟨Z1742,Z5467,Z1742,Z1742⟩,⟨(R u49 Z2588 49),Z6324,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3976,(R Z7316 u16 16),(R u65 Z221 65)⟩,⟨Z1119,Z5036,Z1119,Z1119⟩,⟨Z2021,Z5693,Z2021,Z2021⟩,⟨(R u56 Z2850 56),Z6504,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z389,(R Z4276 u84 84),(R Z7502 u92 92),Z389⟩,⟨Z1254,(R (R Z5177 u78 78) u127 127),Z1254,Z1254⟩,⟨(R u107 Z2226 107),(R Z5856 u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z6725,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u109 Z663 109),Z4664,(R Z7743 u92 92),(R u109 Z663 109)⟩,⟨(R Z1513 u94 94),(R Z5324 u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2356 109),Z6126,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3458,Z6875,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R Z7073 u94 94),(R u65 Z65 65)⟩,⟨Z1000,(R Z4915 u78 78),Z1000,Z1000⟩,⟨Z1837,(R Z5493 u127 127),Z1837,Z1837⟩,⟨Z2652,Z6374,Z2652,Z2652⟩⟩,⟨⟨Z270,(R Z4046 u127 127),(R (R Z7357 u16 16) u92 92),Z270⟩,⟨Z1149,(R (R Z5077 u78 78) u84 84),Z1149,Z1149⟩,⟨Z2058,Z5738,Z2058,Z2058⟩,⟨(R u113 Z2928 113),(R Z6556 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4402 u87 87),(R Z7569 u94 94),(R u65 Z440 65)⟩,⟨(R u90 Z1343 90),(R Z5208 u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2243 43),Z5986,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 (R u56 Z3269 56) 64),(R Z6773 u16 16),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨Z758,(R Z4750 u127 127),Z758,Z758⟩,⟨Z1576,(R (R Z5372 u84 84) u127 127),Z1576,Z1576⟩,⟨(R Z2484 u128 128),Z6182,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3505,(R (R Z6922 u16 16) u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,Z7165,(R u65 Z118 65)⟩,⟨Z1065,(R (R Z4951 u84 84) u127 127),Z1065,Z1065⟩,⟨Z1879,(R Z5539 u87 87),Z1879,Z1879⟩,⟨(R u113 Z2719 113),Z6418,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z328,(R Z4120 u127 127),(R Z7401 u92 92),Z328⟩,⟨Z1165,(R Z5096 u78 78),Z1165,Z1165⟩,⟨(R (R Z2096 u102 102) u120 120),Z5774,(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R u90 Z2987 90),(R Z6594 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u43 Z531 43),Z4528,(R Z7601 u94 94),(R u43 Z531 43)⟩,⟨Z1403,Z5247,Z1403,Z1403⟩,⟨(R u107 Z2276 107),Z6020,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3328,(R Z6809 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z823,(R (R Z4785 u84 84) u87 87),Z823,Z823⟩,⟨Z1592,(R (R Z5402 u84 84) u127 127),Z1592,Z1592⟩,⟨(R u113 Z2510 113),Z6222,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3555,Z6942,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,Z6980,(R u1 Z18 1)⟩,⟨(R u90 Z926 90),Z4846,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z1646 u16 16),Z5448,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2549 113),Z6296,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z185,Z3862,(R Z7293 u16 16),Z185⟩,⟨Z1104,(R Z5011 u127 127),Z1104,Z1104⟩,⟨Z1959,(R Z5578 u87 87),Z1959,Z1959⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),Z6470,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z377 u16 16),Z4212,(R Z7451 u92 92),(R Z377 u16 16)⟩,⟨(R u56 Z1216 56),(R (R Z5147 u78 78) u127 127),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2204,(R (R Z5822 u102 102) u127 127),Z2204,Z2204⟩,⟨Z3076,Z6692,Z3076,Z3076⟩⟩,⟨⟨(R Z612 u92 92),Z4600,Z7678,(R Z612 u92 92)⟩,⟨Z1466,(R Z5302 u127 127),Z1466,Z1466⟩,⟨(R u109 Z2324 109),Z6092,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3417,(R Z6848 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,Z7010,(R u1 Z36 1)⟩,⟨(R Z986 u84 84),(R (R Z4882 u102 102) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1772,Z5475,Z1772,Z1772⟩,⟨(R u113 Z2604 113),Z6336,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3992,(R (R Z7322 u16 16) u92 92),(R u65 Z233 65)⟩,⟨Z1127,(R Z5046 u127 127),Z1127,Z1127⟩,⟨Z2046,(R Z5706 u127 127),Z2046,Z2046⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6518,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z394,(R (R Z4312 u84 84) u127 127),Z7507,Z394⟩,⟨(R Z1276 u26 26),(R Z5184 u78 78),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2230 107),Z5956,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3189 126),Z6742,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z688,Z4684,(R Z7776 u94 94),Z688⟩,⟨(R Z1517 u94 94),(R (R Z5330 u84 84) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6136 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3464,(R Z6901 u16 16),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R Z7098 u94 94),(R u65 Z69 65)⟩,⟨Z1004,(R Z4921 u84 84),Z1004,Z1004⟩,⟨Z1850,Z5500,Z1850,Z1850⟩,⟨(R (R Z2677 u84 84) u120 120),Z6386,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4062,(R (R Z7365 u16 16) u94 94),(R (R Z295 u78 78) u102 102)⟩,⟨Z1153,(R (R Z5081 u78 78) u84 84),Z1153,Z1153⟩,⟨Z2062,(R Z5746 u127 127),Z2062,Z2062⟩,⟨Z2960,(R Z6570 u94 94),Z2960,Z2960⟩⟩,⟨⟨Z472,(R (R Z4418 u87 87) u127 127),Z7574,Z472⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R Z5214 u102 102),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u43 Z2248 43),(R Z5994 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u64 (R u56 Z3273 56) 64),(R Z6784 u94 94),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨Z774,(R Z4757 u78 78),Z774,Z774⟩,⟨Z1580,(R Z5379 u84 84),Z1580,Z1580⟩,⟨(R u49 Z2491 49),(R Z6194 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3521,(R Z6927 u16 16),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R (R Z7179 u16 16) u94 94),(R u65 Z128 65)⟩,⟨Z1077,Z4957,Z1077,Z1077⟩,⟨Z1883,(R Z5548 u87 87),Z1883,Z1883⟩,⟨Z2731,Z6430,Z2731,Z2731⟩⟩,⟨⟨(R Z347 u87 87),(R Z4143 u78 78),Z7407,(R Z347 u87 87)⟩,⟨Z1169,(R (R Z5103 u78 78) u87 87),Z1169,Z1169⟩,⟨(R (R Z2101 u102 102) u120 120),(R Z5782 u127 127),(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R u126 (R u90 Z2991 90) 126),Z6612,(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u107 Z548 107),Z4544,Z7610,(R u107 Z548 107)⟩,⟨(R Z1409 u92 92),Z5259,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2299 45),(R Z6040 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3357,Z6813,Z3357,Z3357⟩⟩,⟨⟨(R Z827 u78 78),(R Z4796 u84 84),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1610,(R Z5409 u84 84),Z1610,Z1610⟩,⟨(R u113 Z2515 113),(R Z6238 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3575,(R Z6950 u94 94),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R (R Z6992 u92 92) u94 94),(R u65 Z22 65)⟩,⟨Z941,(R Z4858 u127 127),Z941,Z941⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z5454,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2553 113),Z6306,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3875,(R Z7301 u16 16),(R Z191 u84 84)⟩,⟨Z1108,Z5024,Z1108,Z1108⟩,⟨Z1966,Z5667,Z1966,Z1966⟩,⟨(R (R Z2839 u87 87) u127 127),Z6482,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z381,Z4228,(R Z7457 u94 94),Z381⟩,⟨(R u56 Z1221 56),(R Z5160 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u43 Z2212 43),(R Z5829 u102 102),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6716,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4626 u102 102),(R Z7692 u92 92),(R Z617 u92 92)⟩,⟨Z1471,(R (R Z5313 u84 84) u87 87),Z1471,Z1471⟩,⟨(R u109 Z2328 109),(R Z6108 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3434,(R Z6853 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3683,Z7022,(R u1 Z41 1)⟩,⟨Z992,Z4891,Z992,Z992⟩,⟨Z1781,(R Z5481 u102 102),Z1781,Z1781⟩,⟨(R u113 Z2616 113),Z6352,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,Z4010,(R Z7327 u16 16),Z247⟩,⟨Z1134,(R Z5058 u78 78),Z1134,Z1134⟩,⟨Z2050,Z5719,Z2050,Z2050⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (R Z6536 u92 92) u94 94),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z398,Z4351,(R Z7527 u92 92),Z398⟩,⟨(R u90 Z1283 90),(R (R Z5194 u84 84) u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2235 107),(R Z5968 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),Z6758,(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4700,(R Z7784 u94 94),(R Z695 u16 16)⟩,⟨(R Z1540 u26 26),(R (R (R Z5339 u84 84) u87 87) u127 127),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6150,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3489,(R Z6908 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R (R Z7128 u92 92) u94 94),(R u1 Z89 1)⟩,⟨Z1008,(R Z4936 u127 127),Z1008,Z1008⟩,⟨Z1862,(R Z5522 u87 87),Z1862,Z1862⟩,⟨(R u49 Z2682 49),Z6394,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4080,(R Z7380 u16 16),(R (R Z299 u78 78) u102 102)⟩,⟨Z1157,(R (R (R Z5087 u78 78) u84 84) u127 127),Z1157,Z1157⟩,⟨(R u56 Z2066 56),(R Z5760 u127 127),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z6578 u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u90 Z488 90),Z4488,(R Z7590 u92 92),(R u90 Z488 90)⟩,⟨Z1362,(R Z5221 u127 127),Z1362,Z1362⟩,⟨(R u43 Z2252 43),Z6002,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u64 Z3283 64),Z6794,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z809,(R (R Z4767 u78 78) u127 127),Z809,Z809⟩,⟨Z1584,(R Z5387 u84 84),Z1584,Z1584⟩,⟨(R u49 Z2496 49),Z6204,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3527,Z6932,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z158,Z3829,Z7203,Z158⟩,⟨(R Z1091 u87 87),Z4961,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1887,(R (R Z5558 u87 87) u127 127),Z1887,Z1887⟩,⟨(R u126 Z2769 126),Z6438,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4156 u78 78),Z7418,(R Z351 u87 87)⟩,⟨Z1202,(R (R Z5110 u78 78) u87 87),Z1202,Z1202⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5791 u102 102),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3018 43),Z6622,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z559,(R Z4560 u102 102),(R (R Z7643 u92 92) u94 94),Z559⟩,⟨Z1419,Z5272,Z1419,Z1419⟩,⟨(R u45 Z2310 45),Z6052,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3376,(R Z6820 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4802,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5420 u87 87),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2520 113),(R Z6248 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3585,Z6964,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3653,(R Z7001 u94 94),(R u65 Z27 65)⟩,⟨Z958,(R Z4868 u102 102),Z958,Z958⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5463 u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6314 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3883,(R (R Z7310 u16 16) u92 92),(R u1 Z195 1)⟩,⟨Z1112,(R Z5030 u102 102),Z1112,Z1112⟩,⟨Z2006,(R Z5681 u102 102),Z2006,Z2006⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z6496 u92 92),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z385,Z4244,Z7476,Z385⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R Z5167 u78 78) u102 102),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨(R u43 Z2222 43),(R Z5842 u127 127),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6720,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4648 u102 102) u127 127),(R (R Z7736 u92 92) u94 94),(R u45 Z634 45)⟩,⟨Z1490,(R Z5318 u84 84),Z1490,Z1490⟩,⟨(R u45 Z2333 45),Z6116,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3452,Z6869,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R Z7037 u16 16),(R u1 Z45 1)⟩,⟨Z996,(R Z4902 u127 127),Z996,Z996⟩,⟨Z1807,(R (R Z5487 u102 102) u127 127),Z1807,Z1807⟩,⟨(R u56 Z2645 56),(R Z6364 u92 92),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z262,Z4026,(R Z7340 u16 16),Z262⟩,⟨(R Z1143 u94 94),(R (R Z5072 u78 78) u127 127),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2054,(R Z5726 u102 102),Z2054,Z2054⟩,⟨Z2893,(R Z6548 u92 92),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z414 1),(R Z4375 u87 87),(R Z7535 u94 94),(R u1 Z414 1)⟩,⟨Z1293,(R Z5201 u84 84),Z1293,Z1293⟩,⟨(R u107 Z2239 107),Z5976,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3213 64),(R Z6766 u16 16),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4728 u127 127),(R Z7791 u94 94),(R Z747 u16 16)⟩,⟨Z1572,(R (R Z5362 u84 84) u127 127),Z1572,Z1572⟩,⟨(R Z2457 u16 16),Z6160,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3496,Z6914,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R Z7140 u94 94),(R u1 Z104 1)⟩,⟨Z1042,(R (R Z4944 u84 84) u102 102),Z1042,Z1042⟩,⟨Z1873,(R Z5532 u87 87),Z1873,Z1873⟩,⟨(R u113 Z2712 113),(R Z6410 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z310,Z4100,(R Z7388 u16 16),Z310⟩,⟨Z1161,(R Z5092 u78 78),Z1161,Z1161⟩,⟨Z2080,(R (R Z5767 u102 102) u127 127),Z2080,Z2080⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z6586 u94 94),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4510 u127 127),(R Z7597 u94 94),(R u90 Z505 90)⟩,⟨Z1386,(R Z5228 u87 87),Z1386,Z1386⟩,⟨(R u107 Z2272 107),Z6012,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3320,Z6801,Z3320,Z3320⟩⟩,⟨⟨Z813,Z4772,Z813,Z813⟩,⟨Z1588,(R (R Z5394 u84 84) u102 102),Z1588,Z1588⟩,⟨(R u113 Z2506 113),Z6214,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3546,(R Z6937 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z162,Z3843,Z7219,Z162⟩,⟨Z1096,(R Z4974 u87 87),Z1096,Z1096⟩,⟨(R u45 Z1892 45),(R (R (R Z5565 u87 87) u102 102) u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2789 56),Z6452,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z356,(R Z4168 u78 78),(R Z7425 u94 94),Z356⟩,⟨Z1206,(R Z5132 u78 78),Z1206,Z1206⟩,⟨Z2175,Z5802,Z2175,Z2175⟩,⟨(R u107 Z3041 107),Z6660,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z587 u16 16),Z4572,(R Z7653 u94 94),(R Z587 u16 16)⟩,⟨Z1423,(R Z5284 u127 127),Z1423,Z1423⟩,⟨(R u109 Z2315 109),(R Z6066 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3392,Z6833,Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4808,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1627,(R Z5424 u87 87),Z1627,Z1627⟩,⟨(R u49 Z2525 49),(R (R Z6260 u16 16) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3601,Z6968,Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,Z6977,(R u1 Z5 1)⟩,⟨Z906,(R Z4821 u87 87),Z906,Z906⟩,⟨(R u64 Z1638 64),Z5445,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2530 49),(R Z6282 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z167,Z3858,Z7233,Z167⟩,⟨Z1101,(R Z5001 u127 127),Z1101,Z1101⟩,⟨Z1950,(R Z5572 u87 87),Z1950,Z1950⟩,⟨(R u56 Z2797 56),Z6464,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z369,Z4193,(R (R Z7444 u92 92) u94 94),Z369⟩,⟨(R u56 Z1211 56),(R Z5141 u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2201,(R Z5815 u127 127),Z2201,Z2201⟩,⟨(R u64 Z3065 64),Z6678,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z596,(R Z4592 u102 102),(R Z7658 u94 94),Z596⟩,⟨(R Z1435 u26 26),Z5292,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u109 Z2321 109),Z6080,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3403,(R Z6844 u92 92),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R Z7006 u94 94),(R u65 Z32 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z4876 u102 102),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1754,Z5468,Z1754,Z1754⟩,⟨(R u49 Z2591 49),Z6328,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3980 u78 78),(R Z7317 u16 16),(R u65 Z226 65)⟩,⟨Z1122,(R Z5041 u127 127),Z1122,Z1122⟩,⟨Z2032,(R Z5697 u127 127),Z2032,Z2032⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6510,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z390,(R Z4294 u84 84),(R Z7503 u94 94),Z390⟩,⟨Z1266,(R Z5178 u78 78),Z1266,Z1266⟩,⟨(R u107 Z2227 107),(R Z5861 u127 127),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z6727,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4672 u127 127),(R Z7770 u94 94),(R u109 Z664 109)⟩,⟨(R Z1514 u94 94),(R (R Z5326 u84 84) u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6130 u92 92),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3460,Z6889,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R Z7086 u94 94),(R u65 Z66 65)⟩,⟨Z1001,(R Z4916 u78 78),Z1001,Z1001⟩,⟨Z1840,Z5494,Z1840,Z1840⟩,⟨Z2662,Z6378,Z2662,Z2662⟩⟩,⟨⟨Z272,(R Z4048 u127 127),(R (R Z7358 u16 16) u92 92),Z272⟩,⟨Z1150,(R (R Z5078 u78 78) u84 84),Z1150,Z1150⟩,⟨(R u56 Z2059 56),Z5740,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u113 Z2934 113),(R Z6558 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4404 u87 87),Z7571,(R u65 Z449 65)⟩,⟨(R u90 Z1353 90),Z5210,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2244 43),Z5988,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3270 64),(R Z6774 u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z767,(R (R Z4752 u78 78) u84 84),Z767,Z767⟩,⟨Z1577,(R Z5373 u84 84),Z1577,Z1577⟩,⟨(R Z2485 u128 128),Z6186,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3512,(R (R Z6923 u16 16) u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3774,(R Z7174 u16 16),(R u65 Z125 65)⟩,⟨Z1067,(R Z4952 u87 87),Z1067,Z1067⟩,⟨Z1880,(R (R Z5541 u87 87) u127 127),Z1880,Z1880⟩,⟨(R u113 Z2720 113),Z6420,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z330,(R Z4124 u78 78),(R Z7402 u94 94),Z330⟩,⟨Z1166,(R Z5097 u78 78),Z1166,Z1166⟩,⟨(R (R Z2098 u102 102) u120 120),Z5776,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R u90 Z2988 90),Z6602,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u107 Z542 107),Z4530,(R Z7602 u94 94),(R u107 Z542 107)⟩,⟨Z1404,Z5248,Z1404,Z1404⟩,⟨(R u107 Z2277 107),Z6032,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3339,Z6810,Z3339,Z3339⟩⟩,⟨⟨(R Z824 u78 78),(R (R Z4791 u84 84) u102 102),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1599,(R Z5403 u84 84),Z1599,Z1599⟩,⟨(R u113 Z2511 113),Z6226,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3557,Z6943,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R Z6982 u92 92),(R u65 Z19 65)⟩,⟨(R u90 Z927 90),(R Z4848 u127 127),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1659,Z5449,Z1659,Z1659⟩,⟨(R u113 Z2550 113),Z6298,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3864,(R Z7294 u16 16),(R Z188 u84 84)⟩,⟨Z1105,Z5016,Z1105,Z1105⟩,⟨Z1962,(R (R Z5580 u87 87) u127 127),Z1962,Z1962⟩,⟨(R (R Z2836 u87 87) u120 120),Z6472,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4216,(R Z7453 u94 94),(R Z378 u16 16)⟩,⟨(R u56 Z1217 56),(R Z5152 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2205,(R Z5823 u102 102),Z2205,Z2205⟩,⟨Z3080,Z6696,Z3080,Z3080⟩⟩,⟨⟨(R Z614 u92 92),Z4612,Z7679,(R Z614 u92 92)⟩,⟨Z1467,Z5304,Z1467,Z1467⟩,⟨(R u109 Z2325 109),Z6096,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3420,(R Z6850 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,Z7011,(R u1 Z38 1)⟩,⟨(R Z988 u87 87),Z4884,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1778 u102 102),Z5476,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2605 113),Z6338,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3996 u87 87),(R (R Z7323 u16 16) u94 94),(R u65 Z237 65)⟩,⟨Z1128,Z5048,Z1128,Z1128⟩,⟨Z2047,Z5712,Z2047,Z2047⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6522,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z395,(R Z4338 u102 102),Z7509,Z395⟩,⟨(R Z1278 u26 26),(R (R Z5186 u78 78) u127 127),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2232 107),Z5958,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3201 126),(R Z6748 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4690 u127 127),(R Z7778 u94 94),(R Z692 u16 16)⟩,⟨Z1522,(R (R Z5333 u84 84) u87 87),Z1522,Z1522⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6138,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3465,Z6904,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R Z7109 u94 94),(R u65 Z70 65)⟩,⟨Z1005,Z4922,Z1005,Z1005⟩,⟨Z1853,(R Z5502 u127 127),Z1853,Z1853⟩,⟨(R (R Z2679 u84 84) u120 120),Z6388,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R Z296 u102 102),Z4064,(R (R Z7366 u16 16) u94 94),(R Z296 u102 102)⟩,⟨Z1154,(R (R Z5082 u78 78) u84 84),Z1154,Z1154⟩,⟨(R u56 Z2063 56),(R Z5751 u127 127),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z6572 u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4420 u87 87) u127 127),Z7575,(R Z480 u26 26)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z5216,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u43 Z2249 43),(R Z5996 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 Z3274 64),Z6787,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z775,(R Z4758 u78 78),Z775,Z775⟩,⟨Z1581,(R (R Z5381 u84 84) u127 127),Z1581,Z1581⟩,⟨(R u49 Z2492 49),(R Z6196 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3522,(R Z6928 u16 16),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R Z7183 u16 16),(R u65 Z130 65)⟩,⟨Z1088,(R Z4958 u102 102),Z1088,Z1088⟩,⟨Z1884,(R (R Z5550 u87 87) u127 127),Z1884,Z1884⟩,⟨Z2734,Z6432,Z2734,Z2734⟩⟩,⟨⟨Z348,(R Z4144 u78 78),Z7411,Z348⟩,⟨Z1170,(R (R Z5104 u78 78) u87 87),Z1170,Z1170⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5787 u127 127),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2999,Z6616,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z554 107),(R Z4550 u127 127),Z7615,(R u107 Z554 107)⟩,⟨(R Z1410 u92 92),Z5262,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2300 45),Z6044,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3359,Z6814,Z3359,Z3359⟩⟩,⟨⟨(R Z829 u78 78),(R (R Z4798 u84 84) u127 127),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1619 u87 87),(R (R Z5411 u84 84) u127 127),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2516 113),(R Z6240 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3581,Z6959,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R Z6996 u92 92),(R u65 Z23 65)⟩,⟨Z953,Z4863,Z953,Z953⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R Z5456 u102 102),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2554 113),Z6308,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3880,(R Z7302 u16 16),(R Z192 u84 84)⟩,⟨Z1109,Z5026,Z1109,Z1109⟩,⟨Z1967,Z5669,Z1967,Z1967⟩,⟨(R u56 Z2841 56),Z6484,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z382,Z4230,(R Z7458 u94 94),Z382⟩,⟨Z1222,(R Z5162 u78 78),Z1222,Z1222⟩,⟨(R u43 Z2213 43),(R (R Z5831 u102 102) u127 127),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3101 u92 92) u128 128),Z6717,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z618,(R Z4628 u102 102),(R Z7695 u92 92),Z618⟩,⟨Z1472,(R Z5315 u84 84),Z1472,Z1472⟩,⟨Z2329,Z6110,Z2329,Z2329⟩,⟨Z3436,Z6857,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,Z7024,(R u1 Z42 1)⟩,⟨Z993,(R Z4893 u127 127),Z993,Z993⟩,⟨(R Z1782 u102 102),(R Z5482 u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2617 113),Z6356,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z249,Z4012,(R Z7328 u16 16),Z249⟩,⟨Z1137,(R Z5061 u78 78),Z1137,Z1137⟩,⟨Z2051,Z5722,Z2051,Z2051⟩,⟨(R u56 Z2859 56),(R Z6538 u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z399,Z4352,(R Z7531 u94 94),Z399⟩,⟨(R u90 Z1284 90),(R Z5196 u84 84),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2236 107),Z5970,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),Z6759,(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z697 u16 16),(R Z4706 u127 127),(R Z7787 u94 94),(R Z697 u16 16)⟩,⟨(R (R Z1541 u26 26) u62 62),(R Z5352 u84 84),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6152,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3491,Z6909,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R Z7129 u92 92),(R u1 Z91 1)⟩,⟨Z1009,(R Z4937 u84 84),Z1009,Z1009⟩,⟨Z1863,(R Z5527 u87 87),Z1863,Z1863⟩,⟨(R u49 Z2688 49),Z6402,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z300,Z4084,(R Z7384 u16 16),Z300⟩,⟨Z1158,(R (R Z5088 u78 78) u87 87),Z1158,Z1158⟩,⟨Z2067,(R Z5762 u102 102),Z2067,Z2067⟩,⟨(R u126 Z2973 126),(R Z6580 u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u90 Z495 90),Z4492,(R Z7591 u92 92),(R u90 Z495 90)⟩,⟨Z1365,(R Z5223 u87 87),Z1365,Z1365⟩,⟨(R u107 Z2269 107),Z6006,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u64 (R u56 Z3284 56) 64),(R Z6796 u92 92),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨Z810,(R Z4768 u84 84),Z810,Z810⟩,⟨Z1585,(R (R Z5389 u84 84) u127 127),Z1585,Z1585⟩,⟨(R u49 Z2499 49),Z6206,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3533,Z6933,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z159,Z3830,Z7215,Z159⟩,⟨Z1093,Z4963,Z1093,Z1093⟩,⟨Z1888,(R (R Z5560 u87 87) u102 102),Z1888,Z1888⟩,⟨(R u126 Z2778 126),Z6440,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4160 u78 78) u102 102),Z7419,(R Z352 u87 87)⟩,⟨Z1203,(R (R Z5112 u78 78) u87 87),Z1203,Z1203⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5793 u102 102),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3028 107),Z6634,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z565,Z4564,(R Z7647 u92 92),Z565⟩,⟨Z1420,Z5274,Z1420,Z1420⟩,⟨(R u45 Z2312 45),Z6056,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3378,Z6823,Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4803,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5421 u87 87),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2521 113),(R Z6250 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3589,Z6965,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3654,(R Z7002 u94 94),(R u65 Z28 65)⟩,⟨Z959,Z4869,Z959,Z959⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5464,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6316 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3884,(R (R Z7311 u16 16) u94 94),(R u1 Z200 1)⟩,⟨Z1113,(R Z5031 u102 102),Z1113,Z1113⟩,⟨Z2017,(R (R Z5686 u102 102) u127 127),Z2017,Z2017⟩,⟨(R u56 Z2847 56),(R Z6498 u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z386,(R Z4250 u127 127),Z7479,Z386⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z5169 u78 78) u102 102),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u43 Z2223 43),Z5844,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3105,(R Z6721 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z657 109),Z4650,(R (R Z7737 u92 92) u94 94),(R u109 Z657 109)⟩,⟨Z1503,(R (R Z5319 u84 84) u102 102),Z1503,Z1503⟩,⟨(R u45 Z2334 45),Z6118,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3454,Z6870,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,Z7041,(R u65 Z62 65)⟩,⟨Z997,(R (R Z4905 u78 78) u84 84),Z997,Z997⟩,⟨(R u107 Z1815 107),Z5488,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2646 56),(R Z6366 u94 94),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z263,Z4028,(R (R (R Z7353 u16 16) u92 92) u94 94),Z263⟩,⟨(R Z1145 u94 94),(R (R Z5073 u78 78) u84 84),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u56 Z2055 56),(R (R Z5731 u102 102) u127 127),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u49 Z2898 49),(R Z6550 u92 92),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4380 u87 87),(R Z7536 u94 94),(R u1 Z423 1)⟩,⟨Z1306,(R Z5203 u84 84),Z1306,Z1306⟩,⟨(R u107 Z2240 107),Z5978,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3215 64),(R Z6768 u16 16),(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4735 u84 84),Z7818,(R Z748 u16 16)⟩,⟨Z1573,(R Z5363 u84 84),Z1573,Z1573⟩,⟨Z2476,Z6174,Z2476,Z2476⟩,⟨Z3498,(R Z6917 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R Z7141 u94 94),(R u65 Z115 65)⟩,⟨Z1044,(R Z4946 u84 84),Z1044,Z1044⟩,⟨Z1875,(R Z5535 u87 87),Z1875,Z1875⟩,⟨(R u113 Z2713 113),(R Z6412 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z320,Z4104,(R Z7389 u16 16),Z320⟩,⟨Z1162,(R Z5093 u78 78),Z1162,Z1162⟩,⟨Z2082,Z5769,Z2082,Z2082⟩,⟨(R u126 Z2983 126),(R Z6588 u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4512 u127 127),(R Z7598 u94 94),(R Z507 u78 78)⟩,⟨Z1397,(R Z5230 u87 87),Z1397,Z1397⟩,⟨(R u107 Z2273 107),Z6014,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3321,Z6802,Z3321,Z3321⟩⟩,⟨⟨Z820,Z4781,Z820,Z820⟩,⟨Z1589,(R (R (R Z5396 u84 84) u102 102) u127 127),Z1589,Z1589⟩,⟨(R u113 Z2507 113),Z6216,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3547,Z6938,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z163,Z3845,Z7224,Z163⟩,⟨Z1097,(R Z4976 u87 87),Z1097,Z1097⟩,⟨(R u45 Z1905 45),(R Z5566 u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u56 Z2792 56),(R Z6454 u92 92),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z359,(R Z4170 u78 78),Z7428,Z359⟩,⟨Z1207,(R Z5133 u78 78),Z1207,Z1207⟩,⟨Z2176,Z5804,Z2176,Z2176⟩,⟨(R u107 Z3045 107),Z6662,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z588 u16 16),Z4578,(R Z7654 u94 94),(R Z588 u16 16)⟩,⟨Z1430,(R Z5286 u102 102),Z1430,Z1430⟩,⟨(R u109 Z2316 109),(R Z6068 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3393,(R (R Z6839 u92 92) u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4810,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u64 Z1629 64),(R Z5426 u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2526 49),(R Z6264 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3602,Z6969,Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3616,Z6978,(R u1 Z8 1)⟩,⟨(R Z907 u26 26),(R Z4823 u87 87),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u64 Z1640 64),(R Z5446 u102 102),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2531 49),(R Z6284 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z172,Z3859,Z7235,Z172⟩,⟨Z1102,Z5006,Z1102,Z1102⟩,⟨Z1955,(R Z5574 u87 87),Z1955,Z1955⟩,⟨Z2807,Z6466,Z2807,Z2807⟩⟩,⟨⟨Z372,Z4195,(R Z7448 u92 92),Z372⟩,⟨Z1212,(R Z5143 u78 78),Z1212,Z1212⟩,⟨Z2202,(R Z5817 u102 102),Z2202,Z2202⟩,⟨Z3067,Z6680,Z3067,Z3067⟩⟩,⟨⟨Z602,Z4596,Z7670,Z602⟩,⟨(R Z1436 u26 26),Z5298,(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u109 Z2322 109),Z6084,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3412,(R Z6845 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R Z7007 u94 94),(R u65 Z34 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z4878 u102 102),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1755,Z5470,Z1755,Z1755⟩,⟨(R u113 Z2602 113),Z6330,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3984,(R Z7320 u16 16),(R u65 Z231 65)⟩,⟨Z1124,Z5042,Z1124,Z1124⟩,⟨Z2043,Z5699,Z2043,Z2043⟩,⟨(R u56 Z2852 56),Z6514,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z391,(R Z4296 u84 84),Z7505,Z391⟩,⟨Z1267,(R Z5180 u78 78),Z1267,Z1267⟩,⟨(R u107 Z2228 107),(R Z5867 u127 127),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3150 109),(R Z6738 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z665 u78 78),Z4674,(R Z7772 u94 94),(R Z665 u78 78)⟩,⟨(R Z1515 u94 94),(R (R Z5328 u84 84) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6132 u92 92),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3462,(R Z6892 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3721,Z7087,(R u65 Z67 65)⟩,⟨Z1002,(R Z4918 u78 78),Z1002,Z1002⟩,⟨Z1841,Z5496,Z1841,Z1841⟩,⟨(R Z2675 u120 120),Z6382,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z276,(R Z4052 u78 78),(R (R Z7363 u16 16) u94 94),Z276⟩,⟨Z1151,(R (R Z5079 u78 78) u84 84),Z1151,Z1151⟩,⟨Z2060,(R Z5742 u127 127),Z2060,Z2060⟩,⟨Z2942,(R Z6560 u92 92),Z2942,Z2942⟩⟩,⟨⟨Z455,(R Z4410 u87 87),Z7572,Z455⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),Z5211,(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u43 Z2245 43),(R Z5990 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3271 64),(R Z6775 u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z772,(R Z4753 u78 78),Z772,Z772⟩,⟨Z1578,(R Z5375 u84 84),Z1578,Z1578⟩,⟨(R Z2486 u128 128),Z6188,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3517,(R Z6925 u16 16),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R Z7175 u16 16),(R u65 Z126 65)⟩,⟨Z1068,Z4954,Z1068,Z1068⟩,⟨Z1881,(R Z5544 u87 87),Z1881,Z1881⟩,⟨(R u113 Z2725 113),Z6422,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z333,(R (R Z4128 u78 78) u84 84),Z7405,Z333⟩,⟨Z1167,(R Z5099 u78 78),Z1167,Z1167⟩,⟨(R (R Z2099 u102 102) u120 120),(R Z5778 u127 127),(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨(R u126 Z2989 126),Z6608,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4532,(R Z7603 u94 94),(R u107 Z545 107)⟩,⟨(R Z1407 u92 92),(R Z5257 u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2278 107),Z6034,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3351,Z6811,Z3351,Z3351⟩⟩,⟨⟨(R Z825 u78 78),(R Z4792 u84 84),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1601,(R Z5405 u84 84),Z1601,Z1601⟩,⟨(R u113 Z2512 113),(R Z6234 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3560,Z6947,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R Z6983 u94 94),(R u65 Z20 65)⟩,⟨(R Z932 u84 84),(R Z4851 u102 102),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1672 u92 92) u94 94),Z5451,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u113 Z2551 113),Z6300,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z189,Z3866,(R (R Z7297 u16 16) u92 92),Z189⟩,⟨Z1106,Z5018,Z1106,Z1106⟩,⟨Z1964,(R (R Z5585 u87 87) u127 127),Z1964,Z1964⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),Z6476,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z379 u16 16),Z4220,(R Z7455 u94 94),(R Z379 u16 16)⟩,⟨Z1218,(R Z5154 u78 78),Z1218,Z1218⟩,⟨Z2206,(R Z5825 u102 102),Z2206,Z2206⟩,⟨Z3092,Z6714,Z3092,Z3092⟩⟩,⟨⟨(R Z615 u92 92),(R Z4620 u127 127),Z7680,(R Z615 u92 92)⟩,⟨Z1468,(R Z5306 u127 127),Z1468,Z1468⟩,⟨(R u109 Z2326 109),Z6102,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3432,(R Z6851 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,Z7012,(R u1 Z39 1)⟩,⟨Z990,Z4886,Z990,Z990⟩,⟨(R Z1779 u102 102),Z5478,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2613 113),Z6340,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4004,(R Z7325 u16 16),(R u65 Z239 65)⟩,⟨Z1131,(R Z5050 u127 127),Z1131,Z1131⟩,⟨Z2048,Z5714,Z2048,Z2048⟩,⟨(R u56 Z2856 56),Z6524,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z396,Z4349,(R (R Z7522 u92 92) u94 94),Z396⟩,⟨(R Z1279 u26 26),(R (R Z5191 u78 78) u127 127),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2233 107),Z5960,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u126 Z3205 126) u128 128),Z6751,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4692 u127 127),(R Z7782 u94 94),(R Z693 u16 16)⟩,⟨Z1527,(R (R Z5335 u84 84) u87 87),Z1527,Z1527⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6140,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3467,Z6905,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,Z7112,(R u65 Z71 65)⟩,⟨Z1006,Z4931,Z1006,Z1006⟩,⟨Z1858,(R Z5507 u127 127),Z1858,Z1858⟩,⟨(R (R Z2680 u84 84) u120 120),Z6390,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4068 u87 87),(R (R Z7367 u16 16) u94 94),(R (R Z297 u78 78) u102 102)⟩,⟨Z1155,(R (R Z5083 u78 78) u84 84),Z1155,Z1155⟩,⟨Z2064,Z5756,Z2064,Z2064⟩,⟨(R Z2970 u26 26),(R Z6574 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z484 u26 26),Z4476,Z7576,(R Z484 u26 26)⟩,⟨Z1360,Z5217,Z1360,Z1360⟩,⟨(R u43 Z2250 43),Z5998,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z6788,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨Z776,(R Z4763 u78 78),Z776,Z776⟩,⟨Z1582,(R (R Z5382 u84 84) u102 102),Z1582,Z1582⟩,⟨(R u49 Z2494 49),(R Z6198 u94 94),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3524,(R Z6929 u16 16),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3823,(R Z7184 u16 16),Z141⟩,⟨(R Z1089 u87 87),Z4959,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1885,(R Z5554 u87 87),Z1885,Z1885⟩,⟨(R u56 Z2750 56),Z6434,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4148 u78 78),(R Z7414 u94 94),(R Z349 u87 87)⟩,⟨Z1173,(R (R (R Z5107 u78 78) u87 87) u102 102),Z1173,Z1173⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5789 u102 102),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u43 Z3005 43),Z6618,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4552 u127 127),Z7623,(R u107 Z557 107)⟩,⟨(R Z1411 u92 92),Z5265,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2301 45),Z6048,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3372,Z6816,Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4799 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1621 u127 127),(R (R Z5416 u84 84) u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2517 113),(R Z6242 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3582,(R Z6961 u92 92),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R Z6997 u92 92),(R u65 Z24 65)⟩,⟨Z954,Z4865,Z954,Z954⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5459,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6310 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3881,(R Z7303 u16 16),(R Z193 u84 84)⟩,⟨Z1110,(R Z5028 u127 127),Z1110,Z1110⟩,⟨Z1969,(R Z5671 u127 127),Z1969,Z1969⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6488,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z383,Z4232,Z7464,Z383⟩,⟨Z1241,(R (R Z5164 u78 78) u127 127),Z1241,Z1241⟩,⟨(R u43 Z2214 43),(R (R Z5836 u102 102) u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3102 u92 92),Z6718,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4632 u102 102),Z7725,(R u45 Z622 45)⟩,⟨Z1473,(R Z5316 u84 84),Z1473,Z1473⟩,⟨(R u45 Z2330 45),Z6112,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3439,Z6863,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3688,Z7027,(R u1 Z43 1)⟩,⟨Z994,Z4895,Z994,Z994⟩,⟨Z1784,(R Z5483 u102 102),Z1784,Z1784⟩,⟨Z2626,Z6358,Z2626,Z2626⟩⟩,⟨⟨Z258,(R Z4020 u102 102),(R Z7330 u16 16),Z258⟩,⟨Z1140,(R Z5068 u78 78),Z1140,Z1140⟩,⟨(R u56 Z2052 56),(R Z5724 u127 127),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z6540 u92 92),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z402,(R Z4366 u127 127),(R Z7533 u94 94),Z402⟩,⟨(R u90 Z1286 90),(R Z5197 u84 84),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2237 107),Z5972,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R Z6764 u16 16),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨Z724,(R Z4708 u127 127),(R Z7788 u94 94),Z724⟩,⟨(R (R Z1542 u26 26) u62 62),(R Z5358 u84 84),(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6156,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3493,Z6911,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R Z7137 u94 94),(R u1 Z92 1)⟩,⟨Z1014,(R Z4941 u84 84),Z1014,Z1014⟩,⟨Z1866,(R Z5529 u87 87),Z1866,Z1866⟩,⟨(R u49 Z2694 49),Z6404,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z308,(R Z4092 u102 102),(R Z7385 u16 16),Z308⟩,⟨Z1159,(R Z5090 u78 78),Z1159,Z1159⟩,⟨(R u56 Z2068 56),(R Z5763 u102 102),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u90 Z2976 90),(R Z6582 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u90 Z499 90),Z4496,(R Z7592 u92 92),(R u90 Z499 90)⟩,⟨Z1383,(R Z5224 u87 87),Z1383,Z1383⟩,⟨(R u107 Z2270 107),Z6008,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3317,(R Z6797 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z811,Z4769,Z811,Z811⟩,⟨Z1586,(R (R Z5390 u84 84) u102 102),Z1586,Z1586⟩,⟨(R u49 Z2503 49),Z6210,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3540,Z6934,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z160,Z3831,(R Z7217 u92 92),Z160⟩,⟨(R Z1094 u87 87),(R Z4965 u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1889,(R (R Z5561 u87 87) u102 102),Z1889,Z1889⟩,⟨(R (R Z2783 u102 102) u120 120),Z6442,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z353,(R Z4164 u78 78),Z7420,Z353⟩,⟨Z1204,(R (R (R Z5114 u78 78) u87 87) u127 127),Z1204,Z1204⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5795 u102 102) u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3033 107),Z6640,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z579,Z4568,(R Z7650 u92 92),Z579⟩,⟨Z1421,(R Z5276 u127 127),Z1421,Z1421⟩,⟨(R u109 Z2313 109),Z6060,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3380,Z6824,Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4805 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1625,(R Z5422 u87 87),Z1625,Z1625⟩,⟨Z2522,(R (R Z6254 u16 16) u92 92),Z2522,Z2522⟩,⟨Z3598,Z6966,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3656,(R Z7003 u94 94),(R u65 Z29 65)⟩,⟨Z960,Z4871,Z960,Z960⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5465 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2575,Z6318,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z201 1),Z3885,(R Z7314 u16 16),(R u1 Z201 1)⟩,⟨Z1114,(R Z5033 u102 102),Z1114,Z1114⟩,⟨Z2018,Z5687,Z2018,Z2018⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z6500 u94 94),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z387,(R Z4252 u127 127),Z7481,Z387⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z5171 u78 78) u102 102) u127 127),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨(R u43 Z2224 43),(R Z5851 u127 127),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3121 45),(R Z6722 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u109 Z659 109),Z4652,(R (R Z7738 u92 92) u94 94),(R u109 Z659 109)⟩,⟨Z1506,(R Z5320 u84 84),Z1506,Z1506⟩,⟨(R u45 Z2336 45),Z6120,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3455,Z6871,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,(R Z7062 u16 16),(R u65 Z63 65)⟩,⟨Z998,(R Z4906 u78 78),Z998,Z998⟩,⟨(R u107 Z1818 107),Z5489,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 Z2647 56),(R Z6368 u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z267,Z4032,(R (R Z7354 u16 16) u92 92),Z267⟩,⟨(R Z1146 u94 94),(R (R (R Z5074 u78 78) u84 84) u87 87),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2056,Z5732,Z2056,Z2056⟩,⟨(R u49 Z2902 49),(R Z6552 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z429,(R Z4384 u87 87),Z7549,Z429⟩,⟨(R u90 Z1341 90),(R Z5205 u84 84),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2241 107),Z5980,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3220 64),(R (R Z6769 u16 16) u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4736,Z7821,(R Z749 u16 16)⟩,⟨Z1574,(R Z5368 u84 84),Z1574,Z1574⟩,⟨(R Z2482 u128 128),Z6176,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3500,(R Z6918 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R Z7142 u94 94),(R u65 Z116 65)⟩,⟨Z1063,(R Z4947 u84 84),Z1063,Z1063⟩,⟨Z1876,(R Z5536 u87 87),Z1876,Z1876⟩,⟨(R u113 Z2714 113),(R Z6414 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z321,Z4112,(R Z7392 u16 16),Z321⟩,⟨Z1163,(R (R Z5094 u78 78) u102 102),Z1163,Z1163⟩,⟨Z2084,Z5771,Z2084,Z2084⟩,⟨(R u126 Z2984 126),(R Z6590 u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u43 Z519 43),Z4516,(R Z7599 u94 94),(R u43 Z519 43)⟩,⟨Z1398,(R Z5232 u87 87),Z1398,Z1398⟩,⟨(R u107 Z2274 107),Z6016,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3322,Z6807,Z3322,Z3322⟩⟩,⟨⟨Z821,(R Z4783 u127 127),Z821,Z821⟩,⟨Z1590,(R Z5398 u84 84),Z1590,Z1590⟩,⟨(R u113 Z2508 113),Z6218,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3550,Z6940,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z164,Z3847,Z7225,Z164⟩,⟨Z1098,(R (R Z4978 u87 87) u127 127),Z1098,Z1098⟩,⟨Z1913,(R Z5567 u87 87),Z1913,Z1913⟩,⟨(R u56 Z2794 56),(R Z6456 u92 92),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z363,(R Z4172 u78 78),Z7429,Z363⟩,⟨(R u56 Z1208 56),(R Z5135 u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2177,(R Z5806 u127 127),Z2177,Z2177⟩,⟨(R Z3047 u127 127),Z6664,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z589,Z4580,(R Z7655 u94 94),Z589⟩,⟨Z1432,(R Z5287 u102 102),Z1432,Z1432⟩,⟨(R u109 Z2317 109),Z6070,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3394,(R Z6840 u92 92),Z3394,Z3394⟩⟩,⟨⟨Z883,(R Z4812 u127 127),Z883,Z883⟩,⟨Z1630,(R Z5428 u87 87),Z1630,Z1630⟩,⟨(R u49 Z2527 49),(R Z6276 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3603,(R Z6972 u92 92),Z3603,Z3603⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30301 ok30301)
