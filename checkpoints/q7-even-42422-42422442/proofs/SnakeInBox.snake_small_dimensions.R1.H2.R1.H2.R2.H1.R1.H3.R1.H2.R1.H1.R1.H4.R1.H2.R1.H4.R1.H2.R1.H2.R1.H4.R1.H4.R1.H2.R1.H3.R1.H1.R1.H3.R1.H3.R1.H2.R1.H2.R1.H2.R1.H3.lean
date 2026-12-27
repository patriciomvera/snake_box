import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s39707 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1720444884563640414) (lf 140753327775852) (lf 57349)) (node (lf 2080595979) (lf 900827138461597726) (lf 1153055656971763762) (lf 2080595979)) (node (lf 1126002723126591642) (lf 954875276826345500) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956932425629850) (lf 8265060184905422045248) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 40134926082057) (lf 3490079) (lf 9003083039456151584776) (lf 40134926082057)) (node (lf 12282290311) (lf 810727101253779472) (lf 12282290311) (lf 12282290311)) (node (lf 8412670170696942895236) (lf 8265060166213724373022) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 950360685840629772) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731956875) (lf 3408207) (lf 6789140490831622602772) (lf 9731956875)) (node (lf 11476983951) (lf 954846689523630104) (lf 11476983951) (lf 11476983951)) (node (lf 130306960629957) (lf 1080962878159061044) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194637) (lf 122607358967856) (lf 7584194637) (lf 7584194637))) (node (node (lf 83418980840616371656237060) (lf 3506557) (lf 1099005863165591656) (lf 83418980840616371656237060)) (node (lf 101716973625493) (lf 11543052316) (lf 101716973625493) (lf 101716973625493)) (node (lf 729111) (lf 9371810779537410097204) (lf 729111) (lf 729111)) (node (lf 8255332403) (lf 1071979318270083114) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 1335435) (lf 3162371) (lf 1152999579059339272) (lf 1335435)) (node (lf 1288081172555022350) (lf 107214867365946) (lf 1153052362060709992) (lf 1288081172555022350)) (node (lf 12953510047) (lf 819741997224230942) (lf 12953510047) (lf 12953510047)) (node (lf 1826911) (lf 8265096220299510841420) (lf 1826911) (lf 1826911))) (node (node (lf 900803498022609028) (lf 3244331) (lf 6494001588452941152268) (lf 900803498022609028)) (node (lf 57727649128485) (lf 9371657637358869921808) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 900818886352863272) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 122606285078542) (lf 1892455) (lf 1892455))) (node (node (lf 1224988445433233416) (lf 3440987) (lf 765702107344224292) (lf 1224988445433233416)) (node (lf 1369155863667154984) (lf 819749700382408728) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 15101190345) (lf 1080966176693944378) (lf 15101190345) (lf 15101190345)) (node (lf 69826572574823) (lf 17181696160) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2080579607) (lf 878304191582781456) (lf 9002812838871671652388) (lf 2080579607)) (node (lf 11437512781245968597014) (lf 109962706092060) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1728663) (lf 7822257256844736544822) (lf 1728663) (lf 1728663)) (node (lf 134706416615636) (lf 1071979318672736304) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 9463472261) (lf 3195149) (lf 6125057697579801018376) (lf 9463472261)) (node (lf 1008911880453079192) (lf 1144021519950659638) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1581121) (lf 954857689606422558) (lf 1581121) (lf 1581121)) (node (lf 15101304993) (lf 1004393985495842824) (lf 15101304993) (lf 15101304993))) (node (node (lf 7453250302387237781643) (lf 3424567) (lf 738678309348737038) (lf 7453250302387237781643)) (node (lf 12550774955) (lf 954857688666898448) (lf 12550774955) (lf 12550774955)) (node (lf 119310502109321) (lf 954865381221548072) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129454227497) (lf 1098994317085540366) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10805715085) (lf 3342697) (lf 1098969579281874982) (lf 10805715085)) (node (lf 92487031319406406334308386) (lf 7084369463003828371480) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1080987069697327304) (lf 1008918478260535372) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 16040911055) (lf 950352991003951142) (lf 16040911055) (lf 16040911055))) (node (node (lf 31337759301641) (lf 2684641308) (lf 9002812839971183280166) (lf 31337759301641)) (node (lf 35737953558553) (lf 1144013269854748700) (lf 35737953558553) (lf 35737953558553)) (node (lf 729161) (lf 9371954895824997842998) (lf 729161) (lf 729161)) (node (lf 1144050111280365750) (lf 950367285863284792) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 4764852231) (lf 3293461) (lf 8707655911099364409352) (lf 4764852231)) (node (lf 88255274414891845003001860) (lf 927847081589604387) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 8855256897381701435422) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 1098994316682887176) (lf 1876131) (lf 1876131))) (node (node (lf 918813498284261508) (lf 3260741) (lf 8781532962685419290638) (lf 918813498284261508)) (node (lf 1062946280693907620) (lf 8265006115321614434320) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 51132458639373) (lf 1080976068271767592) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449960523) (lf 1004410478975811604) (lf 7449960523) (lf 7449960523))) (node (node (lf 7748434236364146507923) (lf 3539313) (lf 828760198708920370) (lf 7748434236364146507923)) (node (lf 3557187605) (lf 9371864807339775852568) (lf 3557187605) (lf 3557187605)) (node (lf 51132995510293) (lf 8855256909476329340980) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175194345) (lf 1098994318696153126) (lf 16175194345) (lf 16175194345))) (node (node (lf 101715094446217) (lf 105557613084700) (lf 8560118009296671146032) (lf 101715094446217)) (node (lf 101717107974297) (lf 1080966172666970140) (lf 101717107974297) (lf 101717107974297)) (node (lf 614427) (lf 8855364999165921312826) (lf 614427) (lf 614427)) (node (lf 8523833451) (lf 1098994320709419076) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 155655) (lf 140204578889967) (lf 140753864646772) (lf 155655)) (node (lf 12550660251) (lf 98966985670696) (lf 9003056044246666379320) (lf 12550660251)) (node (lf 3959857181) (lf 954876376337989660) (lf 3959857181) (lf 3959857181)) (node (lf 794717) (lf 8265069192104676802624) (lf 794717) (lf 794717))) (node (node (lf 79791760605869319544422404) (lf 3227941) (lf 1152999579327774732) (lf 79791760605869319544422404)) (node (lf 26940786663461) (lf 900799095143366672) (lf 26940786663461) (lf 26940786663461)) (node (lf 6912860231) (lf 100067101294632) (lf 6912860231) (lf 6912860231)) (node (lf 7852564517) (lf 1044951121422778380) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671480971) (lf 3539279) (lf 9002758786880050085908) (lf 10671480971)) (node (lf 16040419471) (lf 711652306692849688) (lf 16040419471) (lf 16040419471)) (node (lf 61028197556295) (lf 900819992575541302) (lf 61028197556295) (lf 61028197556295)) (node (lf 130307900154029) (lf 122607895838776) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516071190661) (lf 3441023) (lf 1099009161700474990) (lf 99516071190661)) (node (lf 828761849185206420) (lf 105557411561500) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 778311) (lf 7600977391653600460852) (lf 778311) (lf 778311)) (node (lf 16577880243) (lf 140752455024682) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 7158066364012550996100) (lf 3260675) (lf 738678308946083848) (lf 7158066364012550996100)) (node (lf 88521357598865) (lf 878304193998700596) (lf 1153055660998295662) (lf 88521357598865)) (node (lf 17114341535) (lf 927828389891735582) (lf 17114341535) (lf 17114341535)) (node (lf 778271) (lf 116010422886450) (lf 778271) (lf 778271))) (node (node (lf 2885787659) (lf 3178801) (lf 1153018271025725452) (lf 2885787659)) (node (lf 31339370061833) (lf 864770297587630096) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754527523827993837576) (lf 1080962874132037672) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449927719) (lf 950352989393338382) (lf 7449927719) (lf 7449927719))) (node (node (lf 1225005488064790536) (lf 3375457) (lf 1044925284241702948) (lf 1225005488064790536)) (node (lf 11879686289) (lf 918828892184739864) (lf 11879686289) (lf 11879686289)) (node (lf 15101190289) (lf 927847087897952320) (lf 15101190289) (lf 15101190289)) (node (lf 69826438291535) (lf 950356289404665892) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10268893331) (lf 954870333050617872) (lf 9002839860469435924516) (lf 10268893331)) (node (lf 135802102669491) (lf 123156845821980) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023623) (lf 7379562420672666271798) (lf 2023623) (lf 2023623)) (node (lf 1103514964915290292) (lf 140751649767472) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10000375941) (lf 3326221) (lf 8781388844198808289288) (lf 10000375941)) (node (lf 303139) (lf 878307492936286266) (lf 303139) (lf 303139)) (node (lf 12953526433) (lf 6715425577628246376478) (lf 12953526433) (lf 12953526433)) (node (lf 9445746397716005191840) (lf 1004399483054063624) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 9887580933094851559428) (lf 3178813) (lf 828750301896310798) (lf 9887580933094851559428)) (node (lf 129205167038635) (lf 7084360451406527102992) (lf 129205167038635) (lf 129205167038635)) (node (lf 15638012041) (lf 900825483422728232) (lf 15638012041) (lf 15638012041)) (node (lf 7047028777) (lf 122606285127700) (lf 7047028777) (lf 7047028777))) (node (node (lf 11879456905) (lf 3309933) (lf 828755800662409258) (lf 11879456905)) (node (lf 100617462112403) (lf 8264979098121896673304) (lf 100617462112403) (lf 100617462112403)) (node (lf 1080987069697294480) (lf 1144027566593523790) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 62129856946281) (lf 950357389050527782) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573028832560988180) (lf 98966985670684) (lf 8781695105466144456742) (lf 10330573028832560988180)) (node (lf 3825655833) (lf 918834384642424860) (lf 3825655833) (lf 3825655833)) (node (lf 14564368585) (lf 7822284280641524072506) (lf 14564368585) (lf 14564368585)) (node (lf 1693418338862825560) (lf 1062965522885083192) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 13355786375) (lf 3424537) (lf 8560117987306438590472) (lf 13355786375)) (node (lf 125905692565637) (lf 1080971125838446656) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336097181701) (lf 7822257243650597011486) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892515) (lf 1004380791624548364) (lf 1892515) (lf 1892515))) (node (node (lf 918828891648401540) (lf 3408201) (lf 1153051256509267982) (lf 918828891648401540)) (node (lf 1062946280693858444) (lf 9371864802941729341456) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12249124496039062568972) (lf 1080980466318344232) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906726091) (lf 1062972117538930708) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190509587) (lf 3408249) (lf 140749435043890) (lf 46731190509587)) (node (lf 3825639445) (lf 94568603435036) (lf 3825639445) (lf 3825639445)) (node (lf 102762974726248130400632852) (lf 7527109350565335220276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856689) (lf 950356289807319082) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 119309428072601) (lf 113254932439068) (lf 8560172052492199690288) (lf 119309428072601)) (node (lf 105565532897460) (lf 927847081589604380) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810643) (lf 9371900854828492554298) (lf 1810643) (lf 1810643)) (node (lf 17114816699) (lf 1062977062656868435) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1138821) (lf 141304358772929) (lf 6493884492663606050824) (lf 1138821)) (node (lf 1946378261) (lf 109964249595944) (lf 1153051259327840312) (lf 1946378261)) (node (lf 532509) (lf 1008922871206674460) (lf 532509) (lf 532509)) (node (lf 6241820701) (lf 8855392024062220468288) (lf 6241820701) (lf 6241820701))) (node (node (lf 84122371432581) (lf 3162407) (lf 792721504743063564) (lf 84122371432581)) (node (lf 31339370061863) (lf 1008885487810871312) (lf 31339370061863) (lf 31339370061863)) (node (lf 13490512007) (lf 112161729380392) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 1071972719187050508) (lf 15638241477) (lf 15638241477))) (node (node (lf 13892706439) (lf 3473749) (lf 1153019371074240532) (lf 13892706439)) (node (lf 1958031) (lf 94568200863768) (lf 1958031) (lf 1958031)) (node (lf 12322920488879339945998) (lf 1008906383632629814) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1080994218402152652) (lf 127558315409512) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 810731505810817156) (lf 878285499884830736) (lf 6789149506826970382372) (lf 810731505810817156)) (node (lf 1098979476296204436) (lf 116553870016540) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103367511432038938879508502) (lf 8855392017465150701620) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 958565) (lf 1004403883784994864) (lf 958565) (lf 958565)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 801728703729385480) (lf 2483101701)) (node (lf 123705863954577) (lf 918833285130780707) (lf 123705863954577) (lf 123705863954577)) (node (lf 1532063) (lf 1144001175226744862) (lf 1532063) (lf 1532063)) (node (lf 1826975) (lf 1004380791356112904) (lf 1826975) (lf 1826975))) (node (node (lf 9597722763) (lf 3326257) (lf 8560172032700990390284) (lf 9597722763)) (node (lf 89464347826474012186542088) (lf 1143993478645350416) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 128106595147973) (lf 918834384642424872) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 950360685974847502) (lf 15638257863) (lf 15638257863))) (node (node (lf 88520417992841) (lf 3490145) (lf 140748495519780) (lf 88520417992841)) (node (lf 106114751766673) (lf 1080958478770372632) (lf 106114751766673) (lf 106114751766673)) (node (lf 13758963857) (lf 1144019870012129344) (lf 13758963857) (lf 13758963857)) (node (lf 16175194347) (lf 1004403882979688484) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671546515) (lf 878304192119652376) (lf 8781695104366632828964) (lf 10671546515)) (node (lf 101717107859607) (lf 837768490630152220) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 8265006136212335362102) (lf 1777753) (lf 1777753)) (node (lf 1040503) (lf 950367285460631602) (lf 1040503) (lf 1040503)))) (node (node (node (lf 13221666949) (lf 3408145) (lf 8560036922513145774088) (lf 13221666949)) (node (lf 1351843) (lf 954865381221548067) (lf 1351843) (lf 1351843)) (node (lf 141300197695665) (lf 7600869293167915466782) (lf 141300197695665) (lf 141300197695665)) (node (lf 876647) (lf 1004403881100640264) (lf 876647) (lf 876647))) (node (node (lf 9887797112474035109892) (lf 3375425) (lf 1098966279539032078) (lf 9887797112474035109892)) (node (lf 95119232770189) (lf 7084387473004291375120) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214411) (lf 1008911876090232872) (lf 13893214411) (lf 13893214411)) (node (lf 131957033582820) (lf 950352989795991572) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1812111379) (lf 3285391) (lf 801737501433020464) (lf 1812111379)) (node (lf 8929061901273753084066) (lf 7527136356769936703512) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 942163) (lf 1144037462198173792) (lf 942163) (lf 942163)) (node (lf 1657386792662171752) (lf 950367284655325222) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 88520954929301) (lf 100060054863900) (lf 1153018273038991402) (lf 88520954929301)) (node (lf 3825639465) (lf 1080963973643681820) (lf 3825639465) (lf 3825639465)) (node (lf 14564270233) (lf 7822320309438543102010) (lf 14564270233) (lf 14564270233)) (node (lf 1693418338057388088) (lf 1098994319904112696) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 11208417415) (lf 3375389) (lf 1153022668803866632) (lf 11208417415)) (node (lf 1026919682161262724) (lf 1080973874818842696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115941660810297348) (lf 7379562407478526738462) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 122606285062156) (lf 1990851) (lf 1990851))) (node (node (lf 43431850270727) (lf 3539273) (lf 792721505279934484) (lf 43431850270727)) (node (lf 16040468651) (lf 94568200765464) (lf 16040468651) (lf 16040468651)) (node (lf 13758980293) (lf 1144046255204073512) (lf 13758980293) (lf 13758980293)) (node (lf 16040943787) (lf 140752454844436) (lf 16040943787) (lf 16040943787))) (node (node (lf 46730922074117) (lf 3506553) (lf 1071957877122252856) (lf 46730922074117)) (node (lf 7852171301) (lf 864777994168942620) (lf 7852171301) (lf 7852171301)) (node (lf 9003002018649834406084) (lf 8855274923874838855732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248952553) (lf 1004403883382341674) (lf 17248952553) (lf 17248952553))) (node (node (lf 7969822190145161576596) (lf 123156241842204) (lf 9003056039848619868208) (lf 7969822190145161576596)) (node (lf 105565532881048) (lf 1144019866924613660) (lf 105565532881048) (lf 105565532881048)) (node (lf 1827019) (lf 7527172407557188288576) (lf 1827019) (lf 1827019)) (node (lf 1007725) (lf 1071984269629177960) (lf 1007725) (lf 1007725))))) (node (node (node (node (lf 1138823) (lf 141304291655872) (lf 720654014831771656) (lf 1138823)) (node (lf 1302559) (lf 123156241842216) (lf 1153051260133146692) (lf 1302559)) (node (lf 1581243) (lf 1144037459110920220) (lf 1581243) (lf 1581243)) (node (lf 15101305045) (lf 9372026958916594040896) (lf 15101305045) (lf 15101305045))) (node (node (lf 7379382255801213173892) (lf 3424553) (lf 1044923083876270092) (lf 7379382255801213173892)) (node (lf 57728185999399) (lf 774706006990241808) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486430125394151096454) (lf 139649520484392) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676901) (lf 140751649472524) (lf 15906676901) (lf 15906676901))) (node (node (lf 9346855575561) (lf 3424599) (lf 1153049057888632852) (lf 9346855575561)) (node (lf 62126769446953) (lf 864774695634141208) (lf 62126769446953) (lf 62126769446953)) (node (lf 13893214409) (lf 900822191598796858) (lf 13893214409) (lf 13893214409)) (node (lf 1080994217999302828) (lf 130856850292846) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 954862087049461892) (lf 878288798419763216) (lf 6789194542823244169252) (lf 954862087049461892)) (node (lf 11437233557518980268054) (lf 98967589650460) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 2023641) (lf 9372026952319524274228) (lf 2023641) (lf 2023641)) (node (lf 7852564565) (lf 1044951123838697520) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 4630618117) (lf 3227913) (lf 1062937482117349384) (lf 4630618117)) (node (lf 123708011454617) (lf 878304194132918326) (lf 123708011454617) (lf 123708011454617)) (node (lf 2089143) (lf 864785697058848798) (lf 2089143) (lf 2089143)) (node (lf 1585320401457348696) (lf 122606285029384) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10403045515) (lf 3277107) (lf 9003056020057410568204) (lf 10403045515)) (node (lf 1342130966965346338) (lf 864785696119324688) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 14564270277) (lf 864793387331960872) (lf 14564270277) (lf 14564270277)) (node (lf 16577781927) (lf 1044957718626762766) (lf 16577781927) (lf 16577781927))) (node (node (lf 88520417976457) (lf 3228003) (lf 828753601639153702) (lf 88520417976457)) (node (lf 1080969475564863632) (lf 7527082313574408159256) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16175079625) (lf 1080973873275338824) (lf 16175079625) (lf 16175079625)) (node (lf 17114734831) (lf 1062965521542905892) (lf 17114734831) (lf 17114734831))) (node (node (lf 12282159239) (lf 927848735823216664) (lf 1153055656032239652) (lf 12282159239)) (node (lf 1515577) (lf 927840484519739420) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 8265060179407863906358) (lf 5973385241) (lf 5973385241)) (node (lf 17114783987) (lf 1062965522482430002) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1006706695) (lf 3522833) (lf 6789167505832317108232) (lf 1006706695)) (node (lf 1351717) (lf 1080971125435793466) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 7084369466302363254814) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1062965519663857672) (lf 1892581) (lf 1892581))) (node (node (lf 95117487743109) (lf 3522881) (lf 1153018271159943182) (lf 95117487743109)) (node (lf 130304007577765) (lf 8855274904083629555728) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634004080183119200394) (lf 927851479636181032) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957033566408) (lf 950357387842568212) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 10403094675) (lf 3441009) (lf 1062946279820984368) (lf 10403094675)) (node (lf 1482805) (lf 8855301930079440338968) (lf 1482805) (lf 1482805)) (node (lf 1990867) (lf 7527091336166825705524) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 1062965521677123622) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715631349911) (lf 102259078152220) (lf 1153051258388316202) (lf 101715631349911)) (node (lf 4362543129) (lf 918836583665713180) (lf 4362543129) (lf 4362543129)) (node (lf 680011) (lf 8265060181606887161914) (lf 680011) (lf 680011)) (node (lf 1007731) (lf 1044951125180874820) (lf 1007731) (lf 1007731)))) (node (node (node (lf 40134925950981) (lf 3359007) (lf 8781695088973470040072) (lf 40134925950981)) (node (lf 10847144912192706764834) (lf 6862873421732043227152) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 117111747289221) (lf 8265006123018195828766) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 1004396184787566604) (lf 1876069) (lf 1876069))) (node (node (lf 9961376916589078724614) (lf 3457357) (lf 1044923084413141012) (lf 9961376916589078724614)) (node (lf 1450127) (lf 864774695634042904) (lf 1450127) (lf 1450127)) (node (lf 15906480325) (lf 918833291573428276) (lf 15906480325) (lf 15906480325)) (node (lf 7584194667) (lf 122606687879206) (lf 7584194667) (lf 7584194667))) (node (node (lf 83417800140907063963435012) (lf 3375485) (lf 1098986071956291652) (lf 83417800140907063963435012)) (node (lf 134702591025331) (lf 954849988058529820) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002017000365523092) (lf 7600923348458071916596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818464107210014896) (lf 1044957720505810986) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1269787) (lf 107212987236382) (lf 1153055656837546032) (lf 1269787)) (node (lf 8254873643) (lf 1008916274136809500) (lf 8254873643) (lf 8254873643)) (node (lf 2056403) (lf 8855337980866691924032) (lf 2056403) (lf 2056403)) (node (lf 2089087) (lf 140753059438696) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 90117) (lf 14093884496544902529118) (lf 1099009165123027054) (lf 90117)) (node (lf 3959676955) (lf 918841536971112478) (lf 1153029269094957112) (lf 3959676955)) (node (lf 4362559541) (lf 1008918473160097820) (lf 4362559541) (lf 4362559541)) (node (lf 1810525) (lf 8855355995265201438784) (lf 1810525) (lf 1810525))) (node (node (lf 79790579942186610048679940) (lf 3522847) (lf 1153055654153191432) (lf 79790579942186610048679940)) (node (lf 15503646887) (lf 819734300642738192) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172895966150788) (lf 8855355976573503766558) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 1004403881369075724) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731956871) (lf 3440975) (lf 8560027921910960783380) (lf 9731956871)) (node (lf 16040419495) (lf 1008889885857382424) (lf 16040419495) (lf 16040419495)) (node (lf 130305886822541) (lf 1144013272942362676) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693645) (lf 116010423418930) (lf 7315693645) (lf 7315693645))) (node (node (lf 99516071190675) (lf 3359103) (lf 140753058922600) (lf 99516071190675)) (node (lf 134702591025317) (lf 98959536488476) (lf 134702591025317) (lf 134702591025317)) (node (lf 680007) (lf 7527172400960118521908) (lf 680007) (lf 680007)) (node (lf 111830139851395719213236274) (lf 1098994318964588586) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1597579) (lf 3187075) (lf 720657313366704136) (lf 1597579)) (node (lf 10805829775) (lf 107215270019136) (lf 1153055660595642472) (lf 10805829775)) (node (lf 17114341559) (lf 837756396002148382) (lf 17114341559) (lf 17114341559)) (node (lf 794719) (lf 9371900864724097204300) (lf 794719) (lf 794719))) (node (node (lf 1138699) (lf 3260715) (lf 8560036924712169029644) (lf 1138699)) (node (lf 31338833158153) (lf 94567663992848) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101532535098123534404) (lf 927840484519739432) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7449944167) (lf 950349690858405902) (lf 7449944167) (lf 7449944167))) (node (node (lf 10035244958226898321416) (lf 3473755) (lf 792723705108496420) (lf 10035244958226898321416)) (node (lf 1369155862660448272) (lf 837764098891923480) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 16174932169) (lf 1144016571477246010) (lf 16174932169) (lf 16174932169)) (node (lf 62129856897103) (lf 950350791846445092) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3691192343) (lf 878307490117713936) (lf 1153019372147982372) (lf 3691192343)) (node (lf 12416639155) (lf 112161729380380) (lf 12416639155) (lf 12416639155)) (node (lf 1827015) (lf 8264979114614571089974) (lf 1827015) (lf 1827015)) (node (lf 134706416615604) (lf 1098994319367241776) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 10000343173) (lf 3244301) (lf 6493992579054663139336) (lf 10000343173)) (node (lf 1008911880453079184) (lf 864793387331960867) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4362543153) (lf 1008900885134966814) (lf 4362543153) (lf 4362543153)) (node (lf 141302345474209) (lf 950352988990685192) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 1155085) (lf 3506487) (lf 765699907113009166) (lf 1155085)) (node (lf 11611234443) (lf 1080958478233501712) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 1008908577555300392) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161865) (lf 140751649488910) (lf 7584161865) (lf 7584161865))) (node (node (lf 11879456909) (lf 3178861) (lf 140748629737510) (lf 11879456909)) (node (lf 92487031301390908245950482) (lf 7084387477402337886232) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1008919579920498832) (lf 1080976072298594380) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 17114718415) (lf 1004396186532397094) (lf 17114718415) (lf 17114718415))) (node (node (lf 31337759285257) (lf 4496621596) (lf 8560118003799113007142) (lf 31337759285257)) (node (lf 4362543159) (lf 837769590141796380) (lf 4362543159) (lf 4362543159)) (node (lf 5973286937) (lf 7379562422871689527354) (lf 5973286937) (lf 5973286937)) (node (lf 7986913385) (lf 1004410481391730744) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 9597689991) (lf 3326229) (lf 1153018270757289992) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 927848738507571264) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1613893) (lf 7084387480700872769566) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 1099000913752653832) (lf 1925351) (lf 1925351))) (node (node (lf 7527046280383705464964) (lf 3293509) (lf 1153029266276384782) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 8855301925681393827856) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 1144026463994478632) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 1044951121959649300) (lf 7449960491) (lf 7449960491))) (node (node (lf 1220629) (lf 3391859) (lf 1044932980823097394) (lf 1220629)) (node (lf 7852171315) (lf 8265096191712208519192) (lf 7852171315) (lf 7852171315)) (node (lf 64327135043605) (lf 9371765743541136310324) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248952559) (lf 1099000915765919782) (lf 17248952559) (lf 17248952559))) (node (node (lf 119309428007061) (lf 107215269134364) (lf 8707691961886615994416) (lf 119309428007061)) (node (lf 106115288719513) (lf 1144016568389681180) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007643) (lf 9371873833230728282170) (lf 1007643) (lf 1007643)) (node (lf 8523833403) (lf 1099000917779185732) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 155659) (lf 17114816759) (lf 140753864745076) (lf 155659)) (node (lf 12550627475) (lf 100066497314856) (lf 1153049060304551992) (lf 12550627475)) (node (lf 483381) (lf 1008919572671741980) (lf 483381) (lf 483381)) (node (lf 6510321693) (lf 8855365002464456196160) (lf 6510321693) (lf 6510321693))) (node (node (lf 84122371432583) (lf 3260709) (lf 720657313635139596) (lf 84122371432583)) (node (lf 31338833174565) (lf 918813493921284112) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302181895) (lf 102266124582952) (lf 5302181895) (lf 5302181895)) (node (lf 6778560549) (lf 1044957718492545036) (lf 6778560549) (lf 6778560549))) (node (node (lf 113810124955787) (lf 3375445) (lf 8560081965106489327636) (lf 113810124955787)) (node (lf 1368207) (lf 774706007527112728) (lf 1368207) (lf 1368207)) (node (lf 61028197523471) (lf 918834391085056054) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057823917) (lf 116011631378500) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108257235077) (lf 3473791) (lf 140753461575790) (lf 117108257235077)) (node (lf 1098979476296319140) (lf 109955994943516) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 974919) (lf 9371864822732938641460) (lf 974919) (lf 974919)) (node (lf 2007157) (lf 950357389721616432) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1089541) (lf 3285391) (lf 747685508200841224) (lf 1089541)) (node (lf 106113677910169) (lf 864790088797028387) (lf 106113677910169) (lf 106113677910169)) (node (lf 1532087) (lf 954849988058611742) (lf 1532087) (lf 1532087)) (node (lf 1843423) (lf 950336496316022792) (lf 1843423) (lf 1843423))) (node (node (lf 2885804043) (lf 3211569) (lf 8560090967907697573900) (lf 2885804043)) (node (lf 57728186064937) (lf 918813493921382416) (lf 57728186064937) (lf 57728186064937)) (node (lf 12101532535098123534344) (lf 1144013269854748712) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 6912794663) (lf 950356287928270862) (lf 6912794663) (lf 6912794663))) (node (node (lf 79724190736521) (lf 3408225) (lf 1062939682751217700) (lf 79724190736521)) (node (lf 16174686381) (lf 927836091439497240) (lf 16174686381) (lf 16174686381)) (node (lf 16174932113) (lf 954868685662224448) (lf 16174932113) (lf 16174932113)) (node (lf 13503584177088541573222) (lf 1004399484933111844) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10671562903) (lf 107212584484888) (lf 1153022670682914852) (lf 10671562903)) (node (lf 12416639143) (lf 131952938975260) (lf 12416639143) (lf 12416639143)) (node (lf 1630359) (lf 7527136373262611120182) (lf 1630359) (lf 1630359)) (node (lf 134705476960436) (lf 140752455073840) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 11074117765) (lf 3162383) (lf 1153011673687425032) (lf 11074117765)) (node (lf 319523) (lf 900827140340645946) (lf 319523) (lf 319523)) (node (lf 17248559289) (lf 6862999530218191224862) (lf 17248559289) (lf 17248559289)) (node (lf 843877) (lf 950357387037261832) (lf 843877) (lf 843877))) (node (node (lf 81000833945388945089052676) (lf 3244349) (lf 1044923084010487822) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 6863008529720864587792) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906121) (lf 918839882200645672) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807456308923179341512744) (lf 950349691261059092) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11879587985) (lf 3342701) (lf 1044928582776586282) (lf 11879587985)) (node (lf 102816485367955) (lf 8855274908481676066840) (lf 102816485367955) (lf 102816485367955)) (node (lf 1080987069563076752) (lf 1008922876307046484) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 62129856946225) (lf 1004400584578973734) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 84628054252196339615170568) (lf 107214463729692) (lf 1153049059096592422) (lf 84628054252196339615170568)) (node (lf 35737953542169) (lf 927841584031383580) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564368537) (lf 8265006138411358617658) (lf 14564368537) (lf 14564368537)) (node (lf 1693418338862825528) (lf 1062972119954849848) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 10134610055) (lf 3473689) (lf 8707691939896383438856) (lf 10134610055)) (node (lf 810742502000967812) (lf 1144021520621748288) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55531042054213) (lf 8264979101420431556638) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990891) (lf 950340894631034892) (lf 1990891) (lf 1990891))) (node (node (lf 1171471) (lf 3424585) (lf 1153055654555844622) (lf 1171471)) (node (lf 11879669927) (lf 8855446040869469945872) (lf 11879669927) (lf 11879669927)) (node (lf 12249124504285601153036) (lf 1144030862041055272) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906726059) (lf 1071972719723921428) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801122323) (lf 3424633) (lf 882806692772347960) (lf 46732801122323)) (node (lf 7852204085) (lf 810734797835190300) (lf 7852204085) (lf 7852204085)) (node (lf 134704738771141) (lf 7600896326860307644468) (lf 134704738771141) (lf 134704738771141)) (node (lf 17248952557) (lf 1004399485335765034) (lf 17248952557) (lf 17248952557))) (node (node (lf 119309428007049) (lf 113262784528412) (lf 8707746005082144538672) (lf 119309428007049)) (node (lf 864792845495992472) (lf 954868679756480540) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810635) (lf 8855446063959214129210) (lf 1810635) (lf 1810635)) (node (lf 16846315707) (lf 1062977069569114216) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1204357) (lf 141303419248833) (lf 6789032397843495747592) (lf 1204357)) (node (lf 1946378253) (lf 112161125400616) (lf 1153052358839484472) (lf 1946378253)) (node (lf 434205) (lf 1080980466318344220) (lf 434205) (lf 434205)) (node (lf 761933) (lf 9371900858127027437632) (lf 761933) (lf 761933))) (node (node (lf 110511187370117) (lf 3211559) (lf 801728703997820940) (lf 110511187370117)) (node (lf 26940786663433) (lf 1080943082922541072) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503843527) (lf 116559775957032) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 1071979316256817164) (lf 15638241445) (lf 15638241445))) (node (node (lf 13892837519) (lf 3490133) (lf 9002839851673342902292) (lf 13892837519)) (node (lf 1071953479747289230) (lf 810731499300388888) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 12322920488879339913230) (lf 1080963977670688822) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1080994218402152620) (lf 129756533358700) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 954846693886673028) (lf 89619861569552) (lf 8560036937906308562980) (lf 954846693886673028)) (node (lf 1499191) (lf 123151745089564) (lf 1499191) (lf 1499191)) (node (lf 1777875) (lf 9371900851529957670964) (lf 1777875) (lf 1777875)) (node (lf 958549) (lf 950367285326413872) (lf 958549) (lf 958549)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 828750301493657608) (lf 4630585349)) (node (lf 123708011454623) (lf 954862082686615587) (lf 123708011454623) (lf 123708011454623)) (node (lf 2089147) (lf 810742501530304542) (lf 2089147) (lf 2089147)) (node (lf 1843297) (lf 950340894362599432) (lf 1843297) (lf 1843297))) (node (node (lf 10403029131) (lf 3162419) (lf 1153029266142167052) (lf 10403029131)) (node (lf 89464347826477860678565896) (lf 810742500590780432) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 110514274869385) (lf 927841584031383592) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 1004403881503293454) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956873) (lf 3514795) (lf 765703206855852070) (lf 9731956873)) (node (lf 132504104607917) (lf 1144008873553674264) (lf 132504104607917) (lf 132504104607917)) (node (lf 16175079629) (lf 918844286689706056) (lf 16175079629) (lf 16175079629)) (node (lf 140203907735783) (lf 950367284521107492) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12282159251) (lf 878307490654584856) (lf 1153049058962374692) (lf 12282159251)) (node (lf 135802102669479) (lf 864790088797028380) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288981) (lf 8855301946572114755638) (lf 6510288981) (lf 6510288981)) (node (lf 974951) (lf 1004410480989077554) (lf 974951) (lf 974951)))) (node (node (node (lf 13221798021) (lf 3440913) (lf 8707610875103090622472) (lf 13221798021)) (node (lf 1368227) (lf 954870335869190202) (lf 1368227) (lf 1368227)) (node (lf 141300197695649) (lf 8264952079822667284510) (lf 141300197695649) (lf 141300197695649)) (node (lf 942183) (lf 950367282642059272) (lf 942183) (lf 942183))) (node (node (lf 9887797112474236461060) (lf 3440961) (lf 140748226936846) (lf 9887797112474236461060)) (node (lf 130303739125925) (lf 7379535378184181071888) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 1080969471201902632) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461640) (lf 1004396185324437524) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3422724115) (lf 3342703) (lf 828759099197292592) (lf 3422724115)) (node (lf 8929043885775664726162) (lf 7600923333064909127704) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 679955) (lf 1144046258291196016) (lf 679955) (lf 679955)) (node (lf 1657386792662171696) (lf 1004410480183771174) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 84122774184073) (lf 107214597963804) (lf 8560172049193664806954) (lf 84122774184073)) (node (lf 3825639449) (lf 1144014369366392860) (lf 3825639449) (lf 3825639449)) (node (lf 761931) (lf 8855337977568157040698) (lf 761931) (lf 761931)) (node (lf 1693417238545760312) (lf 1099000916973879352) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 13356032135) (lf 3391773) (lf 8560172030501967134728) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 954876383787122766) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 7527136360068471586846) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 950350790235832332) (lf 1990819) (lf 1990819))) (node (node (lf 43432789811215) (lf 3375437) (lf 801728704534691860) (lf 43432789811215)) (node (lf 1450151) (lf 810731499300290584) (lf 1450151) (lf 1450151)) (node (lf 13758980237) (lf 819754099771097140) (lf 13758980237) (lf 13758980237)) (node (lf 15772246187) (lf 116009483894820) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801155093) (lf 3539321) (lf 1098979474886524984) (lf 46732801155093)) (node (lf 7852171285) (lf 900806791724777500) (lf 7852171285) (lf 7852171285)) (node (lf 8117540287063797563540) (lf 9371783757939645825076) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419314353) (lf 950367284923760682) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7969822186296669536392) (lf 123158389325852) (lf 1153049059767681072) (lf 7969822186296669536392)) (node (lf 1531963) (lf 918844280247222300) (lf 1531963) (lf 1531963)) (node (lf 2056415) (lf 7600959383852160712768) (lf 2056415) (lf 2056415)) (node (lf 958573) (lf 1099005866588143720) (lf 958573) (lf 958573))))) (node (node (node (node (lf 1204359) (lf 1157564758318907584) (lf 6789041405042750504968) (lf 1204359)) (node (lf 10551960965571011592206) (lf 123158389325864) (lf 1153055658179723332) (lf 10551960965571011592206)) (node (lf 12953542815) (lf 1144046255204073500) (lf 12953542815) (lf 12953542815)) (node (lf 15101305037) (lf 8855355999663247949896) (lf 15101305037) (lf 15101305037))) (node (node (lf 900799099506311300) (lf 3522857) (lf 1062937482385784844) (lf 900799099506311300)) (node (lf 57727112241161) (lf 6715326490739862650896) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 819754091852234792) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 140752454778892) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175854093) (lf 3490135) (lf 1153051256911921172) (lf 26939175854093)) (node (lf 62125695639569) (lf 918817891967893528) (lf 62125695639569) (lf 62125695639569)) (node (lf 15101190349) (lf 918836590108311610) (lf 15101190349) (lf 15101190349)) (node (lf 1957999) (lf 134154579869812) (lf 1957999) (lf 1957999))) (node (node (lf 954862087250813060) (lf 107212047712272) (lf 8560081973902582349860) (lf 954862087250813060)) (node (lf 11437512781245968695334) (lf 100067101294620) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1777815) (lf 7084387493895012302902) (lf 1777815) (lf 1777815)) (node (lf 7852433461) (lf 1044957720908464176) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2483200005) (lf 3260681) (lf 1071944681372106760) (lf 2483200005)) (node (lf 123708011454609) (lf 878307492667850806) (lf 123708011454609) (lf 123708011454609)) (node (lf 17114259615) (lf 900814494077878302) (lf 17114259615) (lf 17114259615)) (node (lf 193520556818524) (lf 950349690455752712) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 11476787339) (lf 3309875) (lf 1153049057351761932) (lf 11476787339)) (node (lf 1342130965958639626) (lf 900814493138354192) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15638012101) (lf 900822184887795752) (lf 15638012101) (lf 15638012101)) (node (lf 15503777959) (lf 1062972117136277518) (lf 15503777959) (lf 15503777959))) (node (node (lf 97316510998665) (lf 3260771) (lf 1044926383753330726) (lf 97316510998665)) (node (lf 1466419) (lf 7822230218754297856024) (lf 1466419) (lf 1466419)) (node (lf 15101141137) (lf 1144024268058640456) (lf 15101141137) (lf 15101141137)) (node (lf 16175194319) (lf 1071972720797663268) (lf 16175194319) (lf 16175194319))) (node (node (lf 6715326495144419672198) (lf 954870333587488792) (lf 6789194543922755797030) (lf 6715326495144419672198)) (node (lf 31339772813337) (lf 954862082686615580) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288969) (lf 8855392018564662329398) (lf 6510288969) (lf 6510288969)) (node (lf 17114783975) (lf 1071972721737187378) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2617319431) (lf 3178773) (lf 8560054936911655288840) (lf 2617319431)) (node (lf 10773132748219717271556) (lf 1144021520219095098) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 581699) (lf 7527091324072197799966) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 1062972116733624328) (lf 1925349) (lf 1925349))) (node (node (lf 112711552868493) (lf 3547567) (lf 8560117990604973473806) (lf 112711552868493)) (node (lf 130304007577741) (lf 9371783738148436525072) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 1144024264971190312) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 950360686377500692) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 3457393) (lf 1071953479075741744) (lf 12013707411)) (node (lf 3825639475) (lf 9371810764144247308312) (lf 3825639475) (lf 3825639475)) (node (lf 1728659) (lf 7600878312461798129716) (lf 1728659) (lf 1728659)) (node (lf 141303419363565) (lf 1062972118746890278) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 101715094462601) (lf 107214866432028) (lf 8560090987698906873904) (lf 101715094462601)) (node (lf 3825541145) (lf 927843783054671900) (lf 3825541145) (lf 3825541145)) (node (lf 1007699) (lf 8855355991966666555450) (lf 1007699) (lf 1007699)) (node (lf 1007723) (lf 1062965523690389572) (lf 1007723) (lf 1007723)))) (node (node (node (lf 22541666230281) (lf 3408159) (lf 1153049057083326472) (lf 22541666230281)) (node (lf 10847144904496058220550) (lf 711647907975233552) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412670172896167502018) (lf 8855301933377975222302) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 950356287794053132) (lf 7315726437) (lf 7315726437))) (node (node (lf 9961593097067841052682) (lf 3490125) (lf 1098966279941685268) (lf 9961593097067841052682)) (node (lf 1958065) (lf 900803493189877784) (lf 1958065) (lf 1958065)) (node (lf 13758931085) (lf 927840490828185652) (lf 13758931085) (lf 13758931085)) (node (lf 62129722712141) (lf 116009886548010) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 83418980840616371656237074) (lf 3391869) (lf 140750643003460) (lf 83418980840616371656237074)) (node (lf 99517816152213) (lf 1008893184392282140) (lf 99517816152213) (lf 99517816152213)) (node (lf 729171) (lf 7822284277342989189172) (lf 729171) (lf 729171)) (node (lf 1990771) (lf 1062965521945559082) (lf 1990771) (lf 1990771))) (node (node (lf 2080612379) (lf 878304192522305566) (lf 9002839868166017318962) (lf 2080612379)) (node (lf 12550824107) (lf 1080973869248479260) (lf 12550824107) (lf 12550824107)) (node (lf 1728667) (lf 9371846814931498893376) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902529118) (lf 1071986468652433516) (lf 14093884496544902529118) (lf 14093884496544902529118)))))) (node (node (node (node (node (lf 155653) (lf 17249067255) (lf 140753461993582) (lf 155653)) (node (lf 10671579283) (lf 954870333990141982) (lf 8707908139066776682552) (lf 10671579283)) (node (lf 4362559517) (lf 1080976068271767580) (lf 4362559517) (lf 4362559517)) (node (lf 6510321749) (lf 9371864829330008408128) (lf 6510321749) (lf 6510321749))) (node (node (lf 79791760533807327459983364) (lf 3178789) (lf 720654015100207116) (lf 79791760533807327459983364)) (node (lf 15503515783) (lf 837748699420655632) (lf 15503515783) (lf 15503515783)) (node (lf 1630279) (lf 8855364983772758523934) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 950367282910494732) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671497359) (lf 3457359) (lf 9002749779680795328532) (lf 10671497359)) (node (lf 1400975) (lf 1080947480969052184) (lf 1400975) (lf 1400975)) (node (lf 8707854107422429315212) (lf 837769597792239670) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429734148749317144652) (lf 122607493185586) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 117108257235091) (lf 3383707) (lf 1071986464424575084) (lf 117108257235091)) (node (lf 134702591025301) (lf 100059182333980) (lf 134702591025301) (lf 134702591025301)) (node (lf 974931) (lf 8855337974269622157364) (lf 974931) (lf 974931)) (node (lf 16577896691) (lf 1099000916034355242) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1335443) (lf 3227907) (lf 6789068426640514777096) (lf 1335443)) (node (lf 10671579279) (lf 837768490630152227) (lf 1153052362329145452) (lf 10671579279)) (node (lf 1581215) (lf 864777994169024542) (lf 1581215) (lf 1581215)) (node (lf 778319) (lf 116007872749580) (lf 778319) (lf 778319))) (node (node (lf 1006739467) (lf 3309867) (lf 8560054939110678544396) (lf 1006739467)) (node (lf 57728185999397) (lf 819734300642836496) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101460469257547055112) (lf 954862082686615592) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7047274567) (lf 950350790370050062) (lf 7047274567) (lf 7047274567))) (node (node (lf 1225005488064806924) (lf 3490139) (lf 801730904363253796) (lf 1225005488064806924)) (node (lf 1369155863667154960) (lf 864785696656195608) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 13893181585) (lf 900825490133680192) (lf 13893181585) (lf 13893181585)) (node (lf 69826572574799) (lf 1004393987374891044) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2080563219) (lf 900827137522073616) (lf 8560118002699601379364) (lf 2080563219)) (node (lf 101717107957927) (lf 113261241024540) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023647) (lf 8855274924974350483510) (lf 2023647) (lf 2023647)) (node (lf 134706416484532) (lf 1099000916437008432) (lf 134706416484532) (lf 134706416484532)))) (node (node (node (lf 11074084997) (lf 3260685) (lf 6789140484234552836104) (lf 11074084997)) (node (lf 8265006124671624741008) (lf 864793393975787578) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 175926222979120) (lf 1080958479173025822) (lf 175926222979120) (lf 175926222979120)) (node (lf 17248821465) (lf 1004396184519131144) (lf 17248821465) (lf 17248821465))) (node (node (lf 42332338626571) (lf 3522871) (lf 792721504877281294) (lf 42332338626571)) (node (lf 15772000427) (lf 1144008873016803344) (lf 15772000427) (lf 15772000427)) (node (lf 15638143177) (lf 1080966172666970152) (lf 15638143177) (lf 15638143177)) (node (lf 7584161833) (lf 140752454795278) (lf 7584161833) (lf 7584161833))) (node (node (lf 97317584773257) (lf 3195245) (lf 792727003643379754) (lf 97317584773257)) (node (lf 92487031319405306755432466) (lf 7527109335172172431384) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1080977173958426768) (lf 1144026467081896012) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 9372026984762366017742) (lf 950356289538883622) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330428896601853558792) (lf 13086556188) (lf 1153022670817132582) (lf 10330428896601853558792)) (node (lf 31339772715033) (lf 864791188308672540) (lf 31339772715033) (lf 31339772715033)) (node (lf 729113) (lf 7527136375461634375738) (lf 729113) (lf 729113)) (node (lf 7986815033) (lf 1044951124375568440) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 10134560903) (lf 3375385) (lf 6789203534629336137736) (lf 10134560903)) (node (lf 99517413499013) (lf 954870336271843392) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 7379535385880762466334) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 140751649439752) (lf 1990887) (lf 1990887))) (node (node (lf 918828891648401546) (lf 3342661) (lf 8781695092272004923406) (lf 918828891648401546)) (node (lf 1062946280693907596) (lf 9371810759746200797200) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12249124504285601153092) (lf 1008919572671741992) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040960235) (lf 1044957719029415956) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944596496403) (lf 3252619) (lf 1071954578587369522) (lf 15944596496403)) (node (lf 64324987412501) (lf 9372026936926361485336) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632900) (lf 7084387492795500675124) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347177) (lf 140751649685542) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715631349897) (lf 109964249595932) (lf 9002839867066505691184) (lf 101715631349897)) (node (lf 106115288703129) (lf 900825483422728220) (lf 106115288703129) (lf 106115288703129)) (node (lf 104576584825608356753915930) (lf 8265096210403906191418) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816755) (lf 140751649931332) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445881521099734106334) (lf 720652915320127496) (lf 77978150488493595035746308)) (node (lf 12550627467) (lf 107214597963816) (lf 8781713129760258621496) (lf 12550627467)) (node (lf 483357) (lf 1080977167783411740) (lf 483357) (lf 483357)) (node (lf 6241820749) (lf 9371873836529263165504) (lf 6241820749) (lf 6241820749))) (node (node (lf 110510650499207) (lf 3309861) (lf 8559955859918876213260) (lf 110510650499207)) (node (lf 22542605918217) (lf 927820693310242832) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893181639) (lf 105564659515432) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 1062965519932293132) (lf 15906709733) (lf 15906709733))) (node (node (lf 13892706443) (lf 3391829) (lf 9002803822876323872788) (lf 13892706443)) (node (lf 1958055) (lf 6862900447727854010392) (lf 1958055) (lf 1958055)) (node (lf 12322920488879339946054) (lf 927841590339813430) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 132507057627309) (lf 122608701145156) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136316053) (lf 3506559) (lf 140753864228980) (lf 117110136316053)) (node (lf 1098979476296319124) (lf 112155286634524) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 581655) (lf 9371873829932193398836) (lf 581655) (lf 581655)) (node (lf 958579) (lf 1004400585250062384) (lf 958579) (lf 958579)))) (node (node (node (lf 872488965) (lf 3293443) (lf 765699906710355976) (lf 872488965)) (node (lf 123705863954585) (lf 864790095440904244) (lf 123705863954585) (lf 123705863954585)) (node (lf 12550856863) (lf 1008893184392364062) (lf 12550856863) (lf 12550856863)) (node (lf 1827023) (lf 1004379691844468744) (lf 1827023) (lf 1827023))) (node (node (lf 2885902347) (lf 3244337) (lf 8560117989505461846028) (lf 2885902347)) (node (lf 57727649128457) (lf 1008885487810969616) (lf 57727649128457) (lf 57727649128457)) (node (lf 12101532535098123517960) (lf 837769590141796392) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040927463) (lf 1004399483456716814) (lf 16040927463) (lf 16040927463))) (node (node (lf 88520417992845) (lf 3440993) (lf 1071946882005975076) (lf 88520417992845)) (node (lf 12953460881) (lf 954857689203769368) (lf 12953460881) (lf 12953460881)) (node (lf 15101173961) (lf 1008911881190768704) (lf 15101173961) (lf 15101173961)) (node (lf 13503521126143666995278) (lf 950357388916310052) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10268893319) (lf 878288798956634136) (lf 8560172045895129923620) (lf 10268893319)) (node (lf 12416639127) (lf 139649520484380) (lf 12416639127) (lf 12416639127)) (node (lf 2023575) (lf 7600923349557583544374) (lf 2023575) (lf 2023575)) (node (lf 2023543) (lf 950360688390766642) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221601413) (lf 3293455) (lf 6494001586253917896712) (lf 13221601413)) (node (lf 352291) (lf 918841538850160698) (lf 352291) (lf 352291)) (node (lf 17248559265) (lf 7084360459103108497438) (lf 17248559265) (lf 17248559265)) (node (lf 876645) (lf 1004400582565707784) (lf 876645) (lf 876645))) (node (node (lf 9887797105876965343236) (lf 3277117) (lf 1062937482520002574) (lf 9887797105876965343236)) (node (lf 97318390292621) (lf 7084369458605781860368) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262138234951729288) (lf 927847081589604392) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 950350790772703252) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6493974569610265067656) (lf 3211631) (lf 1071950180540858410) (lf 6493974569610265067656)) (node (lf 133603213615283) (lf 9371783742546483036184) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728595) (lf 1144030865128407124) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 950360687585460262) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10330573028832560988168) (lf 100059182293020) (lf 1153051258119880742) (lf 10330573028832560988168)) (node (lf 4362543157) (lf 954863182198259740) (lf 4362543157) (lf 4362543157)) (node (lf 15101272265) (lf 8855301948771138011194) (lf 15101272265) (lf 15101272265)) (node (lf 1693418338862694456) (lf 1071972722139840568) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 11208351879) (lf 3490073) (lf 8781478916191355863048) (lf 11208351879)) (node (lf 1026919682631049378) (lf 918844288233209928) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 46734412128261) (lf 8855274911780210950174) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925315) (lf 1004384090159480844) (lf 1925315) (lf 1925315))) (node (node (lf 43431850270731) (lf 3457353) (lf 738678309751390228) (lf 43431850270731)) (node (lf 1450155) (lf 711652306021744664) (lf 1450155) (lf 1450155)) (node (lf 100344827939107644646129676) (lf 1080987063388209192) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846282987) (lf 1098994317488193556) (lf 16846282987) (lf 16846282987))) (node (node (lf 29139004497941) (lf 3449251) (lf 1044936279357980728) (lf 29139004497941)) (node (lf 31339638464533) (lf 819741997224149020) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771093) (lf 7822257255745224917044) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419347121) (lf 950357389318963242) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6789122479188201341064) (lf 116559171977244) (lf 1153029268558086192) (lf 6789122479188201341064)) (node (lf 101717040857240) (lf 1008911876090232860) (lf 101717040857240) (lf 101717040857240)) (node (lf 2056413) (lf 9371954898024021098554) (lf 2056413) (lf 2056413)) (node (lf 16846250171) (lf 1062977070374420584) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1335429) (lf 141304291786976) (lf 8559919828922833928200) (lf 1335429)) (node (lf 1946329101) (lf 112163272884264) (lf 1153055657374416952) (lf 1946329101)) (node (lf 1423172670513905692) (lf 1144030862041055260) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 6241755165) (lf 8855446067257749012544) (lf 6241755165) (lf 6241755165))) (node (node (lf 110511187435657) (lf 3227943) (lf 828750301762093068) (lf 110511187435657)) (node (lf 57727649128487) (lf 1143993478645252112) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893165191) (lf 123156845821992) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 1098994316951322636) (lf 16443613413) (lf 16443613413))) (node (node (lf 7600770206283894702214) (lf 3539285) (lf 1153022669609173012) (lf 7600770206283894702214)) (node (lf 1450033) (lf 819738698689347608) (lf 1450033) (lf 1450033)) (node (lf 16040714383) (lf 1144014372453990454) (lf 16040714383) (lf 16040714383)) (node (lf 8855504637150434525356) (lf 129757338665068) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954862087250813074) (lf 79169333723152) (lf 8781397866791225835556) (lf 954862087250813074)) (node (lf 31339772796967) (lf 131948911853596) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827033) (lf 8855446060660679245876) (lf 1827033) (lf 1827033)) (node (lf 958517) (lf 1004410480854859824) (lf 958517) (lf 958517)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 882793497022201864) (lf 1409392645)) (node (lf 106113677861009) (lf 837769590141796387) (lf 106113677861009) (lf 106113677861009)) (node (lf 17114292383) (lf 819749700785061918) (lf 17114292383) (lf 17114292383)) (node (lf 1585320401457348696) (lf 1004384089891045384) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11476770955) (lf 3195187) (lf 8707908114877520871436) (lf 11476770955)) (node (lf 1400875) (lf 819749699845537808) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 1008906378532012072) (lf 15638012103) (lf 15638012103)) (node (lf 16577847527) (lf 1004410478573158414) (lf 16577847527) (lf 16577847527))) (node (node (lf 10805715087) (lf 3539297) (lf 792724804620124198) (lf 10805715087)) (node (lf 132503030833297) (lf 6862999526919656341528) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101173905) (lf 927851485944463432) (lf 15101173905) (lf 15101173905)) (node (lf 16175194343) (lf 1044951123033391140) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671546503) (lf 900827138058944536) (lf 9003074047650059616292) (lf 10671546503)) (node (lf 12282388647) (lf 900818886352863260) (lf 12282388647) (lf 12282388647)) (node (lf 5973385289) (lf 9371810780636921724982) (lf 5973385289) (lf 5973385289)) (node (lf 974903) (lf 1044951123972915250) (lf 974903) (lf 974903)))) (node (node (node (lf 7231862348606289805445) (lf 3457297) (lf 8781397851398063046664) (lf 7231862348606289805445)) (node (lf 1400995) (lf 1008908577555300387) (lf 1400995) (lf 1400995)) (node (lf 141300197630113) (lf 8855247890182446678046) (lf 141300197630113) (lf 141300197630113)) (node (lf 942187) (lf 1044951121154342920) (lf 942187) (lf 942187))) (node (node (lf 95117487743115) (lf 3473729) (lf 1153012773601722382) (lf 95117487743115)) (node (lf 130303739125901) (lf 7600896307069098344464) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 1144019866924613672) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542600) (lf 950356288330924052) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3422773267) (lf 3375473) (lf 882802294725836848) (lf 3422773267)) (node (lf 8929061900174174208146) (lf 7822284261949826400280) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1745107) (lf 6863008549512073887796) (lf 1745107) (lf 1745107)) (node (lf 1657386792662138928) (lf 1044951123167608870) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 101715094462613) (lf 102258473984028) (lf 9003056036550084984874) (lf 101715094462613)) (node (lf 35737953443865) (lf 864793387331960860) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007709) (lf 9371846811632964010042) (lf 1007709) (lf 1007709)) (node (lf 2056315) (lf 140751649833016) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7305658333200028598407) (lf 3440925) (lf 1153029265873731592) (lf 7305658333200028598407)) (node (lf 1368103) (lf 684626310076760080) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 7600923336363444011038) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 1004393985764278284) (lf 1597603) (lf 1597603))) (node (node (lf 43432789794827) (lf 3391821) (lf 828750302298963988) (lf 43432789794827)) (node (lf 11879637135) (lf 819738698689249304) (lf 11879637135) (lf 11879637135)) (node (lf 130305886871749) (lf 837768498280611892) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 122606553661476) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190509573) (lf 3187075) (lf 140749837697080) (lf 46731190509573)) (node (lf 101716973740197) (lf 918821190502694940) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 7379562419573154644020) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175145137) (lf 1004410480452206634) (lf 16175145137) (lf 16175145137))) (node (node (lf 7969822190145161576584) (lf 131954482479132) (lf 1153051258790969392) (lf 7969822190145161576584)) (node (lf 3959840811) (lf 927851479636181020) (lf 3959840811) (lf 3959840811)) (node (lf 1826971) (lf 7822320312737077985344) (lf 1826971) (lf 1826971)) (node (lf 958557) (lf 1099005867393450088) (lf 958557) (lf 958557))))) (node (node (node (node (lf 1597575) (lf 1157564758318907584) (lf 8559928836122088685576) (lf 1597575)) (node (lf 1288081172555055126) (lf 131954482479144) (lf 9003074085033454960744) (lf 1288081172555055126)) (node (lf 17114341563) (lf 94568603516958) (lf 17114341563) (lf 17114341563)) (node (lf 14832804045) (lf 9371864833728054919240) (lf 14832804045) (lf 14832804045))) (node (node (lf 900803497552822404) (lf 3162411) (lf 140748226920460) (lf 900803497552822404)) (node (lf 31339370061861) (lf 6862900443329807499280) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729259987013) (lf 837768490630152232) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 950340894765252622) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175854089) (lf 3359067) (lf 1153055654958497812) (lf 26939175854089)) (node (lf 62126769446929) (lf 1008889885857480728) (lf 62126769446929) (lf 62126769446929)) (node (lf 16174932173) (lf 954865387127341114) (lf 16174932173) (lf 16174932173)) (node (lf 69826572574827) (lf 134155385176180) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1237015) (lf 837748699420712976) (lf 1153018272636338212) (lf 1237015)) (node (lf 11437512781245968695318) (lf 102266124582940) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1728711) (lf 7379535399074901999670) (lf 1728711) (lf 1728711)) (node (lf 134706483601589) (lf 1062965522348212272) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630683653) (lf 3293449) (lf 1098966279136378888) (lf 4630683653)) (node (lf 864779649745617040) (lf 900827140072210486) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 2089119) (lf 918828892587393054) (lf 2089119) (lf 2089119)) (node (lf 193520556818520) (lf 1004392885984198664) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 13624270987) (lf 3326259) (lf 1153051256375050252) (lf 13624270987)) (node (lf 10994736881380117200906) (lf 918828891647868944) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13490495625) (lf 918836583665713192) (lf 13490495625) (lf 13490495625)) (node (lf 9076870068535266164902) (lf 1071972719321268238) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731940489) (lf 3309923) (lf 1062940782262845478) (lf 9731940489)) (node (lf 32439284441139) (lf 8264952076524132401176) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174882961) (lf 927853684967718988) (lf 16174882961) (lf 16174882961)) (node (lf 140203773485263) (lf 140751649669156) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1253401) (lf 1144021517937393688) (lf 8560081975002093977638) (lf 1253401)) (node (lf 3825655861) (lf 1008905279020367900) (lf 3825655861) (lf 3825655861)) (node (lf 794713) (lf 9371900852629469298742) (lf 794713) (lf 794713)) (node (lf 17114783927) (lf 1071979318806954034) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1543626759) (lf 3227925) (lf 6789194527430081380360) (lf 1543626759)) (node (lf 10773348927599102173218) (lf 900827140743299136) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1614019) (lf 7600878300367170224158) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1071972718918615048) (lf 1990885) (lf 1990885))) (node (node (lf 112711552835717) (lf 3178821) (lf 1153022669206519822) (lf 112711552835717)) (node (lf 130303739076749) (lf 7379562399781945344016) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710789) (lf 927853678659469352) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 1004403881905946644) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 3482023) (lf 1098975076840013872) (lf 12013723795)) (node (lf 31339638579221) (lf 7822320290746845429784) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 7822239241346715402292) (lf 1744981) (lf 1744981)) (node (lf 16175194349) (lf 1071972720931880998) (lf 16175194349) (lf 16175194349))) (node (node (lf 88520954912905) (lf 105557411520540) (lf 9002812845468741419056) (lf 88520954912905)) (node (lf 94298575369917379513745432) (lf 954865381221548060) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 679963) (lf 9371864826031473524794) (lf 679963) (lf 679963)) (node (lf 1007675) (lf 1062972120760156228) (lf 1007675) (lf 1007675)))) (node (node (node (lf 40133852274697) (lf 3440927) (lf 9003074032256896827400) (lf 40133852274697)) (node (lf 88859811120682653817520134) (lf 79167521783824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 9371810767442782191646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 1004399483322499084) (lf 7852597349) (lf 7852597349))) (node (node (lf 9961593097067773902854) (lf 3539277) (lf 140748226986004) (lf 9961593097067773902854)) (node (lf 16040468623) (lf 918817891967795224) (lf 16040468623) (lf 16040468623)) (node (lf 14832738445) (lf 954862088592457780) (lf 14832738445) (lf 14832738445)) (node (lf 7315742797) (lf 122606956314666) (lf 7315742797) (lf 7315742797))) (node (node (lf 83418980840614172431630340) (lf 3416479) (lf 1062977066146562152) (lf 83418980840614172431630340)) (node (lf 134702322573477) (lf 1080950779503951900) (lf 134702322573477) (lf 134702322573477)) (node (lf 729159) (lf 8265006135112823734324) (lf 729159) (lf 729159)) (node (lf 7852679219) (lf 1062972119015325738) (lf 7852679219) (lf 7852679219))) (node (node (lf 3959660571) (lf 864780749256523806) (lf 1153049059901898802) (lf 3959660571)) (node (lf 12550758555) (lf 1144024264971190300) (lf 12550758555) (lf 12550758555)) (node (lf 2056395) (lf 7600977398250670227520) (lf 2056395) (lf 2056395)) (node (lf 1720444884832141406) (lf 1099008065611399276) (lf 1720444884832141406) (lf 1720444884832141406)))))) (node (node (node (node (node (lf 90119) (lf 17249067247) (lf 140753462091886) (lf 90119)) (node (lf 10671579275) (lf 1144021518340046878) (lf 8781695115361749106744) (lf 10671579275)) (node (lf 532539) (lf 1144026463994478620) (lf 532539) (lf 532539)) (node (lf 6510321741) (lf 7822347334334842257472) (lf 6510321741) (lf 6510321741))) (node (node (lf 79791760605864921497911300) (lf 3195173) (lf 8559928838321111941132) (lf 79791760605864921497911300)) (node (lf 1035927981061849222) (lf 864770297587531792) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302198343) (lf 8855392005370522796062) (lf 5302198343) (lf 5302198343)) (node (lf 7852564549) (lf 1004410478438940684) (lf 7852564549) (lf 7852564549))) (node (node (lf 13892722831) (lf 3490127) (lf 1153011674492731412) (lf 13892722831)) (node (lf 1958059) (lf 1143997876691763224) (lf 1958059) (lf 1958059)) (node (lf 1695823) (lf 864791195556511798) (lf 1695823) (lf 1695823)) (node (lf 132507057873069) (lf 116010826072120) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117110136283283) (lf 3408255) (lf 140753327358060) (lf 117110136283283)) (node (lf 134702322458773) (lf 102258474024988) (lf 134702322458773) (lf 134702322458773)) (node (lf 679959) (lf 9371846808334429126708) (lf 679959) (lf 679959)) (node (lf 16443662515) (lf 140751649718314) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1597587) (lf 3252619) (lf 9002677715489687502856) (lf 1597587)) (node (lf 8191075032088930599054) (lf 837768491234181172) (lf 1153055660864077932) (lf 8191075032088930599054)) (node (lf 2089153) (lf 918821190502776862) (lf 2089153) (lf 2089153)) (node (lf 1040479) (lf 116010288668720) (lf 1040479) (lf 1040479))) (node (node (lf 1812045835) (lf 3326251) (lf 8560081960708442816524) (lf 1812045835)) (node (lf 57727112224777) (lf 837748699420753936) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532526851584983048) (lf 1008905279020367912) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7047274535) (lf 1004393985898496014) (lf 7047274535) (lf 7047274535))) (node (node (lf 1225005488064806920) (lf 3318163) (lf 828752502127525924) (lf 1225005488064806920)) (node (lf 12953460909) (lf 900814493675225112) (lf 12953460909) (lf 12953460909)) (node (lf 16175079631) (lf 918839888643194944) (lf 16175079631) (lf 16175079631)) (node (lf 69826438324303) (lf 950352990869733412) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3691241495) (lf 918841536031588368) (lf 8707691955289546227748) (lf 3691241495)) (node (lf 101717107957911) (lf 116559775957020) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826967) (lf 9371783759039157452854) (lf 1826967) (lf 1826967)) (node (lf 1103514964915290292) (lf 140749300195376) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13221568645) (lf 3293453) (lf 8560027915313891016712) (lf 13221568645)) (node (lf 1008911880453030032) (lf 864793387533336634) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12953526449) (lf 1144008873956327454) (lf 12953526449) (lf 12953526449)) (node (lf 17248821409) (lf 950356287525617672) (lf 17248821409) (lf 17248821409))) (node (node (lf 42333143965709) (lf 3277113) (lf 801728704132038670) (lf 42333143965709)) (node (lf 102815948431499) (lf 6862999522521609830416) (lf 102815948431499) (lf 102815948431499)) (node (lf 14564270217) (lf 1144016568389681192) (lf 14564270217) (lf 14564270217)) (node (lf 62129453998121) (lf 116009215361044) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10805715081) (lf 3244397) (lf 801734202898137130) (lf 10805715081)) (node (lf 102816619602099) (lf 7822257240352062128152) (lf 102816619602099) (lf 102816619602099)) (node (lf 1080987069697327248) (lf 1080977171810222158) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1974385) (lf 1004399485067329574) (lf 1974385) (lf 1974385))) (node (node (lf 10330573011789929414664) (lf 11543273500) (lf 1153029267886997542) (lf 10330573011789929414664)) (node (lf 3825655849) (lf 900819985864507420) (lf 3825655849) (lf 3825655849)) (node (lf 15101272277) (lf 7600923351756606799930) (lf 15101272277) (lf 15101272277)) (node (lf 7852597305) (lf 1044957721445335096) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 11208302727) (lf 3408153) (lf 7231952413996934955016) (lf 11208302727)) (node (lf 125906229502117) (lf 1008913531800387648) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530505183301) (lf 7527109338470707314718) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892547) (lf 140752454746120) (lf 1892547) (lf 1892547))) (node (node (lf 918828891447050372) (lf 3375433) (lf 1153049057485979662) (lf 918828891447050372)) (node (lf 1062944631225090188) (lf 9371846788543219826704) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249052438445024641036) (lf 1144027563506122792) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16846266603) (lf 1062965520469164052) (lf 16846266603) (lf 16846266603))) (node (node (lf 46730922074131) (lf 3375481) (lf 1098976176351641650) (lf 46730922074131)) (node (lf 3825639461) (lf 86864103194652) (lf 3825639461) (lf 3825639461)) (node (lf 102762089264516544363790356) (lf 7379535397975390371892) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175177961) (lf 140752454991910) (lf 16175177961) (lf 16175177961))) (node (node (lf 119307817394313) (lf 112163272884252) (lf 1153022671488221232) (lf 119307817394313)) (node (lf 864792845495992472) (lf 918839882200645660) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827037) (lf 8855392020763685584954) (lf 1827037) (lf 1827037)) (node (lf 17114816747) (lf 140752455237700) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1106053) (lf 141304358904033) (lf 6124949611188743929864) (lf 1106053)) (node (lf 837756402512576650) (lf 107214866432040) (lf 9003074058645175894072) (lf 837756402512576650)) (node (lf 532533) (lf 1144027563506122780) (lf 532533) (lf 532533)) (node (lf 761941) (lf 8265096213702441074752) (lf 761941) (lf 761941))) (node (node (lf 110511187370119) (lf 3326245) (lf 747685508469276684) (lf 110511187370119)) (node (lf 57727112241189) (lf 954842291477118992) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 109962706092072) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 1062972117002059788) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671480967) (lf 3424597) (lf 9002812830075578630164) (lf 10671480967)) (node (lf 16040386703) (lf 7084261376612771282968) (lf 16040386703) (lf 16040386703)) (node (lf 12322848423038629232654) (lf 954863188104085558) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 130307497500845) (lf 127557510103144) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136283269) (lf 3539327) (lf 6494001601647080685604) (lf 117110136283269)) (node (lf 1098977826827436180) (lf 113254932480028) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 974871) (lf 8265096207105371308084) (lf 974871) (lf 974871)) (node (lf 7852679253) (lf 950360688256548912) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 792721504474628104) (lf 1409359877)) (node (lf 106113677910161) (lf 878307492533633076) (lf 106113677910161) (lf 106113677910161)) (node (lf 17114292407) (lf 1080950779504033822) (lf 17114292407) (lf 17114292407)) (node (lf 2089183) (lf 950337595827666952) (lf 2089183) (lf 2089183))) (node (node (lf 5033517067) (lf 3309873) (lf 1153022669072302092) (lf 5033517067)) (node (lf 57728185999369) (lf 1080943082922639376) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512069) (lf 864791188308672552) (lf 13490512069) (lf 13490512069)) (node (lf 16577798375) (lf 950357387439915022) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956877) (lf 3473761) (lf 1098968479770247204) (lf 9731956877)) (node (lf 16174817457) (lf 1008900884732313624) (lf 16174817457) (lf 16174817457)) (node (lf 16174915785) (lf 1080969475228827712) (lf 16174915785) (lf 16174915785)) (node (lf 140203907735787) (lf 950360687451242532) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12282175639) (lf 107212584583192) (lf 8707908128071660404772) (lf 12282175639)) (node (lf 16577405111) (lf 819754091852234780) (lf 16577405111) (lf 16577405111)) (node (lf 9076798002143725928598) (lf 7822284278442500816950) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 974963) (lf 1004403883919212594) (lf 974963) (lf 974963)))) (node (node (node (lf 11074183301) (lf 3375377) (lf 6789149491433807593480) (lf 11074183301)) (node (lf 417827) (lf 927848738104918074) (lf 417827) (lf 417827)) (node (lf 106115288670369) (lf 7527082316872943042590) (lf 106115288670369) (lf 106115288670369)) (node (lf 942181) (lf 950360685572194312) (lf 942181) (lf 942181))) (node (node (lf 9887797112474236461066) (lf 3350935) (lf 1071944681774759950) (lf 9887797112474236461066)) (node (lf 130304007577771) (lf 9371765723749927010320) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302231115) (lf 954868679756480552) (lf 5302231115) (lf 5302231115)) (node (lf 1080992019110461640) (lf 1004393986301149204) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1204243) (lf 3244399) (lf 140748898172970) (lf 1204243)) (node (lf 6863008549520194945170) (lf 7379562404179991855128) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 696403) (lf 1080987067414872160) (lf 696403) (lf 696403)) (node (lf 62129722695729) (lf 1004403883113906214) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330573028832560971784) (lf 100066497314844) (lf 8560081977201117233194) (lf 10330573028832560971784)) (node (lf 31339638497305) (lf 1008906378532012060) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101272217) (lf 9371810782835944980538) (lf 15101272217) (lf 15101272217)) (node (lf 13872483031964266987576) (lf 1071979319209607224) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 13355835527) (lf 3522841) (lf 9002839845076273135624) (lf 13355835527)) (node (lf 1026915284114751620) (lf 954873085252239432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 9371783745845017919518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 116009215295500) (lf 1925283) (lf 1925283))) (node (node (lf 17043571204103) (lf 3490121) (lf 747685509006147604) (lf 17043571204103)) (node (lf 11879669903) (lf 83565568294936) (lf 11879669903) (lf 11879669903)) (node (lf 12249124504285601103884) (lf 1144037459110920232) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040943819) (lf 140751649538068) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190542357) (lf 3473785) (lf 1062950677867495480) (lf 46731190542357)) (node (lf 3557072917) (lf 837756396002066460) (lf 3557072917) (lf 3557072917)) (node (lf 134704470204565) (lf 8264979113515059462196) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175177905) (lf 950360687853895722) (lf 16175177905) (lf 16175177905))) (node (node (lf 7969714099905612644488) (lf 116561319460892) (lf 8707908134668730171440) (lf 7969714099905612644488)) (node (lf 105565532897432) (lf 1080969471201902620) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810587) (lf 9372026955618059157562) (lf 1810587) (lf 1810587)) (node (lf 1144052310303654074) (lf 1071984268823871592) (lf 1144052310303654074) (lf 1144052310303654074))))) (node (node (node (node (lf 1597573) (lf 141304291786944) (lf 1152998479547695112) (lf 1597573)) (node (lf 10478164980977407000588) (lf 116561319460904) (lf 1153049061109858372) (lf 10478164980977407000588)) (node (lf 12953542839) (lf 1080987063388209180) (lf 12953542839) (lf 12953542839)) (node (lf 761885) (lf 9371954901322555981888) (lf 761885) (lf 761885))) (node (node (lf 684626317392527492) (lf 3326247) (lf 882793497290637324) (lf 684626317392527492)) (node (lf 31338833174537) (lf 711647908646338576) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503777927) (lf 131952938975272) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 1099000914021089292) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187857) (lf 3359063) (lf 1153029266679037972) (lf 1187857)) (node (lf 35737416572945) (lf 837753097467265048) (lf 35737416572945) (lf 35737416572945)) (node (lf 8781650092016033906830) (lf 864793394579767354) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218401956012) (lf 130856044986478) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7822230218758660702340) (lf 107212047613968) (lf 1153012775078117412) (lf 7822230218758660702340)) (node (lf 65424767508531) (lf 139646432772124) (lf 65424767508531) (lf 65424767508531)) (node (lf 1777863) (lf 9371954894725486215220) (lf 1777863) (lf 1777863)) (node (lf 7852433461) (lf 1044931877553201200) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2483134469) (lf 3178761) (lf 1044923083607834632) (lf 2483134469)) (node (lf 123705863905425) (lf 837769590745808950) (lf 123705863905425) (lf 123705863905425)) (node (lf 1499295) (lf 837764099294576670) (lf 1499295) (lf 1499295)) (node (lf 1585320401457348696) (lf 116009215262728) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13624254603) (lf 3227955) (lf 8781695091172493295628) (lf 13624254603)) (node (lf 1342104577679573002) (lf 837764098355052560) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 13490512009) (lf 1144014369366392872) (lf 13490512009) (lf 13490512009)) (node (lf 16040911015) (lf 1044951121556996110) (lf 16040911015) (lf 16040911015))) (node (node (lf 11879456911) (lf 3162467) (lf 801732003874881574) (lf 11879456911)) (node (lf 132504104607889) (lf 7084360455804573614104) (lf 132504104607889) (lf 132504104607889)) (node (lf 16174915729) (lf 954873083708735560) (lf 16174915729) (lf 16174915729)) (node (lf 140203907735759) (lf 1044957720103157796) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12282224791) (lf 918841536568459288) (lf 1153051257985663012) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 918833285130780700) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729173) (lf 7822338321638029361206) (lf 729173) (lf 729173)) (node (lf 8523800631) (lf 1044957721042681906) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1105927) (lf 3490065) (lf 1153012773199069192) (lf 1105927)) (node (lf 1466531) (lf 1008913531397734458) (lf 1466531) (lf 1466531)) (node (lf 1153027619828400288) (lf 6863008537417445982238) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 106994141370981130044981282) (lf 1044957718224109576) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552835723) (lf 3506497) (lf 8560054940210190172174) (lf 112711552835723)) (node (lf 97318390243469) (lf 7822257235954015617040) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893197963) (lf 918844280247222312) (lf 13893197963) (lf 13893197963)) (node (lf 131957033582792) (lf 1004399483859370004) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 10134659219) (lf 3408241) (lf 1044931881311469616) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 8265006119719660945432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728707) (lf 7084369478396991160372) (lf 1728707) (lf 1728707)) (node (lf 1657386792527921200) (lf 1044957720237375526) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 88520954929289) (lf 102265520603164) (lf 1153049059365027882) (lf 88520954929289)) (node (lf 4362543145) (lf 900822184887795740) (lf 4362543145) (lf 4362543145)) (node (lf 761883) (lf 7822338323837052616762) (lf 761883) (lf 761883)) (node (lf 1040507) (lf 140752455139384) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1122313) (lf 3522845) (lf 8707908112678497615880) (lf 1122313)) (node (lf 10846928731713944436742) (lf 774702708455309328) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 117111478853765) (lf 7822284265248361283614) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 950352989259120652) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 43432789794823) (lf 3440973) (lf 882793497827508244) (lf 43432789794823)) (node (lf 16040468647) (lf 837753097467166744) (lf 16040468647) (lf 16040468647)) (node (lf 14832738501) (lf 864790096044884020) (lf 14832738501) (lf 14832738501)) (node (lf 1941613) (lf 116009618112550) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 3219847) (lf 1044942876427747396) (lf 46732801187861)) (node (lf 101716973740181) (lf 927828389891653660) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 7527136372163099492404) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248952497) (lf 1044951123436044330) (lf 17248952497) (lf 17248952497))) (node (node (lf 7969822190145161560200) (lf 139651063988252) (lf 1153052358302613552) (lf 7969822190145161560200)) (node (lf 3959775259) (lf 954873077803057180) (lf 3959775259) (lf 3959775259)) (node (lf 1728715) (lf 8265042170506912530496) (lf 1728715) (lf 1728715)) (node (lf 1711434936395595868) (lf 140753059340392) (lf 1711434936395595868) (lf 1711434936395595868))))) (node (node (node (node (lf 1204363) (lf 141303352131776) (lf 8781289765007005958152) (lf 1204363)) (node (lf 1288081172555055118) (lf 139651063988264) (lf 1153051262549065832) (lf 1288081172555055118)) (node (lf 1581239) (lf 810734797835272222) (lf 1581239) (lf 1581239)) (node (lf 123160135106764) (lf 9371873843126332932172) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 900803498022609030) (lf 3195179) (lf 1153011673955860492) (lf 900803498022609030)) (node (lf 26940786647049) (lf 7084261372214724771856) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 864790088797028392) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 116009215311886) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175837705) (lf 3391835) (lf 747687708834709540) (lf 26939175837705)) (node (lf 1369129474381381648) (lf 1143997876691861528) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 13893214353) (lf 1008908582655885370) (lf 13893214353) (lf 13893214353)) (node (lf 62129856929871) (lf 17181179987) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1677910035) (lf 837748700024881168) (lf 6789203550022498926628) (lf 1677910035)) (node (lf 93696104703966975552176150) (lf 105564659515420) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023635) (lf 7527109351664846848054) (lf 2023635) (lf 2023635)) (node (lf 134705544077493) (lf 1062972119417978928) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630814725) (lf 3178765) (lf 140748226887688) (lf 4630814725)) (node (lf 1008894837821472912) (lf 954870335600754742) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1144019870952112286) (lf 927836091842150430) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 17248821469) (lf 950350789967396872) (lf 17248821469) (lf 17248821469))) (node (node (lf 13624500363) (lf 3359031) (lf 1153055654421626892) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 927836090902626320) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107668906181) (lf 927843783054671912) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 1071979316391034894) (lf 1908841) (lf 1908841))) (node (node (lf 97317584773261) (lf 3342691) (lf 1071947981517602854) (lf 97317584773261)) (node (lf 92484965266054652776169490) (lf 6863008534118911098904) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16175079569) (lf 954875282731991116) (lf 16175079569) (lf 16175079569)) (node (lf 140203773452495) (lf 140752454975524) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 31337759301653) (lf 107212987154460) (lf 1153018272770555942) (lf 31337759301653)) (node (lf 35737953558569) (lf 1080962874132037660) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288921) (lf 8855446061760190873654) (lf 6510288921) (lf 6510288921)) (node (lf 16577781943) (lf 1098994319501459506) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617368583) (lf 3277077) (lf 8560081958509419560968) (lf 2617368583)) (node (lf 10773348921001831055364) (lf 918841539252813888) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630403) (lf 7822239229252087496734) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1071979315988381704) (lf 1876163) (lf 1876163))) (node (node (lf 774698310208405636) (lf 3227973) (lf 8560172033800502018062) (lf 774698310208405636)) (node (lf 792728653582860428) (lf 7822284257551779889168) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 42336231399437) (lf 954875276826345512) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 950367283447365652) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013756563) (lf 3506545) (lf 140749300826160) (lf 12013756563)) (node (lf 3557187621) (lf 9371846792941266337816) (lf 3557187621) (lf 3557187621)) (node (lf 48933972254741) (lf 8264961099116549947444) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363561) (lf 1071979318001647654) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 101715631349909) (lf 105564055535644) (lf 1153019372953288752) (lf 101715631349909)) (node (lf 106115288719541) (lf 1008908577555300380) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007691) (lf 7822347331036307374138) (lf 1007691) (lf 1007691)) (node (lf 8523833459) (lf 1071972722945146948) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 40134926016521) (lf 3473695) (lf 1153051256106614792) (lf 40134926016521)) (node (lf 10847144912192639614982) (lf 94567663894544) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412634141899923931268) (lf 7822338308443889827870) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 950357387305697292) (lf 7047258181) (lf 7047258181))) (node (node (lf 87420906365067) (lf 3359055) (lf 6567779561946705330196) (lf 87420906365067)) (node (lf 1400999) (lf 927825091356753944) (lf 1400999) (lf 1400999)) (node (lf 15906480269) (lf 1008905284121002036) (lf 15906480269) (lf 15906480269)) (node (lf 62129722662989) (lf 116010289201200) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 83418980840616371454885892) (lf 3441021) (lf 1071984265401319528) (lf 83418980840616371454885892)) (node (lf 134702322573461) (lf 1144001175226662940) (lf 134702322573461) (lf 134702322573461)) (node (lf 974937) (lf 8855301945472603127860) (lf 974937) (lf 974937)) (node (lf 7986896947) (lf 1071972721200316458) (lf 7986896947) (lf 7986896947))) (node (node (lf 2080595987) (lf 878307491057238046) (lf 9003074055346641010738) (lf 2080595987)) (node (lf 16845856939) (lf 927853678659469340) (lf 16845856939) (lf 16845856939)) (node (lf 1663131) (lf 7822338327135587500096) (lf 1663131) (lf 1663131)) (node (lf 1720444884832075870) (lf 1099008066416705644) (lf 1720444884832075870) (lf 1720444884832075870)))))))
set_option maxRecDepth 524288 in
private def p39707 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24ac498892d269e25f4499896d02c605bc47a897110d2324c3e681cd0aaa1e2c03e8c8f0b924bec2bb8c9108c6031c3f984ee993301f40e64c8d8b8a25ac43487cd03921e2c3c992e70aaa324a645cb811912322c60e81a7191a326464a85cf0b8e2c449b68c92993316c40fd862926ed325e0b781c8991b2e040fd8411191a4dec64a862b03ee32644088649192e186c5518c9126fb0394063909c83ef18a40fb537b97024de60fd86290b7a4dde30586391252261443c9234a6eb031c84d537387ca07b291dc7b5077a48ea9b8c5bd0c1618e264bc62b0c92186c29f853b19221c5c64b86d7191e1c04361921ea6df068c9b6c3c926d718449b4c16f0f264c3a9b3c6230f6a1f8c9b2c7fd265618e2645cc8b17014d8e5c084111919322e645841b2669322e64684050862322a9b0c18d0ae94d7e2e086c30fa14d761a3838c8c6b16ec31a535b8b1612aa9acc7d726494b9e0b1816f25ce324a0fbc7d703ee48d29abc60b24614d562aa92e6a6a748c40d08935043a220e46d8882a6a30dc48d148c192da23029a7c60b0b7e48c40e4934d925a4d2e4b68868a6931c0491341f783ee4c929a3c8d111ae26144998879126208742eb8638a5fb4bf44c15333a66621e29a2c7e70fca19da9a1c68d0da518de3118636a683155430e8574a67f15542ba533d88ea15c299dc5550ae14ce64998930814349140e4409f813e003c05053378e72203299ac40d19150eee1dd839ca663189c9985333930a24a2985c62726154cc631c8929130a4c2e43c8983261503fe10380ff044d4c3e2dc854f261d231646d88c4a65f24c449988d6a6234c44486532d8fae48dc992932b92524ca64c28982a64f046410b53258c4e1edc3fe532392fa25ea990d2550ad14c7e314820304394c76063807d20194c6e2569319921a4c5e4be88e8a62b1844989c54f0b6615a492a9236a62325f44c3530f8ad20724986c90d12fa219a985c21d0b1e1ff2984c6ad10194c1e0d781f0910324cc440530592fa21ca981c7cd260324c44998970a5ff21e497ec98511a1097e01f825ea5f7187423a8572a5f30f642e281cca5ef1aec35c85aea58b094c35d92c4a5eb1a1438252f3858a19da978c97125df24cc43652ed91662212074c68f0da10396072801101d14bae3b6881e913f095c97548938d361e8a448c6e325d1192e02f8249112209ec325865104ba4b8c974489184922244449897512ee221444f825d0c9a4ba2035c06b0b5d23364a888cca5d7056c1bf9280a5d302ac15d52e78c3215d2972c45909c611ca971c89d1109238e49388e2a5c34a8c44252df8d2a1e8a96ecc9f193a10145c152db82b601240c852d98152034296bc4590ac611c2444c24901560adc45089651112098a968c0ab25a14b56124868906e20972969c0a502360322968c249056d4b3e3a38710a59b17242d752cb8d1a1b42964c0510ade0662258c4b10da54b1e33b87070da14b1603982868ddf014437752c38e9e0c82960c20d041600a295fc05700514af62218320908325dc42048219042003295dc11b063d4ae6125839506814ade448897511520c7a95ac6990e25120e22e85030905140622c86870ac611ca27ac50109ea1802959c85b116725d4459486f839a20d641a886ea56322dc4b288a0a55f195c4a18975126d4ab66c286c919514aae35986d0a553117424152a780e616ba4a5c7470da125164a58944a54b21044a5c977115520c6418894aa54725d444852a184a2014c34f8270912b1ab43684827904e225249fc657106224fa94fc6df05714a7638886e70dd2180294dc89112ea22a294cc7870f454a5e05482b6a52b224c949c977113d22e60a9833e905720ac45c528d84a24a32948c2150152105415b889d11914a3e128826ea51b012c137432f865e3232945c89d107d4a2622e80530d3e11fa943c45d00a61a7c2404279849609e2430c17d105f20bc430489d92ea227245ac89312ee22d2135c25104d54a16111823c908f2524411c927108d0af601a821508ba02a412683f502a60af444e8823107e216c068817f09b6157424152839086237e4b288dea5031e1c1aa527f84a2014c34f826ea4fb251c93dc965111124e6342803b04c51c6641389390cad1c5e38b865b0e3149e6126805f04f549de4c28878a4eb1ab436752738d3611ea938c78706fa1e9a937c3d707860f6458a526d878e0f6c5a05229a452488a881c37106e6440a935c05b0d4e09ea914d2270e9248a2934c7870d1e1e82933c7b10fa21114932c96b12da234a931c58d039549864b7925f92ba23b236cc7710daf1b6432c86d6a4bb18ac2aa85c70b5d12fe14a8289208d12c625f84b10b5d496e7ca8f930b5d1fb620087eb8fda1fac33b46ef88ba15bc34d84828ddb1bbc3768600a4b317440f952578ba207d292ac92b24a725f448652518c22159c487c217121e25b443a524f8c16085c31b924d90e625f44954907899e139a26bc4d70a2d202e31785af10161802419c833120d492e11c8b70a493413482e829920bd491e0e6924590f2261443252438c52080c3f1821f24831ff40fbc881126626320f6c1f70b3607b291fc68f0d9d48f631481fb246948ee19e839ca47317141e487cca46f188c2d986050c7148d60d3821ca467188c2df863ca46316fc31a522f816602dc300522d8492097a915c04901c1) (ReplayFast.packedGroup 6 0x1e8461cc6650da12c960d183a095731eec98445718d9215c207fc63101fd260e2b18fa2926307ec0fb48eba78a23aa47dc93311f5244e4898980921b121c48384a511db4c5c47a486d8d261b4a434c623246224c4496893312da25c4434863890d7188c9ab45718aaa02042e283db1872163c2c581cd10d621b44ae893311da25c425487d308c61e2c2b848ff8b8a1e4c43993210f9d21ce2e2861726f518e62e283db01021b249eb44ed9a2e10cc2764575878e1ed43e644ed954634c431387b10c722c941ed85c5272e34ac27685c70b9234b469293ed26ad13b6698863911fe13b42ba47fb83424e6a2bacd310f6218e45928aa307b64e5c69588ff0c3218ac2e287d70c4e205c69786490d8a1f444b3896f130a25744c188ed0ff64f2c392823127ca34a2276c7b1164a2a8c1ed93971a5618642aa85c50c2e243455c807b1872349468387cd0f1615c42ba933d08c6058c69381c5018e219c4be887311ea085c2f087f309d9341e3eb93f2987315542e283db0d9233dc3e8858d12de25c44ae893311da21b425481c508c6058c2b9490d95461ec448687d7046230e40fd81a1248133de2e283db01021b24511c1cd12f74bc43e8490d944614fc29985390ee22ae469380e51a4a031c364909891ff34c43d88639164a34b42e293648c7334c43d886270c2e2a8c47f85b10b9e172c2e88d2d1a5634943c986c90c721f2247fcd31280e34b448688ff1a2d2436a038d2d0c5634c430b8aa3102e34bc362890d1a561864324823715720ce482a831b0dae47ca486c7b10fae189c2db87930f92259c4b4898512fa260c4bd87fb0fee1c943808d290a36349a47fcaa3121a0ee41e883c719ee341c1a388ff0aaa18640c6940891ff2a8c48683c71a0e10b461c81af07721f5c30b8d2b0f264c2c320864711fd4c2e2db854f03f607c40b1856912162614985490d921a34ac9f785c10a723492a04c57324fe0e229f7c6190aaa1ec43eb8627082633dc0c685750f161f344b3898527dd23fe3158649045a08dc61c88ff157124363d887d70c4e185c2a785b70f261f344b38969130a25f448e890d12f615a42b287f70422179426e85331a4d49ce4b487c8944718ac51186490c32186c29f85391a56349c0728ab91a4a1e4c23280c7216649cc85f5407a72634c268bc40d1a2d50161f0818d2705500e31481a104394bf697e8444a803058c99f53ff82c607c243cc58110f14ff646993fb92da23aa9fcd34d038921de46d8876a7af4f5c0e653f7835608a404a81eea7eb1f449f9c96727e3261431393ef93061ff29f6c6c927d54cde3179336916f259445b53eba6021f429f4c7e326494f9e30587e303fa4cc699885810afe49029e9c07f27a54f965518ab91a5e0c6c19c85210a361b5c69380e5018e429a9f1c5bd0fc64cc29f0c3c727bf1ed43e853dd839e239a2b3c54f0acd18e631c896aa7b714fc11e53d98c2205bc98753778c524dda43cc629088a2344469898512da21e44b5821d27af163c3e853ada75a442a9eac6c523e54f4e9d1812727a323ac4b68852a79f1b143648d38a79b119490b53cb964a18ac324823d0a7614a46928d2901024e8282acab9154614e42968d2f0672349c072831b20a94e3e30a938ea7931d5c9e3c96b278b25b44ac48ff8c5214e42938533278a34946948d2711ce03cc24384cf130a23fa9e2c5390a4e34949d18d28a7870c6c8f9539d877e0c64222426f871609bc1c653898f620f5c31481a10b8a4e749c4482d801a249c41653c18c1607ec9a9c62926a54efe0d081c8a77718a49dd53bd841a135430053bb8b1e08729dcc07b03994ede55a80c71a154ed61a3838aa46b18a491a53b3855e412a137c04f04dd4ec62d581eea75f497c43553ad842a429a489c93312254eae36b9182a0ab031c854485991b62162824d07920920a3c82a48ff91fe143a0e7c98511fd07160e7858103894ea69948954a74f153c2db81770f2e18442b4533d8aaa4cf29d2c0c702494bee2aa92faa7471b242e0807f2743121c255495b92ba256a9cfc8d10889325e2dc8c96a49346f41579248a73b2614468896710ca11143e882ad03994e6e3ee93998f6249029b0c55526c14d8e9b1897aa483189c92053358b8a4cd29cbc5c50c2e153c0b787930ad24e5699087cca72716f43d89364a6f7153c0b7937aa7231b0c255538f818e085a9c6c5ff0a094e2e3e6837303914c0e2de92370f2e4c0a9b2c6230c121f5c9b2538990f2260c10e85e30ff94e1e3079368a66b07245c0d2f10f992a8e5c08aa326694d8e4be896895474d8c20b8aa2a6d31f5c3d8854f0b6e1e4c9b453858c2205bc0d0930ea6b74d6c3e45241a48208729c1c1af2703172c0f8537f8a9e4dee3c98568a6ef087497f8444a6db025492b53698ad22434489897d126625a44c389810f921fec3a487f6a643494c4b452e78122022c0144c958f2e1f3245fc985117d324e4b487cc9923153c30292370f2e4c82647d32912cd32362438917930a245c2c84c8b8f721eec33b4c898bc64c9231cc96d125a18e260ec35f224d236646d88d89623262c482c95d12092a8e6448b8119164d8c5518c1d034e4de464a823916220f2464685c70c2e4da46494c8d87924de464a81a703f618a43da8c8d12da21f491a4aa38f6a08bc119822b1546325458886230b7a182c31c81a30792)) (q (ReplayFast.packedGroup 6 0x144aa5bc6c30b821ec431384cf090e1c942868903120a52344c585db100552d64418587043552ce0fd821ca96349843e454af893216baa56c1a724e125e64bc87f6a95703cca0a54a991f62632a53c565294b4c843e454a3923623caa50c7dd1235523649393fb0b221f44255819d07725232084c2070212089aa4fc9091106087aa4ec82912e1526e0d393590f6e16444c4546fa8de086aa4cd3a50e9613aa91fc68f247e525e33287a2a92b220c4b9524da49a18daa49c971267218daa48c1ad0135523e1de87cca91b01dc0fa548b835e07d2a44c61d268215cc3c584632625521e2ef84eaa90b249c9fd9312a89b1c04a2684e4a90716642d681eea903013423e547f8b5a07c2a3ec69b09014fbe30285b308ca4fba087c109021e00a2a3dc6c927c134ae2438d2aa6b701fc364935aa8f34ccc31b5411a7f6249ca08547789a2145aa3ac69f255151ce1c49269072151c62d681f4a8df1634287546d840648d2a35c7250a2614442c694698bc2086aa33c7d70e4a200c2c58512a8cb118c3c5933aa8c70f4c3e6546188c6139aa2fc9051316200298dc4650c1a4c6c2b3545da72a15a2a2dc04d08fd244e48987f6a8b314345888802a8af068407981c728ab4d2ca105453890e03cca299420a61b4c342b45453a7f612aaa28d3fb0949513e275944d8bbe1fdaa25c5fd0a0951263eb94378f6250daa23c1a11a5703cc695544581ca51063809440a8870394a20c0c7217950fe482887ea87b1f5ca06543b82e64c3aa1cc58f0f9950de3928802a86b178c3fe5433a4ee4ca4644cc89246950c64828510a85f1f5c3ff542d893a1f22a15d325191e48c2a14d41725e24f7aa13c01f0321509641a898ea84719943d053d7895a4c642b241b383664f5aa10c87d120634aaa0fd41725e248c2a06d40d264950763f1941b8f621ff2a00c78b28014f7e1e493dea8331194a05541783460f240e65415890e143aa09c04708f950463c986c326b5503e2c587c8a49f1a5438941b98372493aa06c98d110208829fbd3f71215243e30b816f121e21caa05c6050f26502691b92550ac9501e305863703f624a49fbd27704354cae9958636a7e723e448853ef8ace494c4958636906714343a8883312bd23b625188ed09c94fb60d88028a7cb1ec49f1c7d70ff91d4e3808752a7af0d240b053cb8d3611fa3d5d3210ac91e963d5865d0f49324e2dc87930c1e15a498792530b1e324a24fc7b50b72153c3c9860f2462259c4b4891724a6127c2b253c5899e143a9cdc5e10a1d4dee340922ca6e318143c9863724aa15a29abc1b102c14a7e98c84a4992f18540b78c9708ca4a7a490c82d12414d3e348847ea69b17140b78873261b4c340e35313a6261f229a3c82110b54cf63c99230a62f014c34f8272a627162c251530b925a18f2984c4cf0a194ba6028847ea5cb2e7c066529fa61a159a94bc7250a192e7e412884289db13b45cf4d27878a349a948c78b0fed49b602180470ae549ae0dc925180d216ba927c1b30051492e38084e50a1a073c47942bd86c20af2695c6251a552616311934e92fb188c9a34977849a4a424bac54f24a125b6311924e8ff7080c3fd496b84064f8a4b2c31927a9258e302931292bb16f49b3425f8d16097a4a9c62326e1254612592e892831a0c972493d87ae49b225fc293097d22e612788b892770a6c9354939849a4a5a49bc24d253d24ce124893891b708b4925421f8c52087a13bc24b04ed18f6311863c8687093c1a14341849e0d021a2c24f06890cfe127833e84f7092c13d427f849609fa15dc24d05750ade12682b68573093415c42bf849a0afa237c45908dd11c622c847088e71164239425d84920972131c24904c5143e312850e8ad3153c2b445658a9e159231dc6230c751ff631387fc843718a410d42218c5208823ffc6270ffd200e31388028a271894289450d8c4a1432288c6250a210986124826084b7092412d489b91b6226a48ec933123920a6499882890af24cc42b48ef926623ba412c965104921764b2885c9073259441c488792ee221a47cc95d11f121564ae88548b2325b42c8489992da2262493c96d12d51e0e4be8782923325f448c48f592fa23d248dc9851235233e4678952924b233c4a048e5919e2392426c927109920f6493883c918f2544463485f92a2217a491c975124520864ba8820909725d4425478392c61e0a32bc93b0cad248e49b8656924324f432b45e59246179248fc9210bc9247649285e4923724742f24919923e17922c8c9190b2120a648d8590801b20a40064825904a0032940c7b124e31f8c101924084fb1a9c125827c8c6b188c31a421d8c5208721d3c3790f0e05741d38352a473172430e933c9003189c40052318f6a48e255cc62f157141562e893f68a0300f42804891849a2242698c69d24e134be12b928089af18b426b427384a209ca138c25104e111ee22e847a8903117424041618ab60582136c25104d90a1e12982868c9318ac32445798aaa15e22b9c5550ae515de2aa857689b3118426c447d88ba11f223fc45d08fd126622f84988a2f18b428b480d8c5e20321aac25706a90d5e12b835686a7095c1a9434f84ae0d3a1a8c25706a1089e31882269a5b06a40f74d2b843617842874d298e02461a693c1a30b7e188c0e6934d2461349664787cc9a2f051c04f4d078d1e) (q (ReplayFast.packedGroup 6 0x21f4314956aa75f1714361807d039a4ebc256556b81e6121c2c885d90a1d55a62e281c8a9c71714a7154018b8a500491855678c26559a2efc5df0a195006a0081c8aacf1f5c38085c70c32133ca24898711ea4c8c27294650fed52a6267872509d652a440152558f6a4952ab2c78725bd558e16082e0aac310346b7555f8fae323e3e68c8f100555762e492faaab71dec1a255598cc61b3aaabc049009a15caaaac1030299554e08081030051543e025950eaaa316fc31b43518cba0d42aa7c6cb124a223aaa6c7e32a21552e8a883f5228916ae2cd85ab09995526970827aa71718dc496892726964e2a9b2c7b726c952eea5d846ea6af08149ab5547834e48ec10188c31102086a462d3a7118a48eaaa2c5150a8d550e02080e0aa83133c2885525a4764fb6a92946ca61f05cc98741b5836a4fb294bc4cf090e4a5a5aec5b70b822d72a9fc1a303422db2a9ec7b50f622f4aa4ed49d0fa132363128c8ca72b1e4c9ca553b8e721de247fc7b511fd54e63c9918caa6f36643618d86aa6b1b0c8c1553383f6500aa98c9270fa154be2e2807d282d54b63d89396a43711943c9921aaa5711948bd5395a72a159291dc1a7247554a6408918caa4f136430055259102230aa91c8c3110248d2987c60f261d515e2439456aa431ed49a6551fa4f6210aa8ec60912b9546e3ca87931b1d54660ab81ba84e7013c34e827296c716f45b140a183420284a01551780a24aa2a2bc07d28ad54562ea863696c716dc2e28b62896b131425a85aeaa271ac435785aea6a31a743d3520191ea13aa8dcd1b906c64d428dcd201237153d6a6994f4aa23310431b54d386c6534aa87c6992a1d23164628914aa1f0b7413954f5a9ea459aa86c7b1269951762db87970c1a5172a85c5b70c1a1e5c3da945caa1311942b355058fae1e54a1555018f2a34963eb8d250ff936f63d887b51b7953f6a4987cc9b831ec43da8dc0a9f71714493934b0fa2163c0e454f981e62caaa7bc0ab056d53d61af912ea9a70dc489254cf8bae1754920520186be4802a64c2c105bd530e1608400a88b0b2433b53f7918a263a9a6c5b70f26183ca2e525583464cd2842cc8f27d140662058bdc9a3b4a4c4554b2f8f6a4e5a595d0852032047c862486b89da533c435840d08323472435c86b299e13b4597823324aa2cc458593f703f61ed42db81a70c52153c91a887d0b222cac29c8b269657121c2938b2aa4ab5404a674c41a7e224a261bd255274d071699994e683370f6c03d81c4832b066c0098194965f533c2768c3718822cbc9a693f7a7ee2c829a6d23712524ca49f48419164535363c987cc988353f4a7c84171a3d30dea6194cf186e2cbc5998793246e10344968b23124e10bca828b20986f533c61b94f91aa210bc68f4c37a9fa533a596c40d1a4125ee0b78c9290d7533c276886b186e25ea560d24528d925ee59682331882068411d8ac1269a35343d885c515460f6c9dc86c512f54d3620e94f4986f13b4a67886b269a30dc9fbc41729e130de27694cf10d64d34119823b186d4e1e3139386a6d3189c0b7861126d14c360d081fb0b7205bc308930d0ad2242c48a927710ee4c9c10d4c3789da4fdc20b840d186d4fde276890f082e4dba9a6c23304764d345908b0b03f629dc0fb8b3310224fdc2968b27034e16dc3c987b50d861f244b39277039e34ac28d8b2aa7ef29dc3a38717288a2ca29b7c40d156d4d360b7823304764dbc48794fb1869243e0d081fb121e21cc9a6811927ed4dbe9b78c92a973510461e40df8096037a05dc0bb00514dbe1e48ab490d7530ca6784ed10d64dbc6208421297152fe0898516a97308bca5c8aa2a6df13b49b794bf165e53dc3c9896929a552fe91b8929125624b4994892726461844a7b879329aa1034599842f16454dbea5f8b2f26de3442a5fd237125a249c495932312524ca430894f916161e4ca6a84291665352e38084ea9a1f104c67f486ba986533c2769509165a53d46a5886b082633f4a5f8d0f034224b4493950b02c653244c2550b868e0f7c1c6878b29a5542627686112a022cbc3c9840d246e2c8c494892b125a4ca4991892729aa541e20e8b32aa0b15d45515503842a13aaa80c16f2992324aa7fc6eb256953f60b794f91a2253ee1e48c92a9f321ac49594f7a4a621caa7ac40d1a3953c62068b229a3f103468f54cf89da533c11d823315e22e9c5b494f1173610645ce87fb08462eb2a78c7930b722da453f94f1173a10745d694f38fae50aaa78c1a128da21f49a58aa327730f6c9dc54efa86624a2a76c4610c01533ea6184ed15e22e9c5d494cf08462eb491b892d124e1e4c3d894c90f99533e5d48ba7299e2bc2a31c79528c553ae34e87a0a9d34cf49809236a9cf181431b54e58f26507aa71c07d0d8650a2a70c2031252537e93b9234a9bb230c46088811913262464454db8f621f32a5fc92d124e52fc9ef54d98d2a535e3728676a9ab1f5c3d887f70f921d2440154d3954653461ed86c50fa551a607994690a21533e91b892d124e4cf45cd54cd8bc213aa090c0f30241532e079821aa9930f6c55154c78e022e8aa62c29f23cd530ea618b2d0b7e352aa61c5b90b662cbaa60c31b154552fe3628aa29a4f01ec69354bd84c652ee472888ea9732b045968d0f1a961cfe03d86091a4d1cf639f873d0ced527e406871b293e) (ReplayFast.packedGroup 6 0x19c01455f19e0211347d555ef80be09daae8c27904ee1aa402f8fa106123ab27ffc2490b4616942d3859504be096c96a925b00763e9428186ef1dad3f76124825f04b60974018803b0d021a2434295d11dd20b6c7438e2d1cda57ac74b4ee99cb63ba47ff8fdd2bd715bcada55e786560c9c317862b10363e22af2c05f04f557467f682db1d1556fe356862d0c5e1b943ac8744a4870f840fa4f7d8d5209ea675c6e32b8533960928ceb19c93a3e3a395b89cf31c2433b4ceb9dea113479f4ce5824a18bc31588191e7d32fe1f08240952f017c353827a824b049416895d11d361134317862b10323a6a22ac6a90e9656fa10bc1fb0c16085a092c12508aa39e4ae8862b0c622a5c2208cbf047e045c19881311cfa39a405595c3063e194437188ad1d26209c93c830d1ce932feae8812508aa179c54b862d0be218ac11a8cbf05ca0ccc2a38549097a141265fcaa50ed63a6a552c62f0c56205474d4a978c5618c40a3824288ab049422a8e7d2ba218bc3158e9b152e114c40c4a979d3617d42f985a70b2a3a0c2218a9703e60dec200844d2bb52a5e74d862b0c6211341204455824a5744317862b0b4e18c42ca82d91d1e1fcc74d8e9708aa206c1c18387066a07cc11f412d83e60902092c5f50be618ac16e82d71efa3394092812d08023e341fa8cc2824b0b7416b8ce51efa5744092812d0bea17cc2008f8d07ea32fcaf3412d9f3e0df43f98fa4824b0b5c6728f7d2ba218b43188ead025a02c408a8063152e049455295e50c5e57ac6634aa58bea17cc31585a70c62165420084192bdd04963168631185204944278855039e24bc31d863d0ba6490a54bc2d71d5a02c4318862d025a04540318a9719d657c4a678aa4abe318ac2d386310b2a577455383f51f1a107caf7c37b06ea07cc12255e782822a9aaeec5f50be6579a921c57d0a1d33ae317814115612a5e3188141152d2a960a08aa499cb3394aee8ceb2bd61ec492155eb840657ac4949277043d57ae317862b19de539e2de863c99d717d42f9862f0c56179c2ca95eb19de331c200834706f60df465b933f034e539c67555eb8bea17cc31595e5198610041a38cb5287b069ca1e55e59882163c110927712525792af3c347080157962bf863c988318243eb8c410c75539e2d994e726660882aeec5f50be618bc31586310bce16546188c2d2bba308c200834706f60df4610933f2bcd577631895ec99cb3df4ae886312bba04e4af295eb083232fc67295ed881a2d9a672c62d0c5e18ac0798ce719ca4f9c5c755ebaba257a63158631048532fe3168631184603cc65f55e7a65a30aaaf2c2dd0c5618c4af28242abbb57447be95dd088202ac16e82672bca047472d86df0576227445483210e8e1d2c3a78e5f112a395aaf2c4410156570c18f86510dbe1b8c456882724f25752aeec2dd0bea17cc317862b0c620904aee837507c2100421f55dd8bea17cc2d3859503e60e1c1bd84012bb6110c7e587f31fa5576e5c4840d19713df616e95d10c5618c4aee95e51efa05041214f7d9efa169c2ca83e52bb607caaf2c1390c5618c4121844d1f11578e36595e1924a225aaefc063022957763158631028208faaedc3870fe63e12aecd5d91ed60b5c73c55d985960b4473e55d79cfa0bec74955d59ff60c347ad55d38156570eae1831eaba3099c73882d105ba0b5c77e8f151e02574c78484432ba23c64aea87470e9e225478855d59e023c2422186df2ba9574636f874b064222a444e82b907ea3c141be95d0abab0c84454889d057602ac1888ea0aba73c541c195d18fe63c72ae7c03704b50e6e1cd8fc71f220a8479855cd8b9e19221cdc39b1f360a94795439b853a0aac79b43998736163c1cc55cb85420a9c82e40cb807211bc94180caab931a8c340954f2b8f00dc91655c5897a4a22ae1cd1d0575570602f86a72b7f0c8c94d827aab7b02a415d55bb8f0e0d4aab7c041025655baadcc6e50e2156de03281d32b3956d62618691008e1202ad9c5bb0c7956c62be858d0c6e56be999821c8f9f1ed436487ceab5b17043619484ab57172c048818b03dd56a60238691098611fa8c2c6eb0d320b4c38a4c8fa30a456c3a7917e81cf0b4402580e694e727d436189e4942f1ec464749b9937246948c98297208d26e64dc828b054641424dcd069051a470a4d4ca17140a26a453795a914e526be4d789ad137226d44c895a981e64f4aad3c49b0d9d56965fd86c51715568e5ca86c31715561e65486c31941413682682a1052a0ab4820504dab0e0a9c147904cab0f561c82155a18d3a0e0c3d3559fa06e44ec1469128a79f4f3c551559d80860272acdc39102b60d5aacccab7173a031c68d559789fe151aacac20f0c01564e0ee8096ab231a6494753b7a76e2e6aac7c859126907162d981c4ab1b16f4a4987ceab17031c0945589878e5612136c69d04d9561e14d918eab0b16f43629583a7d618daac0c289154555fe99d8198aafb01240cc557b8c32171c32455798d5e1f02abbc1632ab955d63038636aae70134ab75571823a434aab7c0b101c155b635f85aa98931ed462454ef809e014c2b954cf834e1ed42de94cf280353bc31b5347805e500c11085dd03f608040ff80590b2205fc22d9346a5f7249c9a59400a4ab172491c92fb0f16058c92a439f8496093c1cf5201a40224aaab5c87f120a)))) (q (q (ReplayFast.packedGroup 6 0x50027afc2c11cbd3c3631585a70c6216541208243011607ca769c01d0ced3afe41180c89d773e842218fce9d2718ac6688b890c1618c461281fb0c5e38c466a4e5f9cbe3a1e65c862b19a218bc66a8631184a4f9c5c44e638c5618bc5c98e63172d39b609892e70586030272fc6311cbe39b42028b669cdb18bc7368405172d39b63158e631cd310345c94e638c1225aa72fcb870c5e331c3188c230c56330c30581fb1c631f5c9984ce58b4a18bc2d38631087e0c2c1db4aa58c5618c41948242943f18bc2d3859515622c7c50f92e703e5188602d8f7c8a0718bc318843f05fe0e4cae88f46848b0bcc1db41258efa0d02056c0ab05750016672812506b23f7418a8005015a00c412d8885110e4a8c44e88ab048a140c1748e932b7e18847454503824a33947ee8005015a0d64018825b110a4a8c44e88871156091416a8502915b18bc315881c8a0718bc31588ad063e0c8c22087470a06207480348ad823a0c14317862b1d7e140c19084411d8a1d8c40e4245862a092417082df115a2a9471895bf0622091408e8eb912763a9a122c6e52b7e18b4317862b06461d1c3a286a1048a24ec27f8ef90282151a718c62d0c5e18ac3188f5f00b609dc13d83930ca20ae41f9843f08820c7c19081171cc52a96185862f0c622a9475f811d25a20c7c1f983f508823ef41da843e915b3e04adf8f7912760c347a140ad800a3f7418a8ce5024a0d6405682e105be38c47c08e5f115a02bc75f864b1ebe0104316862f0c5618c472d8ff10d0209744428887113a22ac96883f307ea3ef41da843f08820c84731c7472b2d396e0338e358992026a057c62d0c6202ba718ce351c8a0c44718864b061a3902057c0b1015d38d6316862b09fe1d7409e8546954b1b94316862f0d6e1d743a240ad800a33941ac80ad05aa3a4cadf8e8b0d02097444292a30c4318841818e748c431a9c13d805f061239a2056c0051fba0c54672812506b20ba4310888711560d6405681170646188444292a30a06397c456c1391e3102b61ac862d0c5602b419087470c42221495185031cbe3fec3a78ff109921522281c7470c5a18bc37883030e8a0c2435086ad048a1d3c75d95e51eb509167ab95e51d7102b622083590c5e18c416086210886221412292a3060a10fc1838ebf072657ba002c005060a0d646728fdd154a22b400282d5015a398c2818321058238d422084430489140e3a585031cb538d671a92e10c41398e08b813d06461d2c72d42458c5e18ac31882ff087e3d3c77c83e1048938d631786310d5257d413c8ebb07261d2c21f844106411886124825f04b6097496a803b0d021a1473645038c5a18ac3a3874b0e9a15242648fec815b0d64018825b111e20c4446883d11c602d416a88ad015a126c2818621022e04bc19180870e96016475d46218c5a18ac2a3874706420c8c08e84410c5e18ac40c83051d89140e018862d0c62136c06d84fb0a060c8c043874b00ae01643104503806218b43158631023a140c121823f088206f419080890e96015c310c1151d75140e78a8f0d0d0a11ba056c62d0c5618c405684db01b615243a383210882090c78a86dd25e902b6316862b0a863a1c2a0400586b233947ee8aa5115a0c5409282e1000a221444692a3113a238c41e85031c6a00fc0568e630c413ad637182ba9d0f1d1c08b83229cc701dc31685a30c56165424d84cd09fe1d9c2a38117028204bc04380591d4102b671a803f0d161bdc456862109363ba405646219cc613fc3104e638646045c316862b09fe150a310c62d0c561d1c2a040af8256577a056ce35093611c4237854f0c1a188473186e305720aec05780ad09d623cc1fc891a9cc739142648f789c6b3a1c3718f748a0700141ac804d0a061a5c23f849b1d6a3ba471a400586b2096c002825c9c6b1a5c026850308fe3b4c371848306b218ac31888851116227442f82bb0146000c7318e35031a038408b831f0882090425d8f109d6b0d6424d8ee91da61b8c0188eb525c6096a774c6810e9a1a8caa7825c9d6b126c1ac803104b62234447883d124a3ad43408ee18e9a1a8c3654eb59d6a3b4e25d8f789d6b126c02682bb0146001c0438e97822e0382743cf7511220aec75a80071efa0c2c7a94e63809a140c241847f0aba398c72284c31ef1398e15c82bb0146002c0bf80e1022e101418f40058d121a04345864f0c9a19e41ac802b00060014018803b1d0e0aec45088b71cc63b847f1837f1f660fd41a24e638a0611fc71a86ef1fea56a47314e359c6a130c77248ad849222b4454927b113a097c12d825d000600c401d86790c9a1a0434486851cda0b5415d8e879eea3b4c7c285030ade545a736cee91fd92a967ee8ce506b22a943a38e87115a49ec12d8e6d04b93a1e317862b06423a6c22088189cdb1a2474b86811d161a2c7438031007638b4af58e6c9fbb3ffc176835919ca3ffc7ee8885113a579caeb95d50c960bec17c8ebeabab5754afc55d785f63e02aeac0ab05761b7caeb82db2ba9579e7ee8885113a4a8caf386e311220aec0038f7d2bf30be41798ea69fff339409283591cfa57e41708f6b1ffe2214951889d2bf63e8418683111e8e192c75655fb8dc6224415d8ead000e0c2c7be8f46abf339f4672835905aa3e7c342825d2bef2214951830505fe0c1c7568f471f4257d602f8f7cabe7) (q (ReplayFast.packedGroup 6 0x2bc168831299cb001422a8f0d1fc608544f749fd8ebe22b2140c393076a0c2c17f830d1dfa3aea092c155048a00141a683591ce229ac1c985a70b2a07cc0b195e90306063414089fd04a63f8c1da8ce505fe0c3475d81250632110c7b88faf07ea1dc452c41258c563ab47c68f6b11220fd445089db14a6295c45b8125262927f62d285a71fba0dec1db42818b46169c1404155869a29ac2d185a70c6216540aa89fd13fe3b240f995e903063f8c140c281020601d2764c63113fe27f42fa81dd03663b22535c62f0c6210fa0aac359000a0d34738862f0c62055421f8f150b4a18bc31585a70b2a0edc12982811e4a07cc0c18fe313c6292453593e714cd3c962d385a5076e0a0412985f50c5e18ac2f3859503ba06cc7f18a4914d6299c4b5845d0c0a15cc5324f15800a169c2ca8257076a0d2479289f906fa0dec78c81f31d9e56d478a8f479f860a447a94ea79d4e0a44759415586b200141a68e710c5e169c3188595087e055412b83b506923f744fc837d06f63e940f98ed72b6a3e5478ac56314ca3b220aac6310c5e10fc1c985a50c56169c1db8ce51f1a0bfc1868ead1ed63e8444883f51142372c6e788b70c121f5c19f8155266139c631786311e2a3e447cd843f05320abc1c98f471c920c2c17f830d076a07747568f6b1f423e347388ed69e2b18bc3188ea103ba10fc1c98a0d06160bfc18683b51f123bf41558fb71ef23b947388eb89dfb3b747598f711f5e39c60a9889107ea4ac419f4a0d941a3d3c14a8fc6941b0a441558f56869b00142fa85f3058257742008257069628347fa8ffb13f20d349688ea11ce23a4c9968ec99cda57a2738cf1500090d362f985f5058210047fd837b1fea2834aee83f306b20d3417294c31dfa3b244bb8e70a98718ac2d386310b2a3a4c12181f302624b821a6cffb05ba17cc2fa82c108020dec7fa862b0b4e18c42ca834d1d26090c09c81f2869b17cc2fa82c108023fec4fc8267141a0d3412b95dd0be24cb4a6186770dea1cc436854c39fea00143598f1d9e3a3c02996c62f0c5628ec5358a65265a299a7fdcff51ff552b6333828500514bd67958e49054e3e6a970d5bf200e0c4c96ac6b3050d3fc67f892d18c5618bc40c8faa9fff0a1c1894a0d8c5618c47fa8fff04822832803c06700c60c4a7ffcff50be617d416084010696095caee862d0c5e18ac2d386310b2a3fec1bd81f103e6090c78681311cda04e4333866d05ca0a1c18987450eb609127fdc5f30bea0b04200834d04ae5774002839b05c23f7434686b3050e00749634ff58bea17cc16084012bba0014317862b06ea0fbc40c8fab1fe33c8479f81e5053e399a7f1c5f50be218ac2d386310b2a09041218e6d03e6062401482c3020203540604e6d8bea17c409c8e6c9fbb3c947c88f2b05163d1a792cfdd1e4a0a747a74fdd85220a247984fcf8d663ef603382869f671b7c15d4ecf9dba0a447674f899fe20aac7e74f8590323c82511c1a114453e061568e3c9eeb4bb41314f63806e098a7afcef91dea0a3471c4f1d9df20a447844f199fa60a447b14f159e220aac7844ea19e2a3a8472b4f15855a0aa47e34ec59d8a3d1c724828d1e553b167628289052638f2762ce41053e3c9275fc6dd0e093a8615582ad1ca13a4e315863104813a1e73382a31e7d3a0e01a82151d7d39d62268f089cc73fb43f98ff49a3b347419244559d060a4473a4089823201640414005800a022422a83590882106420f8e871d2618bc31586311d422e5c7318b669d430014044845508323a1c1ac8441083e10347494e639552398a749c62f0c62331c6118cad1272228c466893108293a1e7c4844d1df932fe224844b1e4111560448327000a0d6422a8cbf1e5657dcae74cbf86b232fc220830505fe0c1c2268e86997f3bd418282ff060e573c7508ef9197e3c6222ac089064e110400282d3060a0bfc1838e93089a3c047508f151df23c6408d805f08a93a4e7d58e87a00e3b147b395f525364aea731ccad196a4f9c5c24aa98f6e52b24fcc5e70b2a0dec1be933e8c971d34190450389361502044c9f906b2022419495e91dea0be417682f31d423bf43258ef881132aa404489f9000a030c1ac862f0c620b7c160843f05fe0c1c18283a31d76398c2218f2b0a064b84ae74e639e623acc7a795cf197f4b84afa4aa993f20014061862d0c5e18c46128cd5199a32fc16f832906562aa4af48cd301e61c9475082fd1e3132fe1608e86811302242fa85f329863a1a50fc62f0c562062044ca1b0c5602243188cbf143d397ea8f80c8943f27e400280c30b4a169c1db82f305fe0b7a122cfd708863eaa044c5a50b4e3c140448f0908863c041228a1b8bea17cc3178631298610fa044c359000a27e477a95cf111a20f4445885f110a22cc01b862d0c56286c1c28f1d0efa287c2028345068200241c983ef037a078471c80830112045c08f849b1e020cac2a44a1f8c5e18ac5c99393172d286e1ac8ec9042a054c0bf81790b720d64317862b0c622e4c5b38b970c0a398ca00833e93f317d42f98e5f13f20dd4a6149f99d26397c1328251000a030c2fa85f31ebe5774200837b069627e450d832b115a3c8250dc9f9141b3c042218f0893f317d42f8862b0b4e18c42ca824104863c340de81f3022e04c404a80c10052287c5068a1b138a27e4508860b0b76) (ReplayFast.packedGroup 6 0x324278ec5b526353c6612994ac9e2b1a3c44a4f0d8086564a77ec2a52b953be62d9940a9de317149ef4b5d8b8a505a3c1c5510f052a9634d8aa481cf02d4073425f8b8a2d72124c24904bd250601c89409caf171c72b4273870e09ca2efc7250bbe1ffa772c2392af512ce2aa92cc893301a425984989dbb133c309924a8e631cc41c840ff845206ac0fa80ff25cd3b5e0408e669da73b4c1b58371234d3b4e907836723693b3e333865f0daa3b2629e86d09d77261c99187f69d73171c30c933a9ceb39d4824829b054e4652756c45d0ce2197c2e58573267606343d14ea78fde1802489c793122539d683c91c9051a46c225fd04d1cea12fc8c9829f20a13a8622e845f0ba2133274dc5ab24ad3a4e9dd87fc9d170cc422b43fd87fa1802743c62f0aae117c738c7bd1ce139f629e80969ceb413482f919b051a46f2738c1af0b5d07160e2821c9cdb0f64ab44e67a74223ae47587569cc756e438886e71019244e30789130ad1395e30c85729c73031c61e4aa58ade120250fc5bd26e128362ea85e326a524ee2e2908527bd1cd61c886950e630e243c387a08beb1d9c9654483809a1a5c241413f8e6a1cc433b412d8f26333a002c12d000a13b2096ca0d027e04b22cac25704aa1002137c6f50ced0916125893a827f287c2ca84410c5618c409f8e57143e09bc2ca8441000a091409d83390bea3bd477c8f210ee63c441478aa2848b395c2ca80051c7209122fac5f50be60dd45524e399df238e47af829b1c923c4272fd2ed0689395e1798a1e9ca3019c04b4a1f9ca2397c122826f0882395c1a383ef0882287c7f8434d869a4bd272bc5f50be6395a72fc26f0bea17cc1ba8e5785fe1002728c4410c5e18ac40c800515463d9c7d5828905260a5479f8e6719ca3fe2137c4410c5e18ac318843f04de0f841208a0c9c9b012cac8413f827e090a724c6932519391697195ce9c831b8c15c4e3d8efa0d122cac4410c5e18ac40c859493f30a8455145e7806e05522caca0d088216547d5814b2bd116561378e9b000a179c2ca8aa31c7a3cfc1c0838324fe3bc499f900b13f23f9a71ec289053e0a847b38e671ff227f61d58fce84df2834096c9fd025a09160028aa2825b110400282452bd205140968e3d04a20e1c1bd826f0d263f5c73382af1ff138f67438fd699cb1a4c65f412d8c56169c3188595025932fe022928e954b0bb42004a6b911a20f40414a0d9e4227f62208a1e93f308542b18ba6915b104453f45f18d123d8a002c0050be23c82002c005064e0cac45645f1800a0c9c552439b858a0b0ca568ed3050d0d361a68e57053e3cda1a6c2a11f0104963598454800b001465f812485031adc1434005824a0014140839b1fba1acc1a68067083e0a1a22ac76525950d361a684551e560a8c724445585520a7471e434d9f223cc414f8e50850304941408e751fad0a062f8828105ba0b4c002834d04ce0aac154829114d633945068e4514d617c414082dd000a3b3c22a80050be239041a6828105ba0aac53582d305520a446728359024a28342208977042a0fd44fe89f906fa3c64ada8f470ac60f1c5e64e4586161acc97086d10eca399a506ca0d1d163b94185830d042a00d475c8f8925a64a2c4484ce59c8a3d0c7e78f7894d700142f8829105520aac14082d3069a0dec1e38125083218bc3158a6b13fa0fd46d393931b4527f67268fb713fa3d2a535ce451e863de44fec30b25c117c614082dd05a600141ac8f911ed639f405485f106f60e1c7c68fa50efa0fd415b88a1116e0f1c1a045f185020b7473e8005069a049476b82151f22169c2ca8a6a850300141a6812506b2169c2ca89fd06fa0e1c1408f911f3e3e3476b85f12bb20854535c3db078e2bd47d5844d03e117c60a986df07ea0ae445088b7078e0cfa140c9fd06fa169c2fa838702c200141a6826704ca09442f88ce51cbe0b94731828114d61acca568ea101ae5712535c45d070e00141a6826704ca094431585a70c621654143867700ce1e740f992a901b608fc5354e6388ba0014317862b1cc6006414386b3102a3f5c1558ff89cc752b401486d100ce3a8272fc2ff0be13396133834d13fa0e1c2f885950bce15cc672806728460a1a672c00504ce17c475086b30da21dc47eb82a91ccd17c64fe837d0b4e17d41c38161000a0d3413382651d9e398c2f88e41141a0b4405783130d5a1b443af8e5e8be33d1c67285f10c5e18ac31885e708aa1414271821518062dd460394cf1791398e7208ecf141a0944317862b0b4e18c42ca845d0986398c36a86d703e239b439a809b200e018c1688ea708aa046c10a8a7b15062a54a678a909c83390414882931ca139067a782a91c81398e26195a9013e14dc36b4ce59f960a447ad49fd800a04941328267069a57c44fe8ce50da228347de8ea099cb33941438f1d089a397a672ca6b089a339472fcfd705223d9a672c01900ce0bfc75082e50daa050429780e094d73c2478e82a900ce38e24fec9fd0fe63f2c15582911cc61acc7ad49fd9fa63c6415586b31cc50d3620f8124850317cc2f887310de90496092862b0c5e3e120aace5f04c50496092834d0c5e18c421f83e11d250496749800502aa0f5c1ac8005069a39c40aa824513fa29ac2fa812503ba06cc2d285a71f223b741408fdd076e09441be89f91e3256d47e1856319ca))) (q (ReplayFast.packedGroup 6 0x594e3c99408992b22fc4b38c94aca3262c48294aaac9f030c16f54a78b6e529a976d2ed04414c4e2b2891124a6497c4b49312ac9b1b142bf564b81e6133c9f2898b131a2414440850f0b1a0882379c6f309b1537ea6f8966ac9303cc26786130c52080c3ee821f25ea21ec2c38918ac8f118c25156458d8645f2b21c48711d959063c994a0a9cb255c3ab54ab899e52aaa5ac901121252d448c449f893e5392b1fc5c726a954c6a988c889b271e546c9544f91ea4c8ca27563d909e049ab1dc5c72aae57aab1cc6c31ae958de6fa8e070d86133c4195465924e4fec3e99465094558d61ec81a10f6a54c44698444ac6701f4b18c0f3090e515497c4a51880e1ff4a1a879314a150d61ec85c50f6250d297ac62925e958be2c18918ac5b25a447a84e4a5eb133c07992f50436160c48c887aa75f4ebcb14962b88c61e2c75c56298b8a01f436181cd25e215fa100d57b0a7e205a006c06103fe0804006885f02f1589e3da83c30f99589639c8312aa630f64493934b11823bc49188e6d25f20e741d0877d02a60d1445a82448ffb0f640d085c50c521ec43eb87fd236226244c6896710ca22043e692f903921e4c9a348338ea220cc4ac858b2a61588e2bf93c70ea119ce33086730f455886025941ea92f1964a4b561f86de46a2b0ec65f0ce21e8ab0dc5f70a2d586697b8286ac2f197c33386d0ab271964ac956158cce19c43e08fe69d4f19c433684611d4d584e32f86670d9d364e3c98d92ac231d8c28b56098c52080c3ee8f9495cf2ac4b048ae6ac1f1b148c1560d8d8a288aa3ac05328e92ac65588cdb2c1701f481f56098d92020483d56078b22247ab02c6c90f621f8c9fa5603870258060278270abff53741ce54358f9a259c93b9329286a500aafec07b1445566e26486d68717566c1c555fb884e2052afcc6c522d957de32d865d0fdd579e0ad83548e2b19843378714970317145c095e6abe31e143d186590f8157be9a7923f1d7157ae2e393552796395aaf4c4bd24da11fa907d20f23ca1d3c90455e78b8a06840e544ef84a2095416f44e989d2174c2775495a4625254a3655df8b32166c1db55dd80f61b1479855d98d8a1d5aaebc81122e9575622b95d1883a2052ac3c7470d8a561a9a7c4bb269d572e08d821a86ef056c1bb8352ab8316dc9bf55bf8fba244aad4c69904e156963758710ab471a3ca4b86d0ab2f1a3436795938cc61c42ab8d03f2ae2457a199c8130666115aac8c7f3243d562632d866b0f4555b6079850eaabf521c96f554f80c6025aa50c7d7294155063da87b1196d542632d866b0f414a3634e82d72519469e90291a7054e41aaa80c29d23dd534620f8356a41b0ed41ab51e3a3c648143a6920ca9871a6c02692a8a95b521c3554f898342532a4bcc7dd1f1225e2909d1e724261d3490554a19d764f92a47c7872661521e32e866b0e213e263148f88a8ff0f6c3e65429877a506299ac7b50792069c99a40e3816a038aa0fc69d04e150663d895008d571a543d04657873a0e841a286ab0cad322643e8c88a82f0f243da8927118248c41ce878b06760e3224ac4950a2d50360a9834495832b047a3540b890e4bd2a04c6c90c1a11943d553f1822200a29efc3d10f994ee67ca898727c94ec63838676a6ef1a5ca8b53718f4a36448c6532d8f6a523a7cad32324a6184c2db87930aca4cb47ca536388ca5022998c69d0f45123628b848d0a9536463c987951b214cb626e87f6a63749b40f7531592b623527c6c7931f194c3e3eb93e5130e262c4c7932312b623643fb87570f8e1112933d1c90b02499a43cc20310f24b3297ac4cf01e6086c976d43f0a1d4b869e487d0a5634ac48fa524383421ec492191b1a4ee4ca48d84f4383420f647a1923112ce25cc93b88d925c14b9e0d083d923924f944c4898d2696220497c811d04414b86110811d08894b468fc864722b94b361019376a563191c8ac524b8baa521a921c3d90b8a259c43287cd06e639b28e4c7b1088a4ddc46885e327e146c6a0d85e32805465697e941ca10b191c8f3504da4ee4ca410f85e3283541262e283d90fa1288e2e28a2291f71d5c47d895ea017170430684650f2e529a7fdc7c91ff34d8c3fb4ff58f6a1ec46da4ff18f2a1e4c6bd4fe788be155c2d74fe3ab4a1b24ad14fdd81aa03640144d2d8b96061469647ab8b6e1eaa7ebcfd723e61d9c8fa4fd78ee21dac8f74fd3a406484427190ae9f970d2c7e14fc78b2616840f74fc3835205827dbc5930b4207c27d7c59928fd3c6678c82869f5706b403a4fa584ae094c1db4fa18b2e4ec2767c0951d9e3a8264ac5b719293ace7598eb10b5d3e7e3248539102d3e562a7860d1231273e4f689ef00511f2e4e989cf0051195e41586568dff06bc92144678dfe119c272457f8f9615fc3e94f918e4a200458895409f1b18342db86c308ca1eae3d587d29f13080ca504f858b6e1e4c2b287d308c655b2489c5b712253e061c883890f0e0d5a7bcc1ad011e07ba7b8c7010d86133c24388329ed71c046224f678c2611949ca4f63a67e395c3c584630fa649842514f5f8c4e4ca448b85db28353d6e30695089dd30a8477447cf878e1f3a7abc2952b813d4e30594009e9f1ed4ac44f4b8f62557a3cdc79b261d3d1e2e293b89e871714a0f4f3f8b76506279bc5c529a13cc62e294289e57069ca064f258b7a) (q (ReplayFast.packedGroup 6 0x193c5e18ab197b62a14b188bd68f5f101c37c84111462097c4338bc307862f845ec8b870e021eba546c40717b9193e29d840717ba14d42e781bd06b218640c695eb267e004ca77879d06ae193a4e0c4071785219ea02843918291be612f81bd14620d6437c8411001a219c5288533138129462198bd29383173c21786ff07c2270404a8b97152a0f5c18b915306562eb24e0cc070aba5a0c1eb8b9690cf097c22088670c3659d4ae6486794620d6412f81bd0df21044006855d08822704433400d8f26183c2db854f0c521ed41e181a72c4e4e549a6896708b200f493b88bf122e48d4110839f001927063c9842f17922f44380842f17a216dc5c2899f87ae4f224cec153067e4acc0bc4867902e46c460348618d023dd2414c7011a251f6e1f093068df31be4208843318291ebe18c86c5088a4c543ab46f984be173c51884412af61864a0284110866080440b8f9f17fa2f4c54a85272c62303a327d57b2bd61b647f1802b22c643e4894818102a6216c42f88b31116127e1a2864f04c5127643088ba84bf28c41ac844104be1fe424e849f0ff629443fe92e70402267224fcc0d093b097c9f2898d110228c41ac849d0ffa4e24a0181fb1381127612f87f90882127c24e8e1f08d5127612f849d08221be42938afd14ea592c57f46f984be127c3fc8441040211aa24fd3e51312249c3d885b70f261f342088b3a893b097c9f28989124e1fe422088172af611ac2db87930822589c2158af488d71044580425f893e14cc24f852d0882097c40b853508d6027c36b903f156201ec573446b96ca2d7c36193aa84bf14b4546825f082210cc29a8e1d080e127443383d91926059c0b887930c1e153c20381a10c52146c57486c32c524c4c3e9899d133e2b54235896912e2249c2439323105250843d987af01ee03d449087db0df21fda574c52d17ad219e2968dd115d22b5a24ec3d9080e06842968dd31bce2b6403e860f0f264be44328867106a49dc0e7925312e615943e9849d288e146c6f04c0d88222ee25b0c68b04c52ba6ac3851b1bbd2a3629684db0a6a2ba42038411151a06841ec8c0d17ae4ebc5424a8d83420f6428d85350b8e186c29684db14620d64606842f151a0c749d79635178d2a362e281a107b218a45418a89151a1ed497d86c3090e21f4a4e85dd24692ba628d85350a5a10445dc8aff15f629d4b18842f15e9127e220849f2ca62d841ec81a12cfa205cb3784410402149c29c8ae8acfb55ecb37ce2326d6301ab29c49f2ca659f4b3783d9082214e4b41cc150f262ff4a048b96acfb594c24f84410402149c29c966f08222a54607958717f959be2088b06aca7127c22088172af610448d8cc1b182a3e3638087931e87461ca56918c893f127c208840708662f6224fc4110c5238741ec81a10b8a101c7a1880f0a7255ec7c6843317ae2f7424f8bc29f1b10bc5eb8bdd2ca62e1a7a1ce1d07b2101c208843317c21c0421c8bc323622f743c98f8d1e862f5c29d8a84ac57555c07051b18c32171c0d083d90c264bec43e88f712fe48d42f085e309ca58ac3fb4e1d882210cc5dcc40715ed2cee1eb8aee967316f43d881a123622834494967d248128c6207966f14624f944c6933929ce59ca518d66f081e5a1c5dc844114625a0c30d8e1c9467183cae04a31881e5a1c5dc84411462387c5198793082250d45794a3394661ff459d4a3194621ff459c566fad0e103cb37568b8d9215fa70ece1d2b99387eabd8e1d8a66205a574cae91c3a561c70f568988560faa98cc7930c1e121c2e096890afe0ee40f881f502c601dcae0931909555a2630785c112d225bc929925f2b824e840b1807703dd386e278860099c35a2470d86c919c15a2636286c319ad5a1e2038433081e10445d856858fe645f2b41c411176d5146a28892cacff1ed40d3839d11864ce4440967ead03589c4b3897124ee4ce4b3fd2352cfb175c31b56338c1253f62de94fcac6303cc2e087b5034e55ac1105587834258ca606c1a1180a2fec549851b00fa58c460654398b0250e25dcc40f1772357620884071761224e2b98893267d2ee620786130866561cb3e8433081e3574220957b102e149c2088bc11502592c5dc567d886611046ae8201081e184cac3c411177a16f431b892926524f945e052adab0e4ab2b3bd15f207e0a7c898546585820b8a8bcc6c30b82249ca32858b26bd35766ae8d938822101c2078bb09abb45e42de86070c6e24a493b96771b26103c6ae923d177559de8bc86330f4a11043c9918d086620628bcd67b08221e943c9918d2cee136c2078bb5177a11948bc965d08f61a44485918126521b0c9f28bbf101e2f02b3bd6772cf7103c2088bbaacf31c0460b56778f261e94220918d081e59cc29c96758866205ab39c411177959be2088bc09b27181c2de863712524ca49f287a52cde10bc6c9566f888218ccb37567187ae0c5c222566facae4632b36c3d12c993fa67f4949cacd735d41e88cc8acd31194b2e56679b520f1c66456659b660f1c66956639bf2502466955bf82c656fa9e4c3190d8a4f22b30c60d08ca1b0c989565f99761b146e9565d8b6e18342b253c9a7921f4ab2dd0a920c6046486c51c9834e4722976c0f3099e4bb2676c31719d9038e16880e2acb3207c8045657885e206243cc3190d8a0f5c43c56558d2e11ea989c5c12625) (ReplayFast.packedGroup 6 0xf248ba853d103d377e0068ddf07b62e226efd65722e9375e0068dde8c9f16f431e89292652375c006864f236214f45ac852516a651242198b5aa3634f048d85307881a2d0a327d1b1001a193c2068dc48c9f375c006853d103e10346e68701230e564c32752e78f1615da327cdcd0c9e32e2959d2cb230546c68d88dd6a48f1ec42178bf0a36300348b48bd523622f14a67843317e146c65ea83b90c122e2429e8bef085e56143d88bf0a2d300346f04fcb899e51827cfcbeb1e7e2f927bac7b11b013cae5d9840d1ac9387636b91830d861b246694ddf8c1238726ebc00d1bae377c1f786090b7a18dc49493291c3a387e21793c127ca2d6a70ecb8910d22be26efcbe527822d3a6ebc3b91bbe375a6f0c20315d22be26efc6091bbe3784364840d171137862de86090c6e24b49fd89270fa2162c20684ab1712020457c4ddf997221a45a14dd797ca374e2068dc29a9b2cec4b84d139312324e49387c8981b0f44b454bb9a7ca4c445194b3ba672539a037c1a1248e086a035c06f00d52ba6304935295cf1dcc40f4a559b5251b46e14a5180c600a2518c5b71a9927063c99660917f0f5c1e18b84916b184ca2648678b823d9a430c5c128f520be2db87fd8f2615d23d9c0c708ca25d237cd515283516c61058fca82e313eca40400d9462110410c800d02e21fe43d887d727ca20644c4898d131e230499c88d929ce10442d8843f179e0f0c0d38f2b074211140758275062a2ea45c982c106320a541898c170ec2460a2d8c39327ca263499c94e7130e494c1ac86f9037a50143fe87db21fa1ecc2d883f3068e30448b4860f0f2621842b247fd82c628cc60847b3a7ca263499c94e702f51be69f2898d2672539c1ac86f9068e45a412787fd16051be69f2898d2672539c1ac840714aa1ff45a44171801a05c437c8411001a05c4219817a8df3104460c417b880e2f7a0b8ca3106b205c41cf817b0c0710445e9449d9172054c24e439f880e16f431e893511b224b44938929117e49dc3da83c3073d05ee219817a873f069cb3f9681246a0e843e8844504421e340ff805f0d4e0a541a288b504f505ee203841102f60f0c5e1417b8b7a18f449a88d9125a249c49488bf17861ed40d383a10fa2111414a8b8682e305c40068a3108820e4ca028407073e10bc1a3881922d210442de863d1256494c30481bd06b205ecae08c1482f722e40a988bb105e05ec0bc803d1df10e7e2088171073e0f5c573439f9462101ca0285bd0c7a24b4493892b24a618245ee87932b8215fc0b187db0ba22f5c3648b8682e31044006860302e210cc60c417182e22c1c219860282e316f431e892d125222fc93b860302e228c41ac8a510b7a06849a583d9039a4efc31487b529d20e7a301c1710f662ee42de863d125249dc4968a3106b2101c5e194e90c0505c60b88b3b080e104437c843917c51ece203800d17bd1be61ec84070b8a06841c9874714620d641a388670c7a24b4493934b277e073401786f922ea45a40a988b9117622f4417892502fe1e4c77c918d0afe1f3433f838309421ecc89882a70d9526763f8891890cf00342178c1890c300f44ce46f9801a110421c881882e30034220881f138205c44338c0c873f0e7c9a3460383424d2c97c83d92ad217143148bc313aa2ba20b8c441001a207c51883590726180c2ae8793231a2cec1ec8407192645d40b883790706341c8b491312306218445c46039382180c0068b3b08222ac41ec84070b8a2a345ef8b870c1218f443486c5125a1be45eb4b3b882210e458349c18882003440f8b3b0882219c20889c096770fcc3018441001a207c518835907260d1c217916908222cec2ae8793231a2c1c1ec8c9322ea05c445c83831166341c898888523062d963408262967710bc60d8b0707b22cec60a4b5f82c653ea59dc5c518322e5c304863d10d21b144968bfd0df355dca7d460388221be43018441001a207c4338bb895d31ed49a346038df21044301840717b1180e220800d103e104437c8ab10e02461cac986030f7a398c34691830d8a2b9e2038b869563101c5f046f98882003440f84110df22704433c3d910cd27062198b0690cf0fbc8ba46f9885e306c37c91870e02301a37cc42f1836564c301464fa596583a301d2cb2c1e2e5a12fc7011aa50036518835904be06f42e7864f0f624f944c3898924a6249c30184110a661be42db860f0f2657040068866933f36dc5548dd68df310444cf86f91801267e29c85cf0f624f942088989124e55ec30c818d1cae4cfcb1d95eb0eee1dac944878b24da07b41dc87cd05d217045d046f98a7e149c547964b1811180e32793e51312249c4c392530f621fe412f85cf1462110440b957b2b9a180c30d86f90b6e1e4cae096270822219e3e6816307ae1f6c5c246f9a7ca263c46c86f90772111420887af98260c645c846f9882245d46098c010e02110c987464f84be06f451883590df2104432787af001a101c5e1855d0b9e1f6c5f18189101e14e42998bd708fa54ac5ec47af8c9e097c51886f908221ebc2038bc30a7e149c29c8ab08f5f50145ee853f0a662a3c60085272c923022327c4110df2097c0de8a3106b2193c00689c10b9e06bc2038be10f5e2f642968bd70d86146c98c8bda8f5f1e4c20385b70e02267c5c3464f880e1ebc12f851b0a5a28c437c841110ce))))) (q (q (q (ReplayFast.packedGroup 6 0x5354702842f19963d3c6d547d381ea193c6068ccd103e16f400686291eea07ec31e892d081a249c3e98ddf231a52b48c387011b6615d46694ddf8c1200343c98e111b5e3d3c66747d38b7a18f449689271eea377c04a85d10dfe3bc43e993709bbf16f431e892b0c124acc2178ddf0f264d8c7ca87d71bf5377e7088ddf1be93dd630485bd17d63e7c04a85d10c6e287c495892d02c6494c49381ef03da0ee47c24ccd903e00345a88b591f1a2d52606c5bd0c9e00343148c0d199a36ac6ff81a70f6a153c3c98ef90c7a24a4496853d122e249ca168df0999b14f42de863d125a249c3048ccd0f264d8c6d48575199133362de863d125a249c6fa8daf10c2333a606cc0d0b7a193c00681af199a2f9c6ff81fb0f26104c31e8d77125224b41f09277124e4db49dd8df10f921b246654ccd801a33343d28ff11eea103429e918d103210bc9594f75835e2ecc5f58f9f081602549b685d117aa07bc1dc8163248e4d32666c1af0b7a00341f0936d0c7a24b47ba892719993dd66678f3f199133362de800d035e0f849b68f9f0c7a24a493b81fb199a10347ba92b3085e20649dd918d0f920a9415582af2262457c81f869d008a0cd494752b39b923cfc6e14f7587c245d42bf88190d9210bc6e14ccd801a1e4c6fa86c9081a3724217881923061fcc3b39186981b193c07a800d16a22d5479f853d169d247e036828692131ed41e393ea8c9f0034484864f103e303448f8ef1199a38046be87010f2a461caaf918c999b185c07a800d0b7a18f4496892727321f4c6668f751e9e0ef464f4f7587d245d2666c4131aad1f4e0d7842f0fa60ee49b68e1d2cd51f4e3e986c51ee9247e606864f103e003448f8e010e0233448c386c52b264aca48fc0f51212193c48f881f001a16f466683b9275e06340f680951c3a599a9d7c63d125249dc0fd923516814eae34b8695267533362de863d125a249c07a89090c9e303448f8617001a4eac2198ff526be56146668cc8a75716f431e892924ee185c8b48f4f28da32e2606c64f121200342068dcd181a4c4e2098d7e981b003470a85bd01ea2d64a028db31ea610cc70c464f801a193c98993ab181a36c41de8d7ca7574c4c327800d275635f41e88cd0a7574c4c1dc864f121203d400685bd0c7a24b49fd93ab0b9606bc9b681f52cd601dc2098c9f0d924e842958d78a75700349ccc413166d4c4e3278909001a4c4c9a98c0d801a16f431e892d124e14f49cc8795265a32bc6068da8a73335d464f88611aad4e263ca932ca627193c484800d26264d4e2098d7ca627193c484800d0b7a18f4496892726261f4c7ba86c90a7a4c527bac413193d1f4e3e987d10f2a3dd298ac4131ae94c4e006842f1de3103470fc4131ac9295640c91748c9f242407a800d0c52193c1dc891f1c3e16f431e8a55125a20647fa8f1f1de2172c0c681f10a7a0674b338591090e4c4c7a983c719a94c4e2958dac9de32d047a98b5a9c3f36c46ebc3c719a1295607a89090c9e247c21985bd0c7a24a493b800d22d251b41e38cb8923f0034a028b570b7a18f44949329081a387c5a1464f921207ec006891f103245d4327940514aa36c40fb8e1694ab501400685bd0c7a2954496853d1ea6249c6fd886119a9193e07a800d0c9e2d5a48fc433123d29562de863d125a4fec49380f5001a2d042e5818d195e14f46d486c90fa61f443c5858b2c8e15da48fc909001a247ca02930f0b7a18f4494892d24ee249c8b487b528da1f4465c86c90a7a295248fc0f5001a4c1a484c0f5001a378457c8be70b7a182431e892d124e242440f8bef0e02461c48f8bb32abe1e548c6491fa80a2e247a78bc4921316f44848bb30f2a102c9968bd5178a2e2492393de921350145c48bc510c214f45f245518092064a234c9091106086a07acdd70a6a03d46eb81a1001a11a42a8936b0f260f6c29d8ccb2cc233222a8c00d0aa20f6c6678dd7040210cc6eb8201079203d4006871f881a10e46cd455188d203d46eb800d0aa21c7c6ff87010a7637fc2e285291c0e58dc39288338866384a38fcdd7086608022a8d33d081a14ec30c85c71b8615c465c446981ea3bc40d0800d08d238449b583db19a511a6778800d1bae171c30c853b1bf215c466944678fae1ec47fd40f59bae14d46eb8ef1001a2fbc07a8beb0f262f9c29d846681eb00346eb8ef117de080429d852917ce06843148be517d21b0c2438439178a0f2498985dd0bb603d2233d66117c903d630c85c70b8a068431486130e0227844ee8be517d21b0c8bc84cf090e20cc47b9421123e119c391871f09ca03d407b85510aa611a449053138b8a0f243da949c9baf375c6f0800d26264c5470b531383f606849895315801a375c6f08433261d3bc629f800d1bae3bc498a8db1261e07ec0fb84331c2d4d1eaae838524714c5629f9314a67b10346e45315801a375c77881fb034210e470b93138fae4e62987c40d1b953bc66eb853f1bc300345f64dd7a78218cc2e281bd001a18f46eb8929125a249c6f0930f17de4c4c5f8842f178a4cf49188ef117d61e2c361923917c94c4e99494492623147c5f4530f8c6606f429b8dd69bc300340de8de117a946c61e48cae999b16f431e89292652334c66a94490a4a33328b4c40d1b35377e38086c3230e565c8c14dd7801a2be4327916917aa375c5f28ddf178a) (q (ReplayFast.packedGroup 6 0x455c1529152a95f4bdca5754e988325a22a64c7b7074152de303863aa94b05640c845098b06142448c5499899e03cc30a80c703f6086c234887b10fe23d442a9498a93b12842375101a2260dc4880549b82de0282999d46d2666539a6ddcdbb071952363058636a91351642ec9484a6eb03949ba41118222500a7bcc1cf24ee4eba288cdb7125214423e7c5c10f9d3d6e2da8f5a9e2b17447bc475f8ebe3c52a42c5c1291950fe2e094888737094c1cd52fb87924bea9adc5c126b550462da9410a4ab0f2492a53d78b8252129ddc62729354e6e2da93d6992f16e464b4e9384064ca493b87e31d25175e39293ba8ba7069c9cd41c58b1e0712288c0f3293a18f42eb85d30afa087ca1f956c88d303cc2348510a93b18ec6db89288e831d0428b53bba4ee4ca43ff88010bc64eeaa49c2e52b520b7aa40c07f0d8e41eaa3dc6950f5151c6230845d0a0951be1b587f6a8d30efc22254619002162c2ef540389a21252981c07b2605490699c88812aa2175ca014a0d8b7e06843db9401141a175c920539b8f6e4902981c3c5039936de0e7927701e60886110821f0b1a4e6a6accd59260636daa2fd2030942482aa28c3d71545038e02580e2916322c4191544d8f2639b2a23c3c30889135626a80c0a85b155ca7647358e6a0b9a736c3d72c9936eea7583889ac306847364c918b7a35846488dba8e3f217c470439f8e3e0e7a9c5c3d30f6216f4304938aa7eb11e42b953f181e651aa9efc4631169043608693f0a7973674a678dd4a75f03cc9d753c987b656129d7d4690b1a144a9d3c7930f914e6603f84aaa6ff181c31b892924ee073c9b8c4cf26ab03cca375319a8a218d2926c60b249a085a98ac3292ac530de61b9236a6271c94a2f9308a567544c36842018b7a18143cb8200a4cf18dc980966c8b331664a38524787ea452a91dc6c527c13fee0d4818303dd3e7e3928be89f1b0f2497d8c889f0b08542744579a67e15e42e492889eeb1a5c9544f679ece2c641e88b369ecf0f4c1ed8c9e9ec744c414491429e87013c0cc4df59bea45d2778d2a304f52a960288aa49c3b2f342328bc89beb110c8af4df18ae64f2c99f45d58f6237843e885d5292537863d893f496270f341eb83d91625377e81f9131051a450a2d8c1830b6102f605e814c8df316f437c4dd7834e088246bc32929911be646888d726524ce437c4c958f6a325491d4ccd829a03ac2874cc986321b149334b578f1658fa490c1fb02da02820bac17512412d3e13282de90670a4c310471f879a16f4b4083632cfd193e92f892e8acb49849af4201acda4c849bf40f581ea14c429a8201103e003470e86d71bf2583c66443358e1a0cd417442018a6e03d607a800d0c52193c100856516a237fc2a787930b6e14ec6f8853f1c061b0c38f8dab034e1ed43e48967122e121c2948dfc8e3f380c36181af0b9e14a498c8dfc8af752949bf45658c9e003466685650af61e4c2db853b0e3e59846d987b52cca3d9a38fc57b199a08040068df90e0237e43c986d719921b148c094ad22f915ee2b28201001a2fac6d7857b1bea333c4308967081a4ca46e49359106515ee29d864e8acb3334327857b0b9e184c00681af0e3e126c2e08b570f2659842328cd32cc6159436483b9122207d492f8077169d2d5e38f864f0af6173c6668201001a2fac7088b571c2652dc2948e0696af10bc99e471f8c9e15ec666800d16ae375c29d8df917ca37ec66487010f621b1438f4dd78b6e1e4c2e781af0c26375c04a936d03de0ee40b1937f24a625a42bf8ddf081a10bc6e686c51971377e5f786c51711375e3c98df917ca33243808dd71aea4e9c990966c9baf10bc3ed95bf1b852d5e327857b0b9e08040068beb1bea025437f8b56999b14fc3274c0d97e2104c6c04b57882635ea5a7c5c1294e162c25447d3890e129238fc5b70f26184c3e48ffb12d223d4929924b042a4dfa2bdc64f0402003407a8b550a7e1e4c5ac96610a762d3a100c64f01ea00341008b510af635dc2098be68af714ec6f885291bfa121c2e0853f1c061b0c30c85c7280a06346658dab078e3d8a100c64f0a5214fc29d820101ea003430987d316ae1c7c2bd85c117ca37e46f98701099e25e46e1842f262a14ec2948df3099e14fc6fc818d1992599c72b86c50afe118cb16471f801a03d4327820116ae14ec29f85290fa6333438f8dd7262a4c4c38086c31bbe062caf78c0c9bbf171c9aa923f1819375e294853f0a7618642e3818d1cae57ac231926d03da0ee46eb8ddf2b5a23dc4bf88b49bbf18642e38e0b19a6121c3648f629baf184c6fc8da91be6332438084cf2c5a15d238fc393085e1c7a606cc0d230133361008b570a7614fc294861317de2f945f487010d86133c24388ed08c63ae472b818b031a57bc606d55f22f92d5e57c840d08662d0a3e9c6130b8e1e2c3ca93551d72118c5ab818d1aea35fc3e98d7896af184c5ac8b4f16a61f4e38085c10d86133cb21464f801a193c3e98e011c1e1e4c5ab881f1c2a1c047a14b578c9e00343e98e0f1c022d5c6d8853d0f6a383c2db8e011bee375c7b34b579bc2003407a8b57181a37dc04a85d10dfe4d4a606c5b70f26378430b800d08ca15944859329081a372c21793e51c2d1f4e327800d0b7a182460687d317ce380c6ff87930c7a1034494892b125a37149949323124e) (ReplayFast.packedGroup 6 0x14ec0a680eb0a7a142c76783e307ca0ee4100802508ee14c42e887a50c0a415478a8fa103de06a41a785a300aa4a84ad58269143216ac50986bf14161ab4a8d857f12ce49dc30f8c830ffa1f546ca8dbe8ffb357cb008d6e8fab1f543fe829306c247023fed0810e9641f23eac36123b9187e88490270526443202ac055097e0a1c180959305c5015625d8a0b00aa02ec17145a38b4630b2302c095046a0cc428583e52b7e05320acc159041d168e65a8ca72a8e330a285c025046a0254198925703da06a40d68ecf1fba0534aa981892b7d080611a80950a6211dc0128ecf040206b40d48fdd0b0e149429e81af0356067428545878c0a181c3058c008a1716f419886370a1616f431b892d124e24a40e785a30c3e48ec3628c5d18be161c62d461f8b7a18dc49588f51856309c6148e9b16ce287c26795028b4730bc64387fd18c1142e49689270b7a0cc40a680eb0c6654542858bd118261ff45ca450b925a249c49481cf06620534075850b170a2f2c5e48bcd0d8a161e2678793281e3332285c92d124e24a493b87b52c0248ec5c88b8714620ee4aea4201846a025419885d103de080406c804f05d214f42988a0b012a174411a81ef0402014426685a30b3a4db41f1800f1432013c19884bf0a6211dc0b180d90a7a053407585250a161bdc009801107ca0ee431982df0dd6136421288d7041e187c30087d50b0e244a50cd2c5050e1acc266450b87720f941f1850b097e282eac992ca8a172e145c18b912a162e32100ca191416196c11a80950a62174423b852503de058c9b683e307ca066400f855b02b2109426c853d077214c46248c4f0ff231442858baf170a08045e64c5196f22dd43068d628a17142c6008f25176d142e0d387b10b7a1fe4303957519be24a436293291ebe2e3c7a9850b1001313e62486330c3e314431786010fd2287c80c8bba98930ee45df8bd1180a542c6094a19812a08d423b936d0ba207bc1f28425066214c429283e302c60ee429e8a19189e030c0a680eb192231543628c489923182ca8a858f034e56146484cb3852641ea50cc095046a0cc4298847726da282c2e885250cb60f940f78199003e13642128dbd0c5e05642ad816307c60ee4319861f0c0228643ea80c3029a03ac2c38e9b1225161e305862303f618ec494892b24ee086c2c3858f034e24646ac84cf19653a6e6178701184d244e4898c2a9b7b08d49b683e307ca02542e881ef08ee182c198853102c60ee42de8d6303f6493431b80c31252053493b80eb043d358e6b1853d19be1b1462a4d63aa8230ac613945d183d31566438f2518a9337eac18d632b063c946de4c51972e30541008bc0941708d49b683e307ca0ee404a85d103de11dc19885312a2e09c4505848f099a1afc3598e9b2a2618bc7628c510c0a181c66f4e9b8ab60662628d5412b0528661dc83e507c62862505c23526da0f9404a85d103de11dc0cc815914160f8c00d828704e2149429e80c3046a025419885310ba207bc0b1936d07c60f941dc86d1097e04bc1138a199432313e305964b189d2866ad18b84941709c419885310a7a0ba4ad29492804b11dc11a80950a6217443308669002a00949548a0b07ca284c0cc81ee9427025476485aa941702547648e9a9413069ca8a44778a7a025419884770a76282412882530cd2198450c86d1097d282623b825104a619a43308257046a0254198853118a20ee41f283e30da212fc5048a0b14261ed430394d329f9314612882530cd2198412b925703da063436885ab097e1bbca7a8a0888ef3b3c04a82351a5a11dc7ee81ad26da0f8c1dc8f15031a058c061853b0a623144933958d177a102c20c8bdeab1b08d404a85311a5a11dc0618fdd1e2a058c0c681ad26da0ee41f18c5124ce14ec9c4c413081a10646b752678b7a49342de93890c0e14f4ad18b85175e2f443ca9266ab0716f4ac15389976e2f24642c7950f6a58ca628c095046a34b423b8fdd1e2a06340d680c30a623142624c5bd0c1218dc49689270fa215fc3ca8c4898a308d49b683e307721094292853d0a763144641cb7b0826314a628c609189f31446278c2718b656346414c51a712133c62e8c51190a30a4ac6c7b50f2a1b14ac653898b7a55d4495892d11ea249c275870118c24e2462a564b8c16085c982892b0c7537ae309920088ef08d404a8d2d066214f40a68deb07ca11dcaa955aba54209c434984ccab4716f43da86092c6618dc3ca892d177e2e0c493923a88ef02542e884772b56062c2bb95a30b5537ae04a82350662053469681ed0316554a6cacd952a8e37aaa8ac5bd280d3d4e2de81a71ea6501c5cb4f538b7a3d4c5c78b951f222e329b9c235012a4dca900c4cf0e02480431d54eba9d65452b23d5a905ca09aa6b1c7b10f6a358ab21c5bd0d8618d498087c8ac6f0114b1ac69304e158b62ad8555033158a627c82e4a637172c0c5931aac1f2c4428956018406069c10d55ef870e5802ae0c1e5012d56feadf830505bd56fe02795a9060a0b929b0c5cb26c147ee11c886aa35308540bf479b8f3646841b391fa8f370d6c1af91a887970f2c3cd55878f2650d2abbc5c507b21f325abc16316ad55b6408957aaad300d410a80c8aac70e0ca0f5551814a0332a95d199234a0a548c85515a246449c1559128a9db08545d154eba9d60a8414e916ca9d7))) (q (ReplayFast.packedGroup 6 0x1e2c92b497992f234e429f937c92f32e844bc94d3187525e63a38ba1121e185c55d8d3b102255b4ae68d370c36153c3c98d330e2e1c046ac85291a6a107426789791a312aee55d93af1a692aee5d087470a522aec28d93b71a654ebe3eb8ba103f618a4a248725130e262c4c6890511024ebc55d85351a663e54ab38d369ab334cc5d094431575243e6ac890f29eb13b42088ba0a9530034276549988222bc26accd590a5a243c276853b08221d1c38b84ed174629fc18e870128630ce4958497b87b225ea6accd590a722eaa6acc90f164f1044276490f964e10944874b298f621c043eb86130a4214ec5d28a7f2892133c39294a91ab2262c08d9430921f243c5b4852d17462ca429d8a7e96532ca4409881117562eb42908ba528d703cca24887f13162414a354b298a5a14e438b8d291755243e296890f165214ec0728a77018e42744098b31276f1c5c9bac70126e93dae3c987012941243e2968f6b121e311c61e8811276d243e48793b7102214ec562490f8a5a243c40988110e2e351412f9374921f14b408b80e52af64274063890f1a7d3dae20f8f6aa76f14b429c853b0e2e2b0c6948abc9ed73dac9db853b15314ede0fd81f70a762ad27b5c52d187a107c414c1fb022e03940fb8d0b276e4274409871710524dd261ec11701ca38e461e909d10261c5c7b5909a964f5264593537d95762e84299881326fa34caa4cd499084a30eaa69c41b29a552665d094991a761074a69c40d1a3152660d092810832346294fc1a12931159e30885c3253e159a2eed56b0b221774a6554cd83f6443e887938ea97b245c4859668a8ab03cc24381a128aa235a64bc1a1192d52be30d88c4a8a7170c03e9452a93b31143618c3aa54f4a9ca575375822e4dd260ecc1d22c1438601990e08deb1cbc37a549ba3860a848dd490d88ca2432a48d11f054244eaa34c29f223d50b60fd85b929354c0e0d1930283ab078c0ea85aea643008c013820f285936e603f8db88f9f1f3c99096689b7318346dc4f799ef258f2a33c1fb01414f6e9ed957aa8bb069c976545b89761b4aa07c4fb269d4fe62d783b32c3149e635386cb2bc249e29cdc1bd01094db61f98356a69b1ddc40f52d7807a4b5a98cc06503b6025a984c39306ad4bee24d84fb28b538f60a98e3ca56707841f85297a3061f1c8ba527d8ed6453a933c31728d1498e11b80f4a4af0634b1f524d8822301a441c1a325f521fe441898f10fe241407994668443240443d8220a44b06d42d74513890e144a692c5b70f261ec46924f459f1e3e2c1ca8f44a3bb47047ce4fef8e961d3c7f751c18fe63e8a2b3c16f0acd468e12080f4a3432054214881e8243031c3fe884f0241467e00c80e0a21317242bb4db38c2a031c4834da5a4ee52ca5e8d1091b662f446d251118472173c1f2818d192207b2745c3e51d15369620c8da4a21f1ff44384bd1881a2f42886c19d28720ee40f8510988222f42883c07d02512ba61018ae8a203498c25250ff89f655ca87dc6932565439634e95eea1c319fca4e5081a546227493c865112a101be0fd80f300dd407e87290e10942407a83ec3d70d921ec4ac15055aaf6077cb1f496d818e53344b6502785be13b280cd3f90c6d3e8605980e09ea71b7c05480d125160aea792d091023240ba767d28301a1032e25080ca9ce318bc7384ec989c6032a0aac68502a93b16a84924e9d371b141ed95fc840f081c1134e5f8f62344ca0e4e21ab22488a6f2c03f297a11ba6ecd10106e6587a6dfc371233d36f61b1879a9b7311949cd4d9583d207642d74d8f8e4a583ca244d598e4a1f5c3a98955039e4ca49848adf8b16200a56bca8f1ab2106456f4a8f95ae10345474d6384860032664c3d7199135662088a8e99bf06b404792568393068c1e481c8999b20b44524c998b76121c98c4c95a4da37c2648c61924da57aa643c0d701ba00a2641c40509d9320615b82b90006002c630c64d0caa397c131426f8aae15642fb85f904dd317e62f90f506d643ea62fc36906e645ca056c6df0159317644e8936874f1b5c34783a706f21e1c36895130b921e9a25ac775096a1b5a62dc59b0762314224fc8a124f622dc24f4c558dbe0afa628d2c5050e01c42d74c4fa4fa098a624c2d319c930be617836f06e20d7c8874c2f985e0d841b991a0985f43fc1b191049857457c869811b213930a600c8011012d309e3a58ebe82fb00f40be4a19898a1b5a509c84d114909861458260912f225c453827b000e0aea489c2372b99235e2e18c9881ff06ac0fa80ff02661616102822684271c0426786170e4a1f5c3138487252e5164480858511ea246410984ea918b08e4ae647fd839e49dc0fd93708fab07c4a4881ec8e3f57a40f6461f8f6e57fa0bec17d0e3e11ca302c15302f116ae146829f237d142e285910706c2468a285c36f06be444223bc74d0e9e4892012c41900490156007801b03323c52012c50b07ca16ac100823508ee009402a8ecf0c0a058c29d8d8f07c6357c3da83b9269916ae212853b0a160f8c10084770a6216ac6dc8c03190237644628e208b5708d402a850b08ee0094767860502c608041f185aa8c0b02542e88f1503de06a47ee45ab8a760ee43028dc128ba16aa302c53b085218146d1950b1bc918162048bcf16f6325460845ab881637922d1c40d1b4d015604a82350662) (q (ReplayFast.packedGroup 6 0x58c0b789272696294c97c85c925ce50e24ddc9b1149656cc4968927269618e450747c3935e10c40dd8a49137610c40dd89db12a624b449381ab0b7a18c43e187cd0afe1eb47f385d114961b2450747c3886206ec4ed8953125a249c0d585bd0c621f0c3e887ad1fce172c3c98a528f871e2c3e189bd0f2a28a24dec953125a249c22e8b291462294a4ddc3d7141d26de2169614936b4d7451d49af935e27fc20889be935f06ec20c89fa843f07ec10f49ad94ce10444f949a993b6031c52649a585560a9482149998822276a4c8c6c7274125d62088a3a837f08ecabd41bbaa1627ac00b8671004e008c32f801d037606fc31985bd081a27d43048637125224b49948927295227dc4ba89912b0a3a1c4e787a10ba21e4cb098a73230208d42a449918b7a182431b89f5125a249c00b8027004600744d58991139e1e4c79b89c4932326ac2de86090c6e27d449689271322271422e8f3710d21e2c88489e4932326ac2de89f50c1218dc4968163138a1b141ed94fa92eb005c0138023003a568c3e5480b87b6445a0dfc80b03764d8c0dd950b13d6005c0138023003a06fc4ba95090b8a10344e787dd132210a4408956d2a3626fc4cc823b13ce265c30992f49323117475c878b13ee1ec4a248989124e559c3e489e70a5a29ca4bad45312e906fe4c895090aba19c432f87a10f261f7400b80271322064c2db81bb2a1627ac3368667081a26944d488110e8a27dc3928a17037e4a048c48233137d26a6336865f1332279c3889348934b1e4c9c3911d102227da4ccc9ab002e0074296961313ca29cc29a9591132d26462ae86710cbe542c3d081bb0f2610344c88793047227ac33686670e8a27dc3929188932308e4a9441bbaa1606ec2de8991084e27dc3d886092a9926460dd950b084e57544c887b50f62107c52049918c1616f420f8991140e2904a3c946c9323182c2de954c837706ec405c40d13e51f8e214880a8377542c40981bb0a6614e43f194fc92eb10344f7480b884256323f1d50b1dca103490d89e4837714fc405950b102627ac31285390a6606ec4d589ad136e26d44c881fd0c2a10a411984cf137a55ec3f189bb0a9e1194a5141bb8a72005c00e80990a66008c070880b2a16204c1f989a9134a08cc4df8999140225d40dd8a04934b005c00e809908ba009c011957b032626944f289cf132e119403e9034934b269456b931d14dd269622e816f21ee422c23280c7134926a65018a6d134e08ccb05480baa1627ac4d4823b0a7214cca8494fd0342080c2068a8f13c906ee0118027041e18ac230855708be00742e386191d4e108c0dd880a9353080c10c950b102627ac00b80270a6614e4abd819314e20c5419b89a9135e068487e816f13ca279c547d40b132d29c65388017004e542c409957b032614e4299821907e627ac22e8023003a14fc08a809929f2265c4c889a7134a2a3c232816f21ed29c600b8533004614fc0704a1d8f264602508ca110d862872508ca1114e1578640995ccabab1094a8555bf863a1112ad1d23b138928763648a1c94231b145085591813201f483d558d8356585290dc45d0ce2197c4f787a12435542e203950a9d5b187475655858aae117c2e58e70a7a70c6c9e955738c660902a51d4a31b654d8e20689f49b7f16cc9b1479b8f3636fc1b5879aaa8f51e4a59553185520a5c8df551b840607f44df550b881a278aa84c40d1355540e3928edca5eb068497a54fd881a279aa7ac07d2041534e30c93208fa7497c3e954a98fc650da531c2410019293e3f984e493d7293c531841113d551862e58572949f106452754538c323ab2527d453149d2ca62e58b28a8a710344f5544384661922750d6171d4117ce2fc85f30b5d50ee2dd93a0a74b031c85a484f81e6213c9d253dd87a650ea9d8c3d107a62c7a9d7c1a128a54e9e0a080e4a73f1c2c9d853818d2a19da76ec48708ca3b7288bc60b2b0a163c4c250b3a22e0854859537d8dbe56f29bac6190b9a220a932c5b50d864e9a84dc0c305c93e3608d900c9ef340b41fa90308a1f121c23284cf0fa64f7428744e791f2139a4bac1fd0b861194063816f12e93d7e0c693809ac316fc9b24d598d9237821a8c35104e1351e8fe920b072a472a6a1d23b15450cf63db833d27d1235e3618de090cb068c46b8f5f10c934f63da81a724862aa4a984d35863a243c9cf4d1b8f6a0f0c18e935f24ca511a2efc4870bbd346614591e0987b17149df8b570f992cb62b88aa28777058c6b0433da7ee068c19e83ba965306342bb4abf87c6522a55ed3d3154525e60d08f8c921f4ca40e7872528c120a6b388aa284bf243c4bc852d1ab214e438b825f17462eac380918710222ca45d6425f8a5a14ec07285390e2e20a455e825f084e351212fc0c7213a426c408825e957b1c5c55e8ac51586204469448298a5a14ec29c862710522af456186151a6a106c54c81fb1a32148455f48298a5a14ec07288290a5a30f420d85390e2e346c063909b0e022cb268dc52d081a346a414c52d0a72173c41483e3035e07d455180771a86148469e4d439a8e04846a14d4781e61c9418d8f789a7b1c5c69e93751a8d20a629688289ab352a459384ed1a6610c45b44d198fae1ec426794490e4a3464a2c4d3991e613aa69ac53b156e103453f4d33880e2e7268cd62f130d25e64bc94f49577) (ReplayFast.packedGroup 6 0x7262e281c894af0864ab946f58fce1bd2526c5c7192128e63038dbe945f0b4ca7f436586ca38f2510c12f21fd285e1b78932941f1a1c96b4a038a5206da379c0452ac50b7616e8e4c817f02fc37949fb8a3606da32bc58d0cad27de0d194168af716dc2bd49ef8b6e4e524f5c5c528c5187e0d3861e866b036c19a49cb96263d9a401c6192c75144e4018b110a2527168ba915f055226f47e7903e937b457c8ba8291228526de3059546936b1b7c05488dd11ca227442482bf081a03424d8c68b29760922135c04f070209aa4d7d1a5053646424d5d1870e92460a4d4c61d27e926864d089a924920aac15490509353268482791bb055a470a4d0c9a113520a4c14a90689353268482e829b23c126861488299052e417a4ccc9a1133254ac1488299233526864d0949b053a0a948de49a1a322463c155919293330a241478d1892f741c414691aa92eb323c3f1c7e30e961d348be47e3a2b21d248ab420186424a6c13c41e98cba30e20ddc6e307ea0ae207bc0a501ee4b920dbc1e9036e08040dd81a7135225d20ddc1e9037606dc0fd95af12a506ee0db81e904021f8c4bd81bb08ba26644d989a11cae3ae40b1878b13524cd451d49a9885606ea4d0c9b3082628bc00b8671004e197c3d0819314ca1e4c9c283b9079226d24ccc41103d125ee10c8a6314cd1f8e0f48201142e27ac0db81e90402086433880230cbe0074a2987a124c604542088a6513461e4c07990d10c8e43aa3e5c5c128ad190e0798d8f10fe1634a6545d78b6e153c3128487297912ce22e878b0f2a1e4c4e58b2913dd07a60f48201883206ea0f4c9e303d206dc4f984b313ee1ec49f2898904020f5c4e244b3886606ea100c927269628c44f79453187a26aa0f4c1bb036e005c0138023003a16f44f1839f0c7a1f2c494932927ca10bc4fb41bb836e07a425985d7043219b433887ef037620543158643264106ee0dd81e9040206dc2eb82191026295c30487e3136225ec11f47e3837607a4100881314ae16f40db863d125224b49fd85d713b627ac11a89a10ffa26dc52645d7837607a410084b314b6175c409939314ad175e33884b30cda1fbc0dd8a5b03d206dc10c89eb0cce296440a87450e4a18aca6986710cbe294c3d08793231112ce2138201837626620f4c1bb03d2295c10081b7037607a452b821913d6008c00e8115134203cc25985330a5a296452596130d86439a259c9a1002e008c07089a92111080629f866d0cbe296429d8a4b2c261b0c29a8711149a1c0490f41e98376080452481b7043227ac2ab845f096603d4ab989db0c16254c4949277247a28e43f18a590bae296c73885d103d11f8e4ed8953125249dc91e8a390c1614f40f4ca4b0aae117c333865f141e1b541eb907d0d92296c90581e91ce112ce10081b70c66086412189ae840306dc0dd89eb040212cc52b87e31342276c2de81fb0c164dfc31b8a4d125a4fec4dbc52f13f6292a3f1c1bb0966295c10087e3046a276c4d8860b12f714f44de8a4a8fc708040dd84b314ae16f40db89eb0c4a18f478f89290a6e2934267860713b607ec48d84270fae296a259c2010a7e080429c81b7043206ec4f586710046197c00e811509663b9411c8a530f4254e2259ca4b134203cc00b801d13620264a7a4201836e08640dd89eb0046007452c87e302c6080452596130b821b0c4db897b022a268407994570966432a4bdc23b12f526de0dd8201149617040db8a570a92276ca46897b125208d493b89b6840306ec4ed87e302c606dc0dd89eb03f60804296853b149a443c4d04201836e06ec52b85bd291a24a493b8201136f54cc4d842018376295c3f189b7135e080451049b783ba3a823f1c1bb14b206dc4f587e314ae16f44ed81fb291a24a493b81cf140626dc29889a127e2532c52d81a7084628e24dbc9b703761f8c52b89db0c16292c2a48235137a26c2501c9db149a182c52c866d0cbe1c443809201042a446a4dbc1bb135e25ec29889b692f725ec52c49b794b219b432f8a4d0e2234a24d7c1b7043206ec4f58023003a04544d080f321a51f8e0dd87e313b525ee52596132a691f8e0dd845d1cae294c338865f0f421e4c88e918d02de12ce11c89b0836f26dc0dd89af0fc606dc52b8a6d14b6276c4d880170ce2009c32f84b314a61e840c9879302de25ec9b4911d14062922259c1bb136e27ac4d787e3036e295c5368a5b13b626c42e2845d0b8e3ae430c878b096610445379443149112ce0dd89b70fc626c44d783d9079212cc5244a6f88223d2c5248725140529b64ed842908222922520c7931e9528a672b83851d71281e20889aa936f10c44d747e3935e18c40d587e3140e28a42e789b6945306dc4d789f30fc6106c50bc41114cd281e4d784350fc726bc0db81bb14ae06ec3f1899993322922502c9031312177a3f1c6310b9e1f8a501c81314b106de4d78425036d28061dc93fe93f74e8c50749bd90d2283a4ddd33b070e15ca3e1c45d002e009c0c8961d0aed12ce2108a38836f26bc2de81bb08ba117c2188a490f8626c41ec89bb137a01dc4fd8637125a06dc3c584b314a6172426685770d7e2d7a259c431037629244d889bb0f2606de2de81bb07b227ec31b892d124e18c422f96272aee50e451c87ad036e12cc52993d913b527ee30589da937b276c1ec85bd08ba182c4a99019125a)))) (q (q (ReplayFast.packedGroup 6 0x151c443c2fb0a2d20f63ba85f70b3a12ec348945b0a921ab428b473585c630f47b443239c860a347a082e305e63da2187ce4304ba09647bb83231eee0c3c7218031054e1dcc44789250d020b8c7b4825d0e6a3dfc35186cb0e923dec16d8d291ced1cd617182fb1ed118863b9888525461882187ce4300620b8c7b482a70ee6223441e88852546097412c830f064705c44fe82e6861f021c02c86211d510b8e721831505c6126c6488f77110e390c18a82e319223ddc24d8f7f064604746c78ea885c7390c018829f0ee6223441e831504ba096439a8ea9061e39dc171811f010e016c7a08cfd1eee30e6346876725550c3e721829f00621dcc446883d0e6a3aa419c812f061e3ddc61c8d8f0ec255126c7cf771c8600c414f8773110a4a8c0448f6f1efe20cc7a0806d1a330eac96a430f853e00c43b9888d107a1cd4754888f124a221495186811dc23dfc18782451e8133f67b48e77061e3dfc3a695c89923097412c817113fa0b8a61cc4db09f626c47b948878ec21b5a191c031053e1dcc44388ab110a4a8c4198f410d6630e47bd874b064530e634687670da527f62aa849b09423dcc27c965486730ce47c34773a45a096c344868106b23e0c5368f768c430bf417a8f7f0c423d02227c6ad18710ce63238efa84bb09742278f8713fa2a8c6488e43054e3ddc3b986d70a760ce2648cf87089e09740a48777067105c62aa8170991f158c2718d3e93fb27f46d2825d089e4bac7c3444f84ba02247b7844f1df529b62ac855514d927f67c1825d01123dbc2fd85f91f0e114427689fd06f210045afc40708222e724fec25d01123dbc7c384510ab215543d3868f1eee2a8c0448f6f054e0fc4721855183ca3bea12ec25d1ed10f762b18ed084ef0e4c13b431f8f2633f212ec25d13f23dda12ec25d2b023d0212ec0891ede2a8c14f89fd1c8502260448f4116be3da4221829d07ba097444388ab0aa20c7a61cc5590aae1a34a6b48c7889a3e1a2a8cf690aa20c2c7544551822e046c08e8e771c86010472d425d96be3da414e836704b609742a886851ef50f765af8f69053a110c1b38f770d02097444388ab07ba4b0c7bd43dd87ba3bea2a8c555007e00dc7b984831ced0f764638e431eee0f7425e855087bb231c7218b5f1ed23ddc12c8f7307ba0b7c4fc43dd81123d041298a51008204e461c8ed1191e126c27f83dd1f0d323e5af8f69053a0d9c340825d111a238c0448f4104a615642ab8ee9141e3dfc7c186b729b1231e7bb8b5f1ed20a7412c85551546231c16f84a109063dca61ec14b1df52d7e04482f31e812a96020813d012d05c624d84a102e23dca463c03106ce0a7412d888d107a02247a08ee90e6a3dfc1878ea88e6b016408e80868aa3011c2aa8c8e87bb17dc2ce86470a8658442a5437f99223dda130c0492c5902261b3828b0aaa0984446883d01121a2c34286890d023dcc7bd8f831eee120cada8e771c8600dc02d8d29010e020c24d81c3154a3b42044c08905f20a2c1bf8e7707ba0e547b6825701122944721812f016215641c9855b06ae0ee412c85a10b263da42218aa305c213fc07080491da207cc20c81c316310db609c8efa81133bec1bf8e770112010414582611d520f741ca8f6d0ab20e4c2ad8353110a4a8c1dc82590aaa30e4af286a728e63dda044c28b04c202247b9803f1d52017c1bf8e77111a20f444292a31c860db408e8e0486db0a2c1b6855101050f76130888525460a2c13c82770d52017c7bf83111d510dfe130888b118e2214951828b04b2030c1bf83931df638f42aa83dd037a21ac61e82de86ff3bec68c83b904b20dfc2ad85591b1e3db41a98391008615545af437f84b20a2c1308885254634644458d8f1eda23342ac855b06fe1cd47688393042a0d5c1f98e3d08291cd612c828b04c222149518d191116231c6c78f6d018615541bf8ed1042a376477d87351c7b110c702cc3d1ed11cd61dc825907ba06f439a886a9bb315645cc92df05cd0dfe2aa855b00860dfc0cc4d8f84ea0ee42fd85f90aaa156c2cf85a106760e541db84011b1e3b4402181931b7f077477d4d8f8ab6058c10a8f81175d346613080891ee600fc446883d10460a2c721805b1a52021c77d8e431a52030c01f82590aaa34640a582f915ae3aa423295509a330b7c5514089911a20f414585550ab6346473b8037011236fc6c78e429b7f155425e847d28fa13e46decf831b4b1fcc7bd4d8f80b634a41b680831da206f40c94d29823234a2044c28b008e01447218ed100b6070c1b680891a53047c75482f91ed115460de85511da134660268555281e13ec7bb94c319231f1c7c14c8f8f8e51f47c1426184c20a2c2aa868b0d0a3dcc7bd84832b9e39da130c261005600c401d8e431da2316e61c8efa987b0be417d8ea92bea3dfa528c0410aae156c0588a50987315542ad8b5f83ba064a2a8c5550ab61542535ced50386391a1b6c28d00620db40e18a6b04c12c4e6d2892896234a24872933a951f49347024a71924e4d2c31c479b9b7a1e6a537c6470a9529b634787a694c737641b4836706d64412326c64d057d24de13b9295126d0ffe3718621252a0aea1fec3ff07f9296e30485bd265650ba2d6c7932cd116262d68c5a82ab00dc0aa45098b12142252cc035235117562de85d493df183c4f749b1807e26c2044c02d0111) (q (ReplayFast.packedGroup 6 0x30c2f484630bee141400385fb0bf215542cf85a11dce3f241bd8401010e3ee41db8f5907ea0e546d08d9f08ca13246ce425d8bd2030c23185f70a0a164c0b1825d200205243ba84c9013e29bc3ea425d8ac602a44a088dd040322747d940878d260944359827280630114ae0400780623c9c043800704020e1c12e4273861a09ba135c4db28e908060188f27010e09ac1be8f83000e00c41008f2684d709ac04385590aaa36ea135c007010e00c4793838304bb3e0c100c2dd1b4905c60e18aee827320cc14992b6800f001c4638efa800f04e47b4808700623c9c003800f04ca011455184ed1c860ab414984431eee3d0468c8f6e800f15542ad8007032605c20ccc291072a32ba0cbc1312a9d05c600381391ed239dc0188f2704a217ec2fb85570ab63b4410a81711ede110c57c81c31712390c77d82911e82019c0148097026203020b8ce771da208542fd808700623c9c2fc855506ea0e0c2008f8302e23dcc94384bd0aaa00c47938ed10bf639dc10a808706ea3db42fc840107063e0c0b88f7328ea136c9438153049e00d400381391ed20944721811f01a620fc0cc81971df5066609c8f691cee390c08f8ea900b2029441085311329065e2ab855b0446554c11e41718ac62f742038bea800f04e47b48e77010e0d640188f27037a05c47688035042a065c1ba8f6d0c0a217c422883b25a63aa42a88e43023e55a4003830b01060a4c7a041979cee05c4768821502723da404380311e4e09442ac85571ede110c27682e504ce2e2415582911eee3d0435992c682e336fc0188f27010e04e47b483811ede110c2fc85fb06f6100472182a92bb5021e0188f270aaa156c7a1855b0ab217e42fd808708020d4c1c983a3082e0ed47a081711cee04e47b48f6f08863b441b48215176505c609c8f691ede110c14880311e4e543c7bd81712c6e3ddc3a786a7040105c60188f27009604e47b48f6f088615542ad8e4302e2065c76881c306d22cda0b8c5550ab616842c9819903e5021e2ac855b06aa3db409c8f6900623c9c04381711cee09747b783ab1e8209ac022804f1c863b44149821506c22e0a135c1390062591c793425d9cee3db409c80311e4e0ee41ad83dd04d505c60188f27009609cc72181711ede58d40188f2700960ce20b8c0311e4e543c7bd804b072604e47b4963507563ddc7a082ad0e9e19ec0b8805b0d4e578c13e40878ab2156c1aa8f6d00623c9c2aa808706b60d8c12e8f6e810f021c73b82731c8600c4793804b02723da4b1a8f77055a0c8a139c0311e4e543c025963704e63dbc19cc0311e4e507c1bf42739ef600c479386f30671021e09c80311e4e030c043826b9c860114b234087818615642ad83551eda04e40188f27010e3d0413983dd080a013ca49826a880b04e47b480c31da208545cc8b8329260ab400792d51eed0f7603b80311e4e16842c98f6f061e3b440f9821503862bca187c5550ab63d0a043c02d02723da408f80c30ab2156c1aa8f6d00623c9c2aa830f072a3dbc043836304bb56847c1408782723da414980311e4e155412e808728ea58a498b40879eee1a9c09c8f690526016c7b984a1010e3bc441b43239eee01dc0188f270b3a164c9508f73099a1284650425d80623c9c2aa869304ba29b4b018f73194a0f747c1430f82723da414982731935097601892a11e4d04e60188f270ab2156c09c825d06ea0e8c1a9425d827200c4793825d05b23dec187838306710c3e0188f2704ba3db413985f90bf6100409c82d91ef60b5c73b85f70bd24a847b9850509c635a418784471aed0c3e2f485f7254214142028bb684e700c4793836106c63b448728f82827300c4793825d05b23dec09c833884db0bdc13741399ede04e472180311e4e097416b8e77005a16842c990e51da207cc1b4821503862bcc577837d052e3db47a0860505ea217c754884502320c8a12ec1391c8600c479385a10b2609741398ed1251a09b473b8383042a3dbc0f981c315e109767c1825d00623c9c0278f8304d64a3c7b786930c4109760188f270aaa3b4493f8f730ac609747bb8e491cee08545d3425d9da200c4793927f1ee6158c09c8e430aaa16742c986bf0942133469b413985f209747b780311e4e0c3c8728f8302723394310c7c71eed04e60188f27061e439409c430f9d5209747b780311e4e011412885fb0bee155c2aa855b0b3e1684768830f05ae0b6473b80c11ef6029401a82150052015c0338f41049636f4a0f837d076e3db41ca8153170a2744412829910863ddc06895b509c63dca19cc7f31f050c3e12e8f6f00623c9c65f8ce50d3a0dfa12ec0311e4e0114ab18f8304ba32fc34c8da484bb00c479380452ac604e67c182d91b4900c601883391da102263b5871080633bec3108ea900760c3c7bb803105e63d0414786a700be55243b9403181123dbc01881e50c423aa401d830f1eee097412c8f6905be0a8402081390ee622149518a971ca23d02310c03104ba02247b7825900c63bec0f282f9154a0b7a1b6c0471ee90ce6018804318b50c3e187803101123dbc2648551013d0c8e0529568861f0c3c77d825904ba00c40a282de861f0db401842e38936027a018c2e31ed2390c018830f05ea3d041468620861f0c3c1718f690eea0ce42fb859d0e6a0c8c41e8f731362126c4438548936317dc2ce89b109b6) (ReplayFast.packedGroup 6 0x22741358fb9015a0802135c8df1db20ad43ae826b04f214c426d84f91f6214047df869506423ed48708e4b028e3c0a190c75d24e909e615a831504f23ed4227825105be1c5213cc82724f60d6413c8b651e5909e637285590aae094434c86770d6e3d2414a8a97040109ae37283150ab2155c53f899305be099c227867714fa3ed435b82951e91088e08d820186223aba043c201110900c61118321001202a415a85fb0bf215342aa80871c523eec76c8f4908023ad401a8215106e228445283f707f2209c41188332ad203449698e4b1e06045c26d8eaf00c651d40188fb1071a137c27084e30f1624744c087f6810f088c19080a9056a0c541ac855506ea0df43b98265010e17c47e68f4d1fa200d410a8eb51142229441388231066034472784db067251d47e0408786420d642ac855b0886021c7758f5d042a0a444bb86511711021e190822308860df41ba80a9056a155475a88a5113a208c454837f04f23b347b08f55006a0854043826b01a109e6111844301523ad444e88a906fe2284413877304ca0df415a83590ab2156c3548291106609e46758f7d0726045c02b835707e625dc7768ee31c6a10123b9c22306fa0dd41ac87730be23bbc22184ed089a3b1a3b9c5590ab620ec3b98fcc9077155410a8ba7006a02a42ac855b1d6a229441180d109b651d41cc8773888625dc276865187e653421cccfd10ac63f02111c32101520ad418a83991d963cec79e8eb5114a0c4c41195691de6045c22682230c8e090a1ccc31501860ad419083590012194416f855507320ee41bc85f115460a24150829f1ec23d5471f82152b6a2e9c2b18f508ca302a47dd8f491e5a3ad41448e44873300dc1cc888507ba096c1448f4c873302a42ac855b2546227475a8fcd1eba0a74ade82b70ca20fcc98482788643002405483210882110c2f88035042a0e647dd8fad1e063ad445288232ad24b4c08f8eaf1c9607943b94399842a00d42218275056a0c540618359107621147e68f17076a0fcc1ba837905be3cec8018b9b0d120e6444488c31d7a22041118dd716d120ee10a8035088602a415a831506b2155475a88a1114a49ec411956925a6034408f831709b6573c41d837506fa51d47278fd11f82011419c483b86163a8a2f8c00901520d6476c8eeb1db63ad41ba837911423b2c776927b0be110fe344826286430024054843f0d6620ec76c8eeb1dc63ad43a6889d11520dfc1908edb05420dd4765483b815200d410a883d07e620ea422c5590ab6211241ec35912ed10fe0048359087e20f41f98976908b48347dd483d842a00d4054883b90763eec75a88a510464b4c1858eae907715642ad920c887f002405485590ab63b647758eb5113a22a4906841900123b641a382b5062a030c8138375050e3b6c18580671d3a38cc15492ba801315642aa833b1b7610fc1fa85fb0bf20ad419d8401106e00241868ecc887f0fd42fd80c30bf20ad419d8401106e20f474e811b0bee030405480091d9a0adc763889d115222944268823114220e4775883b08823bbc1d5884500ae019c07c8e33043200b421f86470ff2090431081bd1dc6021424d86d8908b094c2ab855b005200ac20892d2907b0fd42fd85f9056a0cec200883700120c2c766483b864a1d343a58ee31dce0494777483786b208545c3865381520adc4bb88a5062e3a0a004c5f90bf60ad419d840107ea02a41ac82b7114a208c004821512ee55a418b8b8680130fd405482b71142209c13a82b5062a002477588331c66194c76381e506261dce111877280130024329c4491d8d00261ac83f501520adc45088b7104e00241c98837022e047c08d8e331d3a3b1c0f2928480130cfc1a080090ca609fa41bc3f5056e229442685f90bf60ad419d840106223a7402f80f9043210fc4038eee8ee704c411e473590ba1812135c26b1ea1192e32388188c431b8c75a874d0d46229c467872a8aa30a5479a449f98c2127c15f444786ca20ac45182b687bb00dc14e825a86ff0aac325426d8d6609b2043c08708c6030c34985f70aaa17a418a837f0a0a0f7472c84e321364a3c69f804f0ac638ca1eec0c3062a0b9406185e908c617dc2828555251e2a8c02782a91db6323c7e4437f84a2113c00380870d0e00e422c80a906b21a4c12685590aae15542ad837f07ba393c76d8fcd023e013c1bd86e31d6a4a3c7d688a107ea1df445b88390e320d143508009273e1b4c24d939b03250f76043800704a2113c1bf80a907ba101408f844706f63bac2218cea888f021c128844f000e0dfc1ee8405023e02a42fd85f90802110c34982510ab2155c2cf85a119d63eec1fa95c30db619dc35983b71eba0e546564405800e02a41ac8e5d1c661b8c75a837b0886570c4508e4b023622dc1fa877d1c5e4ae41858e3e87bb094434985590aae0aa41488e331c7e013c35992c7251d0dfe3c585630b2616840b181f3015215541c6821517222c041bf8e4f1f9a047c75a928b2ad10dfe2aa82a905220f1471f83b517990ce62b18039000e02a410a833911ca283c24d837f2ad2210c41f885d113a060475a81bd1a2e3c5a1bfc117200e026a19cc0a91092218c45392d303023ad478b8ebd032f06f40cb408784fa021a191c30b018109f63b3959a84e7046c74f425d822e046c04d80631d39021e67280450186001c172825d0fe6))) (q (ReplayFast.packedGroup 6 0xba45514171897a504a018c1970012001c55182d304ce00c477382150aaa2e442ac87a10f263ff2018c1970062059c1ac85551fde05c41dc83750706088c3f990031fe63efc351867b042a054c5c88b951386093c3bf963313de2e4c27185331719093e12786dd0e3224fc4a388bd08a60d0c12dc7b513dd088e3f98eec82e3065c55182670012001c16980310ab215543d081711dc63bb43e38eda82e315542ac87a1042a2e443c983391fa2110c12d40cd819a3faa098cee71ffa158c7ed40cd9ffa1f1c7e4403184460f740cb816704ba03340188215172a09cc7ed81310aaa16842c98e591722158c7fe83831f9207cc0b8427389c61d2c7ef40cd82ce065c11180c30bd217dc1ee8505171a033410a8eeb1c663b9c3a5827284bb09f411183dd032e03340188215064204c62aa8b9108ca13245c540cd808a030c2f482230bee0f74282819702ce2e3410a8eeb1dce3b7c763868308a600e44a3894911be208c237849b04ba2aac0668131014a3a7213ec0c30bd2088c2fb83dd0a0a065c13e8e331ca6396410a84e3171909f63a3822307ba09cc13e83218ee23f9213ec4e30ee24002139c0c30bd2088c2fb83dd0a0a065c0b38b8d042a3bac77382731dbe1a0c2294273823e20c445842238012001c1698aa3032f059c00480070aaa16742cf8273032e0a4c270822307320b4c35e8ce51cca38cc10a87651d8a0c84730422389c2065c1118289052609f471d44e1832e0a4c1448315018617dc2aa85e909c23b2c1118e3b1e7256d42828f3309c60ba4a7644e1832e0a54149829102ce002400382550aae156c2708edb1f9a3f247278fc5006a08540228ce507ba3f04341845312920b0c411802925a6018c75844e1832e0a5414981670012001c1ba83830672138472c87f31cc113861ee804519ca1384800855189921b62270c24b09c23bac76f8ed91dda1aa436e84590d06114c3be92ae89c309542ab855b006a08543f990031fc21a0c22989490586208c01492d300c63b020cbc4e104e615540cb928707ba3d5425e82ad1c7d065e13985511eb21384766803502ce3d7406183590bee17a47a885050d06138c22989471292237c42e88230a023d8410a837d25a6034c5d18f491d4a047c13286051c7e065c77b455189c209cc0b38009000e16742cf83990d7a3d943b28a2e89c309cc766803502ce3d741ac85551e460a8414f8f551c7e56d47a8868b04c6223c418845304fa3d62229c74b0dba138c3824405880a0a8414f8e54880b38ec1568f3487f31fcc7f943f78fe63f6a1eec55509764a1a1ccc2550ab2155c37586990ced0ce67f987f31fd50c862aa927f174e158c7294273801209ae17f800684470a242a84201852a2a5a0b3c009060e001a043c29105563d52018cee709c63b7a004c031061a030c10080870012095c01882b5062a088c1be816705ca1d74227827304d60aac10a8b9484d73d5410a82911729059e12b826b089e059c139c2731dd909ae0b3826a8447030c04383b90012095c01882b5062a0d641c882df04f2113c3af822284f3266455142239e7a40041ee92e326f908063a380870012095c018820104460df4776826b089e09ce3e38ee284d73bb43f98ee68447021c1dc8031056a0c5406183591d960e4416f83dd110a22741398ee7015a0c4474e4201810e00241ac822304020f7444588cd04d509ce372924e84d70c5406182b50ab2156c10a8443204e194420a42238186021c004825700620ad418a85590aae15541be822304ce0b94372844f0cee1adc10a844304b63fcc7aa82911722158c7ec84f928e9096e1558b890f8e40242268f1a844700241be80870062059e1dc825701520ad41268555042a110c5d384ed02ce1e4c80441678aaa08545d389c7006a0c5406185fb0bee155c2ad844d062209cc7db80c12ad229fc5788843029a059c02292bf1049080606182b5062a110c8138f3d089a3bca043c00900620ad4043820104b600d4111425b84ae0c54061825b06ea0b7c10a8bab0ec63cf212dc0c31e5e085412d8bab0ec63f5212dc3150ab2155c13382e50dca1d742278677172a3f1435b82951e99088e00480870402095c01882b5062a030c2ac855704460b7c13382e506ea1b9422786771f8a085435b8f4d06220a5475892d3210220fa111c009010e0804018855504463cbc10a837d174e0c441cc8eb128ea4a1c08d853114fd088e05485590ab60dd4a609569107e22741d1831106ae3a8c1f994f684033b2c1ba8eda810f002401880a906b200dc043822304023b6c1bc94c11dda1a241318885111a2274411826b0191080601b825701520d64100837904b6113ca609569108649ec49982630d123ff212dc379006e09641ac825b111a208c4fc80a9056a0c540618ff71e1e55a4229831d204d096e5b282630d123fca100c03701520d6410a83111d62046c969815510863f2493d8b650401088e12c82b5062a593a043c08704b2002401882b5062a030c1ac82df044609e4450927b2b9e0a2412d83f3061a194c766425b975615642ad835704b6348213ccbab04d7002405485590ab60adc1f9835704b7085464183df1db5088e3ae87632001021e01b80a906b21a1404382628403095c22786e506b23fdc3ad92b51e6a096c144830d1ea900260048ed90062085401a80a90186088cab48843107e) (q (ReplayFast.packedGroup 6 0x186429a823b0a761f2c9d5865d0cb64cecb1f80510a7e03fc1de85292ada1554315827d0fde4c544614499847614a4ab686190a6a14ec3e586590cb6171c32e933b2c7e014407f862b2b6e027424c925d0032006c3e084d90842155420b95f72b2926ee94489ba918733e46808d032ace33ea339d2a725ee1f0207fc23b0b8e55ec30c853f2ada280c29d8535222219cc07f8c4f183a0ef42948b1111860ee422883e314de2afc6c58d990e02320a55fcc4f0c32307455f85c70c322c445c095672892360c8bc89889703328c6c4870118c12afe6548d850d921f5c2e08de0918708ec29d85c70c3214d48888b110a7e313c1de88c319520cb4a7548c3847614ec29a956d0c3214fc29483bd2222307462785c716221d4431388c319c2360c6c487b10fae28143928487291117662ec9458918708ec29d85352ada186429f8529077a444460e8c4f0b8e2c443a892ad2ace328c3809205078e356c3808abf235e0524a8047519b1a54dc6c58d871b3232ac38085c1240a46bc14e82a31ccd0ef63a8823b2ada14fc1de841318350ef629d853f0ea20ef42098bfa877b14fc3a883bd0b8250621dec3bd083e2f423a8c5290a7e14d429d88c30fae1e543d88c5b17020f443a886132ace1fdc66c897f0b821b0c64947518f62338466e87250ea12e0629d853518b6230c3ca853f0a52317c67096230e4a2e0262fc7950fae18642e386132ace1fdc4bf892722f259b466c4c5b918614ec29a853f0a521c043d8879519c2316c1e88cdd19ae17046498a0498b71c043ca87d70afe259c99494371703104c5ff48c38a6a186429f823b0a760d6460e956d0b8e230c3808c5f1622301c20693151bb9230e11d853b0b8e1864abd85352ada14fc1ac8c1d189e230c62d87950a5215543158b11191e293409e8421170232441e88413172d324690791e32b12525c3a24b8182c601dc1dc83e32b3a0ba49358b33188e1eb45c04c8f847614ec2e386190a6a0d64588957b2ada14fc60e8c4f1186316c630964519b5316e228814906622afc9d893cf2409230e3ca823b0a7614d430c853f06b2313c60e85292ada171c2aa862b1622316c64788c302920cc462f91a71545323e11d956d18b614ec2e386190a6a0d64588853f189e19cc60e8a030a5255ec22883ed01fe29bc641870118be0b8420582c11bb9320e6308cdb19ce550465b8c310b821b0c2438625034e3fa2630c6c523de41dc14f91ae98bf1c046a248c398b6230c9074c5b87a20ef465b48c386b25624a4b95f10e8a31444cc88c3196e0ef48f14c4f8c32171c91f83430f9530f62e1808113212c46a778b11283e15e2339c6610ce61f2a07fc44b01fd30762e3955f27561f2a5a3c5cf045a06ac0f74b399672275c2088a449673101c20689de955f35747954651809658d218fc795063d0f7632883dd15f12aae2df9018954b17bc2004a978f6a560a537c5cb03c232524fec7850f8127e62f585ef0181247e359891e93ef27dc8d5919d0552412a4fbc9f720e20a7483149f785465312490c52b036d1cee2e28920827f1cec0db813e938f271c14a82932029271e80782ad2145270e80890a10536429a4d8c29f23e526567b1915e932733fc6818b9919ea4f9c6194981817218020b6c17702da2d1a4bbc46509d1252659c8af282bf057c107493382de2cd248ec659284509f613e94a52a4d233634f84f92b71231e814828f205522f61ed942c912706340f644d7839226221adc35b09ae22c444f88bc89af224c1adc8c706b6135c1b3836b224a43948b348c7a2c230741b0836321ea43948b944d7a2c20da4879410b8216135a462caaf0e022aaa461cce30e0233c245ec8bd224e0dbc87a48bd86ce0da487648b191620dc41b59126916345cc1b3912e841717fc10592c90a09224e4478c5f1a5e004c3bf488f809e579c32e827091170ba416f84570d2a1bac044488991120a8c154919a9113478414f91a4908b211443ad5ed18452116422887519864de45c3487590ea39a2443c3e5071921d69998845970a20f62068cac907710346614837881a104465c40b98bf6056491780b902991d4640093a90ea107269a589f702c607223e5ceb925d258fa3bfc37d283d1dce3a48ebe8eb71a0c01c846e8e2b1c549378b188e2b49bc8d846d9875a16ba355c6930da11a2e3cf933e89c355aca6541bf89c210340df46538e023852328c17702da2d5213ec011284d06fe270827d0fd2387c27087e90ca206fc6b787e90852312c0fd85bd291a24a493b8423246a35520dfc7e909c21f942f6881108520e646258b3503421a2c0df8653158e21d49a58f4719391a2e59a81950f4a35b43c9816f2239194e0fd8273037e058c563938f1ad214b428d8d670f9635aa328c41309c117c62de87951a9a4cb2270c42709c1155e2058af289c309f45d987e907f7102c5ea43dd82e62faa1e9c3d302e61e5c8894399902223121a1c6910d1e4cea190c22d2b9909f63f48d9284e7171c449425da5424cea127d2fd26b1065e2078b9882cf1a14627870480630f840f940098062059c004800704aa15642ab859d0b3e065c375825d04e60bfc12786bd27020e42139c5590aaa1aac1c7425d8012001c018825d032d093e2ac855b049d097634685590ab6088c1c8838f049f0fec1d18356844715642aa87a0832f065c01883150186) (ReplayFast.packedGroup 6 0xeda067c0cf0006034a6f3c59f0bf22032630c22d18c135be08f8d6e9b13019c020813d1b11376e24d85449bb3126c23f4dd1838618126dfd28b0159091641382449b7b09eca8f95c684f700dc96c4001800209ea6d7c0a91a6e03426b6c0631ad91b4e26480670d66026c29b86d290db13244364da5a00e36126d0c1e12b39365e0338d849b1f1a0c7644d8d89764a22436c76110d90ece1d985ae9b134c6404d84b7098e4fe26c2c041027a38d244bc6a70d96249444b4cbf8d320b6465f4249a10222141244d8380723b3c2374d6f8072138c3ad928301a535b6099809a90db1ab443640cb8cf6138c0654aeb95d620fa655c0a5023203222a1c49b0a852bae44e8938955b2ab46558e1506363342556caeb155a2b826aecd5d160135a6020954e9abf3e7c5f84c61835631826aecd25160d356e603846517f9353e3c987329a831c04639487b899e21ea69fd4c7175534e6b3c8c029a6f4a2c75a46538ca6380256fcd4f0e023502286c4cf0e4a1432480c7931b91143631389191202261c56f850c90f718a448c887b12024d5238fce570b8e186438f4d2f8526465a694cdf908ca380a671c55519c525566ea8def13823772289c883131112ae36185c10f62144c502848712aa4fec08e84aa865b1ec43928d29090e0cb2694c7b10c4e1b0c5028487290934663da83c30fa1345e2068cc69a031e2c3c99361140533fe2098ac699fb3d3c5534cfb9bb63d3c65e4cf98c3a4d82678c163168d2556361895499db186c299881706413186630832099cf0f0c69a49558e4a1d544aa81cf2652177a573cfcb1cad1dce33d877288a3114457347298d22339a2c4c5a10b11117e22f872899d708e4af0488f86f6223a3adc4e30eb5088e34a822297d71a3c111473786fa523a399c5d917d51cbe399872f0e6e06dc33b46578b16195a47fc3c911fd339e3ba945a96572cac792811d1f19339630c85c705d20b8405a962a99c748bcb154ce18b8a249c9a594db16ae066a432c5c510c9337608d9020806306bc0184cdb881a2b623dcc7b9266d26a621e8816831f063c4d44cd986565192461c4cf28291ca632f86710e51127601a849c88c3117c23088c2994f10246534cd78826357c4988d96996310345654cab863a33b2654c55527564a72287c5b50a1d329699493e2994706dcaa94ca1831209941c4493f881a31aa394c13f08c252fc0db47278e4e1ca449f4c9b85860c4a649c5b500fe1b1c232958b27a212b2648c2150251213642680f8991f121c0e793c499071b1c25647b38b6a1eca63fc70f1cf131a689a9157053640ba279c4f309fa1802328c2e10ca20b92556c31d06322ab2630c5ef044d267630b899c98bf191c3bc4c5b88223842501c4110bb2280c62d8e130bb236bc4988c77081a10c46e44c5b8866176499e4c01843208f40064a03885617643a8c40d0ea121be3628f470b1e4122339cc3d010221bc47845d98ce6176420c867317ba080c20f8bcd084e280a339c4190ce52afe11a8e8a8ce71094339840d18d224c455f4673881a19ca5c8c00f233d2e060638615099e1ff469c4b4f85362e4259dc07b17212c6e9a59302962303cc243949e957f107c6d045138e4a144a1fec5bd07f929be56b96711721280e0fb8c1493fb047c8a949818f624f2224cc40d093115960d18f46893312645ee856508562f322b2c56517d610c41cf8b788acb106c5bc94cf0ac912664c089fd0ea2107c6d08de70c1612624fec98113fa368450184230ea1280e4c0827913fa182c6f48a03198241f42978dd09407368420f8dc893fb1d443399359167626324c0c419130210442188c76933f4c04b1349818856106420884331b5e533c70948c38a2e06da445c7f30f911fbe363943a8f9703745a7479f8e120b14172475188223722339c4271bd117662128b788acb107460a44d989f60ba224ccf4f19810ff631e932f2b7d0ef68f684a120c509e66008279082237fa13cc279084a31fa13cc2791bfe109c20c841f133e388a196c5db0bb109f61e191c884f310446004225a64a0f0497e418787b6159461e40b98a76171c30c8535017226ec58840b9865a02e207fc28f209d02e611d853b0c3214fcabd85350b8e02e49369557017a112c07f40bd85d202f416f40ff8dae2a8c9e7888920be41a414e9046817b4eacad240b9847614ec29a95eb017214fc36b80ff2ada107c05e813d2b6e0274033806924ba27f4af89593070a0ba413c40bd883e08ec29d85352bd602e430c853f01fe0ef4294956d0b8e155431580bd070a1e743cf841904fa061c38b95b90e224a74375888b016605641128312830f18ac2aa823b0a76171cab6852901fe14d4af5841f017214fc1de80bd0f3a0e1413e86d7030e09e213ec673084a01c4a8c4187847614ec29a95eb017255b429f8529077a03fc20f80bd08321e741708535047614a405f956d0c32155431582c5084a1fbc4c040bd8c32307436b85c70aaa18acac4949707da57c43a2875118a212fc65488c3194502e630c823b2ada14a429a853b0aaa18acb1f87cb0cb612640c384172bee108405c860109b248bc05e4187ac7e09f40c385c7047614a4ab686190a7e14d429d87cb0cb2196c3a286610cba4cec0288a032af6155431587c118a2554c18980bf07fa112c1c548c38e4a559c6708b1b19620f24903427d8b8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e4c6ea479182d2063430e85cb0ae6118caae93610f163db42068c6512a624b49eb86c918450cd607b8791081a107c2138953125a4d2c3198f6d02fa068419a47919eda05a42068b0d0f22319492a841f18ad1e467b6860b13091b8643088448aa71b24b2f43359e8e21120becb4d12622cfa07bc5bd0aa610340b4817d0c1603dc19a8783159633fc2e5861d031a55742b98ad308c61b823c1d401084e2b6a370c03100ee326428e8ad4866b16f4a4689290dc20cd410bc413042d0cd611a81690b9618747b6863307c6108c9c181851ea2104c19a899281ef16f42a9948d125a10340be816901ee2b6467f85cb0c3a33e40c6955d0ae63d2c56940f782d206f42ae86e10a621e0c20985bd291a24b49fd892b260a24a426d8d71144a289c6aa8d670f6a069c07b851f1ad51e0e29882350c66108c36b88152306104c95646e1846a16f4a46892d124e24a493b81690b9633e40c6910d2965154e206817d1eda2a742a9853718d9154e7b681690a6231942e5860b0c6a1b0c496892727f650fc0c68f7e842f30dc3c1417d82fa10349e08953125a4d2c0b48f6d042e315c92a8b5d18ca020461142179eda254c49689270b7a05a4305842318de1ec453892390f1651fc611417d881a05f429b8a7882fb202c9e0840d0dc22d2c3058423192903dea8a85bd0c161b0cb218487191a50ec3c884a30aa605f401980f7042d202e7b6840d161a3db463681691f0655740b1880b18453e0e7b6860b14e331944c2c86918451b867b6840d1f063db44a9892d0c6616f40b4860b083e1b840d0884514e20f6c4c281632aba3674a008dd48dc31b845a64b3588262cd27c1d39318dd3e062098d729eff104c6254f7d8dca1d1261bce93286635524b6c60b12d9248e17482e504ce4bca0b4c5d9186e05a248dc7b524c905a620c81688f07109c6b941698f061764206841f084e16cc305863703f624b44938f6d0c661e4c48d8ef908b216cc3058637125a249c4958929146a05a46d3491b8aea21123c1cf6d081a4e4c2138c6e8ee715d461146e18c164f9ca008b3e82d31ec499485b30a9e182c3118793143e50bc77c87d70f9205a4351867f12361dcc37089431166248c19f87829ef7439471781ec9eef15d46624f7390e62c8a7b7c6c5078e482a7b6c43d1ecd264603f8990990701fc6414f6991721e0a7b3c425081a10449c984311b9d05d60b481749ecb2ee46d34f63902a59da7aec6d70ba243ea7a8d0e52542013cabf4ac7882610345634f4b88c656b27a0c6c32b053cee2068b349ba710446e9478d882245a2390c3ef07191c76a1794d50e421c743c8878d0e313ce620893069e6f10346e64d69884a13b267ed58f220d1c9e3c8878d0e4d1dcea73892d124e24ac99185bd0c16188c3c98a1f0fee1f241088f950ee532ae67e8aca992b2cfc7a78b169927172c64a4b79abd205c2592c3c91649195e0168caa8b4f17645bc412b825635a22c4c5a70b11117e33a845e88b7116c32b40f781e603da432c3c310c919ce2e18672983b186460e420b8bde082a600c31b1925271e2208c009387271c4e1435b86b20d6a443c18d110d09ce30c8272917f104445f410f822606dc0874f35aaea2bf2799cdb108222f3a797c9311b4531f65bf841118f93c7e2208f1e9e5b10445f14c7998f210445bd4f278bde4e32792cc7b08222df2669ccd316b13c8e362893a9137226c4b94f1f94ae003278bcbed001a2dea77dc219234533e63c5879319f21762778c2ab052244ea777d40915453baeb1c8d7e9dd31e5c9ee4ee1976e2ed44e08bbe96231ef45884ed1a2f6138c8c34c8f991e23ca273c9110bc2139a767ce2b0012391a6e8c02f1ba124362da890c9d9b16d403f890c99bb337480b4d3ba0ea405c271907e9a130a3c82b4c9583ba32523e2c20317a9189669d89311a11177624386250b8a06840799455275e50843e285dc9abf357c5f74ecb98e631f46388c752a0631da71ec60f1c793b267d295f301a5215e42b812880d30194034925c9d8b069ca654ebf8822279a5bccc7708222de275ec41116dd3ac6568841115093aa654f841114f52b76638841116e52a2656e841115110f4e5e08b07032a0f4a753c5c127211c7e2e78619031a1a2c38f4ea581e63162751d15d0f8e455a750cb5907922f42745c1fb18c53a1e3fd8b6a90ff21fc91e4e838cb6556273cd02f22ae0a9c8914e77a066425408c90c893fb40cc4fe909491af170446b4e69a5160ada592c7b51649396e3928afe9cab2bb45548af69ca3103c5794e4d88220c7453f4e4988220c6418e8a7c8db30ebc36c4e4592b21d5a486c60d1219390e81791550942455a71ec61304f1375ea2392ff1bad38ee501873295c710440068b688dab126c36a43b3834216fca0343b187620eca2c2ca03182506c60d88584869f004c1a749458b4207ca229c6830e96046c22989450649037e05a82d101bd26de2dd89b68a97126c2a54a93952610445714e35823a574a719c06524a138be022941e9adb011443684c90a92026c6b694029c2b17b4a254cd388222c12404ccd308222e52376ce150822305a35ac6ed0d6a20243a24e298d661aaa711c0a91b05032e05281190195387e2718d829c272c1c03e8bfc83cf079c0eb85ae9c0b1a4c44a43cb83420f2a318c631244937fe0228e509bd30e0c99840d38372) (q (ReplayFast.packedGroup 6 0x2cfc64c806f004a1ed41dc860908162ed43649582833f10645ef819f07ca0f7c57b8bc3084e2f8c5068564833f10645ef8419033e2bdc5d883ed08461e0c5f1419f88322ec41dc83e3190a2f0a037c06f033e20ec20c840d195a0f7c51a483b833e10340cf883b00de10641dc8427198e2c740d1936b0bb224c46118233089655ea58ecb1707ca28d62098c9c833f01bc20c8b87033e2c745c2419f80de20ec20c8b8718da0ee46538813084e02841198a35033d329e6368aef077202842148b9727d224ec51a89891fc64dd42ec40a195de17140508b6698db0f94636483b80de20ec67c8cfb0832330c65a83df194d33ee0b48cf9907601bc20c8b85170e2c761ef8c6c907710640378b1d107605a458ec06f17262c740378419072621142148d61172d2c76037841916390cf619e8c18963b33e41f28aef01ee2c7267ccc9919c303dc56c4c99970e31b62058b8292db25b457d4c658b7a1b149f5863c88932dec5e78aa9183110865f18bdf1786533c5b7419faaf61762037c4270892067c20c8c6507be2b1c20683e307be0ee42108b3500f63e047bf84130f62171474d806f1ae2149c6b54c658892103467d8419033e11242138cf907ca0ee4212817d18da2c360be952d161a17642e386190ae2338429c887d18ca48f46ce4c6d80f60ee46d38c6f0b8a1ed4037960d1bc6149c6f7418f84ca00442e38619031d2c3667f87d702fa31b40fd85d319322f420bec17d161933fe6d38b4d2bba37ba67dc4190892109c2068cfa831f063c37e4cfb95962b6c2128931153933e61f6840d0772112c77285d91a4a3e02677cd25169931b65868a9d18ae57746364ad396fe2dac19e8b6c9583108c1f64449833e10641dc8ad307ca0f7c6778813084e1094224957b0bb232ac4f5cac116da2dfc53d8aed27d254fc4f54ac195821fec5548af495832a545e98b07034e2b02677cad307be0f940cf83b90896109c2248cef2af634942ec40a184065254050878b0f26058cb1f85d899df2a545e98c1b160e1ed474d842516fd32562128ca895a7067c20c8c95084a33bc1f1843915a62c6c2058e8715e52b4e57b8a8517c62ec45b789b703422b4a677c81307720fb477285d9084e28dc2058cab9a4a2f8a64ac419033e112c20f8c9499532bdc5428be317c22dbc64cc7b11d3532561dc83ed1dca17642138a37081628c258dc40b17812aae54a831b183528c65f18bc317622f8436287950afe27364b3932926b115962128b6e833f10640cf8565139a0f7c56c49cd833e159421389cc93a34fa42e28b1b1311273620c8727881a37b46d18931084a31aa2b2c19f083215941ef8b3e8acb067c5e7841917be2a442138c1927d226249a58b3f07ca1594581419f883e106407b8c95084e0f9439f8359077218246548c9913a2273457a8bd30b8a01ec434953d1556260431e8bc702c62f44494892b125a148c99488f5124e4d2c5e5942f1462536c0e687270bb21e2c0cf852f10c617242bb8bc902fe118c01a890699331824a8e8c98995303dc39f8a952a3a2a0a64ccd27160d1cfe57b8a850e7e2f0a64ac427192a182407b8c37081625745e04c9581ee2f0c2f88bb098cf10346d14c3797862d762058bae967f2f7c2058bbc95b3104cab047f19cf21fc481482ad22512b4e9788f468af30e042bc4a79a1de0a5487c45ab95a629e42d58d2e948316dc5204ad59b0e36644e08d8a95a729e4825828920ad29e683185ab233929c6a9e8a3089b313e426c4a379a4a2f0251acd25172d1e26603870118350dde3c48376944f006c1a94a25a17a1fcc85f49eba84a3d1a4dbc7b113d5264e3d887d70f263fe451849858826335c629496d8b8235623c1c7b10f05253e6778c2d196a24c45c9480b852a40aa3f8ce7905420a7c81b47918c261fda3c1cd4d13d51dce3c185bd0ee606842f8938b17a51e0e60c8bcf2a0a2c0a3b9cb0728522bd237ed62b017915ce7d08ca8842f40f43f9903882d3106407bc40d042e1e447b682170b7a03dc63381690c1618cca73892b125a249c20f8c570ae631b437e8b0d0b9606343c18a9d0fe21fcc3b947f1818e23d4305880b12d91e0e62b93730dc2319237ecc5729ce24b49a58633034621144348f4718ca14f454e45738b7a3db491d8c22842f103437e857329ce085c494457388261bf421185728dfb103421389930e8e107c0b489850b9607ec07b860b0b7a539c5128929125624b493b81cf26524c1449389b70f06031c9b8938f10161fc43f986fd0e060d644a781f70aea331a4a7cda7146e28d43d8942f0f921a8c396894f116e3da438c47838f062b2a4dbc3e502d2063411a93731ebe4f2c0ce89b69327107c4c28a2729ce24a493b892b14e224b449393050b7a05a42e581fb0c16264c063938f10161fcc3808f7717a1202e99188f524964a444054a7187ca05a411a8f5f033a52ca513c41f01ee182c67d8d9e944b367c0fb8ddc930b109c4c2499399562b624c2c40d083e4f040be480b91ea058c2bb84631f091e467b68f7e81ef109c209840d01ee15ce9c98d72866b35cc4988d5481ef0cd40b4818d2aba18749b0878b1eda03dc3c8840d12a624b42b9842727f6249c31993cb26b621122b9c33502d2254c49693fb0f2207ec2de85cb0c3a06342b984630c1600c403b880b2b621292405c33502d20634211955d081a) (ReplayFast.packedGroup 6 0x8e40be825c847f109420f825d014208fc0b48327084e1064633806f127e0f1c56c8dc1034e0e84a59887d124e230444343a181ee319c1e3844d23cd0a2e145904a84bb107c21380a104ba08e411983a1083227ac5e143a1884e09740508233047201bc1d084210852204c20c8e5500f60f148388539013d10a6050842704ba08e411989eb083232a2210c41913d62f8a1d0ca7b152a2aa420c8a8484bb028412e835b884a08fa12ec427014208ac12e8b7b16da2dfc304841912ba2dba12ec0a1084e08ac20c825d0fc6108219ac3d1175d097612e8bce831f46cc90582a320f5028620f818f00de0cd41d0832708ae20440508429083220f4037835b064e115c40884251a2e1cfe9ac89311312072460f4429962a2c7c9ac898d110248f4584841b081a2c5a050c3350742063c5778b850792106421280a1170d0e8603783350666063c21383a108320c9c212842917a205f439f831b07b6454a39fcacb159e1fec54d4429866a01bc193842508320e842138333031e05f41e2873f00f6454c8198429013e30a4864852d2a86046c84a473f8b8a1cfc4b3923b19b51cfe93b93292a664d64550417d881a05f2214d0332a9e04ac0219095042a43d21d0c18f066a109c20c806f066610944f58c94866b0cd4214873f0742106c4a7473f82d210a419a818f15de2e145cb85bf0c124d9c2d1c419170d10a619a841d0852211219ac419084e168c19a80f727262f4a2d1c18f0832109c2d1872716062f7c54889d11831168e07b873f084a27aa19acc67179d097660c8aa917bd063e20f818f04ba10642128874831f10940c7825d08320cd42b2c40d18ad0cd620c825d066a063c20683c700de0ccc2098c4b2bae31bc19387cf1125063e212806f066a0ccc12e841916de2db41e3840b16d60c9c213818f12310e862128844866b106419a80f704ba109449f433584ba0cd42128b6c866b097420c85650f6a1f74212842716f62dfc2de86092a21097619a825d0832109c41e8343883210344988cc6866b01bc12e832708320864422842706662e545c28b97170e550420593e9170626240c789270bb21e0c932852d1715097603787d506661064193842711fe09741a1818f0826103419a43438bb21f3c2d1425d91fe07ec03787d5064e0ccc0d387b5078e155c2ec834304ba09d4a9183a091ff01bc3ea8327084e0ccc20c88ff17a61f3c2ec818f186d23fe3ea806f064e109ca9e8333034e0f1c47f89190686097413a93ed074124662ec87930f9e306c55586c523ca341c8f048ff80de0c9c2138333083228c46558893831e17623eac4190faa03dc03784271b820c9c63380f7034e0f1ca59915310fa249c4608ad9110f0e741d0833b052a4f842bf85b70f16221c2ec47d5864e086420c806f0faa109c21087e3167e27cc5e789f11832069c1e393e91a4a187c4c4898d0bb20cec4608881031a3d7c1c4888719425324b0081ad0352099c3ce802904ea03ac09f8c9a8fc7539c49492771d2651b45e947d5864e01bcafd845684bb18642e5818f13323dec12e418f8b96063438f818f2aba1f521a1c6190b9607a436b959b09760d0c44987a32675155e3c981fb0b6e155a3e7c5b71a4a0fb41e386c517a11e0e5cb8b8d172a38f47b54557a9be15d22a9c29922690fb63d887931a264f921efd1df07ea474210ec8132af5067e0d08f47248a08720b9cb3f081617c45e1406f80de067c0b983df081a14ec5c580b90bb214d45c689c10a7e2e521efc17300de067c05c85d908320ee45c38351162e14ec29a8cbb197a325c2128c2286a3009429f8535197633144e08cbc82e705cc206835107be05cc037819f07720f8e05c85d907c614d429c84270f2634945e98c070f9e2ff21f1c4270172176430787930fba29c44b493230fee14d4692878886a305cc037819f06a210341f68423017217641dc840b146d0d460b9806f033e02e42ec80250a7e14d4206840b1dc105ce037819f0172176420c817307ca0f7c1a883df07ca0cc420c83b9084e0f8c29c8cef02de3d94a9688ff0d9237521f1c23b07c61b5c2a98611169a2d2c52089930dee1f8a1f1c6110a5a0f8c2a9cb2f17a24da46d343e3969a2d2c5a2870113250d4605c85d90f262f0c57b842729e62f8a0b9c06f033e02e42ec8419077205cc1a883ed08460f8a0b6c16d12650f8e05c8b350bb2104ca968d7286a308ec05c8419004a14fc36b87a50aa628720b9c06f033e02e42ec841907722ec41a883ed15ee108c0b9950d17c50d4620c806f017217641f180250a7e14d45e1855317ae2f643da900a869f0d3c1a8419f884e10640cf842501ee33841ef844b881a31ac7978dec833f10943c183df033e01bc1988419108a109c1ef83e507721f742ab8bcf18322c0c5bd86271e4624ec99282031a4a305c3648987131217645fc88c1268e14ac5928c0318160a5430984cf1232112c7d3455787be18242ab85c512da2db44b58bd292db0ee45748b7f127650743648d25131a2dcc2ec9339268e55d45ba45578fba0f941dc8b0715da25b474985bd1aba24a49a38f34867b155c4db8bbd067a2f3a4dbc55715a618244b58b1a8f071e0c1f684370f06067c5068a35177a30645818b7b136e3a4c4b34a358c12102c5e0896b16d528363c18ac090772cfc2de840b178258145da478387c6067c5ae819f0832))) (q (ReplayFast.packedGroup 6 0x2e945d4851107a62da2119cf6d082213b420d8d1e843b0d440cb821d073208c411983ba873355ec1cc80b90a7e13b440b841107a710d46994399832e0e641ddc8ad09d90e660cb8a7f08364dba10ec351032e18641cc825f15c6170427680b9043a55b454c8a7f15862b1436183d307762ada1e9c41315661fec72f8d0114ed0e661a8819707322a645b4823b164d0e661a88197073213b405c8a7f26de0eee0cb80b914fe10cc5628931083e2ad21ccc351032e104453f823715e20d442088407173a0f141add3e5286a26243c5934b077658fa0cbc35b032e2da40cb83d306b6186420884ed073233ac11c8c47188a097c3eb849b082612ac6198417187d065e21e83d31ad208b412f849b0c3206ac98d85c7088210446768df1031a065a1e9c3d3083213b42088ba1084213b420881170a722eac38b8d3f063a50c2210c41909da10441e98af1174249545cd8411080e10ac5ce441987a6097c1ad8233187614e43238c4516d214b438b93a72971100e289935887a70d6c1e98b0b080652642764403883653c457843d38b8e1864596435b87a60d6c1f1c41f09d90f4e1ad84ed0c320f4c1f18ceb0472097c24d85c108062e6c5d68bab28521f5c2558b99174a105e28d911088070d6c276823904be170430c8ceb03f6100c0d389310f6a354c2708d490a364edc6a244038472097c24d861919d634545e887d709563434209851b222233ca1f1c3d307c6100c5908d150f62105c5e88e9b1545105e2e386190a722cb4312440387c607ec1e985c70c3224c4599888310fa3e246a484030a4e354a201c6190b8e220c43e83d3126207ec7c48d4929c6148431243e387a6171c30c8b9b15e225e45d643d386b60f4621384ec86b710441ad8b5f078b10cc5d6435ba7ca263c46c882886a317642768411174d0cf6208840f177d0cd6700841118050cce2088bfe866328b420889c884bb0954a22423fa0f60a348e5422b83ca3c820e4d2dd03922e242018b868393104464f8409197105ce80b909f054e42ea0b6d1e92216158c8f840f7a2a60ab4819406f884a108c3048025082e03dc5ce806f16d1028617882ef08c101be4b58bac804b107c0b68419004a01bc213872680df107c212816d084e009420c844917bd0096212841f004a106407b823f00de05cca738929125a49dc0e4822a804b4e4c20c80a1084e05b401280f70c122f4c5fe85bd0c6e24b449386e0847f08fc12e8425083e109c0b6898484bb05a411fc23f02da2e4c5de825d084e0f44a0c8c18847f107c21280a102da109c20c8845047e16f4198833d004a20ea198cbb1178650a45f1416d82da0284037823b0665097605085c50b822c0c0128bf8847f0f1c19a416d884a05b2115c23f15ed067e0838ca282db107c0b680a1045602e42ec842704ba10640cf840d0f9e2ee40b78b16833f0cc40cf840d117a31ba198d541196e2c7c1e4939684bb08ac213816d0832028405c8535004a176420683510f9e2552115c41f084e05b420c825c82db107c20c816d084e028405c85d904560cc41e2835b07b60f8a1e2c7cf160d0cc605080b90bb208ac01285351fc654f430787930f9e356ca53422b8a6a1e0a0b6c22b084e05b4050806f102a30645bd8abf0fae2c0c3fd817d17be105c5e7422b884e05b420c80a10c66205455f841f0c6605cc30488451e9e08aa11fd46d15d908ae5828b7d15d22f820b9caf516da2ba45e1416d81420cc4037816d08ae08ec11a8173084e08ac0b48ad918a6105c66b422b96d62ef44a48bc082e70284198806f02da115c11d842702e605a49c4417381420cc40378457047608d40b98773082e08ac60c8bdf0ff61082115d393045505ce5bf939316f505b60b98811014202e42ec83c507a61034225816d082e08fc6b993691ae105b60508173017220442ec83c5089610640b6444b8b6e0284012853515aa4ab41f643d38b6e2efc5e083ed0d8a2e0a1e2c1731022104c05080b90bb216dc03787a5078a0f4ca0c836917710f1605080b90bb21e5c03787a5004a14d47f186d7078a1e0a0b9c815084657440b9844b014203dc5df8b6b175e2ec430487b515d22bcc0128bb51e820f1c4224173aba205cc225cad9167d05ce07b817288531a0c70f435fa0ca0d7c822442196062d242048b3c878b0f4490443a1acb6337408e811f21110a8e8e290570546465a1adcbc3079232aa1a1c6190b8e0d0c00886fc82db0d6c206816d177235ca1adcc37146e0f2457943438c3218ac672857301790c9e1b4911c84bb03dc225422b96362f8a050c41f014105f626b941a814302840be825d0466109c1158327184232dc3fd841919590c9e050817d04ba08cc1938427045601bc1a18c3108261cfa1a1c17d064e109c1a1432781420974119817d170a2d9c2138b971552168a12ec22b037a0d6c050422b82fa0284115823904662c545778b09084e24c458f422b845610940be825d02d230b212ec21902fa09740b4894e84bb05f410c841d108908ae0be80a115de08ac20c8844847f2cd42058f3a833f10345a6417d883e028411f825d083205f419383a10466067c2b243a182fa0f14193823f084e1064050825d033e08cc11c840d161a31ba0cfc1fb033d0c9e20c825d196205f411f842708320284119825d00de2b1c20681c915b6322454e417d847e109c20c80a10466) (q (ReplayFast.packedGroup 6 0x49e208800d137d039622f802681430cdc01340999242009e00e8399036e19b4333865f0e22009c05086cf0132297452f8a690d861c04072921e8133104432f8027014200743368711073206dc4fa89e70e020264072c529103d028629281b68133199c32f86cf14e6487a013c399004e0264a2989ad01421044259840701ca276c21589d281430e64013809928a6207c12f801700460074070865f0cda1c4452f8a692882278a04cc65f003a19b4388802708ba008c04c85c71cae3ae43e1922b070e01bc11c83428133197c00e866d0e220e6440f8099082200741cc845d002e008c070824713ce3b4484e40998732207c32f801d0cda1c4452f8a690e02091c8c3401d836e146c0138ead07320b9c0db80170cce00744d68127043a0284386851f0a32207c12f82472686026484e9183207e04640cb8a72843b13fc093419788223db41d989fe824f0e64013861d1d5a06dc333865f0a3a146428f9471103e1b3c12380c32306065c5398315082208ea050c027036e19b432f861d0465009e10e80a1082206dc29089e5014227ec0938245043a104400b8027004600741e989f52cc2273a122cebf043b0874122839914bd09164fd80a0843b049c1228399043909160508521036d08765328a5d138229a2093c337014306dc1cc83bb043a02845328a5f0f2628e452e8523073202845328793043a297c338865f0f4219b4388881f269229a2050c41107a6087475f80a108be0e640db852b0a4619c432f87a107a20f1440c40a1882227d41cc881f0cbe087433687110ce21e840db80a1024e47e4913831d0e9e1c0491189a70a4a584a093c41107a50286037821d0142197c33687110ce21e8419496171336269c56b86c50e021e4c90e40a181420c541cc881f0cbe087433687110776182431d892d126a24bc493885912b60f8c3808753080e1d5c8ec871b0dc6118415c82f501d622848e68245024d0f8e13c944d14290f161dd86090b7a18dc4968927080e589c1e28a3914a610bc51f43c5949610bc51e421d843a136c1e283d307761e4c24c43d3802e009c011801d0f26273a1e8c24323190f161cc881f0ce2197c3d081b70cce197c28c86cf1422488a1ddc9ad07330094037435188ca45dc3239216866f149c0db432f865201ba18fd061094247aa173ca0713650b9620389da84bf265c20889a28477268c4d98a6714ba33f49194239814205a2119d4710a3a1c4a117c2e500dd065e0db915f230e065c2088a690e9e460c28c9612843b14740db419793c6265c18e89f482d30b9c03740e58b7a267ca7340b9a1d61fcc874406f80de03940cb81690826340c49880b919e505a6072806f02d208bc20884ed10220eec3d2831f231905a60b4806f01ca343a0cbc0e500de10442768413081a33d420d8c3281cb03940378233032e03940b48d1100de310c4988d5108220f420b4c06f082205a427640e5832e01bc20884ed043a15741dd840d04720f9411d839908ae03941a88d25078e0cba072c06f082208742ae83bb09da065c206823907ca08ec1cc845704be185c1e2833702c607b40a4806f082213b4a5780e507a50cde3da879309da54842bd83c7065e0cda072c0e5213a38e420d9598878b01bc10e83c504750f4e55b841d15890f162ab8aa287331ed4208821d0aba0eec12f85b70a9e13b4408881306a2354c69189c11236106c6a28967188e146c0d38c8d1a910d46208821d0aba0eec12f85b709da24c41f6833789361b0ca4e841b1a4108ee20884ed043a15741dd825f1a0a107420d8d15186a1ec40fd823b10262f444e092651a16249c28d8a051a1908ee3eb8627043a52bc9dc8d0a84731044276823b1642341411c87b1083a345211cc21d10e6494c4b484110aba0eec12f84ed272e49941dc83db04722f4211dc411043a15741dd825f0f2616dc27687b5047648c42ba891b0f9a2cc41dc8239902608e211dc9cd08220874276823b12d2494c7b988732a0d08ee10e87932462541c591422f8aba08720cbc06f017310441f1406f80de02e45d58197045e2ea412f821d138214d45d1422f866e0e62037c0b917560e640cb823b046a08bc5d48af100de2da42df9241173625c46a140b9873202e45d48337a726109c5d640b9832e0cdc05c823b102614cc1a8825f08ae2e8c3c983b91ddd0e6627683d317520e645ce843116d2065c9318af1043a561c1e24419a37e0a5c831441792fa4e721e9c399173a13b49c98bad086a2da41cf842f17350e6620384ec832f0e645d68197087a2da20cbc399175a105c0cb8ba907a64ccc5cd43d3873210e45d643998f62065c6208ba884730cbc22b41978472149c5d5839914fe065c10e83bb04be270428d8ba2877747ec27643998472149c2208bab1c9a08e428d87171a7e50c211cca7f174a0e6411c84ed07762da407983d30a6614b45d58ba11c9a2af21e9c3d3175a29fc1dd8b69174a2e8cb24841788662e721e9c23909da0e6410e94511a490eee11c84ed080e0f4a11cc42507322e9411c842704be121c5b48bad043a17042a793bb083e2e6a11cca7f08820e6411c819710d50e665d28a7f17520e642888b68873335a45d28a7f175214445b48399175a539c494932907764fa41e9c43117390eee5d494e712524ca41cc8bad077650745ce43bb974a29fc5d4851116d210b45cd439994fe) (ReplayFast.packedGroup 6 0x14cc5f985c10b8e18643e18c9327ca103c4c48bb7124e063492b80310f16589c5e447c3882214cc5f985c70c322bf42b88b8c8f3f10c42068ad08e770f2439d81648f372b34206842b1d611e5e208876f17c6117c57b47839be610445fa4773880e2f0c57b840317c51dbe5018bdc8ea71fcc835474585521cfe22195da8e7b20dc5c346e188221b82397c42b1b511c9e1cc8b0e8e2f59c45c14715ace22e1a389cc0f08220e64706470f83220282386c07500511c2e21c8bc4813f14d4296809e8e131fcc837470786560ba237ec42b07dd1be649e87148c4b3d643f98f6087f317e42fb83f90c491bb684187f320fd1b862098c4c8d9f28dc5dd45d38882174c63e467d87b210449218a3706b659ea33bcd2514022ee2338c67107ae2e3233ac7d71bc119c66928a8e8cdb364c7f84667a05640bc14490288cbf0e6411e46559eda2e22329c89d11660cfc1a0800b0caa0afa328c0b100da00a231ac343080118c67158e2d0c0118967f68feb0c0118767cc8f9b0c01175e2c989448ba70f642eb85d31a4a169a2ebc441272631e22e9c411080e2dbc2e38619080610ac5b6425f8822097c5c945bf9b623db45e245b395c23db454345a386b2272a04ec49b013916160ee82468aeb0a7482f456d8ada1e922b9c11f019114064448573054e466224cc039073214042b188e51092034420884991c1d010e0218da103c239f22b9c2ad1111159e1d583128aaf10445e14185830a00a2255c4ab1ae913b62ab80ce88b73ce457c4427976210446b244259b9610445ef442386e62aba0bdc42302f62fb2211c411261d03ee212853501f610447b3840d0862372a07dc53700de14d421280fb0a3e357c21386090a62116c31a89292652108c39284310ac9108e6079359179610b42038bda81f714d421280fb17da296c5f840fb81f61f5c21187ff131e236421285350a6e01bc21b8f33273a2e4a211ca5b01f7108c29b806f020a045c10c84db01b60cbc2b384ed01f5159e18c8b968acb101c5f1455798ba20fa07dd0a923ee436406780a5107e212c07d80f90a0e017c3a286b7237d108e212842288b72ff43928bf4884f30643928c0a884714dc40b41b5836a089a210c3870e6e4d5a12ec38106ea4d5a0e0c39919a501be1cc8423272601bc5f78423083e105c0e08c7b102e3cdc30c832116b2171c216840317a10706210806f884601bc9c981c080df108c03784110df20972037c4110846107c20b8619102e01bc190845b16f901be20886190b8e2c14201842717a1005e00b806e87c70f8c03744d989b201ba289ccd900dd142e672806e878b0f1403744ef8ca201ba276c79f00dd13863e5806e87770eec03743b3876601ba26bca1b00dd0e6e1cd806e89671c2403742d985b201ba132c26500dd0b46168806e85af0b5c03742db85b601ba16ac2d500dd037606e806e85a70b4c03742cb859601ba167c2cf00dd0b36166806e858b0b1403742c9859201ba161c2c300dd035e06b806e88c31c1c037432b865601ba22ec70d00dd0ba6174806e88af1c3c037444d8e1601ba134c26900dd099e133806e85bf0b7c03740d581aa01ba06cc0d900dd0b1e163806e882f0e64226845708ba104420b8b7c88bf0f64692445d8732108c63d8bef101210343e7842d1b99115e1cc84230382115c208845b88b62f44a1988d124ce2e5222dc411084d115e1cc842188462fbc0fd81f7081a10845e840bd817a01ba226cc5b1825112e2088ab0884f10ac55840db81b601ba1f2c3e500dd07061cc841f102e2a4c0e084239c32104460d41c18382108c11b8cd28847070407a842719a63c94630813319e22ee20e0c7b1084614ec29a84270f2614a42258bef1c0634a46fc8e0b272e175c24381c10acd112e20883d9180a219c5fd444987b2219a213d57b0b09108e3d882310846161429d8427082231ec6fc81a119ee2022213cbef06b62df2211c42317de561c5be44238f6206f42089397081a3a84210c42b1b99107e1cc86ec883b0f5c8ca441b87322fba20bc41108622ac2103c20700510976b388b9482cb1fec0fd81a10b8a1ec431383c90ba650cc64494dd28ce176c3f087df12ce05942c887cd0fa219f422d4017802e09721f2c0171245043600b810c87c7005c64343d3802e3b22069c01701a50f4600b8630878b005c63f43bb802e4e7a0dac01703690ece00b8fdc8373005c0dc4343802e4b0219bc0170e790cc600b8c8a8653005c9a242e7802e1faa172c0170fd90b8600b86768053005c01442c1a7ca4fdc59242a391d612b2122c60f2c81063e0c78245054a0a9c8384245a76646aa0c8c2c100dd056e1ac8a630f36056c0c8824514c50a2e639841116e9009656f8d39004a1044329425f970a0e7c5b3424583a222c211dc433103508e67c989831da908d6151897b052e0a2a119c301029908769ab810e836f10444eb41978ede05a2093c399024e277c2098a2c824f0e64207833081cb206428540bb89de01ba050c2e100dd02661cc8d7f08222efa013c01704aa02ea011c2352ce635f200ec1a70b66105a00bc017003a1044172401d802e0e644f1840d1491005e1cc80a1135a026401386710cea197c00b872f085e118407580e50486049c4ff89e3141228ea00bc3990142206421880a10732026412f8017004600740708243213a049c52f80c713c5)))) (q (q (ReplayFast.packedGroup 6 0x3b1c05482151c3d0ce62aa8247047a18cc29c864705f610dc21e83f1082e15549148627117e3fc2130c0450bf60b2c2fb80e304a2156c047802905f20302071c26105ae0e64025859d0b26038cad541779fc23ff434183fa81c758dc09e800300960384071800704a22944a87849b2c4209c461486590cf20ce48ee84e11f7a10dc24c8eed1fc23ff4760803d0e9e02b4450900911be11c42c2833d013205dc5f745858b42164c29c87630486159c0f84499893214e4011824306e63b1a270d50f2c420ce402582710cf20fec24c874700460dcc06f8e9c8933155407e43fb9ffa1d3c06f8ec081fb3fc47248d9081bf17ec2f4862507f20a5493c4055942603f2001c055061e17dc2f480030a0a15542ac805528f6037c16980070a5a136c2aa8e6f1e163c6c76380a90931015606f85f70bd2000c28282d905a60e64296852f0a62138402a85fb0bf215542ad85a10b26064c1c0837b03ea10046b6881f1f523f547fb83e385561cfa06fc5f70bd2000c28282d905a60e64296852f0a6217ec2fc824701be1614027962d03be0dec200881f1f523f543a28e6481bf14c41cc852d048617dc2f480030a0a0b6429780df07c6174c218840f07f50f8e2088f6d26a5037e1cc8055903e3ea40048e9880070e64296852f0a62136c24d82510aaa156c2d0804b05ba0f8c06f808f00aa000c92c9563103e402438bc7f32001000e1cc824305a2001c16b82dd0bf617e42aa855b0b3a167c2d085932afa0e1c1bd81df080216cc001925b1ca61d147e040038d06000a2d9cf9d1f921d1472c40038dbe16cc4a18947113a237c237800300660afc1fa8e4a8b671b7c1cc87052382392455685b31eda0c6c5c440559e2a337c1c0805481bf0b741cc852d0a5e14c424d859d0b26091c06f8f13099a1fcc5f58f1a81bf091c78584db04a215542ad80451ada064c7878ec70cfe00f423788dd113a1c5c16e80df14a23c4c00380ad1d3d1c5e78584db0bee17a42828e6f05a6001c10a8e2288d717642358b548e2b0e7459b470d9cb62c1a381c3a51f790e3e1c78c2f00451b3e0c694608d970a1435e46a5855e269233ecf0b1d8e158c78d46718fe645ca328c5a10b3a156c386459b8b2e166c03a46279f923f343a48fc4832f065c16f45d3873a2eca011c399004516b63ba876705d10db61b682e880470e7401186271af9008e2938539073a35e42998d77176635d42e98023073a048403f8c9e8047008c2d68399073a03d42e9cc4d08623caa011c5ad07320e743288d7d004608c41ce8c4d17662cdc5158671084e10cc6c0873b0ba519c61ce8c4d166e1fec6c0880f08724f6c6ab8ff1292919461cc839d0c4f2ecc7b68c4d12a624a493b8627084e4f9ca368d810872355a313c399073a189c2198d808c4f0e641ce8bb31eda3134a6785d38856355a2d6c39d07322b222c8d43311a2499a287cf5b27e625da1cec411073a101c2198bb0873b10441ce80991782143c5b58cc917050e762088bc10b220e745de459188224e4c5e0450f8862364a285d64705bd008e11b802286bb0d746e844d78732498a236c39909ad117e01f8b608893094c328437787520dda12bc2570f0e0b82220c6190b4d0fb614a8896879b1194479890b149e59a2122c465048a047c08e8c8f120d0d6e293853902a2104429983cd06b60fb45f984870f62101c43287c287db10441f6845f17ed100e2158bc687db121c20887b107b2101c4328867179a10ac5ee435b96022bf457d84650b6a0d6c2d643cd8a7210442998bf518122ffc57f87b108910d6e48887d3122223e448581cf08ca183448381191185072e2038bd682a314fc0a884411d5210440bc835b14ea0f642038d2515ae18642e3840303950d6e2e78321035608b430c867715ad054629f835b079a104453a85cf0a662a2c220874727ca2624493815124ae063429c878b149a2a2401885c12c4e2a0a0a8c15115ad0f360de853f138d0916287811b121905e628582c102f1068e1dd832b07c906762f68aa482f305e421881a30a1610443a383cd02a22a320bcc50b03460f3420884410e8e4f944c788d902a2169c9318a6e82a31f5c9f28987131621544c4892724a61ec41ac85cf037a189c208854f0b6e2ee43c98d25048a0fb47ca85ad2cba058c1dc83d708861c0c0a8846d09c605e443189250d961a942c8819d221a07cc11b8077025229f2285c40f073b0d6c20893e5131e236438b435b8822103c29f8a8083470d6c0d187f9082211041ce89cb081e2ebc36786190b8e100a1cec35b03461fe421b867d0ba50d6e0d184111ca1068e29f81a3082229d49f2898f11b259c457742c18b8e1864299853f0ed614e43bb89bb0a15068e0d1853f058210b4208844127ca263c20388d90e2a3ac20d1c1a30ff20d6a160c1a30b8e18643fc82c108620d6e1ad85d285831fe4208877283972a0c2168a848347068c3fc840708561e5a0d1c411088219c45808bcd0f6249bc9f287d70b8a068c16089891bc2249c9a588c12aee0e743c5833b0e42058c5a781ca8ce349bc69243cd8a660f3433882788f872f642158bc88ce310443fc84410ce10f3629c85c70c321044220853317e61ec43e1800d0a4e14fc1458bff1516121c1e68afd10ca101c5e4842d17b10f36220800d051610445f985c103564c6c6f8818d176e0f34a0c47c38822) (q (ReplayFast.packedGroup 6 0x3eb2077c3990b3a167c2d0859307ea3ac40708fc11d66116401e80d281c3110c1558cb881a7054c0518399049a53dc45088b710ba209445c860501de03c41c9841118c6371c140810a801317e42fd801700160df40628401000e015c0228009070617dc2ad859f0b4239fc74083f508860e6465c835507a60c8c1db40c580ae005c004800b0706037c74080c505a63a32062c39908861324744874f055620245c4853d0a7233447378f6d0485015e00b800900160e0c2fd85f90bee16842f4925900ae037c7408e6b0c620aa422181c307322c6202bc5f90bf6005c005837d0802001c1c185a124b200242fb85e900ae39fc7408e6b0c620fd415481c3162d015e00b800704ca0e642fc85fb00160df420083830b4249642c9859d099a1a74128855b0b3e0b741f380c501c202c4224802901a6015c07e86f907323d347d6829307ea072455340fd9c9639647278e3f07ea0a441ca893681c3005c00585930b3a13341c185a124b217e42fd837d0802001c128869d05ba0f9c0628265000603f41cc831501c2091c11e80a30c8e08642d98e65073216742cf85a10b2604c43a28eb2826302b408e8059109a229207ec007073217e42fd84011d3e38dc781811d07ea3ac2062c2510ab616742d083b3025e38a403a400b801603f4062813102823c6a098c0fd018a002c06f8fa3002e0b747fe826707323f8422c8eed007a012c00182510b3a16842c98131099a39841f3817706ea49647e882a90386110c58c4177800e0e642fd85f90ab610047df83f502a605dc76084491ec20a4c46281c999720c746624177849a02ac0568059199904c607e80c51fc2002c06f80071f460b747fe86831dda00f424d825114a23b0405688a1113a237c454847109923fcc3a781771bfe04c47e881e50cf904c615592bc81fb0b5c00540c58016031416e87f31f39031600580c505ba0fda062c68700160b7409880c481bf000c07340c58016005c24d82510ab215542ad839905ba0b4413380fd14a2060456b80c50a46132429c80df027e37fc2aa8ad7073215642ad8779103207241c68fb7076a090c21a8356839317ec2fc85550b4207941ba82270802169c3a8817b0a22302206fc0070b3a167c06f86bd04dd037e3a3876301be3b0a0c0c08d076503f61cc85550b3a164c26683e7018a2b5c0a087f31e250316062831706363842062cccf063a33a2005c0170006126c12885590ab616742c980c5099a03f411c8ecf0476002c7358e851cf60724507844f0ece461446e8e91000e4a8c44e86e3106606ec15c8e731cfe0fcc906400b84760d642aa8009005a3b547c98a0f042a2384472885f109229640c0800b167655a211dce9500123e8a11cc0030aaa03f413c82391fc23a5427182d91ff908e607e85550bb2164c2ce80c5099a1dd4001827904720b641658007067a052c56b80c70e660d4c203900117ba191c11d423985b207263f98e8c81fb126c00b80fd0472072416c81318fe604c20e4c0fd04720b64130813081fb0c5407e40c5802e126c0628cbf03920f0411c80fd81fa002474a43c18aaa1ccc54685550bf61ccc65f85f9078200242218e8106ea0b4c20043c187e6155439983591cf63e8c76a8f93141e00d446e88e11166217c1b281811f160dd41a38f8f07822f320e4c017018a32fc1cc85fb0bf2155420881c901fa0b4c667875108020dd41a383551cf6085476a435580123a0415582911d123f3c73940fd8472002407e40c5818a07243f9830f9d1a085477340c5802e000c24d8555061e09e439983531d1a3f6c7fe8009080e00e434384711f3a052446e82cb15ae227400380c5056d0d4e1a984e30fe63f821a9c7f31d290c3e00b813109361fcc130cfe11d2a00e43ad84e3001226d411c82cb000d03f673585631d09038e2fd85f70ab6023409980c10051005e2ac855526a2005c02295a901c6098400b804504a2156c11780fd011e0b0c01441c99dda085474a40fd84c2038c18784170732005c0e48147048e14e42aa80fd07e2272c7e841c99e261fcc78d40178732164c2ce84cd0d2615642aa87a7061e005c7e383f10aaa0d4c1ce867d1af5005e1cc85930b3a133434985590aaa1e9c18780170392174c1a9c3531dda0da47e8435386d60dcc76d41c981c6098418784170b42005c92c823d0936155420881c91fe20fea0e4c30f0b4249641698007039217ec2fc85590ab610042168352847b090429d823c839310442ac85550ab60d540e483cf0e2a35ec213816f07ea3b621e7c4110aaa10241ee8b43079e3b6a00bc5930b3a133400180170ece282a211ca030f5e1cca20bc5551daa39ec11c8fa306e608545dd40178b2616742668a6d061e0984071849b0aaa08bc8ee80170cda0fee7768e611fc23a547fe82151add005e2ac869314da005c36683f107d20fec21782370c8e01bc724841687f73814217881f00de40147d4874b20010f9e3b086cd04dd09862aa855b1e86038c001859d0b26098426687750d260e6416582d9000e0cf40a583e70bae0fec121864714da0fa42158d93082f15547f8900887f717dc5a3854702260bec24643e78732052c2ac8555047a10c43d4843707ce272c76d84231fa10cf624d83399cde3c4c7858ec701520854214426181c6126c0229637197e0e641658e2f04e20524003867904c20ce47378f131e16) (ReplayFast.packedGroup 6 0x2b242a281fb2c62355c09681bf162104c628d8521004602646bb870102623bac60e8c4f0c8e487a098c5210a36008c04c8d770e023bac60e8c4f22f9033626d8e5702c655ec2e38eb90c32008c04c88172abe1c042e98131019a35e2098c5d3087a313407a94cd159103362948521019a2b2477593a4825b36043eb8023013214b425541258bd617b455c811f86521bd4085c331101903f6153828f20a503c614d911e81df4e4c54a40e38caa3342070d1b3232e0a6c82540df85320abc82040d39d4a36b2066c62f037e338a062cbe517ce2fbc3998edd17d1022637886e50141021e18380a080c31034758405d950a101c1cc8a8680af102c2098bd4802f018c014400b8bb23722001c0030aaa51d427c800307321554a3a869f0a5e14b440f87170ab215543d0965880130e649a64003802e00241c3800b00ae470400b800907020e1c02b805d0dee099c12885fb0ab217a400182ab05220fe431286b305c20c34162826e8007015c00b839900120dec1c380030bf617e42aa806119960d4c1688007080204b465c83f51f7d018600b800907020e1c02b844300bb1fcc7e84057802e00241bd83810b3e168402b83b704d6167c2d0801700120e041bd8057076e0e4c0058267070e013c1ac800304a20ad4043805d1fa23f247d6877d05ba0fd40308341089e20ac7e688a30375021e7d18f8b1f3a1df41fa82dd068239ec41580a911460afc7d486db011101762fc85fb002e00241bd82b508020e0402b83870006167c2d083b70732013c1288555088601747df8fb905ba021c7da82ab0259021e15a859f0b420edc2fd85f70ab6113c7dd830b0dc603041e9808680bb110c1cc855507ea03846e48e3d0f2652847f98ffd1b9e113c0928de680af002c00b839900120dec1c383810bf617e42aa805d000e100402b82dd1ffa3e747e48fb908860fd4480405d8016005c133839900120dec1c0804f05a63e747e48fb9088601740cc8f5880bb15642ad839a80af002c00b800906f60e1c1c0804f000609442ac82b5045e015c02e80610d660eec50540618b3a164c26680e300ce3c34783405d84a2000c00b800907020e1c1bd800b00ae17e42fd82b5080208bc13383990b3a164c02e8061099a3ef4ac9873f0ed60aac7fb40618bf217ec15a8401073209442ac844f0d66247c7e783bb05c21b6c221808707ea018465c82a91cc1021e7258eaf055238d2030c5f70b3a145c12682b911420e642aa84431b8e372465c8dcd148e1e643c782a90e321c8c72e405d802e002c004837b1f160fd41c38fa30bf217ec15a84010732155445f890080af17e42fd82b508020e6402b806100ba021c39f40618bf217ec15a84010aaa3e3c7e88fc51f5a3d341fa82950f26330202bc2b5045e113c264805680bb17e42fd82b508023e2c7a283f50f1a2f0a02bc0571d023e3c7a68e4f1f9a02a414983fe80af0e6402e80571cfd01762fc85fb056a10041fa805d0822110c7a28bc280bb32e46cd8f45072a0aa471f40579f16392c7a48fbb023e110c09c400b802e099c004837b070e0e0424d82510bf617e42cf85a105ae0b2c16c80070802002c13683b700ae3f247dc8f5907ea0e5465682970992396202bc7f31fc2015c74a400b802e00241c382d90596001c16b83810936002c02e80571d2a3a043e38e8880bb3f847e087c71fb1002e00b800907020e1c0664009802e0e6400583830b42017492c800906fa0d642fd85f900c2037c946800708023e3c76a8f8b1c8e29ac1fa8b43162e10441df80c506b9018600b800b0706168402e92590012000c03082cb05a63e3c76a8f931f3a39ec53584e3042a2bf2030c5e90bf6005c1cc800b0706168402e925900120df41ac849b0bf217dc003840100c20b640778e7f1d0239ac31883f5005e070c79c80d280c33e3c76a8f8b1cf629ac1fa821515ed0176004801700160e0c1be83590bf617e402e8cbf1f1e3b547c98f8b007a0b4c16e8007080239ec1fa821501a50176004801700160e0c1be83590006126c1cc805d000e0b2c06f8f8f1daa3e4c7c58f9d1cf6085401a84e30eb62e345f388e107aa217c302405d8936005c005800907060df41ac800304a217ec2fc854d049a0ad420080f1251a29447c78ed51c4e3e4c7c58f9d1d56054c01e845907ea1a0c0558c55114222dc46f882511720d14238846f00c201741cb87810ac2157c26e96070422034a078c5f90bf60ad4200839906b2126c11780ef1cfe3a047128e6b1d0a3a341fa803d01a610441088dc50672137407881451d6103c603b854d2b16267442840d38732034a077c5fb0bf20ad4200839906b202a40778edf1fb63f047d88215006a1b7c1fa82bf17aa2e1c45083d50e6903be2fd85f9056a10041cc83590072015c1878ee71f923ee41fa80d397aa2e1c1ea83bf0c0a0316329885a80af00e427189b50eb5002600b800b07060df41ac849b04a217ec2fc855b00ae031400384010012060426482dd0732034c7718edb1db20fd407040d384a2294406980ef1f623ed47dc8f490cfe1b7c3a783ec81df0e642ce859f0b42164c1fa80ef1d6e038475940ef87ea0e64a7b88a1116e209c45c80ef01c208047a640ef9f8a0e547aa40d38732094452880450ab616740338dff005206f40778fd91f8a3ed475b8459007a110c1fa80d315a103be1cc80ef07c6))) (q (ReplayFast.packedGroup 6 0x8ec1918bee81eb0e6407a43238732149c5f48b710a7e2a1cb18870a84770e640cd8323150e10f45b88439178a538c57c823b0986259c93b946d08662f52261c7b50d86170448d87c915761cca11dc399176610cc11d44b18b822184930899089574f4c07143238732066c1918be7087a2dc426b8af913821264399432387324c441cc819b087a2dc426b8af906460e640cd843d16e2135c57c8c3d01c512662e38619092f15c4071448d8d92038a201c64f2875061e1ed81870b1e19ca191c8f124be20d44b7863901c50c8603f80e2848f09941744225a746038a0e5c6990e21066e19184110396066c191841108662ff20cdc399044a066c191800d0641089619184110395066e1cc8323082212345eb824708060864116823115f62a243eb819b0a4e2fec215831d044a2f1a201c399064610442468bd715ba125c57d8323082234f4201449787320c8c56e8247082212345eb823707322a24191841108562f1c24ac59101c51236203832288ef3324071432387320c8c6388be50862374a191c39917ca11dc6e18323086637ea191c399064511de1cc8be507e6374a222cf4701c50c8e498872e864310c456e4247a7260e646fb841117f1066e1cc8411048e066c56e8bf706422bec19181ab045a173c208867717f90c862088bf7037a0f642228bfd06b629043928bfa8337066c1cc861908222bec56e84770641066e1cc8add033611de222839908222ff40bc8816888b1044191c4070889066e1cc83230b8e18643248231151210440cd8989080e2f5c21a8bfd0fae4c94201419b82c64d2c0cd80e28647171c30c864904620f642e28411048e395cb1f84630f160c8c2a28803251211dc493888329b62f1c21d8bfc88ef091c2088bf3099e184c47b84e5080e1bdc2898bd6864758fc3c584110a662fec19189892892101c5fe8445886a2f5a191c3990b8e1864324823115120f642e281bd0822249c9a5888329b650e497c8bc70876384a123c3990f0507261cc824682a31b1c9cc40e38732038c208848d172e05449c981c881c70e645c4883708660e640a880e3184a07245c4860b19aa25ac65c94cf08560c8a0a8c39902a2104424a8445195e24c423b8431184911161cc844502a1070e0b781c287a7171c30c957b07a6052c05e4495873205442088cd5091b10cc23b4445885620da0a8c477091a0e6424a8433172e2e241919359034e262c4c68905110211140a88539171634ac2938b8e892b10c45b34445891a0e64191880917120f0c24a8b9726b21f5c4c788d711b22e2c29d8e49088912561cc8b89080e10cc5c3448d885611da23fc2c12af511de1cc873d106e101c5c4444f8082011417443ef87320fba072c39901c9112624b86ca8853095c172441f874a289c14343cb873206441e5436387320f2a1aec39906b90cf68e584a1238d0c9e19e836b064d0cee18180a086470e645c28411195d097e1cc841106763064191825f03920c6420f433b88220e7c19d8bd30856159219dc41704be0c8e1cc82191ac5097e19188bf04bd0c8e208833b06460f5c9c98b9286774e4c1cc841103921b2429e8bf88647175433a83990f621604938842b0849097e1cc8efb0f620864208825f0baa3ccc30f943315520cec4b384250fa215fc0c885b70f160d8c0ce8c1126c22ef212fc39904be1b2429e8322882f4e4c208839f17a601bc208842b17c621e45cb44098732207a1ffc2df09fe02821fdc3d707b62be21fbca030c2215ea1f6c2f903610fa626186d680031a9c93d882700024dea0a8c41102a22e5a14dd07f243e0a6c8e643e78fca1ee211cc39904720186030841108660172030c399150e10cc03042398272104411c40ef81de2a421f1c0f518e50f4e0a08648823f06643bc80a10d26047a1e7c1931b750f2e5578d9300ad03fe0d08ee881bf037c07f426d8a0209b21e0c32b2a7503fe4dc83c101fe41121e0c2a7135d0efe835906709c6404a1dbc0a9005a15ca00bc0410162005a1cecd1d01590e5e1cb9221243e1d2c8f940fb848203ec123439788ee47d43a4874f23ed0e36330866f0e2206621bbd1bf0c8e44d21aec41106b6305458383cb18f90d562e781f486a70e7406643418a7614d423f433da42a0dcc88a433997120f1c5e2432388222b745e3839f17f10c3e8ae82a58fe6456207ed59f1cea1d2407e912a81bf26e415280de8573432c8678749219909be0fd8ec484db41a477e904484670bac11941fda7262f8a0c5c18b03fa3a2a0c5c7c516e106160c5818484d71a0c2718705108e033a130c691096108f61bb948284772f145ea952516e1020e016808281330e641f440238046026211cc151152908462078be88403103c1ce41c999a210445c941c3818e18543d98f5b08ca139a0ccc25104aa02820c0c85712bd05de30787aa82632b340a28a9f034e2a1c5898130821b043424a802882732a1c3cd8ae5150e04e40a2c79f150d04e64988a9e82632a1c4a98ae0819b008c04c85d3026235e4066853b159214b46bb812d189a559c21e8d80825b185406394cd0ffa058c4798ae6819b04b40988d791aea121c01180990ba6185c09c82370a6a35dc26787011dd6313c2e088ed08c6033209ccd75026235e456481391aae0514b188c4c828b008c4d44139804610e440b412d9aea04c46bc85d30c32008c1908913189a) (q (ReplayFast.packedGroup 6 0x64e11b805c825f5774071401b858a006a07ac3db01c503168919029023a4302044c5d1033501ce195962480df099c22680a08093038c36486a480370b7c06180a10cb6198c337866b0dd212cc00d804907760f1406c841b00de10f42198141027a01cc73185a929060cdc044879902f60a2c6f585608113106c1e9853b0682066cacb80f50d860a2c9e685a680e7050420d84090a76066c40180f5051627042d3406f85be04bc259404981421184259841b05be04f40a080e3009214ec0cd8e830d8e16cc35240499ec6038a00dc6630cde19ac05082df0776006c3e1830b259614b200dc0490cc6006c2b380891ffd012616f84b301b6198c337866b01120284373856705be0124259819f062601bc219843d02c61ba406186f707760ecc06a841b200e01cc086820f01c64b2c362826d06c60fbc0ef81e3031a120c266819b0a82064c4b28399018a143c501419384da18bc402863f03aa101430e406f81120b7c024866f0966067c18985670cd6198c05087c1032617541dd83b30836401c03980e3259601bc362834d07de3fdc0ea419389661f1416f80490cde067c050866b0cc614a41dd841b0b660f4c07192cb0326259429d8c6109ae1e5a3e2c0db05bd12ce16f84b317220284331856701121f143e18ffe8f8b0b7c2598b9101421184331856701c60a1c96584be896712cc050478f8cc64b2a2b3c43901120b7c050878f0f86159c050806f81c60224335866f0cc60eec03792cb0b661b148d99213053a47ca3e1c4b32add1e3e33586630cde10e405083bb00de16cc07192cb0d8a1a9683d89b1236515d6071826d84da1a944448575208d16165b684110b091e362088aec863f0c7c8f74675a042438c25090e6867b0cf482b45578aae19d23c0c79314051bc6266819a8d9b1bc42088c0a8a5f14bc0cd4579870615e2354c02306360c7436645918156127a29ec2e90d2a04e219bc3370a2d14863b585a088ef0c1416f443faaaa01720a6c14d087d08ce1198301087f2cac02e4395886e090219fc3310ba909fe0c183e10fb60d24aef41c183821c0436542778f02164211cc53d0335081e0d8820682d7320c071404f86e210fa009c32f05960b5c85282f9210e02ac16c90b504fe4a84858868308b21b7c126805d05e6428c11c805f12a2228441388df072a405419f80330026013c412908d02d60dcc1b08471217242ac03f82772b750e5616b82f3214608e413f8e2f21720dac1b990ad0e8a423213fc2d704fe0bcc851427f86b208e616b827f0596429416c90b504720e5213fc2d705b242d416590a5072a228445b827f0fe642e4872948f211a42ac0a9955b266109fe16582d7214a0b6485a83951142209c1f983f521560d3c1c982f905f6421c85b805f0d5209fa19fc2d705b242d4a0f833e872b1b7c4a882f9210d0cfe3f990b88473228445b83590fe642e41be8383070e42ac856908d02a60fd41ca833e82730ba4ad282de80c314840cd405d80ba018409c414587ae038a077c6c501c5017602e87c3082210cc54a878d01de08e423b841a826316ccabd40ef81de051421c8130828b0514121800d0f1905160a284350f1d05161f9814500bb104402e47c3882210c402e45cd8b9a066a3dcc45d0b651586382841116ed112e0c680308837106c2b0844a8837106c2b0c43300dd106e2b0840d08350f8e57e84110d950ede57583b687330e641f143fb87320fea07dc39901f50d4e1cc835283170e640c5433987320ce202bc39900ad05161cc814482730e6409c40d38732034a066c399019908461cc821082630e6409845bf873216fa2e9c3990ba51bf61cc86fc8df30e6437c45a38732168a370c3990dc11ece1cc8c0c884b0e64212428b87320a2a3d7c39918f1109e1cc842688b70e6422d417b873205ea19ac39906691eae1cc8a548f530e6479947a7873231f23cfc3991e2d1e6e1cc8d5e8f330e6477d479787323b2a3c7c3991d611e361cc8ea88f070e644804781873235023b9c39916710f761cc83dc8c970e64325475b87322a3a3a8c39914ad1d161cc92b28e7f0e649ed473d87323fd2002c39900091cee1cc8a6084870e641214241873209021f5c39907d51cd61cc8db48e670e646fe472f873231ca391c3991b551c861cc8be88e2f0e64703471587322d4a385c3991b8d1c161cc8c748deb0e646d646f187323822366c399193d1b2e1cc8b508d7b0e645a046a787322d6a33ec39917a919e61cc8a468cef0e6452146758732366a339c3991b8919b61cc8b428cab0e64522464f87322fb231cc399178918c61cc8be68c4f0e6457c462587322fc230fc39913c117661cc89dc8baf0e646ab45d5873220622d9c399102d16861cc881c8b270e645b84591873231ea2c2c39918b116061cc8c768af70e6463145738732385a2b2c3991b9d15861cc8dcc8ab30e646d8454d8b56038a2a2c25304a214b20d9c3992c06004c138956306ea06cc7e187208a5b12fc07143698f621e4c30787d71d762002078d59f054e03c2077c3990272104407740038aaa000c943423b87322fc47b68e16812b02540cd40c5873208ec6af80c486cf0fc48ba836706d60da4898918d21ca43f21f8c39907e1144e1cc8bdb0822371a280c52d0335139e1cc843d19d9138618d80e289bb1ff442744c39332038a191c31701c508ee1cc843d0336) (ReplayFast.packedGroup 6 0x4b40b8d45d0a8104b62b0800b012210942998565018e08b4209842708fe038c766876e80bf158404884250cfa155c2e7800b10fe15ec116832c80ab15840488425036e002c28385270a36106c2b2805f0cfa04b40d5822d0212044c63081b1044e18fc2ff80e30636300402a876f26360432096c67d017a155c498854080bf158405e85570016017c24a854080bf15840058091084a149c20d831d0a0e155c0db81ab045a04240898c610362089c31f85ff00aa043428b931b090a1dbc2da80e324ce4ff40a840558ac20244212822d04320c1c17d830d228a0ddc86280ab00be015415b40bd8122109405e81710a66149c3eb85650a2604b43b7854f086e158433e8615001615040c5887a825b158404884250cfa002c09684370af505c60b88561017a02442128185045a062c2a0841b01c61b1410782750561083e20d85610122109407186c5017a0614116818b0a82077410782b18ac20244212876f0b6e19f4308841b00161e0c32184670a261c0428d8564841f106c2b08091084a173c00586190d9e1a2c32185130a362de20c2c5610122109420d85cf02e250143ed876f02c64e1a0b8c057084d02f62b0800b01c61ec4b388ca511a1024604886330c1216f40c24091a726143a005c091084a002c2ab81170cfa182c07194e7125a249c4308f4f011708e420d400b812210942de81710aca181c0c28091084a05c42b286070116038c005867d065e02f4107814d04521504287841720fa08e213fc6c50835002e1b1808b065e083c04881710aca002c13ac5cb089505c6048842529ce24a499481cf0a3e14dc02e85130836177c0b8400b81c610940058171043f1fe42ea400b89b6104400583e106da087c0b1878312c5087e01890b308ca0222107c20f0a1e02449c98424841f024406d8565084a16f43038185884a10f421c85410aae069c08b8637162619f2080c4390aad02f60488425020a1504081810101d6022c05e818512a624a493b821e830b19f408b8557030a2f742e5803106c5061608b8557084a48dc494904d02e310e428740bd836e058c0c280bd143e2f7205ec411143e002a048c0e307a6064c36485350aca022c29f841b0b82173c38089c100ae109c37f855710c21ed41e3896925c223d49918319084619f40c68e57019a4f7a045c363028e022c33e80e3012a01dc04884250b765234496892727f602f4005813d02e214dc28f841b0fde1c2a0b8c56502e24fbc2328215212d02f6a0288610aad024605e81db012a038c364808b0cfa14a429a870b0aca1c7c04840bd8116025407186c90b9e19f429f85290a6a04f40a4870b0aca024430c8f5f0af202f2048c07700163c7410a890c8117022c04881b7041e064c13a81ab020a081a13ac541041e064c006420f8822038c04a808b012201dc0db8425022e155c1f0843f0052083c0c1838904b2051ca02827f17ba09d491b83d70d9224b444c82b0887f051c08b855707c2038c21f8315063237d420d80d505861dac117443f822e155c0a483e101c60f5c8a9439f865e10fa0fec4910b5d045e21281fd084a0e7c08b461d811202540f741fd882207f2306c32b08350db6a3a836d13ed045e21e85408137045c04d4603822e376a2a1c1170a85152e08b854a8a93045c2a44097822e025a2a3c1170a8d045608b811485c7045c1714243822e090a0e4c117039114c608b865e80bb14c402e45258a4a017211cc23900b90236046805c812b025402e40db81b60172197c32f00b914de29b805c8a6b14d402e451f8a3e0172295c52b00b914a6294805c826b04d402e4141828201720a5c14b00b904de09b805c8287050c02e453f8a7e0172099c13300b9051e0a3805c8293052402e413b8276017209ec13d00b9041e083805c820b041402e423184620172081c10300b9035606a805c81b3036402e408b81160172114c22900b90246048805c8203040402e45e98c26513a1e6c613079903c603b80f087f317a41fc423385d608ca000c28f00010916306824489573db42554341809a0d0211ec23d0b31015e20780568adb0e142b6449b8d26580a04dc49b0135152624d854888f7126c23d44818936120223ec49b08f9146624d86d6833714640cd45238a46066a25dc4bb033512f625e819a88eb11d40cd45318a62066a292c525033512de25b819a895f12bc0cd44cb8996066a262c4c503351326264819a897312e40cd44c7898e066a260c4c103350236046819a811f023c0cd40938126066a2e4c5c903351246248819a891f123c0cd45f1824e0b822e8c72308222f222cec6bd08222bd22b3c78d0e4d1596339841117b11586336841115ed150675e857a8a771bd42088bca8a73180c39a450f9e5a159226bc67708222752266c73b082227a20dbc1b70ca912ce33c841113b10f960cc83e48927124c3a0423f914249ec22f40e181c208fc1538d08873b461c8af914f073a434a255c4ab086607ec215860b082238c439a923524ee24a431d44ab88664e4c3d344a1865e090a241c74708110336066878087b71674b0d43d3833614ec02e43c5885e19ca1d9c5390335033630c84111a021e5406643998be2104c31c430186020e821a5c2330a590d2627c8f74868313ec9544337a43e41fc250921886671cf4208953c846f0ccc399420f86920d2c5e141dfa9624e820cfc0f30955))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4022839301ea1dfc87291512a9643c4329883f2ad103d67519152807b00f4a7580f705560aa481b80452b520b7484c82d3229604cc069817521f20dec07a830b001610ac0964175815255a441f889d061a3ad48bf40f7a9d600f416e813322da425407b80d305a605e4362841b02ea0c920bcd149015222a4455889d108224e4ab483f301ea223c87a41758ed637d2099c1331de245b414a91388267455c2a9915281a753ac069803d06360b7420d830b0ed630aa069d4eb05fe454c022806701364514126915704a20c2c18690c522b61a8c37188911142229c25e88df119e455422c867f0e321dec06982dd212200e423780c70d8a04ca0b7c407001504ce20d83bb07ae0a0c19c40d3a2b61b8c8ab86a312ea106c395915f0766087a058c03d22ae454c14c9135061a25d401e91570147106c3648238807b53ac0b780b105560a543a780f7227200f4186841b22e204cc09e85370dba432484a95c522d609ac2088452807b53ac05882ab01ee011414a913900ce3c1c784816f0cf6025c04d808901a6196433286b725ee45c40d781a903a612f478c839b21ea45ac0519149007a3ad431088a111be349423840d382de02c415594eb01ee0a5489c8067008a025c04d8089050e06bc0f890e50ce102c60b794eb033245b422182a9052240dc89d8067008a02c414380d30636025c04d81af011207c4872918106d6008c215837b0306002c8b1802907ea0b0c8a540d3a2da110c186897522fe034c20d40b1808a1adc4ba917f083602c4069c133027a14dc86590992b8a114c8bb40b18d6e45fc36e897508361a84332865900ce3c3c7888097013612f426383b30a4645dc97b8683035e06ac0d481d31e320e6c87c80a3045e452c01e8eb50162228445390cb11be233c06984710e5a1cac2af80f326ca1eba0b7d16f055645f2096c25305ba05340338fbd008a142c31a83430bfa030401485b1012e027402e82392b25045e06280f5001610ac23692c50616094c08b80671f7a196435c812d05be010431a83ef03b607ac2f9412d80ce094c0228635068617e42fe8d89018206cc0144117829a1fc4025956305ba040610b82ad2d0a4602062c0f5001610ac219830b0d663f3c96a814d001e040403880c50142115481f40c5aac60b7410b407188564b540388fcf0616045c14f807f018a1314349960303de1bf208bc6b3022e17d405041178d661a4c36886d5047104060a6810105520a7c89386930da21b541d987aa820340cc14e902905ba085c87281ed0df103d618583f300860a0c1fa80f480870c2c021800b02020fd48614101808611b4005954b022e3de408e82a9055a0a7c1fa914b224204048a4411780163f3c923800b0556045c1fa9148822f0c34005811707ea001e0038d88822f08bc08b914d0e9a49f420d411787ea002a021c30d0016552c8a391650616431c07a80ab022e04b444882850d6640c484988a522c6046c411874d055655a420d9161008643ca096cf051e06045c8188fcf22c60aac6c49160822f047415482ad053e45848b1912502031acc34996030b12040207ad0c722a203d42c483ab1f7a40c408e80e3055a0a7c8b191250d26580c080c3ef0daa187207ac2ff228e431c186916511222274454915122c2110c1bf916301c64544154829d206244943498d97045e13243b395a68123106c363851905c640da02fc31d00be1b14722400b8202150404880f5084a002c0de8f1e8203024407a8117025903d6048800b084a19f47b693c10a8102460ba80910a1e1ec4080816f001603d421b854101de288a07ac0f5001505d62ab810102de002c0778f3082df05bc00580e301020f4a0b7c00b00f6038a096c4370aad040620d810107661264005410188360244287800b037a0d6c005867d0ede05bc048850f01ea543205ec5c5124e4d2ca6d8b57277d024605e85c70c320244005849707a503b629f841a817b024429f876f083602441e9853513821592048c43d0122002c0de85410a6203b4abd80910a8202f4076c41100161dbc3c1930c817b203c20d800b0a82024430c85c7092e002c03085010a264a7c2b24091801606f433e843d0a8214c4006405f924e4d2c437405580ce026a005c5610122109402f841b0a4e144c02a850f001610e421e85570a8258c41d9405f8122109402f856500aa143c05e851300c203bc08087010ac2024421285c100161ed468d867d018e03342f49272817b158400580bd0a8203cc02f856500aa143c3808b810cfa0c746eb8100817b015421e850e80bf158404884250a02146c289805f09ce150202fc561033e002a02ac091084a015428080550ac2024421280bd0aae002c1d980610836144c02f8ce70cf9017e2b08091084a159430a800b018e01541d9841b017a155c030851300be150411681ab099e1edc25984d726263e4448785830916122407580ed10e223cc1138db309d607e423186830df614349c787df02c605d472b876e80bf1584a35800a80ab1584048842500160154289848700be1504096946b0aca05c6299841a80bf017c2b08091084a015428980bd0aae002c11681710aca14cc673841a82e31584048842500be0154289800b09b6180c0bc832b22be55ec122876e825b158405e855702e2002a02fc5610122109433e80550a26121c05e85570016017c20d85330aca) (q (ReplayFast.packedGroup 6 0x5f41e980e3041e0594283817d036e064c10a841b030e07f210fc70f001507f620881fd0d95036606c8246842b14fc0be420f8a6a05f20d9c6590cba115c1f2416582fa06dc0c9841102ca14a438a416582fa14a40d981e306b2104438284cd0e261fec0b2820f0015084e2998732841f10ac29d418983120b7a103c1830e4507f620d84110e2a084c353843308b50426293841a811f10d4005407587da06ac0848029021e0bcc047849100e907e604780288043196432e81a2802b008400a8e97017507c60c8800a83c710340e9c431001506260c8812c82bb06ac084808902ba3fec0f781891d2e043c0a6415d835604240448093011e3a5c103802908ee09740ae4095848602520dcc243006906de071832f005d06ce20681b18866002a0cfc1ad03f9060e206813282fb060c0be8411030604b42198573085624c42ac4183895604b20bec7af086205ea0bac3ef02f904b6206800a80d701ac08a41178eba233207bc4f91bb103d61cb8779083501c6896917f051e44fa032c7470a31016e346868f018900f620d832b006b038c017c03d006a045c07b806502ea00bc27780f522b100be0ba812d001600d401e811701ee126c878802f00e244d402d824b00ca45143b382dd143242440548215030645440ce836102a6174c132838322ba4cfc1b283491176455422c882c830700f401a811701ee126c8788eff1e020dd41d385d306e64572096c06501ee00d408b83f3025a552a0bac03d006a045c07b849b00ee01940388293226643bc0ba913d0ece0b7420d814d211e0c6c0549569107e227475a8311227d05d6038803d006a045c07b80650dee13bc1c187f3228103de01a807101ee0a4c154913881ef00d40389135052e454a046c095011a132c334951301ee0fba01ac03d006a060c28c817482f31b641f740358306106c0328071007a40b40bc902f20560c6c14890330936408c0cf82dd029a40340548035042a032441f889d1d6a0c4481d419fa05e01c40c1841b007a05e434990390e96225481d4185885e002a0c1c065007a1d843b38771045e369481f406580e200f4032817905a205340c1902f05a640e4184903b0e96106c3b8903e8307019401e807102f20b440a68183226a0b4c89e8309227e1d2c20d87712285060e14b829322a6019401e807102f20b4c8ac915f0ee207a43f984091bd24b420bcc667022f045c14682932245045e0389469226904063b385ad0a7e113c04ec0b51d2d01960328071132a154401e406580e2040404e80651dee3bfc1488f06813b040401e84cb0a321dc403889bc80cb00f4b1b8005008a1a4c0ba8065013a06bc08b409d807a0404acd87711389019601e809d00ca045a0bac4c9007905760c181a903e1045ea8986d48203011401e95631892566c3b880c5a30e02c63f9918c80e300f40218071008a1a4c17f80b11b2e08bc3b386d3290d02c601e807105fe365c01e86b300861a4c12982e100e258dc11781a30f1d01c60628043007a0c2c0a682d102ba002c08080b1022e01c481640c5807a010c185814d05a204040ba80c522920aa4816417580860c2c0a682dd009604043bf8217055219c48b7415d861600f40a6804305a20b747148771080e55c43a3839c820300f402186b302020c2c0a682dd22b200f43f9915f22ba1dc407441338856002a080c03d1f9e10ac00582ff076a552a07bc041035e06e404b80d4808700f417f8c39014100f6021800701ee52443f8803d05fe0b7c08082a11dea3bcc6c44101800e0b7c3f8804301ee524401e8f111e1e362207bc295051244a2003c03d0266057400382d3075603da003c15d0266010c01e810102ea0b441d5846d022e001a0bac15d05fe08ba080c15d008600f40808233045d040602595630201057601e8043026606140ae86f302ea05e20c2c15d0de605e402282dd0d3256a4b01835914f20b4c0c282952132452c8b180a907ea111a0c2d137211e44cc3be8153015208541fa8345117622cc41188c92ad20c5c20a4133808600f41ba80b102ba1bcc02281792b5204ca0bcd141052a4602099c03d06ea010c099822f02ea0e940c8834e82eb5a1414a87f3227904ce01e83750086012c1388659026605d40aec15d055a202a0bac65d0cb2107a0aed13b052640da099c043007a04cc3818a7906e61aa409e413383c24b6a021c03d22ae010c6349135051e448c379804522ba04cc1ba95a9054904ce01e9157008631a489a828f22461bcc8ae813305a600f40218c6922ae44d414791230de60c3a099d151228a552c15282dd0d324244b0180a9088e43c2096c37507460d3a069c52b0835010e01e80d3008602c61d283750131010e01e80b10756010a058c0b121e245441b080d3007a0eac0c8830d061604b48ac8975004603d63f9838322b9034e0589157007a1fc41d590f122460dbc01d80671dfe3c047de82810cca456c06980f506ae057497b81eb07dd03d689183f3032245145b292e31c81034e878912306de00ec8a8815300860fcc17f830b228a1644862404385fe010a058c03d01621fc40f083ef075600f2058c3ab2c0619641c092a1258a3ef41f58e4303c61bc201ed4eb026600f48ab9153055e40bc02280d300ce02c416e95a921220d641699145015203d4140915b0dc60aec45288232ad243c41bd80f780860c2c09640f5a28a) (ReplayFast.packedGroup 6 0x1a54184871120da136c69b826a80574174015828320da031c027906a818f05f40158767081241c2015d06920ba00ac2ba81bb0156106c517874d20b20b748369071202627f408b811b0152191c833901b0cfe1454063854709b609c20ddc57520d2038c4d0817d20ba41ac3a7841b20e21d8c836906b0fe641bc36e86a320e21d3c2ea87370ff24194395894d252606ec17f905882fb0ac483840ab8ed641c2015c02b20b20abc0be906b05a615d4183802b20b205f483582d3055e02ac838868d027214d4204417d855e4174055817d08350abe0a5903282fb1d2c3a7906d050641a2055d0710ee20c1c809817d019e2124418802b20b202ac169906b20e20cac82e90690cf6309c3b1906c82fb00ac82c80ab05a60c1c26d83bf0d3e014c6ec823881570cac18382e90ece15d2027c74b055e106a015c02b009e0a0c071830d1341013e027906b056a050c0b480ab21ca1c22055c04f20d604dc80d80ab0286404c8128dbf2ad1013e01586e505b60b648099045015200dc064884324f6013c837869502fa41a49bd8b6501be1adc170417d8ebe41c2015d06d06160c1c82e82b520260b7c11780a90d323ad445288230192033c015803909b6419c6c68dd920d208e40be430ba0da0ad419581370286106c80d82ab202602ac45288230192033c01b803909b6411483382d91b1a41ac3a4906886130bec14142e1a08a0d641b8835f0be21e1c837428385060b84183c14120650b8682e876109c2106a15bc3f520c90ac632390328507417480982b120d608bc17486930d5a1d84184901b0236029415b8d8d20ce569c14142b782360ada158c2b10622406a158c7590d1a417480986ad02360ac415bd5a700b90ac634687592b710abe3b89070855b0ecc20d424b8072092a155d01b20b2224483640918122179a154c091076d0a960488e1c854302441fd429d812213b214cc0911ea50a5e0488338852b0244386421181220842148c0910ba50a3e0488dbc851b02443c4428981221e7a142c0910f35032e04880ca850702446c7427b8122353a13bc0910cad09c60488d8284df024496c426b812209ea129c0911b5d05560488154849b0244302424b81224b4a123c09111b505fe048817e848b024420a40c981220322068c09101a1033e04880ce846702445e6422781221c8210dc0911811085604889ec84270244581420f8122193a103c0910c7107f6048863083f7024431341f9812218920f1c0911831070e048861e838302442ec41898122164a0bec74d083505962e685c70901022604485cb090104be0f082e2825b53a400540e98eee03360e48034818f1d8c28a8548812304b404884110866104c3d984310dc210ac49885d68127024c0fc4091812205f41d9841b019a0594063817d0122038c017831b0c8e1b1407491f301c6132435589f681d3106c06380e3005e05f432381650636033404880e909921acc20c908481d3038c20d80c7005e1b140be864727860592066c0c702ca078c066853100690336063809102ca05f41f083b301c605f4315841b019a0c6c362840d001610cc2d991f923e63ea40f48d072af203a4abd848f1b29048619885b2818f05f4048806102fa031c09080910a010486195841b024205940f1841104f21cbc39981fb0c86038c3ad812f12ce20bc20683c50e4504be0b281e308221cbc93b826f040d031e18a81e3082204bc19580e303121c1426781650836031c30a84db03c6104413b8d4b11ea255caec418982fa0244030412f862a059426e80c7024205f4048841100c21c5c195841b01c61b143c987010bd25392090c091025e05940f1817d0822186409086cf0e4e140419581c100c20f8c5c087148243024423a8463062a0594195841b01c61b14090812d03c61044397842b0e4624c4219875a8243031c38088fb09d102460b2817d024218642e381e301c6024401785310d9e063434581c31bb20994aab818881230594071812103c607f40c68531012107f619580e3024205f42e086171cae118cb1f878b02ca106c64195ad24be26244bf896f081a2184a6a800b085610cc29c41c381c61b240be85330836146418d84fb275904860b281e302fa104409085810386149c29987050e5e031c190890c8387038c20d81650822078c090858102fa2704397840d0016146c0fe84b10e0904860b280e300fe048420d8a0303860c6ca0888531921048607186c902ca01fc09087931b72084c9d18db711cd04860be85330a4e104413c81210e2d070e501879308361b0c30b81fb14660fdc4858911122a163c2c5927724be21dc10d93271d4d024603f809103070cac017412f82ca078c0de8531042a04bc0e1807d0306089c0be84110a4e11fc38b418389b605940f1817d0822141c090860308fe1602097c17d042a0ecc20d85cd02ca04bc94f840d041e1ed41e484cf02ca4a7c063861503c605f420893971a961604220888311ed04be0be81650766018420d8183025e14ea10ac17d08220854280823300c21cca119c16503c60854208817d0a021cbc0d081fb299621f49a58444842b05940f1817d08220854a71841b0a66084c2ee872e842705f42088212842b05940be8411042a1774119841b0427149c109423382ca01f40de81e30a621d1c113c09101c50856206820f801607f60f1842b0b09061e19782e882cb))) (q (ReplayFast.packedGroup 6 0x19c25e40938566226c3e840898596475a034c4a70afa12b2033c4f70d3e014c24093610f160224063818d00ce00c403b801d00160014001846301c61b2403480930156030429b83e88183038c3648007065603a2055c6c90b8201dc0f3848509524fec92f892d12de539c2bf83d7041d024e2e087ad1f5e1f24114896712de25c493b925f267212a4a73858d263e1eba034c0e30d3e014c36485c101120014001809b1c661eb43e48971267256cc0bd4067806201dc27b869f00a6007400585330a6a106c07180670902026c363936100d2146c3c587ad0b82077c203822680cf12f4018404fa3de1fcc8f84031809e038c29a869f00a6022403380310a02120403f80c700020f5c14b4067809e1a7c029818d01b5013e033801d08ea118c027406780ce106c34f805301120074005848104ea031c204851901c63dbc203820680cf014c34f80890a6e019c240852e80cf063406381ed03e606ac121404f801605ec2038ef91c7500ae2048080803b02ac00e85b100560b5c165804f0bd617bc30d843105f2090c0608166809f00ac165801d0b621a7c02980890156013c002800304a24ef40148167035a019c2998243041210041ba837d06f64d840f984810125019e00e85b1000a013c00193bd02ce094402980290056038c0de83f306b21a7c20d8433022e07740f2809300ce0fa424086c7002615749b085b306fa44646a3849d23f9045e00e85b1000a013c00193bd02ce02ac218824304a2014c014869f015a036e24085008057007412880530b62000c002804f02fa00a40d681670d3e022405580e301b6106c18d84fb00560b240dd8117033e0cc47ae86c523e614042d041bb81c6106c18d825100a600a434f8089000a000c0498e3307d21b1c198864b23e505f610680d7058e13d411740db803a16c422e80db02ce035c163822e82cf1a7c029808904a200a40d68131012612040638f5e826307bcb0181f481b714cc055804f000a000c121820909ee386a00ec0ab003a038c06d85330235036e00e80db0156038c08b85010237072401741178836038c03dc31b00fe1b1c28c905e803b036c055804f00a61a7c12882d90596038c195841b085610c4298801d0c6a10cc17c82fb280601ec24081310a9101ee05580e3085610c421985310a020a841f787aa803b14c41be811708ea140410b807b08d607ec109859d003a159a08bc07f042d036e05582e3097902ae06d804f000a014c34f800304a2017427b84f10a6a02ac240860104120d0c0568241073d03a620485192305031eab19603268102b6029869f011206b49b0818d070607ca055c147029200d2027c04f08ea1a7c12882e70fd213e425d852f0a02106c2d0891d0103038c3628e20809f17b4029869f0902038c027808108ba14cc29b807f01560e0c872856b00020a841e383d70062081a055d36101d21bb2040c69f00a6120402785190fd2038c20d86c7015616cc07184db06b241ec8fe807f00f2020406d90bb019e210c42e824d2232580c0c682a1241502ae3f485ed06ea0df41bd834726c258fc37c85a10a32482a027c69f00a6120400187e904a20b9c0558191009d02ae2f685330a6e038c00282e30136172c0d693610baa38cca8986f30d92482c3df80a9917e0a5a027c69f00a61204071825105ce1fa42f680050006106c363804f05c6026c2e593610a3216cc71986f31ede482c3df88bf040d013e06d8149005713e41174001805600dc16c906b00021c2201bc00120de1d4c000906f208a0dc4344802b059e0b6c809803704c6221444e804f05f60aaa027c02b059e4164822800120de0dc434482db202600dc1318885113a02a401582fd05761b8c8364001800241ac063804f20b200ac16590450156223441182cd202600dc05640c7a0e200ac3808777083502b606880a505de406a055c04f20b200ac1659045059a404c01b800120d61a1450b8263204a0d7c0c8889e809f000483582b5009e41140b480ab0d3602b4450927b142e40942b78340815b000483580ad20360be401540ab800241ac833804f0056031c000906b015600ac3ba8701083502ae027906701564114832835f07ea117c442889d190102ae027904520ce00fc000906b0d0a1b7c08b835902ce117c3a3888d11c611cc2ae92690155045e08b868f2531045e8338001009e41ac01580c781561ddc83840aba0d24114015841b0e9241b417b82fd209e037c124901a809f000401582d70156419c1df804e815702ac000906b00560b5c809869d0dbe014c3779025057a1cdc83240ab89b6013c83380530efe136c027906700a60004835802b05ae404c34e82510dbe0ad483283f5057a002c81283870ade4d44105866505c9013e000906b00560b5c80980a9007226d41378941107e157444e8d31056e3152000c02b05b200ac00082cf20b10006822869500560b6c809803701520004832835f07ea127c0a990250156013c13584db0e221bbc36d9067047e0afa027c843107e49ec44e864d04c5000601590450d2a000412b804f018e1db483840c7a08a41a4340802b05b6404c15a871109b609ac147883f01be227435b80c6800300ac00082f3209d031e17a82aa80031b9483684610cc600ac16d901301521a5475a88a124f6000483480c706b25592063c45f28b6419a027c02b0ed2411416d90130152) (q (ReplayFast.packedGroup 6 0x10f424986c70e52168405c40d5808e01a42a5847b089a0432023c02b00d200241218003008e013423c854b0a860cac089843d05d214841d0404780d2011c08b854a808f03dc04e800301d100ae023800300d200240e481dd03ca004434d80f725f605a4176809c8023298c1c882908013000c004801109f613642d680d480230024008800300560134023811c80570024008800301ee4d3c015809d01ab1ddc07186c9230500ae9a780f706560ba409e82ff0a59002603480d501ee00246ec934f0d3600aa004c0d501ee106c36185c101f601a4001846309f6136420480db001205ac107925f12de34643d484370511002607b841b0d8600242e084630f164f5c98540db88361b0c0a4813701c61464873812f014a05ca06ac41b0d8601a4001846301aa13e426c80090f164f5c49695b301c6083c36185c11cda25bc92f8c830946147c24386cc8013106c36180090a32388206ac04d00d2000c2a5818700220b3c06a40118b82004407d800308c604c40268169032e0b7c37b841b062a036c361878b0eae14644af8959220623bc493829109460e442c583b926bd04c607b80a102d2050c27d8e96823b16b4195834a81ab011c0268069000613640a6854b020e140a008c003002203dc08e80d4825f4264894917d21f20dbc0aa411d823a004407b8069000604c42a5411d8022047207dc0fb0006014407b812f026313ec1618168825f03ec02880f700d2000c08e854b01ab03540c3411d81ee000c08b80d50e0d045e07b810d8656027207dc05101ee01a400180fb013a045c27d84f102d2095417582ef05e20cac071841b0a921b1c316810d0222124c1ed947702ae026c2d482612b3d045e195854a813b000c26c809c81f703ec0a1803481f7014407b8003030d03de34b80f6817342ec873811920f5027617480a1009a0272034c0690836118c29f80e300fe0cac29385330b821b2425688e924be23d44b780b901f60f5c18b857f0fe63f5a07dc1fd044e07e430984cf0f62222c27240b981c610e4219800b080e21841034069800602e403484f901d313ec03ec2ed02d101a605c832f00fa013405c83150006118c07186c700fe01a49fd89590eae1bdc380816901d207f206dc6c32b5a391203ec0031bb21a5c06d816900fa03a620381f080fb02e419781fd0e02000c6ec869701b605a434d847d0b8e186499f934f01720c5423180e91da60a440c681fb0b8601f436182a281d3171c30c933f025e03a40fd807d0d8641da074c61926c20f2a06dcdd90d3611f42e38619267e058c2aa8697269e02e418a87470c56000c23180c302863a5c91780db03fa1c0427488f727f64d2c07483b901f607ec9b09055037e16ca07dc5c300fa4402074c70109d223f442c8ed30522063488381fa81b71d1c203800b0fd216cc3618e2081731d1c00184d901721a5c34882e90142013405a8e97012a04f4296830312e902e66ec804d027102b6181852c812b05040a582e90d2e04e2049c7950b46444c20783dc80cf0e641074053879608ba018d5132b4d000e00192a0803b148c20d400380a61a7c00e94751bb21724018800305ae0b2c03395c5031a0944696813103da06b42bc802905f227e2033c01d28ea00c4049806700060b6416b869f00a637642e48095094206340d5822903e6558c3768a2502320be405c4095803a5712049c0670012000a033c01d28ea00c430c857901c6019c323871e80cf51d430c8579012657141eb83c704ea081a001c01d2b8a0074a3a8003006218642bc871f01c61a7c0298dd904ea02b40338d8d1341019e96a82870502198c1d9864708361c441cb400380ce074c018806704a2007434f80531bb251d40c680950452038c21b81ab0b92001400195c503e6558c1ba821d087a17541d082dd05a23a5c37683df00320a4c08e961921a902560d5815d0c39019e01a801d28ea00c434f80531bb2025413a80e30486019c362808a80cf038c05883d701b61ebc203800b086606442ea825f00ce479a06dc5bd29ce24b449387d10666031e219816e8163083c10385bd1212539a033c375033a15e2018c01d28ea00c407182a100ce072430c85790c8e024e34f80531bb236341d9841b0d8a482a033c0e305420074018805300ce046c16c809322ea461cab180b08127038c004811a80cf038ca3a869f00a637642e486190c9215e41608d8d2bf2106a018c01d0d3e014c6ec80e30062019c04980c708121754195843d019b090401740c78d3e014c00e8dd907a50306103843903f1024e04983d30016038c120817b080e07ec06080c5887a07e2060c6091302022a049c0e3054245d2033c0e30542019c1e9917503061022033c43107a60902018c0e3003a51d434f80532ac6580cb1f8031005e0cac16c8409018900c600e947500a6558c34f96032c7e0e541f7401d80ce024c23a8533083600c400e800b08c6038c15086c5080e02ae71d827b02ed024e34f80530902019c0b2861b0125019e0188067048210f407d40938062038c00e800b0ae2101c0fd406780ce06da015c02b0835019e055803100ce014c001809305f2038c15081c905b2001473b956307de0cac1d683af0012106c25a8080815700c4066409385ae0332033c03105c6001400184c100a6025c719847516c601dc12c87ad01c6046c150831501261b1430640318062) (ReplayFast.packedGroup 6 0xba029c41b06361b1c8f988070b6500d6016852f0a02132420d831b08124f52018c00709fe066406e84fd01ae00b400b80af0256294403181a90136361429785010336131c25b841b022a16bc102806908121ad41cb4007800e00c422b803505de06440d98362806b0be411740078062115c003816905da0ba2003c0070062099c14880e30d3a115c01680350a6614bc0e4807f00a61ddc37681dd03ca0c9a01ac03104ce038c34e869308ae106c01a85010c8e1b1c7104035805a090c2188362800f00c4071869308ae002426d8007059600d40cd851d08361b1c84c9177229601f48be403580621984134800908ae3c9c0718693000e0b2c26a81b504ce0cac1488035005901f601c8298806b106c17d8211057203cc2078188806724bca73817a806300d417c803501c60cac20d807d006200cc2d080830336134424986c72b4e460a041c035065600c401985a100fa002426d8087010645ec84e90d307e6064401c80a5229e39a4068408786561684218800b080e0bec142918a806710f401a832b006201f40198433010700c4016800b02f6101c0c48511044d00ce0cd84d10926569c0194035806a01f60168031048610f421884370016101c0bd823b2a3a16fa03ac1c907720f8407183330d8a319405886cd1a6a078a022c07f03921b2402e831707ae418c0f291e680631404299841b01c61b1c016807f00621464a408647206d00c6299841b0a36140430d8009005a01dc01886f7008a038c17186c7063657340ee875728c2257c4ac88ef28224e8c10d40458062027c022807701c61404299841b0d8e1bdc016831b0eae2564493895f11de191428d87b90b823a9c9d1923b090a39c429d404580621bdc03b85330836146c280802d0aaa088c2e086c301c6154418d8ff31cce1e4c10d4031805a18ac29985010c36002428285f7013e00c42e784d31e4e385402280bb089e0484719809a808b01142ca8772808b0484719809b008a01f2018c02d0a66106c071831b0a021b1c04f85cf0c36002428285f70c56136cae681dd03ca075ca30803123e6485c85d921f1c4200e43d2829901121cc2034c59f0b4a13ca02ec227041e100cad9402d805a01a429b805d0a6a00ce20d84092a6900b602e853708361b0c29b85350a3e017401680330836038c0c88319001605ec11395b30c1224a4496927727f630f40fd8229031225aca3680c0806714dc29a8069029600ca016c4db00ba14dc29a8069029600b4019c40923e500b60a58141045e002409a8147005a439c80e908721ae437c290803304a6201c80f402d828200240a3808323a642c483982a9019e00b42038843107e070c41c80748107050404184092175020e22c814b028208bc0a380cf0072210c41f8839113a01d483d905b0a422244403907880eb212c052841b00b203e410c8241037a020c18c81c1041e2084ad981ff034a56ba036d1f323da42a4065906280d314dc28c805c80a30654049404d886a090a024c62b0c5e1752013c10f004e06e4081403788160a42004c00901c5003e17d8086801300dc00484bb097a000c007804905f612fa024c2f70675003e004801b0766106c0078647006e12ec25e800301fa006c01b800907a60bcc04e404381663a5a007c00f0012006c25d84af097a12e4001804301c60384315818f07620fba021c0e30012006c1d9841b07a612ec25e80030636010a01bc0370012006c1d9841b097612f400180490c8e03bc78740499cca3cf47fb82a701c500de007800900360ecc20d83d30c5612ec25784bd0972000c07182a10d8a05e42ba80df006e0b6c17a90ad0232436a007c01b01c600241d9841b0a0212ec25e84b90006003c024805101c618ac06f948b06aa07b42cc8c510cb20132028c01b00120ecc20d800f01c6140425e84b908c60ee40288b4703de06bc036878b00d25934abd89690b6623d49918433116a002c20381fc80db003c00484bd097201440f781af00362d1c1dc83b30836038c231963f00d31b14055800d0b0a096c2d340518772006c00483b3083612f425d850101c6003c02483d30c5612bc25c800308c6014437781d50f5a08f436289ef00d20a4492b93770156085404e800d00ea169a034c3592372026473885b2809315542fd8fc70dde4ddc36283f8801f002400d83b308360f4c071831b097612f40018647001e010e0218ff700923cf2007c01b0c8e00241d9841b07a6140431584bb095e12f425c800301c603840c783b103b25864007801900da3a5c36280b8809b01440e886ef2a2e1c7c0ad8352808f10b4005402b86f2026200dc0e3009a002425d84bd0006006c0158243008d013600484bb097a000c00d84bf01c21ddc8d0401b85e6006a024c2a71cca1ddc13f401b801212ec25e8003009200ac08d8003001212f4015801b097212bc25d8069012a01341a6826d076213645108e972ae200640ec9618812b0c040cb4069803600ac3b5809c8037000c015801b09b2027434b871080931014021cf991e520a9c723402b8086002425e84bb0056000c0718047ab3e03c44634043865e038c0158003008500ae00180090472017404a40098006002401581410296051c26c82e9012a16b43b580488057000c023802b01ee11f4074809c805700ac00480690486000c02680d509f213c426c816906560bbc20d854901c6)))) (q (q (ReplayFast.packedGroup 6 0x8c17f802701ce0b4c133803501f6038c3d0951300fe075c3764027800200c4080854c8047000408481b10226006c29886410c1a00843f381bf00f6379c21c80150c5e01bc19487a10662008c05080cb00c6365435d80308047000400d860d002a042429885cf0c8200843f381bf00de0cc4156826501c601fc36480230032026c376806320f5008e000807b1bce1834317801b00d63a5c03980550741008600081130036183400a807b101a1eec067802101420454117804b016e3a5a010c0010362044c03d880d0f76006c3068015019e03ec6f3862f017e0b1416186010216043c05c868f0d2603e200dc03d003604cc00d81b10046081c01081f9004e533c0c440278036074a011c01b02660084a73892d124e006c0d883330b7a22fc07180a30fa1008607680230f5e009c3d48021003600cc0d881e280671fe412f827c804f008c12087af0042006c3068033030a0f842ea825f028a479a011c43d03c60084114801b008e084c20780230fae05d43d44021804208c410740218312083c01081f90fae064c0fd801b02661be4103942b191202f413d40218362006e0138147004218340768141026a006c02e82e88043051c09a806702820084325860d045e000c045867501ea0cdc181806d067a3d5c65980e2804300840a3813500ce03ea010c0870042101c000808b03fa083c309840b1e7e008c71d879d00a1019e001805c80a3000c071808b165221a40fd40218c1a051c01980270a8a0084068806f04ce02b2010c051028e183401385450066019c0a080f10066051c306814101c608bc16186630a8a008406980f501aa0364004833f089200a42038001029e1834117808b03fa07040e1820f044e184c2dd863d090e133c494892b125a073c47a93fb282a01c403a82ff138501d627180a5094a016413b8079173d01c6045860d063e13942758325254a092a033c00900bb000437b808b0c1a034c076807d0cea101c06f81fd044e16ec31e8609099e24ac47a84e509d600e405280c9104622bc19283bd0139014600080eb020e04143ee808b080e07f40c4810d044e184c31484cf296a230a013c00901da009a01ac0bb01e1009e0458141028e00cc30680bb0042018c11786d50d621acc35780350586036401380290ca2166c7d583d1048100d601981470c1a0ba40718005010600d4114842104ba0a8490a87f3242100d62ad86af0d661ac435f824103523654a8985cb006a34eca988fd2806b000414581fd066a09e410183d70b0e0714ac14033806a008c0a3860d00ce00cc0f881b103a609040288071018204b403a857500ba028203ac5c70c32049c0018eb91cae53bcac494a5023501c60008e3d023e38ec0fd80ff0311014601180690142000c34e8eb907e20142033c03700cd00d6019803500cf064c011840f0266019a01ac033036200240e982410046168ca4b8eb9023e1ecc71d83dd2a1900ce20580228063130c0f2852c805b07ec0068566801f10dc103400784860a22000c0e30062001c016800f0a02002427e8001062a146c0b880e301861b1c03f8033006e101c36782271c76121c2da815111e24fec42c895902461d5407980d7087a0622019c6c700fe04a442a885911aa25843aa81b10266035c9ce853b0e4a14e2007c60d00ea001c06e802d001e026c03b831501c6030c363813102221c6c0c08754801f01d400382d709fe00b409282f3099201dc07180c3062a003c121812903a62154019400f801e0c54094807110aa26ac01981b1006901d600382d701c600b409c81250336120c17982351bbe090c21e81d300ea00da09cc0e30c1a120c03294808003001c07184ff001200b426d80310c1a0b5c00085010392120c898918722f61a146f2835906cd000607180310c1a00b403f82e301c61b1c1508065000241ec1f7843900a500ce1f98032809b1d1c7be400b809a002a09bc7470a9504c63a38548825f1d1c281412b8e8e180a010c02108350496297841a8203040420d41218e8e14f2039c073083501be037841a823f0d7420d411d8e8e105a08dc4290015045e3a381ca822b047c20d411387ce106a087c3f302bd04361f9818a82071d1c1c640fd824a106a02bc3f300ad03ee1e0841a81f30e3c20d40f7a76a002a078c1a3083503a61f9845a81bf0fcc0bd40258e8e009206dc7470519035e3a3828481ab317c20d40d1827e106a067c3bb0835032e1f9838a81831cfc20d40b987e60562059c747141502c63a39592815f1d1caaf409f8e8e52b204ecfd7083502563a38d0681271d1c731408988c2106a043c80f0835020e3b8841a80fb1dac20d407b8e72106a034c44d0835018e3b3841a80bb1d9420d40538e8e16ca01ac7470b4100c60168031006a014c28e852f0d9201fc02e831720c61dc482f4053800e00b401a811b09fe13f4004841b06361024362804523e61a3c0f48d070d9e1e8a022d1f50fe647e201ac02d0a66140403d841a8063002401684db00620ffc0c880350a5e1404264841b063610248f991ed233a1b0402b8de4806b00c41ff81910016001c03b80dd005a0b8c02a80350d7e01dc28c851d0a66101c02e40358016001c27e800909860d8c20383b907c21b3c13d8e3b040e1704364860f152e1ed410781df0a36089a018c031000e037401682d1006a0154189886d00a614742998763008a) (q (ReplayFast.packedGroup 6 0x1a4031806b23d2473c8ed8027006a00c41fa89591d720f4c0c2892710c202fa00dc02504f6006405e86e900061a64000801b070200ac148401b9d7201bc2bb85970b92034c06881070a2d0066004801b01960224071801f0086006401a813d0d49006602182df03e2015c3ee804301c6007c0128089019600f400d86f70fea101c06f80330c46011c00c892d27f6012401f8035242d01260658089006a46ca01fc0e307720a7c22f803f111a238c3c9958308e2162c05b4019803200ca023cf9723d2466c8538027008e0242021c01b065d00f634486872359007e01280011d7209ec20780250112032c00d80011d7209ec03186f7004e256449383d30a5200f43c9829108d6101c00f8861046500f6013895f11de00f404e821a807b16d402183510095006e06580250dee000400d80070c26038c033803d004d011e4ad84df014e179201ec95f00774ce4014402b8f2a0092014c27b0c763ae4107402581c60004012803300c6022401480cb23e100a600d832e804b022430986f7077200a4031802503f21f5c3fb897f124e02ca014c00107720104034832f23e100660718063296e083a002c06301c5000600c80010d1e1e2c1dc806500ea00f407180410aaa525c35980050706030c04685ab07a600d200cc78b07720104197400180521e2c1dc80e300d215fc4b4932312ce4ca400093e5003200c405781f901c20a6c16c806a8053038c0348001075602641c1802900620bcc35240298f160ee4071802580d215fc4b49323003306c400bc7dd080e00cc02e879080031e2c1dc86f300320004015803b01c601a42bf8971267201040238359002e0fbc1c987bd004a00c4014404780561e143d28099052209cc3de80e48083038c033804680770e143a2402b875200aa00cc6f3077207ac2b683f107de0d641bc83930f16038c034857f12e24ce401285c700f2191488c91b3007647f2000c001000a012411583f08003000400c83ef07260fc41bc838506b21bcc03b878b0772038c034857f12d225c4991933925de009401480310082017430987f70fba0612020c0510b8a10ec01081a1039900a61bc838506b21bcc88c91b323fa00a401dd21f142e017444280331166101c45c40298d2a01e4514861900f900960348035223246cc8fe803b02a6009490f869500f201542ae86eb02fe475c42d83f50ca50096a7380248033038c00bc6f303ca005c19780c2802f04ec01740018f160ee4026805300821bcc000807b00bd000605d801903b6078402980410de60de41f080871c6658640008161002e00a405a80a10d2a01bc18940878aaa01e402fc0a1016a032200cc0530082025c00c80c880a71bcc3c583b90186013618a804781c6006c034857f00ba4f1c013402d800e0cba00dc0070065002e8fb864722b5001e07180690016001c191967111a62354493895b010e009c3c587950f260174148925700a5002e065800b0036017c071401b87b21fcc2bf897311b2026a005c40703a614c40164007800e051404f400780160c8c00d87a9078610f43d781a7259a001a00dc4070309002e0038323009a078a003c3230016078c00d87a9008e001a005c08f00160a22026c41d01c50056026801480873b5c00a40018002010a040c0810029017e02f801481a7000409b801481a30054000812e819f0054000812a819703bc00a40c980023a5a032c0650029030e00a80010241030608e8014817f000415240bd802a000408b40bb802a000408140b9852a0052012c001004a005205bcea7002902ceb26801481633c8c00a40af8002036c00a40ad8e3a0052052c9810029028e06b8014813f0ff400a409d987a005204dd5bf002902567b880148127270400a408ba73a0052044c015000202ca043ce6d0029020e91d801480ff005400080b080fb00045bc407b802a000405740798002027c00a4075812a0052039c0150002024a038cf4f002901be00a80011d1d01b6a71801480d7259400a40698d8a0052033c31b0029018e18c801480bb1c0400a405580024b3c00a4053800209e2028c00107c5012e0008236807b252c00a403589060052019c00103f900c60298014804f1d5c00a402380021d6a010c0010515007600085d080370f0c12740158002006c00a802303fa07e400e8227004e081c01087d7055a00c40c49651264900c60e98021004600c40fd822d007900c600a802303f2009c10393e913124d2c01082ad2a5e006a010c001004607f400a81f9004e081c107860712ba0082013c437004e000401181fd003a089c00d8189055a52ac48193fb0449009e30681b90035007600e80230212083cad98929265200549f281f88047101c07180230212074c099801b062e0054b3888d126524f9429c87a70e2603cc6eb40238c1a00bc00d81d304850086306801b03a606e200fc3e101ed005600d860d002a021c21e81b8802b10f421c81b1002a037c20394e7040e53840c440158212005430c80c10042002436781be802b0004011807b0872006c3068015003e0224034810b0bda573437c83ef22e9007e000802300f6009c08481b1022610e400d860d002a03ec050822f0d26012c07e8e972b9a008400f83ef037e4db41e740278002183400d82c3060a30acab882d5089e3a5a011c0010212044c03d8de70c1a18bc00d85310b9e0ab43208021037e) (ReplayFast.packedGroup 5 0x3e006820f0c0e081c03880e280070034009805d0c26003c0fd80030036091c74994a11252002400b40138026004400dc00d00ba1fe4018957b1c76024c1b480610145004e006801300ba184c00494a1002f0034309878b0051004e00781fb0022091c49494330266081a007c00d0026081c02e86130fae4d644c38989265223d4991934b0fee00343c5861300ba00440078189034207dca1e85e109d613942318eb91c7616e42b183cd038e04641e94013801e06240d0928102650046001800c801f003c0e980b101c500360198407026600cc0068021003a031c011943311a2022c071400d83a6101c0194003800200d4001805d2422022407180692415000e0a2820f0022101c00887dd001a000401a861300ba18ec494892b24ee4ca49919609283a1fdc3c58219006e38ec0fc946d0006081c12087bd230e4a5c02d80728023003410c8001006a184c02e80110c7616f4494892b125a4ca49918927002e1d4412181bd002605040a38135001242bc83890dd240600e413b8059108620e4042806528bd004e00881c30382004c00cc1b103f1004e309863b125a249c495932312524ca42de805d0025005e0e181c1006a45d400981f9030a02a2009c7d7015a51bc4658244802300340d880c0801b00440e9800c80230034309863b12564c8c000805d0fba102c20387f70f160a4413d800301d224b449385bd002216fc04180e2802310ec0fc80a501c5000e594818d00060042006c00d080e0622006c6130c7624a499481330b0a06c49ac87a68003000400c800d00260a4400b803300ba006c0098037013206140184017805a005a009c017005a003400b8001003e004c228401f802e0c5400686bf00320004019805d244e184c013895f001200ea00dd22706e20dcc8db849b2235005e00686bf003200041dc8017006a01140028033041e01743098a97244e560c10387950f620a440fc83e101c610ec0664017802e001c006806507a5005e00c80010066017400b8291006e1e5491381b10061005e00080138026002475c401386b20064019805d0c26003435f8001077238ec13d80ab0b6e15fc4b49253264615a400b87f7048a1f64465927b116e117ca0691b506ea47fa006c0090032003400080e300261574019805d04f601a490e40138032003400080131c75003600680070032101c197821e80273ae401a8080801b003400d80070032000407180630f2601a490e816d080e01741658013053a4752006c0190002001c071806900c6013c710803500623ae4203808f0b4e052c006401b8702080200cc01b000e006400182d905a6022401286f700021e54148837501c6))) (q (ReplayFast.packedGroup 3 0x1fc008806f0d2a3ae400380150026003438d8743012a086a003c0030022001c1e9401581260032009c015001f001c2944003800607e421c800f00060312007c00d040e06240d38629001e1ed43098013044e133c00b83d301e6006408687dd25da088428484688033000c00c4017801a024c00b8e3a8027003c294800d001e004c30c81890c26017410387b5034e01842e0848d00da07ec00d87c912ce25a44b79277264617a44ad87f7004e178cae5401b8f161e549b082908027003471d827b0126004c2924017801a133c309805d0b82123424388ed08c63ae43c587c912ce25a448b93230bb61fda009c0a90081) (q (ReplayFast.packedGroup 1 0x149584001800e000c00784070006033c1978009002206c40718063001600bc0018063000200440c9908507aa02e2007c003001e0042004c0030012) (ReplayFast.packedGroup 0 0x18001005a0034001805d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39707 : (runProg 6 (evenMask 217) (s39707,get4 s39707 0) p39707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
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
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [24] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 51] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h60 h62 h64 h78 h84 h87 h95 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u31 := (R u95 Z1572 95)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39707 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3236 u31 31) u64 64),(R Z6698 u64 64),(R u1 Z3 1)⟩,⟨(R u45 Z633 45),Z4220,(R Z7732 u64 64),(R u45 Z633 45)⟩,⟨(R Z1517 u94 94),(R Z5166 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2328 109),Z5763,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z161,Z3465,Z6881,Z161⟩,⟨(R u87 Z979 87),(R Z4755 u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1781,Z5287,Z1781,Z1781⟩,⟨(R u49 Z2526 49),Z6062,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3682,Z7192,(R u87 Z329 87)⟩,⟨(R u87 Z1186 87),(R Z4915 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1986,(R Z5439 u22 22),Z1986,Z1986⟩,⟨(R u62 Z2748 62),(R Z6248 u16 16),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z485,Z3878,(R Z7390 u16 16),Z485⟩,⟨Z1347,(R (R (R Z5073 u22 22) u78 78) u84 84),Z1347,Z1347⟩,⟨(R u43 Z2214 43),Z5616,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2911 49),Z6440,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3317,(R Z6747 u64 64),(R u65 Z29 65)⟩,⟨(R (R Z749 u16 16) u31 31),(R Z4328 u22 22),(R Z7847 u64 64),(R (R Z749 u16 16) u31 31)⟩,⟨(R u95 Z1604 95),(R Z5196 u84 84),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨Z2382,Z5823,Z2382,Z2382⟩⟩,⟨⟨(R Z193 u84 84),Z3521,Z6947,(R Z193 u84 84)⟩,⟨Z1002,Z4783,Z1002,Z1002⟩,⟨Z1853,(R Z5343 u84 84),Z1853,Z1853⟩,⟨Z2575,(R Z6108 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3737,(R Z7294 u16 16),(R (R Z375 u16 16) u40 40)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z4954 u22 22),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u104 Z2080 104),(R Z5460 u22 22),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2792,(R (R Z6292 u16 16) u64 64),Z2792,Z2792⟩⟩,⟨⟨(R u43 Z519 43),Z4008,Z7442,(R u43 Z519 43)⟩,⟨(R Z1385 u31 31),(R (R Z5093 u22 22) u78 78),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2234 107),Z5657,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2993 u124 124) u126 126),Z6484,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3373,Z6779,(R u65 Z62 65)⟩,⟨(R Z826 u78 78),Z4512,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1625,(R Z5216 u22 22),Z1625,Z1625⟩,⟨(R u104 Z2476 104),Z5976,(R u104 Z2476 104),(R u104 Z2476 104)⟩⟩,⟨⟨Z244,Z3575,(R Z7053 u16 16),Z244⟩,⟨(R u87 Z1070 87),(R Z4807 u22 22),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1878,(R Z5367 u84 84),Z1878,Z1878⟩,⟨Z2641,Z6162,Z2641,Z2641⟩⟩,⟨⟨(R u104 Z394 104),Z3800,(R Z7318 u16 16),(R u104 Z394 104)⟩,⟨Z1276,Z4992,Z1276,Z1276⟩,⟨(R u104 Z2096 104),(R Z5483 u22 22),(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨(R u87 Z2832 87),Z6350,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z573,(R (R Z4125 u78 78) u84 84),Z7520,Z573⟩,⟨Z1419,(R Z5126 u78 78),Z1419,Z1419⟩,⟨(R u60 (R u43 Z2250 43) 60),Z5701,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R Z3047 u124 124),Z6542,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3418,Z6825,(R u1 Z101 1)⟩,⟨Z907,Z4561,Z907,Z907⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5254,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2510 113),Z6022,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3637,Z7155,(R Z295 u78 78)⟩,⟨(R Z1143 u94 94),Z4863,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1961,(R Z5393 u84 84),Z1961,Z1961⟩,⟨(R u49 Z2693 49),Z6208,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z455,Z3832,(R Z7343 u16 16),Z455⟩,⟨(R u30 Z1313 30),Z5035,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2173,Z5594,Z2173,Z2173⟩,⟨(R u104 Z2872 104),Z6394,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z605,(R Z4151 u78 78),Z7647,Z605⟩,⟨Z1442,(R Z5144 u78 78),Z1442,Z1442⟩,⟨(R u45 Z2310 45),Z5734,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3119 45),Z6646,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3248,(R Z6710 u64 64),(R u1 Z9 1)⟩,⟨(R u109 Z660 109),(R Z4262 u84 84),Z7761,(R u109 Z660 109)⟩,⟨(R u30 Z1525 30),(R Z5172 u78 78),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5769,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z165,Z3491,(R Z6900 u64 64),Z165⟩,⟨Z990,(R Z4759 u78 78),Z990,Z990⟩,⟨(R u43 Z1801 43),(R (R Z5315 u22 22) u84 84),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2531 49),Z6082,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3688,Z7213,(R u87 Z340 87)⟩,⟨(R u87 Z1190 87),(R Z4921 u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2008,(R Z5445 u22 22),Z2008,Z2008⟩,⟨Z2770,(R Z6256 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z499,Z3883,(R Z7395 u16 16),Z499⟩,⟨(R Z1354 u94 94),(R (R Z5078 u78 78) u84 84),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2219 43),Z5625,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u113 Z2934 113),(R Z6448 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3323,(R Z6764 u16 16),(R u65 Z34 65)⟩,⟨Z808,Z4428,(R Z7852 u64 64),Z808⟩,⟨(R u95 Z1608 95),(R Z5201 u84 84),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5911,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3545,(R Z6981 u64 64),(R u1 Z200 1)⟩,⟨Z1006,(R Z4789 u84 84),Z1006,Z1006⟩,⟨Z1861,(R Z5348 u84 84),Z1861,Z1861⟩,⟨(R u49 Z2588 49),Z6118,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3758,(R Z7302 u16 16),(R (R Z379 u16 16) u40 40)⟩,⟨(R u87 Z1230 87),(R Z4958 u22 22),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u104 Z2084 104),(R Z5466 u22 22),(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨Z2804,Z6302,Z2804,Z2804⟩⟩,⟨⟨(R u107 Z542 107),Z4028,Z7451,(R u107 Z542 107)⟩,⟨Z1390,(R (R Z5097 u22 22) u78 78),Z1390,Z1390⟩,⟨(R u107 Z2238 107),Z5663,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2997 u126 126),(R Z6490 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3380,Z6790,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4516,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u95 Z1657 95),Z5235,(R u95 Z1657 95),(R u95 Z1657 95)⟩,⟨Z2484,Z5984,Z2484,Z2484⟩⟩,⟨⟨(R Z268 u22 22),Z3598,(R Z7058 u16 16),(R Z268 u22 22)⟩,⟨Z1077,Z4828,Z1077,Z1077⟩,⟨(R u104 Z1882 104),(R Z5373 u84 84),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u60 Z2648 60),(R Z6172 u16 16),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u104 Z398 104),Z3816,(R Z7322 u16 16),(R u104 Z398 104)⟩,⟨Z1283,Z5007,Z1283,Z1283⟩,⟨(R u104 Z2100 104),(R Z5493 u22 22),(R u104 Z2100 104),(R u104 Z2100 104)⟩,⟨Z2841,Z6358,Z2841,Z2841⟩⟩,⟨⟨(R Z588 u16 16),(R Z4138 u78 78),Z7558,(R Z588 u16 16)⟩,⟨(R u60 Z1423 60),(R Z5130 u78 78),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u107 Z2270 107),Z5711,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6554,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3434,Z6843,(R u65 Z118 65)⟩,⟨Z928,Z4576,Z928,Z928⟩,⟨Z1744,Z5262,Z1744,Z1744⟩,⟨(R u113 Z2514 113),Z6032,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3653,(R Z7169 u64 64),(R Z299 u78 78)⟩,⟨(R Z1147 u94 94),Z4882,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z1966 u40 40),(R Z5404 u84 84),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u113 Z2713 113),Z6220,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z466,Z3859,(R (R Z7352 u16 16) u64 64),Z466⟩,⟨(R u30 Z1319 30),(R (R Z5058 u22 22) u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2178,Z5600,Z2178,Z2178⟩,⟨Z2879,Z6402,Z2879,Z2879⟩⟩,⟨⟨Z610,(R Z4161 u78 78),Z7668,Z610⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5150 u78 78),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),Z5742,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3147 109),Z6673,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3300,Z6719,(R u65 Z20 65)⟩,⟨(R u30 Z677 30),(R Z4280 u84 84),(R Z7765 u64 64),(R u30 Z677 30)⟩,⟨(R u62 (R u30 Z1535 30) 62),(R Z5178 u78 78),(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨(R u45 Z2336 45),Z5775,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z178,Z3498,(R Z6920 u16 16),Z178⟩,⟨Z994,(R Z4763 u78 78),Z994,Z994⟩,⟨(R u107 Z1819 107),(R (R Z5319 u22 22) u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),Z6090,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3712,(R Z7247 u64 64),(R u87 Z345 87)⟩,⟨(R u95 (R u87 Z1194 87) 95),(R (R Z4937 u22 22) u84 84),(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,⟨(R Z2020 u40 40),(R Z5449 u22 22),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R Z2781 u126 126),(R Z6276 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z506 u78 78),Z3976,Z7401,(R Z506 u78 78)⟩,⟨(R Z1359 u94 94),(R (R Z5082 u78 78) u84 84),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2225 43),Z5639,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u62 (R u60 Z2957 60) 62),Z6456,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,(R Z6768 u16 16),(R u1 Z38 1)⟩,⟨Z812,Z4437,Z812,Z812⟩,⟨(R u95 (R u87 Z1612 87) 95),(R Z5207 u84 84),(R u95 (R u87 Z1612 87) 95),(R u95 (R u87 Z1612 87) 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5960,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3551,Z7017,(R u65 Z221 65)⟩,⟨Z1013,(R Z4798 u84 84),Z1013,Z1013⟩,⟨Z1866,(R Z5355 u84 84),Z1866,Z1866⟩,⟨(R u113 Z2604 113),Z6130,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z384,Z3762,(R (R Z7306 u16 16) u64 64),Z384⟩,⟨Z1241,(R Z4962 u22 22),Z1241,Z1241⟩,⟨(R u104 Z2088 104),(R Z5472 u22 22),(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨(R u87 Z2817 87),Z6312,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u107 Z551 107),Z4080,Z7480,(R u107 Z551 107)⟩,⟨Z1394,(R Z5116 u78 78),Z1394,Z1394⟩,⟨Z2242,Z5667,Z2242,Z2242⟩,⟨(R u60 (R u43 Z3005 43) 60),Z6506,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3393,Z6801,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4529,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1669,Z5240,Z1669,Z1669⟩,⟨(R u49 Z2495 49),Z5992,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3614,(R Z7066 u16 16),(R Z272 u22 22)⟩,⟨Z1127,Z4849,Z1127,Z1127⟩,⟨(R u109 Z1918 109),(R Z5377 u84 84),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6182,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z411 1),Z3823,(R Z7332 u16 16),(R u1 Z411 1)⟩,⟨Z1302,Z5013,Z1302,Z1302⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5502 u22 22),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6374,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z592,(R Z4143 u78 78),(R Z7577 u64 64),Z592⟩,⟨(R u60 Z1428 60),(R Z5134 u78 78),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u107 Z2277 107),Z5719,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6562,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3451,(R Z6847 u64 64),(R u65 Z128 65)⟩,⟨(R Z933 u84 84),Z4608,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1755,Z5268,Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R Z6040 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z307,Z3660,(R Z7176 u16 16),Z307⟩,⟨(R u87 Z1178 87),(R (R Z4906 u22 22) u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u104 Z1970 104),(R Z5414 u84 84),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨(R u113 Z2720 113),(R Z6232 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z474,Z3863,(R Z7359 u16 16),Z474⟩,⟨(R u30 Z1325 30),(R Z5063 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2202,Z5604,Z2202,Z2202⟩,⟨(R u104 Z2883 104),Z6412,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z614,(R Z4170 u78 78),Z7680,Z614⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5156 u78 78),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),Z5753,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u62 (R u30 Z3167 30) 62),Z6680,(R u62 (R u30 Z3167 30) 62),(R u62 (R u30 Z3167 30) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3313 u124 124) u126 126),(R Z6732 u16 16),(R u65 Z24 65)⟩,⟨Z724,(R Z4294 u84 84),(R Z7829 u64 64),Z724⟩,⟨(R u95 (R u87 Z1600 87) 95),(R Z5186 u78 78),(R u95 (R u87 Z1600 87) 95),(R u95 (R u87 Z1600 87) 95)⟩,⟨(R u109 Z2356 109),Z5785,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z189,Z3510,(R Z6927 u16 16),Z189⟩,⟨Z998,(R Z4769 u22 22),Z998,Z998⟩,⟨Z1833,(R (R Z5326 u22 22) u84 84),Z1833,Z1833⟩,⟨(R u113 Z2555 113),(R Z6098 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z354,Z3719,(R Z7286 u64 64),Z354⟩,⟨Z1219,(R Z4942 u84 84),Z1219,Z1219⟩,⟨(R u104 Z2076 104),(R Z5455 u22 22),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2786 u126 126),(R Z6284 u16 16),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z510 u78 78),Z3984,Z7424,(R Z510 u78 78)⟩,⟨(R Z1381 u31 31),(R (R Z5089 u22 22) u78 78),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u107 Z2229 107),Z5649,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u62 Z2963 62),Z6474,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3353,(R Z6775 u16 16),(R u1 Z42 1)⟩,⟨Z822,Z4472,Z822,Z822⟩,⟨(R u95 (R u87 Z1616 87) 95),(R Z5212 u22 22),(R u95 (R u87 Z1616 87) 95),(R u95 (R u87 Z1616 87) 95)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5968 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z231 65),Z3559,Z7029,(R u65 Z231 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z4803 u22 22),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u104 Z1874 104),(R Z5363 u84 84),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨(R u113 Z2616 113),Z6152,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z390,Z3769,(R Z7310 u16 16),Z390⟩,⟨(R Z1253 u84 84),Z4983,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u104 Z2092 104),(R Z5477 u22 22),(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨(R u87 Z2822 87),Z6334,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z558 107),Z4096,(R Z7488 u64 64),(R u107 Z558 107)⟩,⟨Z1413,(R Z5120 u78 78),Z1413,Z1413⟩,⟨(R u43 Z2246 43),Z5682,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3037 107),Z6518,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3399,Z6808,(R u1 Z89 1)⟩,⟨Z883,Z4540,Z883,Z883⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5248,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),Z6014,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z285,Z3619,(R Z7117 u64 64),Z285⟩,⟨Z1134,Z4855,Z1134,Z1134⟩,⟨Z1939,(R Z5383 u84 84),Z1939,Z1939⟩,⟨(R (R Z2680 u84 84) u124 124),Z6190,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z437 65),Z3828,(R Z7339 u16 16),(R u65 Z437 65)⟩,⟨Z1307,Z5017,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5590,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2867,Z6386,Z2867,Z2867⟩⟩,⟨⟨Z597,(R Z4147 u78 78),(R Z7629 u64 64),Z597⟩,⟨(R u60 Z1432 60),(R Z5140 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2306 45),Z5727,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u62 (R u45 Z3111 45) 62),Z6634,(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩⟩,⟨⟨⟨Z157,Z3460,Z6875,Z157⟩,⟨(R Z958 u23 23),Z4740,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1775,Z5272,Z1775,Z1775⟩,⟨Z2522,Z6052,Z2522,Z2522⟩⟩,⟨⟨(R Z321 u23 23),Z3675,(R Z7183 u16 16),(R Z321 u23 23)⟩,⟨(R u95 (R u87 Z1182 87) 95),(R Z4911 u78 78),(R u95 (R u87 Z1182 87) 95),(R u95 (R u87 Z1182 87) 95)⟩,⟨(R u104 Z1981 104),(R Z5435 u22 22),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u62 Z2736 62),(R Z6240 u16 16),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z480,Z3873,(R Z7381 u16 16),Z480⟩,⟨Z1337,(R Z5067 u78 78),Z1337,Z1337⟩,⟨Z2206,Z5610,Z2206,Z2206⟩,⟨Z2888,Z6432,Z2888,Z2888⟩⟩,⟨⟨Z618,(R Z4192 u84 84),(R Z7687 u64 64),Z618⟩,⟨(R u30 Z1475 30),(R Z5160 u78 78),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u109 Z2323 109),Z5757,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3211,(R Z6688 u64 64),Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3237 u31 31),Z6702,(R u1 Z4 1)⟩,⟨(R u45 Z634 45),Z4224,(R Z7753 u64 64),(R u45 Z634 45)⟩,⟨(R u30 Z1520 30),(R Z5167 u78 78),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2329,Z5764,Z2329,Z2329⟩⟩,⟨⟨Z162,Z3467,(R Z6883 u64 64),Z162⟩,⟨(R u87 Z980 87),(R Z4756 u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1782,Z5288,Z1782,Z1782⟩,⟨(R u49 Z2528 49),Z6064,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3683,Z7197,(R u87 Z332 87)⟩,⟨(R u87 Z1187 87),(R Z4916 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1988,(R Z5442 u22 22),Z1988,Z1988⟩,⟨(R u62 Z2751 62),(R Z6250 u16 16),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z488,Z3880,(R (R Z7391 u16 16) u64 64),Z488⟩,⟨Z1348,(R (R Z5075 u78 78) u84 84),Z1348,Z1348⟩,⟨(R u43 Z2216 43),Z5617,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2916,Z6442,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3318,(R Z6748 u16 16),(R u65 Z30 65)⟩,⟨(R u95 Z758 95),(R Z4332 u22 22),(R Z7848 u64 64),(R u95 Z758 95)⟩,⟨(R u95 Z1605 95),(R Z5197 u84 84),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5827,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z194,Z3522,Z6954,Z194⟩,⟨Z1003,(R (R Z4784 u22 22) u84 84),Z1003,Z1003⟩,⟨(R Z1858 u40 40),(R Z5345 u84 84),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u49 Z2576 49),Z6110,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z376 u40 40),Z3738,(R Z7295 u16 16),(R Z376 u40 40)⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z4955 u22 22),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨(R u104 Z2081 104),(R Z5463 u22 22),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2793,Z6294,Z2793,Z2793⟩⟩,⟨⟨(R u43 Z522 43),Z4012,(R Z7443 u64 64),(R u43 Z522 43)⟩,⟨(R u95 Z1387 95),(R (R Z5094 u22 22) u78 78),(R u95 Z1387 95),(R u95 Z1387 95)⟩,⟨(R u107 Z2235 107),Z5658,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6486,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,Z6781,(R u65 Z63 65)⟩,⟨(R Z827 u78 78),Z4513,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u30 Z1636 30),(R Z5217 u22 22),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨Z2477,Z5978,Z2477,Z2477⟩⟩,⟨⟨Z247,Z3578,(R Z7055 u16 16),Z247⟩,⟨(R u87 Z1071 87),(R Z4809 u22 22),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1879,(R Z5368 u84 84),Z1879,Z1879⟩,⟨(R u60 Z2645 60),(R Z6166 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u104 Z395 104),Z3810,(R (R Z7319 u16 16) u64 64),(R u104 Z395 104)⟩,⟨Z1278,Z5002,Z1278,Z1278⟩,⟨(R u104 Z2097 104),(R Z5484 u22 22),(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨(R u87 Z2833 87),Z6352,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z579,(R (R Z4127 u78 78) u84 84),Z7526,Z579⟩,⟨(R u60 Z1420 60),(R Z5127 u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u43 Z2251 43),Z5708,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u60 Z3054 60),Z6544,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3420,(R Z6828 u64 64),(R u65 Z115 65)⟩,⟨(R Z908 u22 22),Z4564,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1731,Z5258,Z1731,Z1731⟩,⟨(R u113 Z2511 113),Z6024,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z296,Z3639,(R Z7157 u64 64),Z296⟩,⟨Z1144,Z4864,Z1144,Z1144⟩,⟨Z1962,(R Z5396 u84 84),Z1962,Z1962⟩,⟨(R u49 Z2694 49),Z6214,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z459,Z3835,(R Z7348 u16 16),Z459⟩,⟨(R u30 Z1314 30),Z5042,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2175,Z5597,Z2175,Z2175⟩,⟨(R u104 Z2874 104),Z6396,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z607,(R Z4152 u78 78),Z7648,Z607⟩,⟨Z1445,(R Z5147 u78 78),Z1445,Z1445⟩,⟨(R u45 Z2311 45),Z5737,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3121 45),Z6648,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u95 Z3250 95),(R Z6712 u64 64),(R u1 Z12 1)⟩,⟨(R u109 Z663 109),(R Z4266 u84 84),(R Z7762 u64 64),(R u109 Z663 109)⟩,⟨(R u62 (R u30 Z1526 30) 62),(R Z5173 u78 78),(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u45 Z2333 45),Z5770,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z172,Z3493,(R Z6901 u16 16),Z172⟩,⟨Z991,(R Z4760 u78 78),Z991,Z991⟩,⟨(R u43 Z1802 43),(R (R Z5316 u22 22) u84 84),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2532 49),Z6084,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z341,Z3707,Z7233,Z341⟩,⟨(R u95 (R u87 Z1191 87) 95),(R Z4922 u22 22),(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,⟨Z2015,(R Z5446 u22 22),Z2015,Z2015⟩,⟨Z2773,(R Z6266 u16 16),Z2773,Z2773⟩⟩,⟨⟨Z500,Z3884,(R (R Z7396 u16 16) u64 64),Z500⟩,⟨(R Z1355 u94 94),(R (R Z5079 u78 78) u84 84),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2222 43),Z5631,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2946,Z6450,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z35,Z3324,(R Z6765 u16 16),Z35⟩,⟨Z809,Z4429,Z809,Z809⟩,⟨(R u95 (R u87 Z1609 87) 95),(R Z5202 u84 84),(R u95 (R u87 Z1609 87) 95),(R u95 (R u87 Z1609 87) 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5954,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3546,Z6987,(R u1 Z206 1)⟩,⟨Z1007,(R Z4791 u84 84),Z1007,Z1007⟩,⟨(R Z1862 u40 40),(R Z5351 u84 84),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u49 Z2591 49),Z6122,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z380,Z3759,(R Z7303 u16 16),Z380⟩,⟨(R u87 Z1231 87),(R Z4959 u22 22),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u104 Z2085 104),(R Z5467 u22 22),(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨(R Z2809 u23 23),Z6304,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4052 u78 78),(R Z7452 u64 64),(R u107 Z545 107)⟩,⟨(R u95 Z1391 95),(R (R Z5098 u22 22) u78 78),(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨(R u107 Z2239 107),Z5664,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z6492 u64 64),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3382,(R Z6792 u64 64),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4520,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u95 Z1658 95),Z5236,(R u95 Z1658 95),(R u95 Z1658 95)⟩,⟨(R u49 Z2490 49),Z5986,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z269,Z3601,(R Z7063 u16 16),Z269⟩,⟨Z1122,Z4838,Z1122,Z1122⟩,⟨Z1883,(R Z5374 u84 84),Z1883,Z1883⟩,⟨Z2651,Z6174,Z2651,Z2651⟩⟩,⟨⟨(R u104 Z399 104),Z3817,(R Z7327 u16 16),(R u104 Z399 104)⟩,⟨Z1286,Z5008,Z1286,Z1286⟩,⟨(R u104 Z2101 104),(R Z5494 u22 22),(R u104 Z2101 104),(R u104 Z2101 104)⟩,⟨Z2844,Z6360,Z2844,Z2844⟩⟩,⟨⟨Z589,(R Z4140 u78 78),(R Z7560 u64 64),Z589⟩,⟨Z1425,(R Z5131 u78 78),Z1425,Z1425⟩,⟨(R u107 Z2272 107),Z5712,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6556,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3436,Z6844,(R u65 Z125 65)⟩,⟨(R Z930 u84 84),Z4588,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1745,Z5263,Z1745,Z1745⟩,⟨(R u113 Z2515 113),Z6034,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z300,Z3654,(R Z7172 u64 64),Z300⟩,⟨(R u87 Z1175 87),Z4894,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1967 u40 40),(R Z5407 u84 84),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2714 113),Z6222,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z469,Z3860,(R Z7355 u16 16),Z469⟩,⟨(R u30 Z1320 30),(R Z5060 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2195,Z5601,Z2195,Z2195⟩,⟨(R u104 Z2880 104),Z6404,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z611,(R Z4164 u78 78),Z7669,Z611⟩,⟨(R Z1462 u124 124),(R Z5151 u78 78),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2315 109),Z5743,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3150 109),Z6674,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3310,Z6721,(R u65 Z21 65)⟩,⟨(R u30 Z679 30),(R Z4282 u84 84),(R Z7767 u64 64),(R u30 Z679 30)⟩,⟨(R u62 (R u30 Z1538 30) 62),(R Z5179 u78 78),(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5778,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z182,Z3500,(R Z6921 u16 16),Z182⟩,⟨Z995,(R Z4764 u78 78),Z995,Z995⟩,⟨(R u107 Z1827 107),(R (R Z5321 u22 22) u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),Z6092,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3713,Z7255,(R u87 Z346 87)⟩,⟨(R u87 Z1197 87),(R Z4939 u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2021 u40 40),(R Z5450 u22 22),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R Z2782 u126 126),(R Z6278 u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z507 u78 78),(R Z3978 u78 78),Z7406,(R Z507 u78 78)⟩,⟨Z1360,(R (R Z5083 u78 78) u84 84),Z1360,Z1360⟩,⟨(R u107 Z2226 107),Z5642,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 (R u60 Z2958 60) 62),Z6466,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3337,(R Z6769 u16 16),(R u1 Z39 1)⟩,⟨Z813,Z4445,Z813,Z813⟩,⟨(R u95 (R u87 Z1613 87) 95),(R Z5209 u22 22),(R u95 (R u87 Z1613 87) 95),(R u95 (R u87 Z1613 87) 95)⟩,⟨Z2435,Z5962,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z225 65),Z3553,(R Z7021 u64 64),(R u65 Z225 65)⟩,⟨Z1015,(R Z4800 u22 22),Z1015,Z1015⟩,⟨Z1867,(R Z5356 u84 84),Z1867,Z1867⟩,⟨(R u113 Z2605 113),Z6132,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u104 Z386 104),Z3763,(R Z7307 u16 16),(R u104 Z386 104)⟩,⟨Z1242,(R Z4965 u22 22),Z1242,Z1242⟩,⟨(R u104 Z2089 104),(R Z5473 u22 22),(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨Z2818,Z6322,Z2818,Z2818⟩⟩,⟨⟨(R u107 Z554 107),Z4084,(R Z7482 u64 64),(R u107 Z554 107)⟩,⟨Z1395,(R Z5117 u78 78),Z1395,Z1395⟩,⟨(R u43 Z2243 43),Z5668,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u60 (R u43 Z3007 43) 60),Z6508,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3394,Z6802,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4532,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1670,Z5242,Z1670,Z1670⟩,⟨(R u49 Z2496 49),Z6002,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3616,(R (R Z7067 u16 16) u64 64),(R Z273 u22 22)⟩,⟨Z1128,Z4850,Z1128,Z1128⟩,⟨(R u109 Z1924 109),(R Z5378 u84 84),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2677 u84 84),Z6184,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u1 Z414 1),Z3825,(R Z7333 u16 16),(R u1 Z414 1)⟩,⟨Z1304,Z5014,Z1304,Z1304⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5505 u22 22),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6376,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z593,(R Z4144 u78 78),Z7613,Z593⟩,⟨(R u60 Z1429 60),(R Z5137 u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2299 45),Z5721,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6564,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3452,Z6864,(R u65 Z130 65)⟩,⟨Z934,Z4652,Z934,Z934⟩,⟨Z1756,Z5269,Z1756,Z1756⟩,⟨(R u113 Z2519 113),Z6046,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z309,Z3671,(R Z7177 u16 16),Z309⟩,⟨(R u95 (R u87 Z1179 87) 95),(R Z4908 u78 78),(R u95 (R u87 Z1179 87) 95),(R u95 (R u87 Z1179 87) 95)⟩,⟨(R u104 Z1973 104),(R Z5431 u22 22),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R u113 Z2726 113),(R Z6234 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z475,Z3864,(R Z7360 u16 16),Z475⟩,⟨(R u30 Z1326 30),(R Z5064 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2203,Z5607,Z2203,Z2203⟩,⟨Z2884,Z6422,Z2884,Z2884⟩⟩,⟨⟨Z615,(R Z4172 u78 78),(R Z7681 u64 64),Z615⟩,⟨Z1466,(R Z5157 u78 78),Z1466,Z1466⟩,⟨(R u109 Z2320 109),Z5754,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u62 (R u30 Z3176 30) 62),Z6682,(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3314 u126 126),Z6738,(R u65 Z25 65)⟩,⟨(R Z746 u16 16),(R Z4296 u84 84),(R Z7832 u64 64),(R Z746 u16 16)⟩,⟨(R u95 Z1601 95),(R Z5189 u78 78),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u109 Z2357 109),Z5792,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3515,(R Z6928 u16 16),(R Z190 u84 84)⟩,⟨Z999,Z4772,Z999,Z999⟩,⟨Z1837,(R Z5340 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2556 113),(R Z6100 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z356,Z3722,(R Z7289 u64 64),Z356⟩,⟨Z1220,(R Z4944 u84 84),Z1220,Z1220⟩,⟨(R u104 Z2077 104),(R Z5456 u22 22),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2787,(R Z6286 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z511 u78 78),(R Z3988 u84 84),Z7429,(R Z511 u78 78)⟩,⟨(R Z1382 u31 31),(R (R Z5090 u22 22) u78 78),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u107 Z2230 107),Z5653,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z2965 62),Z6476,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3355,(R Z6776 u16 16),(R u1 Z43 1)⟩,⟨Z823,Z4476,Z823,Z823⟩,⟨(R u95 Z1617 95),(R Z5213 u22 22),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5970,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3560,(R Z7030 u64 64),(R u65 Z232 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4804 u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u104 Z1875 104),(R Z5364 u84 84),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u113 Z2617 113),Z6156,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z391,Z3771,(R Z7315 u16 16),Z391⟩,⟨Z1254,Z4985,Z1254,Z1254⟩,⟨(R u104 Z2093 104),(R Z5480 u22 22),(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨(R u87 Z2823 87),Z6338,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z559,Z4100,Z7502,Z559⟩,⟨Z1416,(R Z5121 u78 78),Z1416,Z1416⟩,⟨(R u43 Z2247 43),Z5694,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3042 107),Z6522,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3412,Z6813,(R u1 Z91 1)⟩,⟨(R Z904 u22 22),Z4552,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5250,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2507 113),Z6016,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z289,Z3620,Z7132,Z289⟩,⟨Z1137,Z4858,Z1137,Z1137⟩,⟨Z1943,(R Z5389 u84 84),Z1943,Z1943⟩,⟨Z2681,Z6194,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z440 65),Z3829,(R Z7340 u16 16),(R u65 Z440 65)⟩,⟨(R u30 Z1308 30),Z5020,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5591,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2868,Z6388,Z2868,Z2868⟩⟩,⟨⟨Z599,(R Z4148 u78 78),Z7638,Z599⟩,⟨(R u60 Z1433 60),(R Z5141 u78 78),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2307 45),Z5728,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u62 (R u45 Z3113 45) 62),Z6638,(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩⟩,⟨⟨⟨Z158,Z3462,(R Z6877 u64 64),Z158⟩,⟨(R Z959 u23 23),(R Z4751 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1778,Z5273,Z1778,Z1778⟩,⟨(R u49 Z2523 49),Z6054,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z324 u23 23),Z3677,(R Z7186 u16 16),(R Z324 u23 23)⟩,⟨(R u95 (R u87 Z1183 87) 95),(R Z4912 u78 78),(R u95 (R u87 Z1183 87) 95),(R u95 (R u87 Z1183 87) 95)⟩,⟨(R u104 Z1982 104),(R Z5436 u22 22),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2737,(R Z6242 u16 16),Z2737,Z2737⟩⟩,⟨⟨Z482,Z3874,(R (R Z7382 u16 16) u64 64),Z482⟩,⟨Z1341,(R Z5068 u78 78),Z1341,Z1341⟩,⟨(R u43 Z2210 43),Z5611,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2893,Z6434,Z2893,Z2893⟩⟩,⟨⟨(R u45 Z622 45),Z4212,Z7695,(R u45 Z622 45)⟩,⟨(R u95 Z1503 95),(R Z5161 u78 78),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u109 Z2324 109),Z5760,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3232 u64 64),Z6692,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u95 Z3244 95),(R Z6706 u64 64),(R u1 Z5 1)⟩,⟨(R u109 Z657 109),Z4232,Z7759,(R u109 Z657 109)⟩,⟨(R u30 Z1522 30),(R Z5168 u78 78),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2330 45),Z5767,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z163,Z3488,(R Z6885 u16 16),Z163⟩,⟨(R u87 Z981 87),(R Z4757 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1784,Z5294,Z1784,Z1784⟩,⟨(R u49 Z2529 49),Z6074,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3684,Z7200,(R u87 Z334 87)⟩,⟨(R u95 (R u87 Z1188 87) 95),(R Z4917 u78 78),(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,⟨Z1994,(R Z5443 u22 22),Z1994,Z1994⟩,⟨(R Z2757 u22 22),(R Z6252 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z489,Z3881,(R Z7392 u16 16),Z489⟩,⟨Z1349,(R (R Z5076 u78 78) u84 84),Z1349,Z1349⟩,⟨(R u43 Z2217 43),Z5621,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2921 113),Z6444,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3321,Z6754,(R u65 Z31 65)⟩,⟨(R u95 Z764 95),Z4425,(R Z7850 u64 64),(R u95 Z764 95)⟩,⟨(R u95 (R u87 Z1606 87) 95),(R Z5198 u84 84),(R u95 (R u87 Z1606 87) 95),(R u95 (R u87 Z1606 87) 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5879,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3524,Z6966,(R u1 Z195 1)⟩,⟨Z1004,(R Z4787 u84 84),Z1004,Z1004⟩,⟨(R Z1859 u40 40),(R Z5346 u84 84),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u49 Z2578 49),Z6114,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3739,(R Z7296 u16 16),(R (R Z377 u16 16) u40 40)⟩,⟨(R (R Z1225 u22 22) u23 23),(R Z4956 u22 22),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨(R u104 Z2082 104),(R Z5464 u22 22),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2795,Z6296,Z2795,Z2795⟩⟩,⟨⟨(R u43 Z525 43),Z4016,Z7448,(R u43 Z525 43)⟩,⟨Z1388,(R (R Z5095 u22 22) u78 78),Z1388,Z1388⟩,⟨(R u107 Z2236 107),Z5659,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z2995 u124 124) u126 126),Z6488,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3376,Z6783,(R u65 Z64 65)⟩,⟨Z828,Z4514,Z828,Z828⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z5218 u22 22),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u104 Z2478 104),Z5980,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z251,Z3579,(R Z7056 u16 16),Z251⟩,⟨(R u87 Z1072 87),(R Z4812 u22 22),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u104 Z1880 104),(R Z5369 u84 84),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u60 Z2646 60),(R Z6168 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z396,Z3811,(R Z7320 u16 16),Z396⟩,⟨Z1279,Z5004,Z1279,Z1279⟩,⟨(R u104 Z2098 104),(R Z5487 u22 22),(R u104 Z2098 104),(R u104 Z2098 104)⟩,⟨Z2834,Z6354,Z2834,Z2834⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4128 u78 78) u84 84),(R Z7530 u64 64),(R Z586 u16 16)⟩,⟨Z1421,(R Z5128 u78 78),Z1421,Z1421⟩,⟨(R u60 (R u43 Z2252 43) 60),Z5709,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u60 Z3061 60),Z6550,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3432,Z6829,(R u65 Z116 65)⟩,⟨Z926,Z4568,Z926,Z926⟩,⟨Z1742,Z5259,Z1742,Z1742⟩,⟨(R u113 Z2512 113),(R Z6026 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3641,Z7164,(R Z297 u78 78)⟩,⟨(R Z1145 u94 94),Z4867,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R Z1964 u40 40),(R Z5398 u84 84),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2708 113),Z6216,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z460,Z3854,(R Z7350 u16 16),Z460⟩,⟨Z1317,Z5053,Z1317,Z1317⟩,⟨Z2176,Z5598,Z2176,Z2176⟩,⟨Z2877,(R Z6398 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z608,(R Z4156 u78 78),Z7650,Z608⟩,⟨Z1451,(R Z5148 u78 78),Z1451,Z1451⟩,⟨(R u45 Z2312 45),Z5738,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3143 109),(R Z6650 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3258,(R Z6715 u16 16),(R u1 Z18 1)⟩,⟨(R u109 Z664 109),(R Z4268 u84 84),Z7763,(R u109 Z664 109)⟩,⟨(R u62 (R u30 Z1529 30) 62),(R Z5174 u78 78),(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,⟨(R u45 Z2334 45),Z5773,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z174,Z3495,Z6912,Z174⟩,⟨Z992,(R Z4761 u78 78),Z992,Z992⟩,⟨(R u107 Z1815 107),(R (R Z5317 u22 22) u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),Z6086,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3708,Z7236,(R u87 Z342 87)⟩,⟨(R u95 (R u87 Z1192 87) 95),Z4926,(R u95 (R u87 Z1192 87) 95),(R u95 (R u87 Z1192 87) 95)⟩,⟨(R Z2017 u40 40),(R Z5447 u22 22),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2776,(R Z6268 u16 16),Z2776,Z2776⟩⟩,⟨⟨Z501,Z3885,(R (R Z7397 u16 16) u64 64),Z501⟩,⟨(R Z1356 u94 94),(R (R Z5080 u78 78) u84 84),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2223 43),Z5637,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u62 (R u60 Z2947 60) 62),Z6452,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3325,(R Z6766 u16 16),(R u1 Z36 1)⟩,⟨Z810,Z4430,Z810,Z810⟩,⟨(R u95 Z1610 95),(R Z5203 u84 84),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5956,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z211 1),Z3547,Z6996,(R u1 Z211 1)⟩,⟨Z1008,(R Z4794 u84 84),Z1008,Z1008⟩,⟨(R Z1863 u40 40),(R Z5352 u84 84),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2602 113),Z6124,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z381,Z3760,(R Z7304 u16 16),Z381⟩,⟨(R u87 Z1235 87),(R Z4960 u22 22),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u104 Z2086 104),(R Z5468 u22 22),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨(R Z2810 u23 23),Z6306,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u107 Z547 107),Z4056,Z7469,(R u107 Z547 107)⟩,⟨(R u95 Z1392 95),(R (R Z5101 u22 22) u78 78),(R u95 Z1392 95),(R u95 Z1392 95)⟩,⟨(R u107 Z2240 107),Z5665,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2999,Z6494,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3388,Z6794,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4524,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u95 Z1661 95),Z5237,(R u95 Z1661 95),(R u95 Z1661 95)⟩,⟨(R u49 Z2491 49),Z5988,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3602,(R Z7064 u16 16),(R Z270 u22 22)⟩,⟨Z1124,Z4839,Z1124,Z1124⟩,⟨Z1887,(R Z5375 u84 84),Z1887,Z1887⟩,⟨Z2660,Z6178,Z2660,Z2660⟩⟩,⟨⟨Z400,Z3820,(R Z7329 u16 16),Z400⟩,⟨Z1287,Z5011,Z1287,Z1287⟩,⟨Z2102,(R Z5498 u22 22),Z2102,Z2102⟩,⟨Z2847,Z6362,Z2847,Z2847⟩⟩,⟨⟨(R Z590 u16 16),(R Z4141 u78 78),(R Z7563 u64 64),(R Z590 u16 16)⟩,⟨(R u60 Z1426 60),(R Z5132 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2273 107),Z5713,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6558,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,Z6845,(R u65 Z126 65)⟩,⟨(R Z931 u84 84),Z4592,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1749,Z5264,Z1749,Z1749⟩,⟨(R u113 Z2516 113),Z6036,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z304,Z3656,(R Z7173 u16 16),Z304⟩,⟨(R u95 (R u87 Z1176 87) 95),(R Z4904 u78 78),(R u95 (R u87 Z1176 87) 95),(R u95 (R u87 Z1176 87) 95)⟩,⟨Z1968,(R Z5408 u84 84),Z1968,Z1968⟩,⟨(R u113 Z2718 113),Z6226,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z471,Z3861,(R Z7357 u16 16),Z471⟩,⟨Z1321,(R Z5061 u78 78),Z1321,Z1321⟩,⟨Z2197,Z5602,Z2197,Z2197⟩,⟨Z2881,Z6406,Z2881,Z2881⟩⟩,⟨⟨Z612,(R Z4166 u78 78),(R Z7672 u64 64),Z612⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5152 u78 78),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2316 109),Z5746,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3151 109),Z6676,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3311 u124 124) u126 126),Z6726,(R u65 Z22 65)⟩,⟨(R u30 Z688 30),(R Z4284 u84 84),(R Z7768 u64 64),(R u30 Z688 30)⟩,⟨(R u30 (R Z1540 u22 22) 30),(R Z5182 u78 78),(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,⟨(R u45 Z2338 45),Z5779,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z185,Z3501,(R Z6922 u16 16),Z185⟩,⟨Z996,(R Z4767 u78 78),Z996,Z996⟩,⟨(R u107 Z1828 107),(R (R Z5322 u22 22) u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),Z6094,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z348,Z3715,(R Z7256 u64 64),Z348⟩,⟨Z1201,(R Z4940 u84 84),Z1201,Z1201⟩,⟨(R u104 Z2032 104),(R Z5453 u22 22),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2783,(R Z6280 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R Z508 u78 78),(R Z3979 u78 78),Z7408,(R Z508 u78 78)⟩,⟨Z1362,(R (R Z5084 u78 78) u84 84),Z1362,Z1362⟩,⟨(R u107 Z2227 107),Z5643,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z6468,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3339,(R Z6772 u16 16),(R u1 Z40 1)⟩,⟨Z820,Z4469,Z820,Z820⟩,⟨(R u95 Z1614 95),(R Z5210 u22 22),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R (R Z2456 u40 40) u64 64),Z5964,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3555,Z7027,(R u65 Z226 65)⟩,⟨Z1042,(R Z4801 u22 22),Z1042,Z1042⟩,⟨(R u104 Z1869 104),(R Z5358 u84 84),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u113 Z2612 113),Z6144,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u104 Z388 104),Z3764,(R Z7308 u16 16),(R u104 Z388 104)⟩,⟨Z1243,Z4980,Z1243,Z1243⟩,⟨(R u104 Z2090 104),(R Z5474 u22 22),(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨(R u87 Z2820 87),Z6330,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 Z556 107),Z4088,Z7484,(R u107 Z556 107)⟩,⟨(R u95 Z1397 95),(R Z5118 u78 78),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u43 Z2244 43),Z5671,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u60 (R u43 Z3009 43) 60),Z6514,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩⟩,⟨⟨⟨Z87,Z3395,Z6803,Z87⟩,⟨(R u113 (R u65 Z875 65) 113),Z4533,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1671,Z5243,Z1671,Z1671⟩,⟨(R u49 Z2499 49),Z6010,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z276,Z3617,(R Z7094 u64 64),Z276⟩,⟨Z1131,Z4852,Z1131,Z1131⟩,⟨(R u109 Z1925 109),(R Z5381 u84 84),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6186,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z423 1),Z3826,(R Z7336 u16 16),(R u1 Z423 1)⟩,⟨Z1305,Z5015,Z1305,Z1305⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5587,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6382,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z594,(R Z4145 u78 78),Z7625,Z594⟩,⟨Z1430,(R Z5138 u78 78),Z1430,Z1430⟩,⟨(R u45 Z2300 45),Z5724,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3105,(R Z6566 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z139,Z3454,(R Z6868 u64 64),Z139⟩,⟨Z936,(R Z4733 u78 78),Z936,Z936⟩,⟨Z1768,Z5270,Z1768,Z1768⟩,⟨(R u113 Z2520 113),Z6048,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z315,Z3672,(R Z7178 u16 16),Z315⟩,⟨(R u87 Z1180 87),(R Z4909 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1975,(R Z5432 u22 22),Z1975,Z1975⟩,⟨Z2731,(R Z6236 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z477,Z3866,(R (R Z7361 u16 16) u64 64),Z477⟩,⟨Z1335,(R Z5065 u78 78),Z1335,Z1335⟩,⟨Z2204,Z5608,Z2204,Z2204⟩,⟨(R u104 Z2885 104),Z6424,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z616,(R Z4176 u78 78),(R Z7684 u64 64),Z616⟩,⟨(R u30 Z1471 30),(R Z5158 u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u109 Z2321 109),Z5755,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u62 (R u30 Z3177 30) 62),Z6684,(R u62 (R u30 Z3177 30) 62),(R u62 (R u30 Z3177 30) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3315 u124 124),Z6743,(R u65 Z27 65)⟩,⟨(R (R Z747 u16 16) u31 31),(R Z4300 u84 84),Z7844,(R (R Z747 u16 16) u31 31)⟩,⟨(R u95 Z1602 95),(R (R Z5193 u22 22) u84 84),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u109 Z2360 109),Z5795,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3517,(R (R Z6931 u16 16) u64 64),(R Z191 u84 84)⟩,⟨Z1000,Z4773,Z1000,Z1000⟩,⟨Z1840,(R Z5341 u84 84),Z1840,Z1840⟩,⟨(R u113 Z2557 113),Z6102,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z359,Z3733,(R Z7292 u64 64),Z359⟩,⟨Z1221,(R Z4947 u84 84),Z1221,Z1221⟩,⟨(R u104 Z2078 104),(R Z5458 u22 22),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2789,(R Z6288 u16 16),Z2789,Z2789⟩⟩,⟨⟨Z512,Z4005,(R Z7433 u64 64),Z512⟩,⟨(R Z1383 u31 31),(R (R Z5091 u22 22) u78 78),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2232 107),Z5654,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2982,Z6478,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3357,(R Z6777 u16 16),(R u1 Z44 1)⟩,⟨(R Z824 u78 78),Z4480,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u95 (R u87 Z1618 87) 95),(R Z5214 u22 22),(R u95 (R u87 Z1618 87) 95),(R u95 (R u87 Z1618 87) 95)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5972,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3561,(R Z7033 u64 64),(R u65 Z233 65)⟩,⟨(R Z1067 u22 22),(R Z4805 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u104 Z1876 104),(R Z5365 u84 84),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2626,Z6158,Z2626,Z2626⟩⟩,⟨⟨(R u104 Z392 104),Z3773,(R Z7316 u16 16),(R u104 Z392 104)⟩,⟨Z1255,Z4986,Z1255,Z1255⟩,⟨(R u104 Z2094 104),(R Z5481 u22 22),(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨Z2827,(R Z6346 u64 64),Z2827,Z2827⟩⟩,⟨⟨Z565,Z4120,Z7507,Z565⟩,⟨(R u60 Z1417 60),(R Z5122 u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z5697,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u107 Z3044 107),Z6524,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3415,Z6819,(R u1 Z99 1)⟩,⟨(R Z905 u22 22),Z4556,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5251,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),Z6018,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z292,Z3632,(R Z7136 u64 64),Z292⟩,⟨Z1140,Z4859,Z1140,Z1140⟩,⟨Z1949,(R Z5390 u84 84),Z1949,Z1949⟩,⟨(R u49 Z2682 49),Z6196,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3830,(R Z7341 u16 16),(R u65 Z446 65)⟩,⟨Z1310,Z5023,Z1310,Z1310⟩,⟨Z2155,Z5592,Z2155,Z2155⟩,⟨(R u104 Z2869 104),Z6390,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z602,(R Z4149 u78 78),Z7641,Z602⟩,⟨Z1434,(R Z5142 u78 78),Z1434,Z1434⟩,⟨(R u45 Z2308 45),Z5731,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z6640,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨Z159,Z3463,Z6879,Z159⟩,⟨Z960,(R (R Z4752 u78 78) u84 84),Z960,Z960⟩,⟨Z1779,Z5276,Z1779,Z1779⟩,⟨(R u49 Z2524 49),Z6056,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z326 u23 23),Z3679,(R (R Z7187 u16 16) u64 64),(R Z326 u23 23)⟩,⟨(R u87 Z1184 87),(R Z4913 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u104 Z1984 104),(R Z5437 u22 22),(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R u62 Z2742 62),(R Z6244 u16 16),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z483,Z3875,(R Z7388 u16 16),Z483⟩,⟨Z1342,(R Z5069 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2212 43),Z5612,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u49 Z2902 49),Z6436,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z628 45),Z4214,(R Z7726 u64 64),(R u45 Z628 45)⟩,⟨(R u95 Z1506 95),(R Z5164 u78 78),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u109 Z2325 109),Z5761,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3234 u31 31) u64 64),Z6694,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u95 Z3246 95),(R Z6708 u64 64),(R u1 Z8 1)⟩,⟨(R u109 Z659 109),Z4252,Z7760,(R u109 Z659 109)⟩,⟨(R u62 (R u30 Z1523 30) 62),(R Z5171 u78 78),(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u45 Z2331 45),Z5768,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z164,Z3489,Z6896,Z164⟩,⟨(R Z986 u84 84),(R Z4758 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u43 Z1789 43),Z5299,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2530 49),Z6076,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3686,(R Z7201 u64 64),(R u87 Z336 87)⟩,⟨(R u95 (R u87 Z1189 87) 95),(R Z4920 u78 78),(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,⟨Z1996,(R Z5444 u22 22),Z1996,Z1996⟩,⟨Z2764,(R Z6254 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z495,Z3882,(R (R Z7394 u16 16) u64 64),Z495⟩,⟨Z1353,(R (R Z5077 u78 78) u84 84),Z1353,Z1353⟩,⟨(R u43 Z2218 43),Z5624,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2928 113),(R Z6446 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3322,Z6762,(R u65 Z32 65)⟩,⟨Z772,Z4427,(R Z7851 u64 64),Z772⟩,⟨(R u95 (R u87 Z1607 87) 95),(R Z5200 u84 84),(R u95 (R u87 Z1607 87) 95),(R u95 (R u87 Z1607 87) 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5907,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z199 1),Z3525,Z6977,(R u1 Z199 1)⟩,⟨Z1005,(R Z4788 u84 84),Z1005,Z1005⟩,⟨(R Z1860 u40 40),(R Z5347 u84 84),(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨(R u49 Z2579 49),Z6116,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3756,(R Z7297 u16 16),(R (R Z378 u16 16) u40 40)⟩,⟨(R u87 Z1229 87),(R Z4957 u22 22),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u104 Z2083 104),(R Z5465 u22 22),(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨Z2801,Z6298,Z2801,Z2801⟩⟩,⟨⟨(R u43 Z531 43),Z4020,Z7449,(R u43 Z531 43)⟩,⟨Z1389,(R (R Z5096 u22 22) u78 78),Z1389,Z1389⟩,⟨(R u107 Z2237 107),Z5662,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2996 u124 124),(R Z6489 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3378,Z6788,(R u65 Z65 65)⟩,⟨(R Z829 u78 78),Z4515,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u95 Z1656 95),(R Z5221 u22 22),(R u95 Z1656 95),(R u95 Z1656 95)⟩,⟨(R u104 Z2481 104),Z5982,(R u104 Z2481 104),(R u104 Z2481 104)⟩⟩,⟨⟨Z262,Z3585,(R Z7057 u16 16),Z262⟩,⟨Z1076,Z4827,Z1076,Z1076⟩,⟨(R u104 Z1881 104),(R Z5372 u84 84),(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨Z2647,(R Z6170 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R u104 Z397 104),Z3813,(R Z7321 u16 16),(R u104 Z397 104)⟩,⟨Z1281,Z5006,Z1281,Z1281⟩,⟨(R u104 Z2099 104),(R Z5490 u22 22),(R u104 Z2099 104),(R u104 Z2099 104)⟩,⟨Z2840,Z6356,Z2840,Z2840⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4131 u22 22) u78 78),(R Z7551 u64 64),(R Z587 u16 16)⟩,⟨(R u60 Z1422 60),(R Z5129 u78 78),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u107 Z2269 107),Z5710,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u60 Z3067 60),Z6552,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3433,Z6841,(R u65 Z117 65)⟩,⟨Z927,Z4572,Z927,Z927⟩,⟨Z1743,Z5260,Z1743,Z1743⟩,⟨(R u113 Z2513 113),(R Z6028 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3652,(R Z7166 u64 64),(R Z298 u78 78)⟩,⟨(R Z1146 u94 94),Z4875,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z1965 u40 40),(R Z5402 u84 84),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2712 113),Z6218,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z463,Z3858,(R Z7351 u16 16),Z463⟩,⟨(R u30 Z1318 30),(R (R Z5057 u78 78) u84 84),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2177,Z5599,Z2177,Z2177⟩,⟨(R u104 Z2878 104),(R Z6400 u64 64),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z609,(R Z4160 u78 78),(R Z7651 u64 64),Z609⟩,⟨(R Z1460 u84 84),(R Z5149 u78 78),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2313 109),Z5739,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3145 109),(R Z6652 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3298,Z6717,(R u65 Z19 65)⟩,⟨(R Z665 u78 78),(R Z4272 u84 84),Z7764,(R Z665 u78 78)⟩,⟨(R u62 (R u30 Z1532 30) 62),(R Z5177 u78 78),(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5774,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z176,Z3496,(R Z6918 u16 16),Z176⟩,⟨Z993,(R Z4762 u78 78),Z993,Z993⟩,⟨(R u107 Z1818 107),(R (R Z5318 u22 22) u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),Z6088,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3710,Z7246,(R u87 Z343 87)⟩,⟨(R u87 Z1193 87),Z4927,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2018 u40 40),(R Z5448 u22 22),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2779,(R Z6274 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z505,Z3886,Z7399,Z505⟩,⟨(R Z1358 u94 94),(R (R Z5081 u78 78) u84 84),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2224 43),Z5638,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u62 Z2952 62),Z6454,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3326,(R Z6767 u16 16),(R u1 Z37 1)⟩,⟨Z811,Z4432,Z811,Z811⟩,⟨(R u95 Z1611 95),(R Z5204 u84 84),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5958,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3550,(R Z7000 u64 64),(R u1 Z213 1)⟩,⟨Z1009,(R Z4795 u84 84),Z1009,Z1009⟩,⟨(R u104 Z1864 104),(R Z5353 u84 84),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R u113 Z2603 113),Z6126,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u104 Z383 104),Z3761,(R Z7305 u16 16),(R u104 Z383 104)⟩,⟨(R u87 Z1236 87),(R Z4961 u22 22),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u104 Z2087 104),(R Z5469 u22 22),(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨Z2815,Z6310,Z2815,Z2815⟩⟩,⟨⟨(R u107 Z548 107),(R Z4060 u84 84),Z7479,(R u107 Z548 107)⟩,⟨(R u95 Z1393 95),(R Z5115 u78 78),(R u95 Z1393 95),(R u95 Z1393 95)⟩,⟨(R u107 Z2241 107),Z5666,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u60 (R u43 Z3002 43) 60),Z6496,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3392,Z6796,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4528,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1668,Z5239,Z1668,Z1668⟩,⟨(R u49 Z2492 49),Z5990,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3613,(R Z7065 u16 16),(R Z271 u22 22)⟩,⟨Z1125,Z4848,Z1125,Z1125⟩,⟨(R u45 Z1892 45),(R Z5376 u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2675 u124 124),Z6180,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z406,Z3821,(R (R Z7331 u16 16) u64 64),Z406⟩,⟨Z1301,Z5012,Z1301,Z1301⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5499 u22 22),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2853,Z6364,Z2853,Z2853⟩⟩,⟨⟨(R Z591 u16 16),(R Z4142 u78 78),Z7573,(R Z591 u16 16)⟩,⟨Z1427,(R Z5133 u78 78),Z1427,Z1427⟩,⟨(R u107 Z2275 107),Z5716,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u60 Z3076 60),Z6560,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3439,Z6846,(R u65 Z127 65)⟩,⟨(R Z932 u84 84),Z4600,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1754,Z5267,Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R Z6038 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z305,Z3658,(R Z7174 u16 16),Z305⟩,⟨(R u87 Z1177 87),(R (R Z4905 u78 78) u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z1969 u40 40),(R Z5411 u84 84),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u113 Z2719 113),(R Z6230 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z472,Z3862,(R Z7358 u16 16),Z472⟩,⟨(R u30 Z1324 30),(R Z5062 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2201,Z5603,Z2201,Z2201⟩,⟨(R u104 Z2882 104),Z6410,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z613,(R Z4168 u78 78),Z7678,Z613⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5153 u78 78),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),Z5749,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3153 u126 126),Z6678,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3312 u124 124) u126 126),(R Z6730 u64 64),(R u65 Z23 65)⟩,⟨(R Z693 u16 16),(R Z4292 u84 84),(R Z7826 u64 64),(R Z693 u16 16)⟩,⟨(R u95 Z1599 95),(R Z5183 u78 78),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5782,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R Z188 u84 84),Z3506,(R Z6925 u16 16),(R Z188 u84 84)⟩,⟨Z997,(R Z4768 u84 84),Z997,Z997⟩,⟨(R u107 Z1830 107),(R (R Z5323 u22 22) u84 84),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2554 113),Z6096,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z353,Z3716,(R Z7277 u64 64),Z353⟩,⟨Z1218,(R Z4941 u84 84),Z1218,Z1218⟩,⟨Z2048,(R Z5454 u22 22),Z2048,Z2048⟩,⟨(R Z2784 u126 126),(R Z6282 u16 16),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z509,(R Z3980 u78 78),(R Z7410 u64 64),Z509⟩,⟨Z1364,(R (R Z5087 u78 78) u84 84),Z1364,Z1364⟩,⟨(R u107 Z2228 107),Z5646,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u60 Z2962 60),Z6473,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3351,(R Z6774 u16 16),(R u1 Z41 1)⟩,⟨Z821,Z4471,Z821,Z821⟩,⟨(R u95 (R u87 Z1615 87) 95),(R Z5211 u22 22),(R u95 (R u87 Z1615 87) 95),(R u95 (R u87 Z1615 87) 95)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z5966 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z3557,Z7028,(R u65 Z227 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z4802 u22 22),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u104 Z1870 104),(R Z5362 u84 84),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u113 Z2614 113),Z6150,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u104 Z389 104),Z3765,(R Z7309 u16 16),(R u104 Z389 104)⟩,⟨Z1247,Z4981,Z1247,Z1247⟩,⟨(R u104 Z2091 104),(R Z5475 u22 22),(R u104 Z2091 104),(R u104 Z2091 104)⟩,⟨Z2821,Z6332,Z2821,Z2821⟩⟩,⟨⟨(R u107 Z557 107),Z4092,(R Z7485 u64 64),(R u107 Z557 107)⟩,⟨Z1410,(R Z5119 u78 78),Z1410,Z1410⟩,⟨(R u60 (R u43 Z2245 43) 60),Z5681,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u43 Z3018 43),Z6516,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z88,Z3397,(R Z6805 u64 64),Z88⟩,⟨(R u113 (R u65 Z876 65) 113),Z4536,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1677 u94 94),Z5247,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2505 49),Z6012,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z283,Z3618,Z7102,Z283⟩,⟨Z1133,Z4853,Z1133,Z1133⟩,⟨(R u109 Z1931 109),(R Z5382 u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6188,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3827,(R Z7338 u16 16),(R u65 Z434 65)⟩,⟨Z1306,Z5016,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5588,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6384,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z596,(R Z4146 u78 78),(R Z7626 u64 64),Z596⟩,⟨(R u60 Z1431 60),(R Z5139 u78 78),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2301 45),Z5726,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z6568 u64 64),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨Z141,Z3458,Z6874,Z141⟩,⟨(R Z957 u23 23),(R Z4736 u22 22),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1772,Z5271,Z1772,Z1772⟩,⟨(R u113 Z2521 113),Z6050,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z318,Z3674,(R Z7181 u16 16),Z318⟩,⟨(R u87 Z1181 87),(R Z4910 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u104 Z1980 104),(R Z5433 u22 22),(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨Z2734,(R Z6238 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z478,Z3868,(R Z7378 u16 16),Z478⟩,⟨Z1336,(R Z5066 u78 78),Z1336,Z1336⟩,⟨Z2205,Z5609,Z2205,Z2205⟩,⟨(R u104 Z2886 104),Z6430,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨Z617,(R Z4188 u78 78),(R Z7686 u64 64),Z617⟩,⟨(R u30 Z1474 30),(R Z5159 u78 78),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u109 Z2322 109),Z5756,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z6686 u64 64),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3316 u124 124) u126 126),Z6745,(R u65 Z28 65)⟩,⟨(R (R Z748 u16 16) u31 31),(R Z4312 u84 84),(R Z7845 u64 64),(R (R Z748 u16 16) u31 31)⟩,⟨(R u95 (R u87 Z1603 87) 95),(R Z5195 u84 84),(R u95 (R u87 Z1603 87) 95),(R u95 (R u87 Z1603 87) 95)⟩,⟨(R (R Z2381 u78 78) u126 126),Z5822,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨(R Z192 u84 84),Z3519,(R Z6945 u64 64),(R Z192 u84 84)⟩,⟨Z1001,Z4774,Z1001,Z1001⟩,⟨Z1841,(R Z5342 u84 84),Z1841,Z1841⟩,⟨(R u113 Z2558 113),(R Z6106 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z365,Z3735,(R Z7293 u16 16),Z365⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z4951 u84 84),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u104 Z2079 104),(R Z5459 u22 22),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2790,(R (R Z6289 u16 16) u64 64),Z2790,Z2790⟩⟩,⟨⟨(R u43 Z516 43),Z4007,Z7434,(R u43 Z516 43)⟩,⟨Z1384,(R (R Z5092 u22 22) u78 78),Z1384,Z1384⟩,⟨(R u107 Z2233 107),Z5655,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2992,Z6480,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3372,(R (R Z6778 u16 16) u64 64),(R u1 Z45 1)⟩,⟨(R Z825 u78 78),Z4492,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u95 Z1621 95),(R Z5215 u22 22),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R u104 Z2475 104),Z5974,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R u65 Z239 65),Z3572,(R Z7036 u64 64),(R u65 Z239 65)⟩,⟨(R Z1068 u23 23),(R Z4806 u22 22),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1877,(R Z5366 u84 84),Z1877,Z1877⟩,⟨Z2628,Z6160,Z2628,Z2628⟩⟩,⟨⟨Z393,Z3774,(R Z7317 u16 16),Z393⟩,⟨Z1275,Z4991,Z1275,Z1275⟩,⟨(R u104 Z2095 104),(R Z5482 u22 22),(R u104 Z2095 104),(R u104 Z2095 104)⟩,⟨Z2830,(R Z6348 u64 64),Z2830,Z2830⟩⟩,⟨⟨Z568,(R Z4124 u78 78),(R Z7511 u64 64),Z568⟩,⟨Z1418,(R Z5123 u78 78),Z1418,Z1418⟩,⟨(R u43 Z2249 43),Z5698,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3045 107),Z6526,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3417,Z6824,(R u1 Z100 1)⟩,⟨(R Z906 u22 22),Z4560,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5252,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),Z6020,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3635,Z7153,(R Z294 u78 78)⟩,⟨(R Z1142 u94 94),Z4862,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1950,(R Z5391 u84 84),Z1950,Z1950⟩,⟨(R u49 Z2688 49),Z6206,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3831,(R (R Z7342 u16 16) u64 64),(R u65 Z449 65)⟩,⟨(R u30 Z1312 30),Z5028,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2170,Z5593,Z2170,Z2170⟩,⟨Z2871,Z6392,Z2871,Z2871⟩⟩,⟨⟨Z603,(R Z4150 u78 78),(R Z7642 u64 64),Z603⟩,⟨Z1440,(R Z5143 u78 78),Z1440,Z1440⟩,⟨(R u45 Z2309 45),Z5732,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3117 45),Z6642,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨Z160,Z3464,(R Z6880 u64 64),Z160⟩,⟨(R Z962 u23 23),(R (R Z4753 u22 22) u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1780,Z5286,Z1780,Z1780⟩,⟨(R u49 Z2525 49),Z6058,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z328,Z3680,Z7191,Z328⟩,⟨(R u95 (R u87 Z1185 87) 95),(R Z4914 u78 78),(R u95 (R u87 Z1185 87) 95),(R u95 (R u87 Z1185 87) 95)⟩,⟨(R u104 Z1985 104),(R Z5438 u22 22),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2746,(R Z6246 u16 16),Z2746,Z2746⟩⟩,⟨⟨Z484,Z3876,(R Z7389 u16 16),Z484⟩,⟨Z1343,(R Z5072 u78 78),Z1343,Z1343⟩,⟨(R u43 Z2213 43),Z5613,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2908 49),Z6438,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u45 Z631 45),Z4216,Z7728,(R u45 Z631 45)⟩,⟨(R u95 Z1507 95),(R Z5165 u78 78),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u109 Z2326 109),Z5762,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3235 u31 31) u64 64),Z6696,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39707 ok39707)
