import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s31670 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 8707664940288851722288) (lf 57349)) (node (lf 8486322021408760414342) (lf 8855446040869469945872) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035271) (lf 15033172044) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150634525732254580904) (lf 107761669537806) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 110510650499205) (lf 89620398833688) (lf 1071971072872398928) (lf 110510650499205)) (node (lf 130304007577771) (lf 7822347312344609701912) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750363153) (lf 1004417075643023374) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363537) (lf 134151425392676) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 44533509398541) (lf 1335372) (lf 44533509398541) (lf 44533509398541)) (node (lf 864788446778294416) (lf 8265096195010743402526) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5973385241) (lf 1071986467847127148) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302812360888) (lf 17181573200) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101715094462601) (lf 9150296708473952649232) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592287) (lf 927836086473424940) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 8707745983091911983112) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 8707908128071660404772) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3375473) (lf 8560145030894435418160) (lf 1597587)) (node (lf 101716705222823) (lf 7379454317788934766616) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893197963) (lf 8265042170506912530496) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023324234301610) (lf 140747018305550) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 1008895937332641822) (lf 1062963868517138492) (lf 10403029131)) (node (lf 61026184060971) (lf 7822176178857304195102) (lf 61026184060971) (lf 61026184060971)) (node (lf 1080978823360086160) (lf 14161674320) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9445818464106941382832) (lf 130853293113386) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 114910844559497) (lf 107215269232704) (lf 114910844559497) (lf 114910844559497)) (node (lf 7852236837) (lf 100066832859176) (lf 7852236837) (lf 7852236837)) (node (lf 16711884953) (lf 104462731952136) (lf 16711884953) (lf 16711884953)) (node (lf 17181917420) (lf 6567806592340562624548) (lf 17181917420) (lf 17181917420))) (node (node (lf 10671579275) (lf 8264916043329066860560) (lf 10671579275) (lf 10671579275)) (node (lf 1441187619047702576) (lf 15033172014) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443613413) (lf 9395732492) (lf 16443613413) (lf 16443613413)) (node (lf 3244337) (lf 1044926379994873894) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 1153051258790969392) (lf 11074183301)) (node (lf 8560118009301034107016) (lf 83567984361496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12322920481182758551566) (lf 1080973869248512072) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584210991) (lf 8560027921910960783380) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940485) (lf 1116985077504344104) (lf 8781587032269226901566) (lf 9731940485)) (node (lf 26941189365777) (lf 86866519244830) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704470204565) (lf 1004407181648838694) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 134152364916786) (lf 2023543) (lf 2023543))) (node (node (lf 10268876947) (lf 1080977171206242382) (lf 10268876947) (lf 10268876947)) (node (lf 105015642841239) (lf 900812289551695912) (lf 105015642841239) (lf 105015642841239)) (node (lf 1663131) (lf 747672308961034248) (lf 1663131) (lf 1663131)) (node (lf 141303956119745) (lf 8707655926492527198244) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 999903581552459918) (lf 8264961079325340647440) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1613893) (lf 105565330604086) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 6494019602851450667020) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 801734196187250730) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13356032135) (lf 900809545336029200) (lf 9002866889763781591090) (lf 13356032135)) (node (lf 33538124898317) (lf 136349643374616) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750412365) (lf 9150539936938691559502) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 855765297222090772) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 113810124955783) (lf 13086851118) (lf 8781713142954398154832) (lf 113810124955783)) (node (lf 62125695639569) (lf 136350046027806) (lf 62125695639569) (lf 62125695639569)) (node (lf 2023641) (lf 122607492366386) (lf 2023641) (lf 2023641)) (node (lf 1693419988264484952) (lf 15972810812) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10671546515) (lf 684626313297985552) (lf 10671546515) (lf 10671546515)) (node (lf 136902151184553) (lf 1008900880973807660) (lf 136902151184553) (lf 136902151184553)) (node (lf 123709958062288) (lf 101164197052424) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457297) (lf 936838887815741476) (lf 3457297) (lf 3457297))) (node (node (lf 1026915284316102818) (lf 8855301925681393827856) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13893165191) (lf 9150593966940080570422) (lf 13893165191) (lf 13893165191)) (node (lf 132506789404841) (lf 855760899175579660) (lf 132506789404841) (lf 132506789404841)) (node (lf 3539279) (lf 9002866885365735079978) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 1044936280431722544) (lf 1138821)) (node (lf 22542605918217) (lf 6346391613663047041048) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 123159127523406) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 738668408241160206) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261177481) (lf 1080953530968047640) (lf 1099008063799459948) (lf 110512261177481)) (node (lf 97318390243469) (lf 8265096191712208519192) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573321) (lf 116008409333780) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057856721) (lf 11140562982) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10035389090457605750796) (lf 14228414548) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1080969475564830864) (lf 9150666011339979096094) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8120901705) (lf 828739306377019400) (lf 8120901705) (lf 8120901705)) (node (lf 9445854496202495295672) (lf 130857722298476) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 119309428007049) (lf 7379454313390888255504) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228243487) (lf 8855364991469339918380) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 8707908112678497615880) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211559) (lf 9003074047650059616292) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3506545) (lf 7674728336952530599984) (lf 4630585349)) (node (lf 97318121808009) (lf 8855193843688383250456) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928820162573) (lf 954868679756578880) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 90169885884436) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476787339) (lf 819747502097350696) (lf 1071984262045827132) (lf 11476787339)) (node (lf 61027123601455) (lf 774706000413687838) (lf 61027123601455) (lf 61027123601455)) (node (lf 1745107) (lf 2097235) (lf 1745107) (lf 1745107)) (node (lf 16443662515) (lf 11811651632) (lf 16443662515) (lf 16443662515))) (node (node (lf 936845489248256140) (lf 1116999922857476160) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 34638307680295) (lf 105564391079976) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007699) (lf 129751499767816) (lf 1007699) (lf 1007699)) (node (lf 210014909153342) (lf 7674611236765148987428) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 1261708) (lf 9664053264) (lf 1261708) (lf 1261708)) (node (lf 141300197744825) (lf 927847081589604398) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547813) (lf 17181016076) (lf 16443547813) (lf 16443547813)) (node (lf 3522871) (lf 1153035864956862502) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3506559) (lf 936849889508851762) (lf 1105927)) (node (lf 128654404575394) (lf 100065759117336) (lf 128654404575394) (lf 128654404575394)) (node (lf 114912858300559) (lf 8265096218100487585864) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192090831) (lf 792714902304587796) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 774698310208405636) (lf 11544059948) (lf 1153049060707205182) (lf 774698310208405636)) (node (lf 62125695688745) (lf 100066161770526) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098995421161226388) (lf 1071979318270083114) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 974903) (lf 13154844740) (lf 974903) (lf 974903))) (node (node (lf 14295441557) (lf 1080980471888609364) (lf 14295441557) (lf 14295441557)) (node (lf 7010591510958326464662) (lf 8855337967672552390696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321741) (lf 765686707470549000) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 801730897652367396) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 109960827043856) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 116560447045686) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 7674611223571009454092) (lf 1908841) (lf 1908841)) (node (lf 3457353) (lf 140749837778986) (lf 3457353) (lf 3457353)))) (node (node (node (lf 40133852274697) (lf 1080971122617221136) (lf 9003074055346641010738) (lf 40133852274697)) (node (lf 26941055082509) (lf 7822284261949826400280) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434569) (lf 8855446078252865290324) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695729) (lf 9002866873271107174420) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 927828394321764490) (lf 136350381572142) (lf 1153051262549065832) (lf 927828394321764490)) (node (lf 91882494649641645491159056) (lf 7822284265248361283614) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1728663) (lf 129756532932668) (lf 1728663) (lf 1728663)) (node (lf 141303956300009) (lf 127556100358206) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12282159239) (lf 9150269686876188377104) (lf 12282159239) (lf 12282159239)) (node (lf 1116998273120780456) (lf 8855256905078282829868) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 106994141370981130044981282) (lf 936823494652952584) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408153) (lf 1098968476816998436) (lf 3408153) (lf 3408153))) (node (node (lf 1368103) (lf 8265042144118633463824) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 116561118134336) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803301) (lf 1062926485121630220) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424597) (lf 8560226092389193351210) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 855780690384879664) (lf 1138823)) (node (lf 57727112241161) (lf 7379409281792660979736) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 131955623329876) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 792711603769704462) (lf 16846266603) (lf 16846266603))) (node (node (lf 7379454313395251101828) (lf 107212987285534) (lf 1071961172301299772) (lf 7379454313395251101828)) (node (lf 792728653582860428) (lf 9150593950447406153752) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085573265) (lf 14966669354) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057660081) (lf 17181229094) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 97316511015053) (lf 16107462768) (lf 97316511015053) (lf 97316511015053)) (node (lf 133052920774802) (lf 11274666024) (lf 133052920774802) (lf 133052920774802)) (node (lf 14564368585) (lf 78074452492296) (lf 14564368585) (lf 14564368585)) (node (lf 2056435) (lf 6272640672762163413028) (lf 2056435) (lf 2056435))) (node (node (lf 7969822186296669536392) (lf 8855193839290336739344) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105565935550622) (lf 9150666019036560490540) (lf 105565935550622) (lf 105565935550622)) (node (lf 7315693637) (lf 6493893502061884063756) (lf 7315693637) (lf 7315693637)) (node (lf 3162411) (lf 765703200144965670) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 8707800048277673082928) (lf 4630814725)) (node (lf 128104447385737) (lf 7379472332187444281368) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827885064449117683724) (lf 7822347334334842257472) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726061) (lf 104463537258516) (lf 15906726061) (lf 15906726061))) (node (node (lf 1155085) (lf 900812295390167080) (lf 140753326932028) (lf 1155085)) (node (lf 61026049810471) (lf 774706002426953758) (lf 61026049810471) (lf 61026049810471)) (node (lf 1744981) (lf 1004400584444756004) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 129754184122416) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 1008916280780783688) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 116559507521576) (lf 101717107957911) (lf 101717107957911)) (node (lf 1007643) (lf 6493992579054663139336) (lf 1007643) (lf 1007643)) (node (lf 17249018097) (lf 9002776810074652622884) (lf 17249018097) (lf 17249018097))) (node (node (lf 1288046537603203086) (lf 954842291477266448) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1153027620231119024) (lf 1117002666804314158) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274535) (lf 738667308729532428) (lf 7047274535) (lf 7047274535)) (node (lf 3440961) (lf 792726996932493354) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 756694357259911184) (lf 140749837844530) (lf 9597689991)) (node (lf 1417261) (lf 8855256894083166552088) (lf 1417261) (lf 1417261)) (node (lf 131405532717199) (lf 9150666034429723279432) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080995317913796814) (lf 7010564470111323176980) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 43433863553039) (lf 1080958479508570156) (lf 8707800059272789360708) (lf 43433863553039)) (node (lf 35737416605737) (lf 8855256897381701435422) (lf 35737416605737) (lf 35737416605737)) (node (lf 680007) (lf 1004407182319927344) (lf 680007) (lf 680007)) (node (lf 16577880247) (lf 15973417070) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 1117015865977405536) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1116985074618302504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826975) (lf 8707628889501600137224) (lf 1826975) (lf 1826975)) (node (lf 3178761) (lf 1153019372147982372) (lf 3178761) (lf 3178761))) (node (node (lf 1400995) (lf 123154966773776) (lf 1400995) (lf 1400995)) (node (lf 1026930679425286276) (lf 864791189114060854) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642281) (lf 7010555458514021908492) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440973) (lf 1044928579018129450) (lf 3440973) (lf 3440973)))) (node (node (node (lf 84122371432583) (lf 1116999919636250640) (lf 134152767569980) (lf 84122371432583)) (node (lf 59926672416781) (lf 7822320290746845429784) (lf 59926672416781) (lf 59926672416781)) (node (lf 62127843434513) (lf 1004392886252634124) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488242360368) (lf 96768029491236) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9346855575561) (lf 13087719478) (lf 9346855575561) (lf 9346855575561)) (node (lf 132503030833321) (lf 8855337962174994251806) (lf 132503030833321) (lf 132503030833321)) (node (lf 2023623) (lf 1044951124778221630) (lf 2023623) (lf 2023623)) (node (lf 141303956283609) (lf 17181425726) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1261021641035644936) (lf 6715326490739862650896) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362575917) (lf 11543347244) (lf 4362575917) (lf 4362575917)) (node (lf 1876163) (lf 140746615652360) (lf 1876163) (lf 1876163)) (node (lf 3522841) (lf 9002866882067200196644) (lf 3522841) (lf 3522841))) (node (node (lf 88859811120682653817520134) (lf 1008885487811264528) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 13422395464) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 7674728317161321299980) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424599) (lf 1153049059365027882) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 1062946276330930224) (lf 1204363)) (node (lf 57727649128457) (lf 9150296712871999160344) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769480) (lf 136355548954736) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 936826793187835918) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 878307491057238046) (lf 1044942872669356092) (lf 1006739467)) (node (lf 1062946280693858444) (lf 92369580261406) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178546321) (lf 1728572) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419117745) (lf 104465013653546) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 114910844559503) (lf 16643981379) (lf 114910844559503) (lf 114910844559503)) (node (lf 3422855189) (lf 954855485616799784) (lf 3422855189) (lf 3422855189)) (node (lf 16711950553) (lf 90169080578056) (lf 16711950553) (lf 16711950553)) (node (lf 16846332141) (lf 8560036937906308562980) (lf 16846332141) (lf 16846332141))) (node (node (lf 1302683) (lf 94567664025616) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 13422362670) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 90169349013516) (lf 15906709733) (lf 15906709733)) (node (lf 3522861) (lf 801731997163995174) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 8781695110963702595632) (lf 13221568645)) (node (lf 6789194545579406164104) (lf 9150359763266782461976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 61028331806735) (lf 9150539929242110165056) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906676909) (lf 6567779561946705330196) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887797121270128132100) (lf 927833893154439208) (lf 8560172060188781084734) (lf 9887797121270128132100)) (node (lf 91277957943850287122137102) (lf 9150359766565317345310) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102762974726248130400632852) (lf 1062972118612672548) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114405) (lf 12349489202) (lf 16712114405) (lf 16712114405))) (node (node (lf 7748434236364146507923) (lf 123158389325900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 7379562412976084877352) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826971) (lf 8560027915313891016712) (lf 1826971) (lf 1826971)) (node (lf 17248952513) (lf 7010555471708161441828) (lf 17248952513) (lf 17248952513))) (node (node (lf 10551816850382935736334) (lf 7084369458605781860368) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 565315) (lf 954876376337989678) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 8707601870102859120652) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 8560081977201117233194) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 878301992559493136) (lf 1098976173398392882) (lf 10134610055)) (node (lf 59926672416811) (lf 113259898847256) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092566125265038) (lf 1080987063388209228) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 936849887495585812) (lf 1974385) (lf 1974385))) (node (node (lf 87420906365063) (lf 1335342) (lf 8707908152260916215888) (lf 87420906365063)) (node (lf 62126769446957) (lf 113260301500446) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104419557378146326) (lf 1071972721602969648) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 13872496543863466164312) (lf 13153894460) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10268893331) (lf 6715299469142098378768) (lf 10268893331) (lf 10268893331)) (node (lf 101717107875993) (lf 9150593959243499175976) (lf 101717107875993) (lf 101717107875993)) (node (lf 193520556802136) (lf 8560081958509419560968) (lf 193520556802136) (lf 193520556802136)) (node (lf 3195149) (lf 1071957877390688292) (lf 3195149) (lf 3195149))) (node (node (lf 88255274378863047984037892) (lf 864770298393133072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893181639) (lf 1080963973643862070) (lf 13893181639) (lf 13893181639)) (node (lf 108807456308923179341512744) (lf 1153018271025725452) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359055) (lf 140748897353770) (lf 3359055) (lf 3359055)))) (node (node (node (lf 110511187370119) (lf 10939990040) (lf 1044942878038360132) (lf 110511187370119)) (node (lf 59927477723149) (lf 927825091357147160) (lf 59927477723149) (lf 59927477723149)) (node (lf 62128917192781) (lf 1062972117002059788) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107217) (lf 104464611000356) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 44531361898505) (lf 12886237248) (lf 44531361898505) (lf 44531361898505)) (node (lf 106114751733905) (lf 1080950779504328734) (lf 106114751733905) (lf 106114751733905)) (node (lf 1777753) (lf 140751650029648) (lf 1777753) (lf 1777753)) (node (lf 141303956185273) (lf 17181474884) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1261056275853262856) (lf 711647911062257680) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 35738356211743) (lf 131952938975276) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892547) (lf 8781505937789120135176) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 8707745998485074772004) (lf 3473695) (lf 3473695))) (node (node (lf 127005875298439) (lf 8265069165716397735952) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485877768) (lf 131954818023496) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835670185) (lf 1153049057351761932) (lf 136904835670185) (lf 136904835670185)) (node (lf 3318163) (lf 9003083058147849257002) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3490145) (lf 1153019372953288752) (lf 90119)) (node (lf 1035927981061849222) (lf 9150593946049359642640) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 16107044940) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579047833768) (lf 130851414065166) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 92919001325701) (lf 107212584878104) (lf 140751448506448) (lf 92919001325701)) (node (lf 95119232770189) (lf 8265069170114444247064) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843385361) (lf 1071979316391034894) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363505) (lf 17181212708) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 44533509398537) (lf 1597516) (lf 44533509398537) (lf 44533509398537)) (node (lf 1080969475564863656) (lf 8855392005370522796062) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6510288969) (lf 5239505895649074839560) (lf 6510288969) (lf 6510288969)) (node (lf 9445854497302812229816) (lf 129757942218856) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 101715094446217) (lf 756683905322778640) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638307647519) (lf 1080958476085723180) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990851) (lf 1153029265873731592) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 8781695104366632828964) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 8707718983484380266544) (lf 7158066364012550996100)) (node (lf 128104984289447) (lf 756688305382555672) (lf 128104984289447) (lf 128104984289447)) (node (lf 15772246155) (lf 8855337980866691924032) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 7674728318260832927758) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 1008913529518686238) (lf 1071971067906097212) (lf 11476770955)) (node (lf 34637904994343) (lf 8264898036627138740254) (lf 34637904994343) (lf 34637904994343)) (node (lf 1080987069898670224) (lf 14966980688) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9445818463007429755056) (lf 17181261866) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 792713258540826760) (lf 954870336271843392) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 7852236821) (lf 7379517376979811090472) (lf 7852236821) (lf 7852236821)) (node (lf 761931) (lf 107761266884616) (lf 761931) (lf 761931)) (node (lf 16779215084) (lf 765702100633337892) (lf 16779215084) (lf 16779215084))) (node (node (lf 10403094669) (lf 8855211853688846254096) (lf 10403094669) (lf 10403094669)) (node (lf 175926223028272) (lf 16107044910) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676933) (lf 104463000387596) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 1071947978161750054) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 9003083061446384140336) (lf 13221666949)) (node (lf 10994736874783114616866) (lf 927825091356901400) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 12322920481182758518798) (lf 7822347338732888768584) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129856700463) (lf 9002749779680795328532) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 95117487743109) (lf 107213926809644) (lf 1153035866567475262) (lf 95117487743109)) (node (lf 62125695688749) (lf 927828389891784734) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098997070630109380) (lf 1004399485335765034) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 991351) (lf 17181327410) (lf 991351) (lf 991351))) (node (node (lf 117108257235091) (lf 1008922875703066708) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505322675) (lf 7600959370658021179432) (lf 135802505322675) (lf 135802505322675)) (node (lf 2056347) (lf 7010510420318724866056) (lf 2056347) (lf 2056347)) (node (lf 141303419248833) (lf 9002803831672416895012) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 999903581552427150) (lf 8855256889685120040976) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 46734412161093) (lf 109963377180726) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 6567806579146423091212) (lf 16577781927) (lf 16577781927)) (node (lf 3375433) (lf 8707664936990316838954) (lf 3375433) (lf 3375433)))) (node (node (node (lf 7305658333200028598407) (lf 900827137522073616) (lf 1153025970157371442) (lf 7305658333200028598407)) (node (lf 59927477723179) (lf 7379562404179991855128) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843434573) (lf 8855446074954330406990) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913457) (lf 1044916484390223892) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 711647915559436422) (lf 123156241842222) (lf 1153051260938453072) (lf 711647915559436422)) (node (lf 62126769446929) (lf 7379562407478526738462) (lf 62126769446929) (lf 62126769446929)) (node (lf 1777815) (lf 1099000916571226162) (lf 1777815) (lf 1777815)) (node (lf 1693419988130267224) (lf 16375513148) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12282159251) (lf 7600743184681767469072) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184537) (lf 100067101294636) (lf 136902151184537) (lf 136902151184537)) (node (lf 140752589668568) (lf 1062950676256882696) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522833) (lf 1044925280483246116) (lf 3522833) (lf 3522833))) (node (node (lf 8412490009117514285188) (lf 900799095412162576) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503777927) (lf 109964048269376) (lf 15503777927) (lf 15503777927)) (node (lf 136904835915977) (lf 882782497342455820) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244369) (lf 7674728333653995716650) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 1062950678941237296) (lf 1204357)) (node (lf 57727112241189) (lf 711652307095502872) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 131955220676686) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 8560027918612425900046) (lf 7315742763) (lf 7315742763))) (node (node (lf 110512261243017) (lf 1116982327987077144) (lf 140753461772398) (lf 110512261243017)) (node (lf 130304007577765) (lf 8855392002071987912728) (lf 130304007577765) (lf 130304007577765)) (node (lf 132505178595529) (lf 14161313828) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057856689) (lf 104464745218086) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10035389090457605750792) (lf 14228676692) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 100067571941522) (lf 94569274638376) (lf 100067571941522) (lf 100067571941522)) (node (lf 5973286937) (lf 630578718649188360) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 17181802604) (lf 2056315) (lf 2056315))) (node (node (lf 828746454143238280) (lf 756683907336044560) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115691372703) (lf 9150512896649229615148) (lf 106115691372703) (lf 106115691372703)) (node (lf 7315726437) (lf 1153049057083326472) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 1153051257985663012) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 8560172052492199690288) (lf 2483134469)) (node (lf 128104984289445) (lf 9150341748868272947224) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928551661581) (lf 1008911876090331200) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148749317144620) (lf 97866467393556) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624270987) (lf 11274616867) (lf 140753058463804) (lf 13624270987)) (node (lf 61026184060943) (lf 6715389548831227346974) (lf 61026184060943) (lf 61026184060943)) (node (lf 1728707) (lf 2097375) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 104465416306736) (lf 16577880243) (lf 16577880243))) (node (node (lf 936845489248256136) (lf 109964249628744) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11437512784544503578646) (lf 109962437656616) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 679963) (lf 17180983304) (lf 679963) (lf 679963)) (node (lf 210014909087806) (lf 8560054952304818077732) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 10335977612) (lf 864770297587679248) (lf 10335977612) (lf 10335977612)) (node (lf 141300197744817) (lf 954868679756480558) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369543845) (lf 6272631652368769122316) (lf 15369543845) (lf 15369543845)) (node (lf 3195197) (lf 1153049059096592422) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1006706695) (lf 3539327) (lf 1062950679075455026) (lf 1006706695)) (node (lf 1053936882281627786) (lf 7379517368183718068248) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912858267791) (lf 8855392028460266979400) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192058063) (lf 7010555462912068419604) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1171471) (lf 13087637548) (lf 9003074061943710777406) (lf 1171471)) (node (lf 35737416622097) (lf 7379517371482252951582) (lf 35737416622097) (lf 35737416622097)) (node (lf 729159) (lf 950357389721616432) (lf 729159) (lf 729159)) (node (lf 16712130803) (lf 13960151120) (lf 16712130803) (lf 16712130803))) (node (node (lf 117108257235077) (lf 1117009268907638868) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 9150485872852442087464) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820749) (lf 7231889363602151653384) (lf 6241820749) (lf 6241820749)) (node (lf 3219847) (lf 7010564478907416199204) (lf 3219847) (lf 3219847))) (node (node (lf 352291) (lf 9664299024) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 123157516910646) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500755017) (lf 8707628891700623392780) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539273) (lf 855777391849996330) (lf 3539273) (lf 3539273)))) (node (node (node (lf 40134926016521) (lf 1116971880478433296) (lf 1153055656971763762) (lf 40134926016521)) (node (lf 59926672416805) (lf 8855301930079440338968) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523123217) (lf 950356287525617672) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722499121) (lf 1153025968144105492) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 927828394321764486) (lf 12214255651) (lf 1153052362060709992) (lf 927828394321764486)) (node (lf 91882494649641645356941328) (lf 8855301933377975222302) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1827015) (lf 129757338239036) (lf 1827015) (lf 1827015)) (node (lf 141303956299961) (lf 129755123646526) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 6715326495144419672198) (lf 6198817656675055681552) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1116998273120780440) (lf 9150404810258172526636) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1892581) (lf 1044909887320457224) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 140748494700580) (lf 3424537) (lf 3424537))) (node (node (lf 30239724216359) (lf 8855337954478412857360) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 123158187999296) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 1071933684510588940) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473749) (lf 8707800044979138199594) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 882802288551755824) (lf 1204359)) (node (lf 26940786647049) (lf 711652309108768792) (lf 26940786647049) (lf 26940786647049)) (node (lf 7969930299079227113608) (lf 136353669906516) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 7674638246268285353998) (lf 15906726091) (lf 15906726091))) (node (node (lf 7379454317793297612932) (lf 878301993499017246) (lf 1098982770468175932) (lf 7379454317793297612932)) (node (lf 1062946280693907620) (lf 9150666008041444212760) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132505178595473) (lf 14161412144) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419314385) (lf 96768432144426) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 114908697059469) (lf 16107724912) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094058533) (lf 864783491727212584) (lf 4094058533) (lf 4094058533)) (node (lf 16711885013) (lf 6493893499862860808200) (lf 16711885013) (lf 16711885013)) (node (lf 2056427) (lf 6494001601647080685604) (lf 2056427) (lf 2056427))) (node (node (lf 972878684850667656) (lf 9150341744470226436112) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12886466718) (lf 12214255662) (lf 12886466718) (lf 12886466718)) (node (lf 7315693605) (lf 639588116927201292) (lf 7315693605) (lf 7315693605)) (node (lf 3195179) (lf 792724797909237798) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 8781587024572645507120) (lf 9463472261)) (node (lf 101716705222793) (lf 774702703892070424) (lf 101716705222793) (lf 101716705222793)) (node (lf 100344827939109294114947084) (lf 8265069192104676802624) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177957) (lf 134150351650836) (lf 16175177957) (lf 16175177957))) (node (node (lf 42334217707533) (lf 900827139132686376) (lf 140753461166140) (lf 42334217707533)) (node (lf 61027123585067) (lf 7600833264370896437278) (lf 61027123585067) (lf 61027123585067)) (node (lf 64327135043605) (lf 116009483075620) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131093) (lf 130853695766576) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403094675) (lf 1080973874818842696) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669491) (lf 123156577386536) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765696388744587329562) (lf 738665109706276872) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 17249018081) (lf 1153014974101405732) (lf 17249018081) (lf 17249018081))) (node (node (lf 1288063580369010710) (lf 1080943082922688528) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 140750441922744) (lf 123151745384494) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927719) (lf 7010501415318493364236) (lf 7449927719) (lf 7449927719)) (node (lf 3473729) (lf 7010555475006696325162) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10134560903) (lf 774708755769425936) (lf 855781789896507442) (lf 10134560903)) (node (lf 26941055131685) (lf 105563317338136) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 1008919572671742028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131957436268750) (lf 9002812830075578630164) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 43433863667727) (lf 1080971124496269356) (lf 1153035866970128452) (lf 43433863667727)) (node (lf 26941055115281) (lf 105563719991326) (lf 26941055115281) (lf 26941055115281)) (node (lf 974919) (lf 950367285326413872) (lf 974919) (lf 974919)) (node (lf 16577781943) (lf 16376070260) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080579607) (lf 5829855753602429288464) (lf 2080579607) (lf 2080579607)) (node (lf 106115288719529) (lf 8265096200508301541416) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843297) (lf 792708305234821128) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 101166076100644) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 131951059927056) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 8855301946572114755638) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129453998121) (lf 7674638245168773726220) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457357) (lf 1062942977796046890) (lf 3457357) (lf 3457357)))) (node (node (node (lf 92918464454791) (lf 878288798956634136) (lf 17181376572) (lf 92918464454791)) (node (lf 33538124849165) (lf 8265042148516679974936) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750395977) (lf 122604942229516) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312604388730732592) (lf 97867541135396) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 26939175854093) (lf 864791194952532022) (lf 26939175854093) (lf 26939175854093)) (node (lf 106114751766673) (lf 9150485867354883948574) (lf 106114751766673) (lf 106114751766673)) (node (lf 1630359) (lf 1044957721847988286) (lf 1630359) (lf 1630359)) (node (lf 141303956283577) (lf 114362363281476) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10330573011789929414664) (lf 86871082516496) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 173727132655660) (lf 113261241024556) (lf 173727132655660) (lf 173727132655660)) (node (lf 1876131) (lf 7231979435594699227144) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 1153025969217847332) (lf 3359007) (lf 3359007))) (node (node (lf 100616656707719) (lf 1080943082922934288) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874249) (lf 113263120072776) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803273) (lf 8560226075896518934540) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490135) (lf 8781713122063677227050) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335435) (lf 3162479) (lf 1098975073886765104) (lf 1335435)) (node (lf 10920940892388331929608) (lf 756688303369289752) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8560262142083443753096) (lf 900825483691229248) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 1044913185855340558) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885787659) (lf 900827138461597726) (lf 1071964470836232252) (lf 2885787659)) (node (lf 26941189349415) (lf 7084306415907579953182) (lf 26941189349415) (lf 26941189349415)) (node (lf 132506252353681) (lf 1826876) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464107210014896) (lf 114360618450986) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 97316510998665) (lf 16644595832) (lf 97316510998665) (lf 97316510998665)) (node (lf 7852154917) (lf 1008898681950552104) (lf 7852154917) (lf 7852154917)) (node (lf 15101272217) (lf 96766150443016) (lf 15101272217) (lf 15101272217)) (node (lf 17248985325) (lf 8707610890496253411364) (lf 17248985325) (lf 17248985325))) (node (node (lf 1269907) (lf 7379472327789397770256) (lf 1269907) (lf 1269907)) (node (lf 35738356260913) (lf 622638) (lf 35738356260913) (lf 35738356260913)) (node (lf 16443580645) (lf 93467883945996) (lf 16443580645) (lf 16443580645)) (node (lf 3457327) (lf 140749837746214) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 1153049059767681072) (lf 10000375941)) (node (lf 8560118009301034123428) (lf 10200924184) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 61028197556295) (lf 9150666030031676768320) (lf 61028197556295) (lf 61028197556295)) (node (lf 1080994218402152620) (lf 828752501322055700) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9731940491) (lf 1008898686447255592) (lf 1153029269497610302) (lf 9731940491)) (node (lf 1450033) (lf 10603577374) (lf 1450033) (lf 1450033)) (node (lf 102762974708232082422267924) (lf 1099000915631702052) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712114389) (lf 11945869362) (lf 16712114389) (lf 16712114389))) (node (node (lf 1220629) (lf 131954482479180) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 864783492532666408) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056403) (lf 8707601867903835865096) (lf 2056403) (lf 2056403)) (node (lf 17248821441) (lf 7231916400593078714404) (lf 17248821441) (lf 17248821441))) (node (node (lf 105014032031887) (lf 7379517363785671557136) (lf 105014032031887) (lf 105014032031887)) (node (lf 1614019) (lf 1117005965339246638) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 9002749775282748817420) (lf 15638257831) (lf 15638257831)) (node (lf 3178821) (lf 8707655929791062081578) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208351879) (lf 10939924496) (lf 140749434224690) (lf 11208351879)) (node (lf 33538124898341) (lf 116558433779736) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092016033906830) (lf 1117015860944044108) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 1062950677062189076) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113809185431687) (lf 1597486) (lf 8781695128555888640080) (lf 113809185431687)) (node (lf 62125695672337) (lf 116558836432926) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777875) (lf 1071979318672736304) (lf 1777875) (lf 1777875)) (node (lf 1693419988264583272) (lf 13959299132) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10671562903) (lf 83572547584016) (lf 10671562903) (lf 10671562903)) (node (lf 136901614297257) (lf 819749693805674540) (lf 136901614297257) (lf 136901614297257)) (node (lf 193520556802128) (lf 8707655911099364409352) (lf 193520556802128) (lf 193520556802128)) (node (lf 3244301) (lf 1098979475154960420) (lf 3244301) (lf 3244301))) (node (node (lf 95119098552453) (lf 7600923328666862616592) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503794375) (lf 1116992771199696950) (lf 15503794375) (lf 15503794375)) (node (lf 108807751456828358694338600) (lf 801717703512834060) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408207) (lf 8560145027595900534826) (lf 3408207) (lf 3408207)))) (node (node (node (lf 110512261111943) (lf 13087473688) (lf 140750643200068) (lf 110512261111943)) (node (lf 90673421238059478307602444) (lf 1008889885857775640) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53331750395921) (lf 14966439950) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192107185) (lf 114360215797796) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 44533509398543) (lf 13087801408) (lf 44533509398543) (lf 44533509398543)) (node (lf 132504104607913) (lf 1116979577060163614) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510288981) (lf 1062977069569114216) (lf 6510288981) (lf 6510288981)) (node (lf 141303956054201) (lf 127557308317776) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1261056275853246472) (lf 7600770206279531741200) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 4362592311) (lf 136350985551916) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 1153025967338799112) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 8560226089090658467876) (lf 3490079) (lf 3490079))) (node (node (lf 819747502366670982) (lf 8855364976076177129488) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99135754527527676485861384) (lf 136352864600136) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150666052579048063176) (lf 1153051256375050252) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375457) (lf 828760199782613040) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 101166881407024) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 9150666003643397701648) (lf 1384489) (lf 1384489)) (node (lf 128107132035269) (lf 16643981388) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052578913616040) (lf 17181032462) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 92919001391241) (lf 1008895936929988632) (lf 1062977067757174888) (lf 92919001391241)) (node (lf 130303739125925) (lf 8855364980474223640600) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192721) (lf 950349691261059092) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507191877809) (lf 93469628776486) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10035389073414974177288) (lf 13825761358) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1080961228892078224) (lf 8855446048566051340318) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8120967257) (lf 76974940848136) (lf 8120967257) (lf 8120967257)) (node (lf 9187586568371679461560) (lf 130857453863016) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 119307280490633) (lf 92368640737296) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309039) (lf 1116987273641558060) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 8707800026287440527368) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 1153049058962374692) (lf 3326245) (lf 3326245)))) (node (node (node (lf 872488965) (lf 3457393) (lf 8781505959779352690736) (lf 872488965)) (node (lf 128104447402121) (lf 7822176175558769311768) (lf 128104447402121) (lf 128104447402121)) (node (lf 1053955576127045770) (lf 9150485886046581620800) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129722712141) (lf 8781587005880947834894) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13624254603) (lf 1080971123556745246) (lf 140751447654460) (lf 13624254603)) (node (lf 26941189316623) (lf 8855193846986918133790) (lf 26941189316623) (lf 26941189316623)) (node (lf 1080987069898621072) (lf 15839518828) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7986913395) (lf 97868346441776) (lf 7986913395) (lf 7986913395))) (node (node (lf 936828446616682632) (lf 1008913531800387648) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7852040213) (lf 7822239234749645635624) (lf 7852040213) (lf 7852040213)) (node (lf 1007709) (lf 114358336749576) (lf 1007709) (lf 1007709)) (node (lf 17181868268) (lf 7010528450110397169700) (lf 17181868268) (lf 17181868268))) (node (node (lf 10335977612) (lf 9150359758868735950864) (lf 10335977612) (lf 10335977612)) (node (lf 175926223011888) (lf 16643981358) (lf 175926223011888) (lf 175926223011888)) (node (lf 15906676901) (lf 127552744914956) (lf 15906676901) (lf 15906676901)) (node (lf 3424567) (lf 140748628918310) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 1153052358302613552) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 954846689523777560) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12322920480632667160590) (lf 8265069196502723313736) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449731119) (lf 1153011674492731412) (lf 7449731119) (lf 7449731119))) (node (node (lf 11611021453) (lf 819749701120606252) (lf 8707908142365311565886) (lf 11611021453)) (node (lf 35737416622121) (lf 1008893184392413214) (lf 35737416622121) (lf 35737416622121)) (node (lf 972894631594852500) (lf 1004407181917274154) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147447) (lf 1507388) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408787) (lf 1008922877850550356) (lf 14295408787) (lf 14295408787)) (node (lf 135801968418983) (lf 7822320299542938452008) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126021966727823514) (lf 8560036922513145774088) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 1157561459784024256) (lf 1153018272636338212) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 8191210140077751713934) (lf 9150404794865009737744) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 12214435894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 828755799320117260) (lf 15503777959) (lf 15503777959)) (node (lf 3408201) (lf 8781451913285289263146) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1122313) (lf 107212048007184) (lf 1153029268692303922) (lf 1122313)) (node (lf 59926403964941) (lf 864774696439644184) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523155985) (lf 9150593980134220103758) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856716849) (lf 1098959680723976212) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7600770206283894702214) (lf 123158389325870) (lf 1153052360450097232) (lf 7600770206283894702214)) (node (lf 91880723694654925561987088) (lf 864777994974527518) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728711) (lf 17181696184) (lf 1728711) (lf 1728711)) (node (lf 141303956300021) (lf 2097212) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10671546503) (lf 8264825971336519286800) (lf 10671546503) (lf 10671546503)) (node (lf 136901614182553) (lf 819749695282135084) (lf 136901614182553) (lf 136901614182553)) (node (lf 140752589668560) (lf 140749837500424) (lf 140752589668560) (lf 140752589668560)) (node (lf 3178773) (lf 1062939679261163556) (lf 3178773) (lf 3178773))) (node (node (lf 1026913085091496068) (lf 7600959357463881646096) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1646665) (lf 12885524544) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 936825693676208140) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375445) (lf 8560172049193664806954) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 1071957878195994672) (lf 1335429)) (node (lf 26940786663433) (lf 86871619387416) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668971721) (lf 136353267253326) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960491) (lf 747675607495917582) (lf 7449960491) (lf 7449960491))) (node (node (lf 6198790635083801870468) (lf 1116999920173121560) (lf 140753864425588) (lf 6198790635083801870468)) (node (lf 130304007577741) (lf 9150539907251877609496) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858284177) (lf 14966620196) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419347153) (lf 129753513033766) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10035389090457605734408) (lf 15033720928) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133053122240674) (lf 9150359772062875484200) (lf 133053122240674) (lf 133053122240674)) (node (lf 8120901657) (lf 7674476113383164837896) (lf 8120901657) (lf 8120901657)) (node (lf 1007731) (lf 17181818990) (lf 1007731) (lf 1007731))) (node (node (lf 972861642219094152) (lf 7822176171160722800656) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105565935550622) (lf 8855392013067104190508) (lf 105565935550622) (lf 105565935550622)) (node (lf 7047258181) (lf 1153052355618258952) (lf 7047258181) (lf 7047258181)) (node (lf 3326247) (lf 1153055656032239652) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 8707746005082144538672) (lf 4630618117)) (node (lf 101716168319113) (lf 774702701878804504) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114947140) (lf 1080969471202000960) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 12349243412) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476885643) (lf 11274838056) (lf 1071986461069115452) (lf 11476885643)) (node (lf 34637770743847) (lf 94568603549726) (lf 34637770743847) (lf 34637770743847)) (node (lf 1990867) (lf 950356289404665892) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 114361021104176) (lf 16846315699) (lf 16846315699))) (node (node (lf 936845489248239752) (lf 927851487487967304) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11437512784544503480342) (lf 11274911784) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1007691) (lf 6125057697579801018376) (lf 1007691) (lf 1007691)) (node (lf 210014640652350) (lf 8707628904894762926116) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1212556) (lf 900799095143514128) (lf 1212556) (lf 1212556)) (node (lf 141300197695665) (lf 1080969471201902638) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 6493992581253686394892) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 9003074048749571244070) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 734173610343907344) (lf 1071957878330212402) (lf 2617319431)) (node (lf 1053936882281627786) (lf 819738700165857304) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405666967695) (lf 9150539933640156676168) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080995317913796814) (lf 828760197903564820) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 25840603766799) (lf 927848737165393964) (lf 9003083069142965534782) (lf 25840603766799)) (node (lf 62126769446959) (lf 819741998700740638) (lf 62126769446959) (lf 62126769446959)) (node (lf 974937) (lf 116010288382000) (lf 974937) (lf 974937)) (node (lf 16712130791) (lf 15570763880) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408773) (lf 1080987068958376032) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 1008898681950797864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843423) (lf 7674611221371986198536) (lf 1843423) (lf 1843423)) (node (lf 3252619) (lf 8707664933691781955620) (lf 3252619) (lf 3252619))) (node (node (lf 1351843) (lf 113259361976336) (lf 1351843) (lf 1351843)) (node (lf 1026937276696404162) (lf 131953610063926) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66527500738633) (lf 1153014972490792972) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375437) (lf 882798990016872490) (lf 3375437) (lf 3375437)))) (node (node (node (lf 40134926082057) (lf 1116982327450206224) (lf 129754720993340) (lf 40134926082057)) (node (lf 33538393350157) (lf 900803493458673688) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192783) (lf 1004399483054063624) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 91270471270436) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 927828394254614662) (lf 12215148598) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 106114751766697) (lf 9150449838557864919070) (lf 106114751766697) (lf 106114751766697)) (node (lf 2023647) (lf 134155384815676) (lf 2023647) (lf 2023647)) (node (lf 136905775456441) (lf 130854635290686) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1253401) (lf 6346391609265000529936) (lf 1253401) (lf 1253401)) (node (lf 1116994424628641944) (lf 105564659515436) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1925349) (lf 1062924286098374664) (lf 1925349) (lf 1925349)) (node (lf 3473689) (lf 8560145024297365651492) (lf 3473689) (lf 3473689))) (node (node (lf 88858040197222780681601030) (lf 9150485859658302554128) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874309) (lf 131954281152576) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899593) (lf 1098955282677465100) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539285) (lf 1153035865225297962) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335431) (lf 3178861) (lf 936845484885508144) (lf 1335431)) (node (lf 57727649128485) (lf 7600770210677578252312) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560226109437932765320) (lf 131956428636256) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 1071957875914293262) (lf 15906726059) (lf 15906726059))) (node (node (lf 7379454317793767399558) (lf 10940039198) (lf 140750239547452) (lf 7379454317793767399558)) (node (lf 1062946280693907596) (lf 756691601904173086) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132506252353737) (lf 14966718512) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419314353) (lf 12349423658) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 97316511015049) (lf 16643981347) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094058517) (lf 900812289283047464) (lf 4094058517) (lf 4094058517)) (node (lf 14564368537) (lf 639585917903945736) (lf 14564368537) (lf 14564368537)) (node (lf 17249034485) (lf 747687702123823140) (lf 17249034485) (lf 17249034485))) (node (node (lf 972878684850651272) (lf 774698303832293392) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105565935550622) (lf 1116992771199516718) (lf 105565935550622) (lf 105565935550622)) (node (lf 7852564549) (lf 7674485122781442850828) (lf 7852564549) (lf 7852564549)) (node (lf 3326251) (lf 8560081975002093977638) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000343173) (lf 3473785) (lf 1153035865627951152) (lf 10000343173)) (node (lf 128105521225897) (lf 7600833261072361553944) (lf 128105521225897) (lf 128105521225897)) (node (lf 100344827939109294114897932) (lf 8855365002464456196160) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823917) (lf 17181081620) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887652990688889487364) (lf 92369916100648) (lf 140753863868476) (lf 9887652990688889487364)) (node (lf 61026049810447) (lf 8264916051025648255006) (lf 61026049810447) (lf 61026049810447)) (node (lf 102762974726248130400632900) (lf 122606552842276) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712114419) (lf 134152230699056) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013707411) (lf 1117002671837872200) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 131952670539816) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827019) (lf 7010501413119470108680) (lf 1827019) (lf 1827019)) (node (lf 17249018049) (lf 6567833613938326896676) (lf 17249018049) (lf 17249018049))) (node (node (lf 1288063580369010702) (lf 1116971880478523408) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 140750441922736) (lf 131948912148526) (lf 140750441922736) (lf 140750441922736)) (node (lf 16040927463) (lf 7674584201973245181964) (lf 16040927463) (lf 16040927463)) (node (lf 3506497) (lf 7231916403891613597738) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208302727) (lf 107212047761424) (lf 882803388063383602) (lf 11208302727)) (node (lf 33538393350187) (lf 109961363914776) (lf 33538393350187) (lf 33538393350187)) (node (lf 8191291231262545068174) (lf 1080977167783411788) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131957436235982) (lf 1153019371074240532) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 87420906365067) (lf 1116987276527599660) (lf 8707908145663846449220) (lf 87420906365067)) (node (lf 62125695672361) (lf 109961766567966) (lf 62125695672361) (lf 62125695672361)) (node (lf 581655) (lf 1004410480854859824) (lf 581655) (lf 581655)) (node (lf 1117028513516142774) (lf 2097336) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 3691192343) (lf 6346364587667236257808) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719513) (lf 8855392010868080934952) (lf 106115288719513) (lf 106115288719513)) (node (lf 1585320401323098192) (lf 7231916385199915925512) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293449) (lf 936849888569327652) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 136349106503696) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 8855337975369133785142) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500509225) (lf 8707655913298387664908) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490125) (lf 1071950177185005610) (lf 3490125) (lf 3490125)))) (node (node (node (lf 110510650499207) (lf 89620398587928) (lf 1044939579503476798) (lf 110510650499207)) (node (lf 59927477723173) (lf 8855337958876459368472) (lf 59927477723173) (lf 59927477723173)) (node (lf 62127843418185) (lf 950363984375562252) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107241) (lf 12349374500) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44531361898509) (lf 878307492667850806) (lf 44531361898509) (lf 44531361898509)) (node (lf 132504104607917) (lf 927828389892030494) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023575) (lf 1062965523287736382) (lf 2023575) (lf 2023575)) (node (lf 136905641238713) (lf 127556503011396) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1261056275853262868) (lf 7084261372214724771856) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1564735) (lf 116559775957036) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 8560145008904202862600) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 7674728330355460833316) (lf 3408159) (lf 3408159))) (node (node (lf 127005875314855) (lf 1116971880478769168) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485877828) (lf 116561655005256) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803241) (lf 8707800028486463782924) (lf 136905372803241) (lf 136905372803241)) (node (lf 3539287) (lf 9003074050948594499626) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1597579) (lf 3211631) (lf 140749300006960) (lf 1597579)) (node (lf 97318121824421) (lf 92369177608216) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302231115) (lf 7600959383852160712768) (lf 5302231115) (lf 5302231115)) (node (lf 16846250155) (lf 1062927584633257998) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885804043) (lf 107212987531294) (lf 140750642249788) (lf 2885804043)) (node (lf 34637904994347) (lf 7379454321087469649950) (lf 34637904994347) (lf 34637904994347)) (node (lf 1080987069898670280) (lf 14161526846) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8892402629997261095088) (lf 127554758180906) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 114908697043081) (lf 900827140743299136) (lf 114908697043081) (lf 114908697043081)) (node (lf 7852154901) (lf 1080956277062221864) (lf 7852154901) (lf 7852154901)) (node (lf 16711885001) (lf 12349145096) (lf 16711885001) (lf 16711885001)) (node (lf 140754267570412) (lf 1153012775078117412) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 1269899) (lf 774698305845559312) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702576) (lf 13825065006) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241477) (lf 96766418878476) (lf 15638241477) (lf 15638241477)) (node (lf 3178801) (lf 882796790993616934) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 8781713125362212110384) (lf 11074117765)) (node (lf 8560081976655523119240) (lf 864774695634190360) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12322920481182758551622) (lf 927851479636213832) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1957999) (lf 738671706776043540) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743115) (lf 1008913530189774888) (lf 8560226103384309628990) (lf 95117487743115)) (node (lf 26941189365801) (lf 864777994169073694) (lf 26941189365801) (lf 26941189365801)) (node (lf 134704738771141) (lf 1004396186532397094) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443547861) (lf 104465550524466) (lf 16443547861) (lf 16443547861))) (node (node (lf 5704458261) (lf 136352529055820) (lf 5704458261) (lf 5704458261)) (node (lf 135802102669479) (lf 8855301938875533361192) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728667) (lf 1153011673687425032) (lf 1728667) (lf 1728667)) (node (lf 141303956250849) (lf 7674638258362913259556) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 999886538786652302) (lf 819734302119346192) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630403) (lf 1080980466318344238) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 1153011673955860492) (lf 16577847527) (lf 16577847527)) (node (lf 3195205) (lf 9002803834970951778346) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355835527) (lf 13087408144) (lf 8707718984583891894322) (lf 13355835527)) (node (lf 24741897609229) (lf 123155503644696) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1117024657037197388) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 1098979474081218580) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 113810124972175) (lf 107215269134382) (lf 9003056057440805912656) (lf 113810124972175)) (node (lf 35737416572945) (lf 123155906297886) (lf 35737416572945) (lf 35737416572945)) (node (lf 1827033) (lf 1098994319367241776) (lf 1827033) (lf 1827033)) (node (lf 1693419988264583256) (lf 15570108476) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10268893319) (lf 7084234350616960499728) (lf 10268893319) (lf 10268893319)) (node (lf 136901614297241) (lf 11543101484) (lf 136901614297241) (lf 136901614297241)) (node (lf 193520556769360) (lf 1153018270757289992) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375377) (lf 140749837729828) (lf 3375377) (lf 3375377))) (node (node (lf 125905692598437) (lf 7822284257551779889168) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512007) (lf 7822347328837284118582) (lf 13490512007) (lf 13490512007)) (node (lf 136905372803303) (lf 882806691430170636) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440975) (lf 8707718980185845383210) (lf 3440975) (lf 3440975)))) (node (node (node (lf 84122371432581) (lf 878307490654584856) (lf 1044949475108126800) (lf 84122371432581)) (node (lf 97318390292645) (lf 1080947480969445400) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843418129) (lf 1004396184921784334) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074449) (lf 127554355527716) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 26939175837705) (lf 13423108168) (lf 26939175837705) (lf 26939175837705)) (node (lf 132503030800529) (lf 8855364983772758523934) (lf 132503030800529) (lf 132503030800529)) (node (lf 5973385289) (lf 1071984268823871592) (lf 5973385289) (lf 5973385289)) (node (lf 136904835801273) (lf 129756331606096) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 84122774184073) (lf 8264852992934283558928) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356146207) (lf 8855337969871575646252) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990891) (lf 7674728314962298044424) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 8707800041680603316260) (lf 3522847) (lf 3522847))) (node (node (lf 1035927981128999074) (lf 9150512881256066826256) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 114912455614661) (lf 13825065036) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150666052579048063144) (lf 96766553096206) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408225) (lf 801737494722134064) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 1106053) (lf 3539297) (lf 936849889374634032) (lf 1106053)) (node (lf 26940786663461) (lf 6198817661073102192664) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 116562057658446) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 6493992582353198022670) (lf 1925227) (lf 1925227))) (node (node (lf 110511187435657) (lf 1008913529116033048) (lf 140753059119208) (lf 110511187435657)) (node (lf 130303739125901) (lf 9150512885654113337368) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553901283135817486237712) (lf 950357387842568212) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419347177) (lf 12349390886) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 82209907429028706310520840) (lf 13826023502) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1080969475564863632) (lf 9150593953745941037086) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 6510288921) (lf 6493884492663606050824) (lf 6510288921) (lf 6510288921)) (node (lf 9445854497302006923448) (lf 17181769832) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 119309428007061) (lf 7084306408210998558736) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309023) (lf 8265069181109560524844) (lf 4228309023) (lf 4228309023)) (node (lf 1597603) (lf 1153035862943596552) (lf 1597603) (lf 1597603)) (node (lf 3162407) (lf 8781713118765142343716) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 9002866888664269963312) (lf 2483101701)) (node (lf 101716705222821) (lf 8264898033328603856920) (lf 101716705222821) (lf 101716705222821)) (node (lf 59928820162629) (lf 927847081589702720) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722662989) (lf 1153035863346249742) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10403045515) (lf 107213658374184) (lf 1062977062656868412) (lf 10403045515)) (node (lf 61026184060967) (lf 9150341752166807830558) (lf 61026184060967) (lf 61026184060967)) (node (lf 696403) (lf 15973736558) (lf 696403) (lf 696403)) (node (lf 16577896691) (lf 12349472816) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674638247921714299016) (lf 1080971125838446656) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1499191) (lf 8264961092519480180776) (lf 1499191) (lf 1499191)) (node (lf 761883) (lf 127552476479496) (lf 761883) (lf 761883)) (node (lf 210014909153390) (lf 7231889378995314442276) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 1261716) (lf 819734300642885648) (lf 1261716) (lf 1261716)) (node (lf 106115691389105) (lf 105558217064494) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443547845) (lf 129751768203276) (lf 16443547845) (lf 16443547845)) (node (lf 3506487) (lf 8560145025396877279270) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7231862348606289805445) (lf 3473791) (lf 101167015624754) (lf 7231862348606289805445)) (node (lf 94569476931722) (lf 1080947480969199640) (lf 94569476931722) (lf 94569476931722)) (node (lf 131405666967755) (lf 8855365006862502707272) (lf 131405666967755) (lf 131405666967755)) (node (lf 110620845065368920025317422) (lf 828759098391920660) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11610988677) (lf 878301994438541356) (lf 8781695118660283990078) (lf 11610988677)) (node (lf 26941189333009) (lf 1080950779504082974) (lf 26941189333009) (lf 26941189333009)) (node (lf 1098997070630109332) (lf 1004417077522071594) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 974951) (lf 12752191550) (lf 974951) (lf 974951))) (node (node (lf 10268876933) (lf 1080980469741125716) (lf 10268876933) (lf 10268876933)) (node (lf 135802505322663) (lf 8265042157312772997160) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321749) (lf 6494019600652427411464) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 828760198977306660) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 105562780467216) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 113261912113206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 765688906493804556) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424585) (lf 1044936280029069354) (lf 3424585) (lf 3424585)))) (node (node (node (lf 22541666230281) (lf 1008913528579162128) (lf 1153049059901898802) (lf 22541666230281)) (node (lf 33538393350181) (lf 7600923333064909127704) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750412361) (lf 9150666037728258162766) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695761) (lf 140747420958740) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 927820697673220230) (lf 131954482479150) (lf 8781713156148537688168) (lf 927820697673220230)) (node (lf 91882494582086001678942224) (lf 7600923336363444011038) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 2023635) (lf 122609505796156) (lf 2023635) (lf 2023635)) (node (lf 136905775554745) (lf 107764890763326) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282224791) (lf 8855121781696298680336) (lf 12282224791) (lf 12282224791)) (node (lf 864792845495894168) (lf 7600878308063751618604) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1153045214564909264) (lf 882780298319200264) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375385) (lf 1071946878650122276) (lf 3375385) (lf 3375385))) (node (node (lf 1026915284114751620) (lf 7822320286348798918672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 113262583201856) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608430249) (lf 1044912086343712780) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391829) (lf 8707746001783609655338) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 140749837828144) (lf 1597573)) (node (lf 57727649128487) (lf 7084261376612771282968) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035209) (lf 123159530176596) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 765690006005432334) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379382255801213173892) (lf 878294296917508126) (lf 1062953972912341052) (lf 7379382255801213173892)) (node (lf 130303739076749) (lf 8855446045267516456984) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353743) (lf 14161362986) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419347121) (lf 130853024677926) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 79724190736521) (lf 15033983072) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089971177395601554) (lf 819747494782418984) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 15101272277) (lf 1152998479547695112) (lf 15101272277) (lf 15101272277)) (node (lf 1007723) (lf 17181868148) (lf 1007723) (lf 1007723))) (node (node (lf 972878684850667668) (lf 8264898028930557345808) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12886466742) (lf 9150539918246993887276) (lf 12886466742) (lf 12886466742)) (node (lf 7047258149) (lf 78074720927756) (lf 7047258149) (lf 7047258149)) (node (lf 3424553) (lf 6494019617145101828134) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 8560226095687728234544) (lf 4630683653)) (node (lf 128105521160357) (lf 94568200896536) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344237589254090412032012) (lf 1116998268757835840) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175177963) (lf 9932603412) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624500363) (lf 878307491728326696) (lf 1099008059235991612) (lf 13624500363)) (node (lf 25841409253391) (lf 7379472335485979164702) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728659) (lf 950357388916310052) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 127555160834096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 954873085252239432) (lf 1204243) (lf 1204243)) (node (lf 105015777091763) (lf 113260972589096) (lf 105015777091763) (lf 105015777091763)) (node (lf 614427) (lf 6272631650169745866760) (lf 614427) (lf 614427)) (node (lf 1720442135784570942) (lf 8781415881189735350308) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 1302559) (lf 79169937850384) (lf 1302559) (lf 1302559)) (node (lf 106115624272048) (lf 927851479636181038) (lf 106115624272048) (lf 106115624272048)) (node (lf 7449944167) (lf 6567779557548658819084) (lf 7449944167) (lf 7449944167)) (node (lf 3375425) (lf 6567833617236861780010) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617368583) (lf 878288798419763216) (lf 1098979476094484530) (lf 2617368583)) (node (lf 128654337392778) (lf 7822239225953552613400) (lf 128654337392778) (lf 128654337392778)) (node (lf 113813078204559) (lf 8855446071655795523656) (lf 113813078204559) (lf 113813078204559)) (node (lf 131957436268774) (lf 801722101559345172) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 43432789811215) (lf 1008900885470511148) (lf 1153052359242137662) (lf 43432789811215)) (node (lf 62125695688721) (lf 8264961087021922041886) (lf 62125695688721) (lf 62125695688721)) (node (lf 729111) (lf 950363986791481392) (lf 729111) (lf 729111)) (node (lf 16712130743) (lf 15839199340) (lf 16712130743) (lf 16712130743))) (node (node (lf 954846693886673028) (lf 1117015863829921888) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076626847213796245654) (lf 1080956277062467624) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827023) (lf 8560054936911655288840) (lf 1827023) (lf 1827023)) (node (lf 3547567) (lf 9002812838871671652388) (lf 3547567) (lf 3547567))) (node (node (lf 1368227) (lf 116557896908816) (lf 1368227) (lf 1368227)) (node (lf 954873085387358340) (lf 136351656640566) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66528037642313) (lf 792710504258076684) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391821) (lf 936842186350624810) (lf 3391821) (lf 3391821)))) (node (node (node (lf 79791760605864921497911300) (lf 1116971880478695440) (lf 130854232637500) (lf 79791760605864921497911300)) (node (lf 59927477755949) (lf 7600959361861928157208) (lf 59927477755949) (lf 59927477755949)) (node (lf 53331750412305) (lf 1004407179635572744) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510795824) (lf 93469494558756) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1187857) (lf 12214362166) (lf 1187857) (lf 1187857)) (node (lf 97318390276241) (lf 8265042151815214858270) (lf 97318390276241) (lf 97318390276241)) (node (lf 1826967) (lf 1004417078864248894) (lf 1826967) (lf 1826967)) (node (lf 141303956283625) (lf 134153170223166) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13745439023113) (lf 711647909048991760) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116998273120665752) (lf 109962706092076) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1990885) (lf 1071931485487333384) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 8707718976887310499876) (lf 3490073) (lf 3490073))) (node (node (lf 88859811084653856798556166) (lf 927820693310636048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 136352327729216) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899561) (lf 140746884087820) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359063) (lf 8707908131370195288106) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597575) (lf 3195245) (lf 1044931877553012784) (lf 1597575)) (node (lf 57727112224777) (lf 7822131139562495524888) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 136354475212896) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 882783596854083598) (lf 16846282987) (lf 16846282987))) (node (node (lf 7379454317793767399556) (lf 13087522846) (lf 936856480001851452) (lf 7379454317793767399556)) (node (lf 1062944631225090188) (lf 6715371534432717832222) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085524113) (lf 1827000) (lf 123709085524113) (lf 123709085524113)) (node (lf 132506789224625) (lf 11408998442) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 114908697059465) (lf 16644333688) (lf 114908697059465) (lf 114908697059465)) (node (lf 7852236851) (lf 92364077383720) (lf 7852236851) (lf 7852236851)) (node (lf 15101272265) (lf 1152999579059339272) (lf 15101272265) (lf 15101272265)) (node (lf 17249034477) (lf 7010510435711887654948) (lf 17249034477) (lf 17249034477))) (node (node (lf 1269787) (lf 6715389541134645952528) (lf 1269787) (lf 1269787)) (node (lf 12819284126) (lf 12885426222) (lf 12819284126) (lf 12819284126)) (node (lf 6778560549) (lf 6051198665889813790732) (lf 6778560549) (lf 6778560549)) (node (lf 3391789) (lf 1153018272770555942) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074084997) (lf 3506553) (lf 8707908134668730171440) (lf 11074084997)) (node (lf 128104984289417) (lf 8855211858086892765208) (lf 128104984289417) (lf 128104984289417)) (node (lf 1695823) (lf 8855392024062220468288) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 6493992585651732906004) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000834017446539126980612) (lf 107213658619944) (lf 7674728344649111994430) (lf 81000834017446539126980612)) (node (lf 61026049777679) (lf 8855211861385427648542) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762089264516544363790356) (lf 1004417077119418404) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662549) (lf 17181311024) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013723795) (lf 113262784528460) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 136350717116456) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056415) (lf 7231862342004387381256) (lf 2056415) (lf 2056415)) (node (lf 17248952545) (lf 792723698397610020) (lf 17248952545) (lf 17248952545))) (node (node (lf 1288063580368977934) (lf 100065222246416) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 140750441873584) (lf 136347495530542) (lf 140750441873584) (lf 140750441873584)) (node (lf 16577798375) (lf 8560027917512914272268) (lf 16577798375) (lf 16577798375)) (node (lf 3522881) (lf 7674638261661448142890) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355786375) (lf 819744752043212816) (lf 1044932977064640562) (lf 13355786375)) (node (lf 26941055131661) (lf 10201169944) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297806) (lf 1117005965339246668) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131407344877774) (lf 101165002358804) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 113809185431691) (lf 1116999921515298860) (lf 1153049061109858372) (lf 113809185431691)) (node (lf 35737416605713) (lf 10603823134) (lf 35737416605713) (lf 35737416605713)) (node (lf 974871) (lf 1062965522348212272) (lf 974871) (lf 974871)) (node (lf 2039929) (lf 12751192124) (lf 2039929) (lf 2039929))) (node (node (lf 3691241495) (lf 684626311284719632) (lf 3691241495) (lf 3691241495)) (node (lf 136902151184567) (lf 9150539916047970631720) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401323098192) (lf 7674638242969750470664) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326217) (lf 1062950678135930916) (lf 3326217) (lf 3326217))) (node (node (lf 3020234789) (lf 7379562399781945344016) (lf 3020234789) (lf 3020234789)) (node (lf 5302198343) (lf 1008906378532192310) (lf 5302198343) (lf 5302198343)) (node (lf 108807751488355205487820840) (lf 9002803818478277361676) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3539277) (lf 1098971775351881770) (lf 3539277) (lf 3539277)))) (node (node (node (lf 92919001325703) (lf 819744752580083736) (lf 140750240546878) (lf 92919001325703)) (node (lf 59926403915789) (lf 9150485864056349065240) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388905489) (lf 1004407179904008204) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419363565) (lf 11006345252) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 26939175854089) (lf 900819991971561526) (lf 26939175854089) (lf 26939175854089)) (node (lf 132503030833297) (lf 1008893184392658974) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002143725928598) (lf 1071972722542493758) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641107641) (lf 130855037943876) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10330573011789929414664) (lf 7379409277394614468624) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356211759) (lf 123156845821996) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990887) (lf 8707718961494147710984) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 8560172045895129923620) (lf 3440927) (lf 3440927))) (node (node (lf 127004935774343) (lf 7822347307946563190800) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135164195684672269221896) (lf 123158724870216) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789159081) (lf 8707908114877520871436) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391835) (lf 1153051258388316202) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335443) (lf 3342703) (lf 7674701315354766327856) (lf 1335443)) (node (lf 101716168335525) (lf 7084306412609045069848) (lf 101716168335525) (lf 101716168335525)) (node (lf 15772278987) (lf 7822320312737077985344) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 1071934784022216718) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 954870333990141982) (lf 1044949469739221052) (lf 9597722763)) (node (lf 26941189349391) (lf 756691603917439006) (lf 26941189349391) (lf 26941189349391)) (node (lf 1008921229322158224) (lf 14966833214) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9445818464107209818288) (lf 129753781469226) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 114910844559501) (lf 105564055633984) (lf 114910844559501) (lf 114910844559501)) (node (lf 4093943829) (lf 1116985074618056744) (lf 4093943829) (lf 4093943829)) (node (lf 14564270233) (lf 9127297032) (lf 14564270233) (lf 14564270233)) (node (lf 17181917428) (lf 6494019616045590200356) (lf 17181917428) (lf 17181917428))) (node (node (lf 10671579283) (lf 7600833256674315042832) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028284) (lf 14227767342) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241445) (lf 12349177868) (lf 15638241445) (lf 15638241445)) (node (lf 3211569) (lf 936839987327369254) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 9003074054247129382960) (lf 13221601413)) (node (lf 8560118009301034123400) (lf 900803493190025240) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12322785372643846045710) (lf 1008916274136842312) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7584211023) (lf 7010501419716539875348) (lf 7584211023) (lf 7584211023))) (node (node (lf 11610988683) (lf 1080956280485314600) (lf 8707800055974254477374) (lf 11610988683)) (node (lf 35737416622125) (lf 900806791724908574) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704738771093) (lf 950356289538883622) (lf 134704738771093) (lf 134704738771093)) (node (lf 1117027414004498644) (lf 129754318340146) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10182981044251920580612) (lf 1008919579315667022) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015642841255) (lf 9150449844055423057960) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056395) (lf 6494001586253917896712) (lf 2056395) (lf 2056395)) (node (lf 141303956250817) (lf 8560081973902582349860) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 999903581552459926) (lf 7822239221555506102288) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663171) (lf 1117024657037197358) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 747674507984289804) (lf 16040911047) (lf 16040911047)) (node (lf 3227973) (lf 1153018273038991402) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208417415) (lf 878307490117713936) (lf 8781505960878864318514) (lf 11208417415)) (node (lf 59926403964965) (lf 131951596797976) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523156041) (lf 8855392031758801862734) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946225) (lf 140749837598740) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 113810124955787) (lf 109964249595950) (lf 1153049061915164752) (lf 113810124955787)) (node (lf 62126769446953) (lf 131951999451166) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777863) (lf 116010422599730) (lf 1777863) (lf 1777863)) (node (lf 13872496543863466164312) (lf 15838576700) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282175639) (lf 7379382255796850196496) (lf 12282175639) (lf 12282175639)) (node (lf 106115288604825) (lf 927836086473179180) (lf 106115288604825) (lf 106115288604825)) (node (lf 1153045214564909264) (lf 801715504489578504) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3440913) (lf 855774093315112996) (lf 3440913) (lf 3440913))) (node (node (lf 774711505958748292) (lf 8265006115321614434320) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15503843527) (lf 8855392018564662329398) (lf 15503843527) (lf 15503843527)) (node (lf 132506789404873) (lf 936849886958714892) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457359) (lf 8781505956480817807402) (lf 3457359) (lf 3457359)))) (node (node (node (lf 92918464454789) (lf 900827138058944536) (lf 1062963873617641552) (lf 92918464454789)) (node (lf 97318390292621) (lf 1116976278525280280) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192777) (lf 1004399483456716814) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074417) (lf 129753378816036) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 44531361882121) (lf 13423370312) (lf 44531361882121) (lf 44531361882121)) (node (lf 132504104607889) (lf 9150512888952648220702) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120901717) (lf 140753058463827) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812360920) (lf 130855843250256) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 101715094462613) (lf 8855148803294062952464) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592303) (lf 9150485875051465343020) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 8560172030501967134728) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 1153035864822644772) (lf 3178789) (lf 3178789))) (node (node (lf 1035920284480454790) (lf 8855391997673941401616) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 110514274869385) (lf 14227767372) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855486620552901755048) (lf 9529950222) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440993) (lf 7010564485504485965872) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p31670 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27c064523780d205e291ac49b0ac948ce39d8562a4631424917c5cf0dc148b60cc91e08aab140c23f8554a3e712a48f9522b8142008a914c2e30745489e01a8071224246fc912c0bb0351488e90c92218e221c7a90fc6cf0e0548662f492190b1148760348172a4370f0c77952198c5e1c4c38e52178a0612042ab51ed8f5e1ed442188050ee6200c8f681b2a42b47140a9880703661df63dc877ca427150c38f521186423d423d2c8330f49483e0ba920d8ffe482e419876aa4131b343658588a34346840d9520789b21d9c42187eea40b1ebc3da8843100a1dcc40181b32407149c2ac5201862e210c3d1832aa3830dec8e091cea33b467442051cd8ece47340ba51ff85963ada8f1d1e30ee547be8f781b2a3fb113432851fb8952131a8fcc06502f147de25484c2a3eb201440151f38292131a8f8c135061547be8878174812f0f7427b4095812a001c04b51ed899e15622edc80f0bb547ae16683a2a3d314840c751e78aa214841b1815b222647960c9809f00a246fa8f1c8430ff547862a8838b02ce06fa8efc5590ff6210c3b988412359477603e9120a35314848d440d982ca03628edc1a101aa06f28d8c501094e46c23d4c7b90f51476687f91d7873e1f9e40188050f691da6253850102a604f40ba87670ed2210c41f87730fce06cc29384b8a3ab14742f987068e83153428c8740a3a71fec8e8c8431081473e364837b0e51473609d81a6a3971fec87f51c98292069a8e3c6c9070e1ca28e2c5070ab1470e39491c19082210c3d7839ea37f051c0a08022a37b15342b151a58a9a46928ddc3d9083146ce28084a70a8e46ca8dcd11d097146ce09e91b28e831d042b151b78fce1f1641f87c48fd320cc3f451b5894e13ec8d9c4b9223a43fa8d8c4b902ea46be3f3883f0ed146b688b81b2a34b14648d251ab82b6063a8d4c15f031d469e35a86b90b111dee402877aa34b1ccc2b151a39006201441b51a1873e467e3b9919d90861eba8cdc4230a8944f62a6913c83b300c40ec51998a2213128c2c50d02f11e1e037878710761d422e2c5c50b8613da384c1cf0e120cf427b85c523091c260e781fd06d21b34384513f8afa160489f5197906e1dbe402876ea32b16642fe51938b3218ea126c61501460a1c1265167a2ce1e028c8c0ad0a89463e28e84f6a31b1854124516383a6458a8c5c0e32313016427b51878d9e14742fc8704a30b01840ff51838152092a8c0c1d30d520c3a8bfd1610efd45f62b7863aa2f70f6c20c517984fe028c1235177874e0c228bac27f049945c632d91709013196c404517387ba008a8b8c6090c5543c628884f68e13171427b44c180861302380c70109c21c223acc83d0eb11d2e421882c8e8f15f432740058e8e0012174c74b05d120560e690f08ee305e43a7c74f0ee1202630485af101107960e681e4901318ac2b48815107620220f2c59f03c945be2d2916d839a07921eac3bb07a945ae02d81fea2d31d648b3c83d0f3d45962d481e1839a07828a3c1cd228d450e0e69142a2c704d48a6516190761e1a3c5c1cd008a16ac0f247498f0e1d2440a862a8e9b1d343c542438c16090a3d5c6110c2615123cec6ad0e451d2e3c3883b0f390dce3cf874b0f560dca8afc79d05cd45763c48793907a1e4a8a9c21d039a45740f1856b0ada454a8aec007001207fc2ba824aa2b7185412541e7839a00240f35159839a079a8abc3bb008a16ac1e85155839a167c0f0479190761e428a9c1ff0022092a8a8c01307ba053c28f8418a29f44840d5482b8a22131a3adc75b0f7f20ac3df514d8d520c428a5c22703bf07340ef4819839a01142d581e28f0720644158782a293187c057824ca28f16a435483110016079a8a2c61b0495450e185830d001615bc0f3513d8a1e1582731c1cb009e0abc0f74d7d878635f2075c8430ee503a6074801101d527964f2913d1cc611d422f89fa93cb450c73189eb08c627928a1d14318821194623514388fa11c461e514183a644fe0cd8310a27b120c23b846b18a9398e4f789f308d2278a720ce631c820c8c7b14e6386420c947314b7f809a16c40f74b0d961a174c5bf513b833a44e60578544a26f02a430a824ea26b1b0c3709133874644c641888330f6144be12a8b5c8d271a4c54e8af30ba22bc23e4c8270f912a9e2a68517092e158206cc0d922251a4e3498aa70b9e2a92349c5d30baa2c22302c6930c0718142b58602a25b1a64184512b85c60b2c52351298a9a12a428784f6a24f083c1038d38a24b153428c873d0ac5444e0cc81bc99ab153c8894cd38392071c0e58f1098ef335466984f698eb31d463b84f6a0171874125441b883619b4335908488374024333900a882b106c26f841489830eec26085a707a9448e0e685ab03cd185e30c86170a8944860cd819d0045447e28f8192a23b1ff488dc83f0fcd446620e842ea22f135c39451158a9a1224889c3d908b1195630d824e8ca719542ba8652a22314340a981b702f2443e3b988430ecd44361ae85210325442e39481958ef62014424418b832a138c0c551098b5e18343235107818a18ea882c6310c721622881c50d0db944061bc90faa1ff13ec2a38558a1fb06640df50fb82ae06ca87cc48521ef141c2ae50f58a9211ec052c5070aa9028605080a50a8943ce2c0856d21e301040f350ef826a0c3a876c1c703b1) (ReplayFast.packedGroup 6 0x1322002c0050ec94cb60a992fea64b4c940bc5123808a448a992d20b26494cae8d1855ca653134c1fa53278b9e1b8a992c7ff0ab94c8e3fd855ca6431f1c3fc85cf07ea134c370531f883a10f298ec6b309714c6e94d843ca5b3010c1e852d38c820e143965299a35e12da8dac63f0879463635d91f6a2eb16741e651718d9e1c128a8c3d90821449e01a803909892dfe0b4883f80ae13da41ec16300450f2625483c89077001c8a848338a3e4b4a418c5472369209e01e9122903f0c8c96c481b85a24a620ecc59703b1205e2c59170902707448c6480583a245d23dcc20d224d090e1088b7e8397072c12141ed839207b20f7c1c903dd09160e58244878b0ee41e243c787720f1a25dc4a7097512e625384b8896b129c25a47998f721e623f9c8050fe515a641e85688f7b20f43de4781907a1e02405c83d102d1f4e41387d28ec3209c3b047f190661fc23c7c8330f1d1fe641988308a6720fc29947cf907e1f3a3cbc83f0f2d1eb63d6881e8fef1eb440947c18f5a1f023aac7f90ea9001641d80048feb20ec40d4569901615a2299c7f70a6513663fa84d88fe31fc426c47f38fe6136298cc5b103e307240f853178d5204dc198830ea62b0664989c15b037d440e3629102a577148495d51a986ba46a28f8c1d323e146662549198a4671534919518383a2460a8c3c35b230d45ae0e7916a81b3154406c51138aa2444a89bc1d1226d45360e9914ca0170744805465583a219521e6c3bb07990f4e1dd83d28d5f12b43574139895e04e20f1c1cd03c508060e782008407073c101424783a2091a2b2c54d0ac915862a6856083ff073c0ff41fd839e07f20fdc1cf03f5132625484c8898b12a42624425877e10921e7c3bb079d0f461dd83d088ab153c22a45678a9a159a127c1d1049d09260e882488497074412544578a9e115a229c54f08a511662a7845888b7153c22d431183a60c42187c1d3061d0c2e0e9830a861b074c18650ef83a643ba886c15f2219070e2a881c2837b15440de41bf8aa206fa0e0c551038109360e8824ca29307448a4515384fa454a988c0c101764c3e01191bf261b05640c6434b8d860d2a985c54d09361cdc2b253098072023290cc7030e024a2c3659218a60f04ec0d25305816204320e2c55103894c0e2a391b0a1fb154487e530189aa05e297fc13d02e94bf61ed84f6a5f7154406c80bb021e008c0b09112a5f306c497bc52f087d4bd61ec848d08314bce009814ea5e30554977c50702f2483405252ed8a0e43fc3b8c771100d4bae28e87310be61bfa974c6031d994b9e2bb85fca51312a435e9288a57304f495c52e58d864902971c0c1029a0692970c1a7035205340a292dca5bf16dc30052dd8176008a96dc54f07b213da96cc3251ea5476e2a891da8807100c27b52d782aa46c295ac2e10ce11f5640287d48f8b0f5c88c83f70f8a1f3a8dbc15f0321200e8db83f48ed7471440187ff100a20cc41b876b25694b5693286dea56b143403685d525694b4e24c8087031a13cc20c52d18a1a01b42ea92cf82f2465c37052cd82a606ca965c13b02e14b269058178a58f46741d147d9827647ea3a5c74b0fb14b1638987110b114b0e2a187228f8f20cc3e352c1a41a05c292cc63324b14afe2858178933701b44cd52b5a56a05e292cc62f0b11158e2a687370ac5210e92c86e09083210c4208728a57b468c37051dfa3be133c266910aa5771b3c1ae8706a46b153491a47c38d8a1b82261d29b0f8512de25384b68793130c1e4863aa5731acc8d852b780d635723b9c3a30f5e1ec442188330ee620c40d992b589ae1b825bec5d10baa2df2959c3c321ad4ac61eb83f8a55f4a6c3ae52838276131e28984c6a4eb0e0436181530a1a4a0c93a514583a24512956c15302e94aae0338178a5530e1c87d52a783164a960c6815f06d14a8e279818ca5431f243b6529f8dc218fc946d28d10694a763018f068ec71ee43b1475f82e2482c3af529b90861f6294cc2df05ba268a94ac06700d628c28adc6c3252905ee0e8915a82e305ec2678170a52f1cdc2af52958c8219c439691d110414a4e90587b0898f12a42635291899e1334196528f900e1edc1d2528d8ce220964138824a5171b342ee86fea5130f242615287858a0dfc1d144c78d76131a942c7af07454a0e42187af105a1d9c1d186e1043205e2940c7b7074549fe0f5832ca4fb211c3cdc8270f3549c62869270a4f7499436e5279827605ca93bc6b10e49494e92986dca483141492052758ee621040d992738a621ca2938c1750697465c36e4349869213d41a5510ba21606ca937c14902be14540c7526d8366467e8cf83a2a4d711340745269810e447a933c54d0e8648d2932d11b105d498e03e80710045498639c925f85fe0eda06ac551033206f406c80d5022e46fc0c6482b895220aa92ec4a7078612d292dc03301911e8e42187a2a3cb06642a8815b0a3643f48898563075206a48f281a6a49f05d49278766a373129c2a390ff0d6646e292cc72924af4744416525587ae1fbe42187ef09b1494e1918174a4a31f9c1d1524f90861dcc42090fb249b14c48e3524b8952052428a84c6a4931ac436e455f8a9a125428b855ea48f0c4c73a52458276490e2a386b323691ede3dc87b6a48343fc4018805106e48fe35986dca47b0b2c1d1523b908e1f7e41387dea473)) (q (ReplayFast.packedGroup 6 0xf9e25384bb07d205dc3b3874f0fde20e41f343e987d20fc43f7882d0dbd52662928558a92f1cb48e98556a92b055c0aa8a18951313fc2868a88a927152c25c5491881a100427b548f8b7216dc27b548d8a8e12e2a45d4810e421c9438894858b521afaa3ec54b24cb499425c547b8a4a4e9aa1cc59b287148461d48ec307520dd4a3d947099c70d4c671803b216b06a40cc8396a0d7096c1338fbe9f1b3e34835921120b541ae18b831b1ed53e367c6906b216933b665d8cec99c70d7c0a7801903360d4c1b083a9074e004c00f802128fa1c44389824f072e338c38c91f129095226359947ea90f18dc064548587520dd4a388ec3062e3c3aa24d4490aad338ea4281a8997732ec18b8ce2a9031694a4054858e4a1afc2b585a90b36080c149823d25f60322a3ec35f029e0d4c8f8836128f9520e2a591b0a9030a3c8ac547d87521c840cd871f0b421afc0098577040651f40d4547f8a8e4e9aa3ec24d074e0ea41ba94711d463adc7618e9104aa0a6c5ae828f28f70c4c7415479a41e43d2a3bc15502e933b67718ced1d8151d6a388eef062e3af2a39c14f007606a2a38ced707523b92a37c4ff28db1acca35c54b274d51a627f854b0d661b149d35467878612daa32c6dd28c7468c2ab54618a1a1fe490586e128bf135c0ba545d8d5643baa2dc493025933b61898e8099c70c847394cbb99763aea670c48f0ac932ee18d8e76996332c46768cb506363382658ccbb19c60c846584cbb862e0c4c65d54599d860c5c77254578a4e1494885506b862641aaa2ac1bf0352058401d814e8f531ea44254d8f8a2e46f23cfc3f11df11e4e3c9879e9a23363c68880fd1bf9514e1ec848b08315146242855aa89f0de40ab9205073d5136045835902be447aa04d4090ab1512e1e5814d2331512642087faa88f019c0b8499b9616019c4cd5445a4161ffc87f54438a3a17cc20854418012023a90fc357243d4d5e27e9356a87f1904396543d859e1904338543b8152008aa1cc5990e4950de167810aa86b2c2c8c38b6e83d301940f4823ea867028c1255431a76643faa17c32b0f461d9aa16c03907a90ec61a982fb07610f9e1f386dea857201c3b1810aa8530e24a0c54278a8e155aa12d1e321fd508e1679421819a042aa0fc5c90ce1507603485cf26dd506e1c19419819a06da10dc5d105c2019c10d54178d864de2a0ac153027a05d48d887670a4e03ac95454138f4e1e943bd9411908a4932a07c5a5281b00f48ac540b8d861b722f8c5e70be21622a04d1a32205501e03393df106e1dbc0bc53af819e4ebc2205405819e0412a01c1e3000e07fa976c06725d94bc603392f0a8031f043c253ff8b460f429fec1a101be06f29fdc5cf0a121b0c20e83d70c7e10f49f987dca7f3033c9ae53f7896a4d569aa8434a7eb152c88c935509694e063ee884527014fce3fc86e08fe71fcc41b53b9a77206c29f8c83727df47d42ac53ed829214549a153eb8c660f429f4c4f108314f9e0af8192a7cb0c8473a53e387b2114a9f0c07702ba06329efc5d10dc54f4e2968432a433021c0c5519b828e148490c836527a61ae427a84e709da1b340c991a7258a01dc8df912123354f7627084f503194f6e01f83cea7b314841b293d327af13d40c752198a420d9490c43d3807e169c1e953d587ae4c7a9e9c5210bea0d9438353d18a8e13ec23983c326a14f3e06d8022a4331cc490c53cda242069a97cc3d725f14f2e35986d8a793478c2ab53c7810a062a9e2c15b23b603648df53c38b560f529e0c15b22254efe27a8192a77b1f7c40053bb82b6064a9dcc4d5087d4ede230931ea76b027c0d453b3a6f61fea9d8c15d261d4ebe29781b0a75b0f6425140d582b603529d5c60f0c754ea63ef88470e594e9e93d84b8a74b18f439353a3814200ec06453a1807e0f429b9d373108d4e7e21e939da4761c9a9b5d20b26d54e6e0709112a733145c2b052c9a5924daa9cbc3c1027613129cac50b0d6213241e09301a6020fda9c9c1f50da6171a9c8c039011d4e3e0328416a71b054c286841d019e06c43bb87790ff2482c3ef8175087e04ec269924923f517be2fc85ef07a14be606792f8a7171f7c3bc409780b2025a9c4d11b0d6612d29c3c175270b135c36e51afa35e05c29c1d29b23a24e0621e937f8a5a1c9a9bec0a101914dee07591d1249b493495453798d6604f493853778a1e159a20fc589083e192422953758c12162c2ec862d1017202c40753738fbe11029b8c6c30e4d471e8e3925722054dbe9af91970f854db601a808ea6d71ddc3ee92f8a6d3144c26386bb027647dc0b983c126cf13541fb536580660324008808ea6c71b0c39447d98d621f62228c61708a210929b0d28b258a1c7a9afc15502f14d761eb843e907b05a441e535b8a321cf42b3511da23a12d2887d10f03614d6607581b6a6af0f0c25b842d26ab1f4c3f553358a8e4cd29a4c0d9022602ec0609348a6a7110c91d872aa6a312dc88d934f8ffa155a401c54b0786200c25b534d833206929a5c0c103594d26889934782c2008a9a2c4e322254d0e26291fb2683169c1e8533fa4ca12d299ec7370ac94cee28c8560a2cf43b48b382eaa673107421f53378b1e43b299ac5570ffa446c98e53338aae447425c53318b82080a997c59d07a14ca699486d8a643173c1fd47658ff24c8499383c10d62) (ReplayFast.packedGroup 6 0x3ca2a85d52d2a16371c12f8db0aa170994a85552d9bd23d9412e8fd2aa5754ac13082731e5954ae6e5825b1b7154a613290a0aa4f044408f8454aa4b3fc412d8f84aa47082c1078f36aa4319d48ca551f92a2173c498551d9f663ce412d9010aa37546ca8e8f6f04de3d7aa8ec26704d6423aa8dcf39204609d480855198b4a078aa8bd5172a3224cc23c892aaa3311fc239893aaa2f25344988469127d4cce27d9332aa2b1d8c40355138a924002a88cdef04ba3f62a87cd9b04b63662a86cf611bca09a480a550b84ee3c8aa84c03d03bd3e261f3836c9e633cc47c482591e85518ea3186e0aa0f084478950018a0a174495e85589f5f08a40ef4f4d9f5e541c80082531e99541e12c825f1e693ebe7e18faf04d63c82a82c5a51029540e2d281e0aa03143c8de54ff8b6e1b52a7ed4fd08f6121453e54fd92ce11e44b054fb8c661af438e54f98882148c2ab407f80fe04b2a29c5f728a553de2a48556a9eb1c542a254f38a9211e42ab54f181b25322a77c0e101be008aa76c507090201a42ae920d26bd53ae351844d0d3553a60e781cd0479515e020804509894ece0ab86c50a0a0e1ca2b932ba76615623ecc7f924161f62917c50508fe4cac91754e7904a19baa72c51128a54a8628685cf00d205e495083faa9c714340ba541d8a1a50723ecc50d0fb2440aa70c52d0879537e3fc92308fb31f640ba54dda20a1c82a6dc4990bee1062a6cc6dd24ae1c9aa6bc4f302ca1154a6ac4210045534e3098424a9a3144420c54cf807600fc26254cd829a4d2aa65c1990351532689092e0a98f06740cd94c580fe01cc0115481807a5202a57c09f01cd52ae891823ca5f7030497d549d811204aaa3ac7f70f094d3e1e1854722321f3c9a754258256048c24c93daa423138c2798416a1f7509487d51b18b1e43b48bf81ee9603297c23c8a5687cf0f9c8d892e516013aee17c83b49ce715f435f4e2b811251d2544c0c503591b7e361947e87cf2a241b083530dbe0f9a3f6c7ed29560c6418a8e768fdb38ac75d831f1ce51b7e1d481a7035a066c8f1830b24210f9e1a991b106be0f9c5808a8906c22f6436f87ed105a20dc07591f50ab2149c5e492a915b51fb636f86c30fda1b72a45c71f0a861c440d5830d1f1a478e01e948a8fdb069c3f6819b063a0c8c1858eba814b478c05253038ab21ffc3fc920b24a546c61b091b118254b7606092dca3632c04544836106a646c41b0835f14c146c65e781a7295e04f47178155027a4c0c18b8e2a96030f9c1b08b01182d38c624c812c96030f9c1af8a5d07ce2a241a991b11c622f64580541782c243f2718d49d07525314a0b47ed9c622f643f654c582a2055487e8acea3630d7c1f386df06c20d4c0d78153181e1acc09e91b102ea149c3b380eb0fda4b32a61c5d9298301bc3aa8810a97f113425154bd883a1102a5dc6370e4148069008766a68f05949a354b980d205c28dac475083a0f5c8da54b789221592a5ac3131ca1527609e8e348fe71fcc37054838a2e125c20c53558e220c3296ac4ff25aa12e297cc5cf1e0d2b361e18ef887cf0d7c5448acd26aa0f9c97c527ba4f612d21f3c4ff0e76069c0d685651b1e150c058845d0e421c7c31186b107ce29549fb8a5687cf1b1409e815509fe0f9ca418bf0a5f32a241b0949d25f152ce1eb8c06a93b499c39d81a7035a150c062949ca963066c2128544a95f066c18552f995122f6456d873b1b1e2fd48de84f90aca1174566815726aa0d7c52d89cf00d24d7c3b380eb25364be46038ce1283a30429aac36118260d7c1b08a8926a952b60cd81a6a6ab1cec91981a7035a15946c784f90a8602c422e87210e3e188c358935514ee4fdc53f5355816204f4602935517f52b361b08353179e0d4c5448bd9159a2f225ecc199034d2b3635984ff15120d841af83530e76069c0d685651b1e150c0cd80b108ba1c841858623295a04f45ec8acb159a4d562a583c326aa524aa56ca4b149a4fde2a583c327ed2f660d385430e3e1c840d6819d0d6604f4a578bd9246a521c01e94ac97b3054ca418bd8a95f04f42d086bf0afa196431d828f295b38aca55ce2f062638a2a54c0c50531529e12394a0a26f0a4489b8298a8eb17dc24c8414a88b18dc14c47ed8fda51145e747ed8fda1b7ca3a47ed8d8a0e1c3f6924115b55286a5094a9294e3ec41398dc0a953094c13482671b8d529e12d825d1b9d5286a508f371b5a098478f54a1a94236ac1368f22a94b094c13582671fa5528e12d825f2031528612b82551b615156098816aa5e7001c979524d8082338e2d4915895130d7c1b08ce3249a2a2439d83b505da0be417d94550076527e0d48543293b1c7c39085a10d7e52562be863aa91352245c98389159152261c28387157551ee2e7915aa8ab471c0a7819b019206a2a22c385174949360cc9454a38f002400c814e95130d7c09d836106a62a2460b8bcf182613eca4a944514c12a261af8ce306a62a241a991f1027614148e3924d28eb1b0ca44524d8a0a1b1436e947f105a03ac8e8924d15b55116a228174a38f1ac428286b30d86522456d838728e92a2609d87ed8d862a245e58a5d181e2b74359947b238d1b7e2828a8887cf129c1f387e50fda446c3f7874f105e05dc1f586dea93718dc1495489979652245e451ef82a647ba25dc04307a90fa639692570dc1))) (q (q (ReplayFast.packedGroup 6 0xad417255a3801e160c0108571029e1afcacbd4030e4542d639d8565023e0eda63fc3bf0afe0ef42bc9596918715e42bf864d1d363bfc76d8efd04c623322c3d261077641342bf85830b0e15e42b888c30d7e148439a958f076e0ecc63f90b50236064c0ad8396918715fc2b888c328063254391508985fe1cfc1db506da11241b41908f56a9530bcca54506f8af215c43008d450bf9230e2b8800f118609448ac8583004224fe1888cec91a7037422d48c38b060084188800f0afe15e42b895a32b4a456446187390e6a193c46986410b0615e4658906f127d5696ad1857f003a093c09d83bb209a003c2b882f3018a0a448b68085025a117439d8735121e242cacc891aab4715fc00e824f001e15c4ad182f3018a0edc148835f22d9568e2c180210622003c2b891591f1956861278294ab3f02c40d6559d8a1e47daacdc411082602242fe48cd919a18fc46950dba1b240bc32f90daa66b14144a4893b266a4f4422e8f59126556662829334ab2f193c22955958c9e116aac9c22903c541be0c3906eab2315fc2b89106ab1f15fc2b89403192a1c82ac6d4030e3d562e06286372a3f06a4a7ac5430e413cfe1dd83bf095653d48fb42c38586456a78cd51f1299351624c8f588f7334b479f87b91e32084c6a2558987760ef428f8416ab0f484488f552daa5e54b2aacc4d70365541e17983b6a887019c97754038a86069a9fbc2fb076d48560ea950b04ea54aa8a8c47727ed41be25583bd06aa05fc36a84f6926f54dc149492d926e1184239892c926f24dc233892aa09b1454a834f95877e12ac0cc85449eb30eec1de80870a3e104a79fcd2d1ab23cfc1048f949c070eec1de944299b708acabd4cc38a261312653d4810fd93256544863a98ff14841b186cf18fe057c95d910d22c60d3c11295589923148425583bd0d9e057c27b4c7f86ae1c0a63ec2810c7524fe8268f59062641ba472c8e511460efc1de801d002e219c07180cd08b6380c321893e970f24841e18922900b028c402442181ae108422a4b5f891645424cfcb8716be03344cf4b8781a631f255ac54f0a9a154455a8b8701a62d8263ec0cf132931ee292853124290b9664a8c7b1922329c04e82e4856b31f46618cdb056a31fa673c00700220322663c03f1843168c1ea49df93be30ac23b8c20996f32dc663825b19cd32d62a7854d094531e6003800901d931ce2dd821d0b3e500a638c24704920024abe4243996a31cc638827518f107260e48242ab0b0e8c8ce872cab0748141d1558183a2092c2bf8022aa3300f4a8c557d8ada078a646d57d191955fe0518246aafb32541298c90aaf7167c01e81e2994b3234652826b192955e62dd81fc9a6314246984ceb8b3e08c401b81e2840308941004cb5996a09dc1398cea997315d431d4cb5996a09e465c55778b7655d63439194aa931c7caa48722840316ec02a8200aae71544ab5838915a54b3e0a992ce8b8317040fe5571818a06a2ab7c05b03f555ae1bf956aaadb2ea406789aaaad715441c08abaaad301540ff4c8380aa07ea63ecc7d1905559e02a85bb03fd559629b94baaac70e241c28a96aac30654397555f8a06307aaaec38106f62b22aadc551072955660ff80170b110d361c9834caaaf0134aa64cc98b8207fa0f8c04d03e1320e664829f190555462a785512aa155563318cbd8b5e176263ec54f0aa20a8415382ab197a31f402d809f01d9554e02782b72a99554608780e8aa9f0154011554d8b6607ba172c60d05c9552e2a89488aa9318dc3a255478d02194a32ac0a90ca9509e27d9426a08717647fcc7f70f191e4e02880e485cb1e4c1724fe18a3646f2159c5210e0d0a7614e90271f7a0acc82142a987122ab214ec29d219a0a847f0429d853a0aa47fc417d82fa5152316c02721d900ae2c9802b0f0618b28fec60f0b8219e48fe402b805643b28b4c40722ad1e4e3c98244816f0b9c8b480b69c9b551c726831f1e8d551e18a83131c754126322872a9eab0f5c233843e9cb339647aa83192091311e6238c4108ce3152825cf570632412a61ec479187955162318469187d30f6236847f1879311e2308473188d4636289918ca80b1194a0253f789fa4fdaaa1c50308ce155a099c133014e008aaa0c5030ab920262c58808a707140c1eb84670c8a15749c187faaa7f211c42487df23ea10f42658556a75318fc8da86c9275154f628a807d02960632a9dc1490a2a13148fd85a725c6069405d83d1010e4ec40c655399b9e3cdc13b9018aa6f092412780a3053154d601c859d08160f4283fd07f200e19a483e55338c2a1694142863a9e1317442e78b469e0b3c2475986691e09536636194d8aa630bd4327550782921312a73c24f05213f062828fc10ab94d3e41288009f83539c4004f2185fe0ed26edc2ad11b134fe2d185a70e4934c6239934e9a5b34c410a820f043234b2698cd31042e082c69f4dc39b86376c80e4d31aa0e34c26edcf4504e637626ebcf4304e6375a6e1cdc31ed609a46f74dc384ce09b46de4b7d96fa3f447b18253202d2df65be825504ce3caa5becf3f04b63ee2586cb0b16fa2c345c84daf9b5e376c7e082731b85376e12d825d1bb536be7908f4904c236baa88d5111e6637341398fd8aa235444130825b1b795446a888f6aaa5f54bc7b0825d1bc954be130825b1b6954b67e78dc904e6) (ReplayFast.packedGroup 6 0x1082a36c6c50a0a51b462556218d8a1b72b0fc3c321a5447623983c3223a155a5a4c99100d22d22568d1570991270e56889c2ac3b021c28f81ad2b5a4c42b0dc47b29ed573e05d851f24d2021c279815d27625704ae781cf039a047c11c561993fe1b0ca37521b88e627aa568cad106aa49bc0af921b1829585e3fc95b6a4371524b0b813b035a062c0c7851f27b6486c08e84a4ac2f14142ac960f8ffa446c98e8c10a43730445fc847324352b46b078b0515a2152428286c50ab21ffc3fc92410dba2c0c358924a98d351bc63456158d8a49024e1c9c315bd584e1ee95c09387270c60a960b0ff64744361960907122e8ab08c0750831270e4e18a8f0a921b0c28285590ff603ac8e89611148d0f2628883c8ac230e24394872d0a6218f432281b5150a032c0668cd5091a259a4e1c9c315bd583e60a960da7662f32b04cc7b0e51270eb0489c314bd582e2a491c493872fe460a81530a1a1524239954125de1ffc034920b13864ab409d8a89034e500c0d6819b01820c2c3f69159290216a439149c3a766270ab04ca5f17f230542a4876b02a614343619303166a0d4c76256078a924ab4b02d20d2389580e24080690a924bbab00c389019a5124affc531036957f60a493ed224e0632afdc2d907454fce2e793f2aa7b1acca9e55f98b9e17444c452b9ab46135c95c55f7859a1b0c320837f2b09190e32194bcabeb001c00480e2abe7145c24491baa33f03341be919f036d57c61c095e5099e44d2af7c81b05ae2c2aaf6c2df05b22c2a929c1530d860e0492995e381d64744af155eb86e20b5c1d251c381ee06da8d0c381234214c48e1524f82aa493a9e9c821104647443e787290a4a4f4aaf4c31106a1494e3d79253073d4ae62a592b8abcf05140a68022a4a71434416876724a557963618381074649b43d785311081578e1c08627a6c614c496646258c4e18942b455e182121d74a39c0eb23a206d42989362a59f143437048298a1a4b3a3eac47d016618a421a86730faa20a2680d473034d33ee66b8cfb0cc63402aefc19d017e06a2aeec24b0ada4562aedc3bd095613daa58c019095e52c2aecc6290cdd4c362b9857b0bf653a205ec0bd0186008a0a1c51502864c3299fc4ff267d46568ca859919714ec627193b0abaf0f8424e4f319e62575c13582531fe9575e81f825f1f79575626d84e9031d4f5e27093d6aba7057403155cd8ae615ec25d95cca54b147c04392a5243157462a181a4ab9f41bc28f808701824c442b9857b07aa57362fe9210ab97540c0f085a90e3957261e185d521ad571e361927aab8b074c0e7834eab87150c0d452a389be4a8aac4c3dd00c541be043906f2b11570620c84132b7f16741ea55ab8a2a56aaadec05100660242addc149128625148df49a190ce26840639120ab73066c0e9830f0b064482adbc4ff247d4c6e28f904d0292101c0c649f988fa11e423189f8a53f158c25085608dc718fc371867109964c6c41046e38d864a7a36dc6db099a1b8aadac6c32b6718fcad8c72d247652f2a9ec54b09fe54f2946d28d27bd54f62e783c3267f4cfc37151f3a09a47cca9e9340ab5f057c0428359032556b60ae8079031956ae826814923e6169c0d294cf07a156a6826814923e61af41e8803f035949ee284854b07861acc93d4e738ada39caad3d2132ae1569628b84890ac1568e286813d28d956861bd89b6a93b1264a4e47efa3a21fbc2949362ab3712442b084df09c611542a081bcab1f152ca33416582ca04c401155738ba2173c510507faae218dc961402b84ee00aa20dc41b20fd1b7e28286deaa8b1434955536f8a1a4dba401c4fd10054c9e281932698fb185463e5521aae62e5a623cc3d188d545e2369544a5a71b2496953338a8e4ccaa51c2532945506e0ab941aa6bf14349af54d58b6a54820bec05302f93ebe01b8fae83b302a412341c7838e07628bcc1d122f10a061408812a86f03ac966535189f6151c9a852898a1e1312878c51b2465438e2889288a16b18fca70872a88b3116422b83e129a93d5625490f0887b119c1eb843c88a315140558450994b01a4a1b4c7f883a3d52172c2f305c90e6e763839b1d4d0b960628294856b0ad40d68587001e00840a782e5119b1ceca8042e587760ad40d6800f0b0e00840a781a9032e04eca6592610afe15c4172863b05e6541c1d7871b06ea47dc44b84f910f64b340a9877701d6482c3fd817300ca04b422e855d121d0b961dd82b5035a003c2c38021029e46340d48543299649842bf801d0e4612fc17282f32b410b96007857f003a15c4125915905ca0be463f42e58ae2003c8ac857f003a092c2bc85fd05ca233463fd4a1119523361dd83bf0afe0ef42bc81210232193c20b845b09390b9600783bf0afe0ef400e8579002e230c04981250c9e114c07642b5a4c2161c00783bf0afe00841de85790ae20314ac890b522b20ad4172958f0e4a0edc0a795270d76230c327951721ca42948718f7f04ea2332172c2b524c256442c387352b460b94461c3bb077a15e42b885112b350b9693082b518fe031485a857f003a092cac8951711850ad62b8800f018a42d48ac857f003a092c93095910b0e03bc1df83bd0af2047408f8113076e1cd4ad195950e6a0e641dd83bf0afe12ac1de85790ae2193424e85112332105c8fb81a30bfa1c542a28205194a)) (q (ReplayFast.packedGroup 6 0x6b472d8399035e04ac84587210e46453483c94fb2ca2595e1d59655a01e3b1ab28d65112ca289c72682e1200959461d783752ca941e632c86d7007e512c2528f090c063b3c83c842720f9422e0d6908b018e0a34b284e59834e066c1cc81af0256396c0d68541033a396417683af06ea595c52e4e479c8e401418a8ffaacaf065cb2ac6c3286f143436e94371059396632c81af0192001c01e803f299e512c26484df094a4534071845513f23962b28d1c3076d422e0d69619034e06742a08659019218ec01f94cf2896183c26484df094a114c38d89f92105396e1cc81af02562a24a6681a70a86066cb28908b03be396ab29c3ab1da9396e391914d1cb5422e0d694cd1512196436b91952c32470c31d83b70c1e047c84590830cc2421ab28c1a70336150ca668a8905f20edc8e187230d7a45348ac8e5b9cb618a45bb4e5ba096396a8e1c71b2c32470ab27c2cf22b559362e88b44ac97495c918532f880a4cbab24c4490a89591e14896458c2a093ab21c023047208ec03d85faac830bd41db563f849e0a4a444c4e309c20d3cae28888ac7b054c938563b819e10fa842c0510119358e8428f57042e358ab1cc23f03e60e5ab1bd071063e3d6ab18c4752c6158d62d3803f07a90d061a1834109ed58ce26e8544ac6311f44f4562fa29a1fb2b14c19d048d58662d085a30991312627f85091891581e20e84610c8a54fc39656018c8a0344a5e54e387ba106215ed121035104ae15e93b302554f3e23094f6a41b4834a71412b94ba0af4286812b02760d2a9acc50d0695493e2d2915886970e1c92742bd82560d2c9ac8a490dbe04ac15e834a94a3028c06442bda6b24f3c52883530d8604ec17f87392b1628ec50e8a2f28de0af40eb8a5b1e8a05340ef53cfa4c2294206bc0d7279d4d66282813b2c0d0d2e52e86df02560d2c9ac55cb8e224d52a7dc5a922d94d660a9850d0276403c4e88ba102ea03349ac8766a6ab0c447c64f218e723c821a5c2ff17962e84361873924c2568cac58353181e2ddc599814d0695403e1c48ba08697077c9aa412b82562b741a5812b201e1b7a568c82b15a150463bb9410a9e33f647df82671e6550269059544a38720ac1e884c8a01f29740ab86c50a1a1ce41c3924f28260cac18a8ee4869704ac1a58adc87630a4c3899536869704ac52e812b0dbe2f2ca0481530a1a1b0cad189d1181e1ce4a788bf710561ac436e834b105a20dc59980eb0ede0bec1a983b102f2403c1ba91c2a9e3143403492d102f22ccc3a78353107241cc72f83230db9502654482ff16ee1ce4930940306a6572c5998ba126ab075c15e8f44a67f2fdc2ea8b32a3f3153c1ec8f54942f17542a583c3267d22260f98022869714344e8834b2a8904ae36f85490a0a04ac19386c529e222248fc8a1108e64bbc2ab8a170ffe1fe436e86b126a947e6282854927e21b74adb86b128112226282854923f253ec2ab87ff0ff2222488154fb88e62b529aac4c922ae1ce438f93551f1947e60aa86c5064e1414a7d882b0d6247e2a7dc5050a921b5c7c48739260641caa78d3b3025522263588888a81320ac50b53358a9215628fcc5492811222639c958c825747e436f812b0a0a15244448ad4a3f31b7c09585050a9247e452a888988e6155c3ff87f90e72500c444871ea5df14142a49628a3f31b7c8fc92ef05fe1ce4930940315120ed41a995cb065e1fb2977c6df23f2582c3ff920b0ff647440a9812b0a0a15240bc92ef0ed601a43619609130a0dd439c83b0a5df2724b0587fb01d614142a4847b0d8658045cc51f9ac161ffc905812b0a0a47e497792ad0e72500c54494cd1dca53ec8ac831f1d054bbe0a98549266a4bbc5e18069136d04ae09594f11419583e36185050a92254c23d9464a9e304acb0794f11055583e95c8adaa9170bfc39c89c28257522c095849905fe141436187392806069c1da871f0a820dd435886dd105a20dc8e891f50e5a53dc31e846127c62962095c49905fe14140d381970255522ea45882b14a253c635885052c161ffc3fc940aa917522c528c95b0a9214142ac87fb01d611ec3618a50a917582c3fd91d10d8658241c49419a5ca2e7a8fcc6d70e7247e4358948aa3f3152428285590ffe1fe4282940a8257054cb0587fb0ffe03ac90581b1019647e4095533588e611ec4dd4c69871226a2528d6011475270e1cb83b49283054ca0c46df93861b7c5f68a510d8a2f6409d814918d2052409d815b22261524a78847b08c2586499a80dd12824f12a78c5052c1e155a36fc9c30dbe2fb2a36c46118692f5641588898d62502a36fc6df182a244c5ea8a5117b2304409d850528da2224b169630a8db2f545288bd91822297ca65813b0a0a58b4a784bd5a45a12c45ec813b27a251b45ea56298d66447236fcc150dbe1ac4b148bd914a21414b178c110a2247dc1dd9631a9962444a78c03b29e2274ab17c13b14be58b60aa9478ac531acc36f4a51a45a2f32461c1992c5243f236fc5050a921b5c36f8bd90276294436286dd106e47d4a7b845d08f611844e980d9299600ec05d962d118653242bd8581128203743278cd4ac5b251c4a48c5f02ca58ae06e9112ac53070404f816494a348b452896278a0a15643ff87f924164e1a36fcbd902761b7ab12d44d25494eb620b93ad0829270e4e18becac47168c25d442187b2) (q (ReplayFast.packedGroup 6 0x26c39283ad2cad026e02b8ca70d6202d409d814d028a106c04d83ad06a61c7c8b795ca8137015c65386b1016a0e640d7812b121a05140a686590dae026caef82ed051a0a2c80781a9081614e42a191210ea620f438f94e707563c2430190748137015c65386b1016a05345bb924f2caa0eac1408f5d1f92096c8394057994e1ac40dc8723280604ec20d81b9194e1ac439187252806053438980570752026c1cc81af025619641a9913f076245b42b590e30b3e403c327833e87630ec439141b9994e1ac405a813b0372106e52e9359179506e665386b1016a053402b835322de06e41d4832f1f1906e665386b1013624341cc81af025602d40a2814d00ae0d4c8b7840b0372577caf3883d0c6218e420d83b48ea71b4c368910488370d4c8078ebd0cb212a436b8311066615dc2fe864f067e1444a7392db196a27e4677433f8cb2129478490bd218e199481041b9816a05348b781450cb22ddca1b88cf26a902d6264882b035a58649d0409b80ae329c3588399035e04ac19f907901361c9439183a90a861c4cae1957101762ddc12586291fba408c12a908e81371b5c02b833f06da081465386b1121a1b0c83c94cd01de0e640d7812b0cb2188c4878c95299204ec0248073083608bc9279481050a0944ab895a7024604b40cb83a90196036c02e845d15061274329850d02a60f94288841703720f043ba87770f9e1fe490584310dc258a4012806f0ea61d6405a809b1f66198c7ef441b921a533448794c9002232548f88cb11f1a1c5c20d80c52c8d106e5bb86590952091c64081a30a8a184c31d90e30b322df42e78bf6867f533402b8ca70d620e640d7812b06a645f41a994cd22de430c19f440b8b0624fa19fcc95028a1964a1b831106a653348b7900f067e0ea47c6433f8dae19648ca83b5119e2c2c5b085d105924082120c5730b0218ea02bc241075e329c3588399035e04ac72c814d028a2ad4486833f00ae1c8c388831108360e5c38995df029a2394af3883d0815106e36b916d21c6106a205c1dd03e64b14369834e80af06bc1d78397067e329c35894810352150429c8399035e04ac1208e59029a45bc55a86310c722434aef81450cb21b5c47295e703e6015c41e840b0be21b44a73440ba2ae17ec8fb85770622222202bc659047e01ec0288057094a11544fc8653200e41f43319080867f329c3588399035e04ac1208e59029a2ad4aef833f06831c8c389963e867f06bc1d78397194e1ac41cc81af0256090472c814d156a18c431c890d2bbe05141d7865909521b5c127829111ca579c19f840b0a220f7464b834119d9102e32c86d71e124ba219fc33f111207cc8fb82390476102c9d048e58cb215e432788e49cb3422cacb4ab5873206bc0958b770c522ad49278ece956b329c35883b7073206bc095824116ee18a42548c81156a1c5c8364241994e1ac41db94cd2cc205141d78399035e04ac32c82412ae20314aef85430e4618e4318824f052245b472c83968483533415a83af035e09040e681df22b25324039859f2c7109061d781af04820e5a467c6590dae1c5c8ca94068483329c35883b7299a59840a282b5075e0e640d7812b0482433c32c86d70e2e4654a038b0b16c2174416490088483533432c8241225e5324467862920d959868e19596994f2334653565f8b9e593ab2ec1fb03fa017c2e2565b880e449c1e8565983461512b28d1d125a558f606d849cabb30e9c7784ebd87523b5c73c83131d79329e653813b2c794f4e9e995d8ac7b1b0cb1e8a5cac5314340a98176990306a4b1494a0956b19640648a5126fa027c2a78c8d156a128c4fc8c80ac8702bc12754e787ba3d5219fc1d306220cfc2bb85832c85525638d8ceca86f15bca4a517da2fa44faa03c14d22de501c0d494a1033a05eaa03c14d22de196425481a3049a32345be85451e12184c1e4517daae252a42a194fb0e4544fe0ef90ce950756d4541512f80e607cc11c50c9839a07441484f5b86263d6a861c0c50c62577ca734e59856a0be41d78241018a18c4aef824f05220734a64807303e604b4091823f01b64cbc24e84358a2247da120c4350352067472c888923ee168c1e8915901120904997812c9cb344fc8be9140886b02eca408435111247dc2d183d10c7602242c0823903e6532221ac1d3067e532403982388837196420d44318862148c21a4ca79cb20e640d7812b194e430c1a986c320f2069c0cb943714b9329e72c8ca7073206bc0958a89299a500c390872307520eb435e915921920d4c86750eba3a24d8a867cb77166618a40eb82d51e81432683c951b16ed41e61c38bca994f396483c8ca6a187430c52e5095a12a39ac18f8f72a187054c28689d1280e2cca83cc1ad034e031c14785430336470c7f8d62f0e3d329e1cc81af0256325465386d70cb24654b0c863b0c26183c0d681a7033a032401f94cf2896132426f84a51e121c6c22989f921bd329eb0c8399035e04ac32c863b0afa0d4c1868ca703593256b0c8659035e1b5c54494cd035a069c64a91c301760934ac8853903361604307802320f246541b6883d1fe20e9c08f900f2186432433090ce9fe30ed419c83352ca23c24855903b1fe23eac87582a7225d5946254851100ea025cac4507986a63aee1cb8eba88371294301841a9cb70c548284e599cb2069c0cd8543032e) (ReplayFast.packedGroup 6 0x41f216cc2d906e20e9286bc4770219433e39b94baa18b0fac3f850c38eba042a0d8c47d019e06c285ed64f175542562a585cf28ce200c88d84d3105e48c2846c75d02110b0e1c482c29053173c03486c31051422e1c489aa9c834b147205051905a48c2804d25320111f8636191a0836318fca5e87e10fbe1df442381b10a624dc2804c50d0d86568c5f4850f2106271c8048bed08fa41445f3863f271a033ca5e8531273941460a9850d0a1e420c8048bed138e11f482895a517c540264e392970e6e2f8c9bb8477091e4022841c6c3154e4c2c5f1856117da12449188be7210320b494d91b4a0fb1ec41d147598a1a1b0c1c08758a0eb02fc41e506d819618f488a4ef39de645d477d5051a54241441e086b12b39414628680690b9e05e48cb86daa013054c4e38be317ce01a406783d72591401e248913c9fbf094c7b54f19a272091a3c3c1c9009a1e1a039c07300453c261c086c3105a20e407591d10f6e1cb49b183a3055657fa75ec2cb233d189e07591d10c4d3966362850d0f5e1ec43d187f924160cac881831d02e9393652e805724a62faa06dc46301a6190a039c83d03e601cc06d83e100c53906390871f0d6e4412718c0c505de0a4267fc089083133be01e94fa996320f4a7343b19c9a3d4c82383191cad015e02b90f1076132062bc85830daa576a2fdc5710af217ea5bfd48f0bf52d260ce853d02be5714aed8b7f237d270e2bc83bd0afe0efcaca43b180ae2d241d844b9872e0eca1d8c3b100ae069c2a18721035a520465884b9035e41e484a83a7138512e61d8805707321b5c1aa815f24de0edc6588cef19fe1b7c7188c810972447a718c6d71e12180c8434cff80ae0ec467783551962051c1db82f503be41cc7ae8321062642348b1905099df0d541db839905f60be4a2686df094a58c48414cb1876e06b40c581a72baa00cc08d85390a864df414687208763015c36183b1027605244d043b187321ce436f805707620d7c1aa8b330ba241e41d483ad0dae06b40d38ee90c06147cad6890f194e4484063803d232a433a653c5730af617f225cc079097132060a3858724d2021cae7815d2b9a0af225cc3052bbe12e21d8c05707622d2609d8b490d862686a378c0e897304ec4d095bb09fe152c25c911b105e4f7c59949a18d6656ea1d8c05707321ce436f81af0dae500c0d6818b034e5754019853903363204358872329020ec49be828d075e26841cb86d702be063c28f8f090c063902640c057034e06740cd85410a7206b40c580332baa500c5a483990e721b7c36b8ca70756046c9be82ed051a32043919079121e58d4658851f2b5a008c2b985850d7d32c636b84a51e12180c86290b9084e42f2653c057034e066c2a081ad28060e6439c86df0dae26846408ca68763062c54482410761329e1d781af072d32060c5803327ae1b5c0af818f2b8a137c28f83b1094a3c2430195bd0122115402a89f9069e453486e49a18a72062c01995d5278e022c03b937d04a226842b9857b039e07342fd823a934312940ce819b004626842b885791e3211f42fd8efa9693413428a8149239256a41dd944b2b5a24348904a4589fe4e9a514c45b0d021152217c52d085d1f5618c90608763161c05d9262867f021c718405780ae0cfc51483b10e7648cc28b86590dae2d243ea957325391f5639d856508ba48cc28b83e70fe624fc1d982bb06ea1f544af8a3f14621904361862901664f4a3eac5cf190229142a583c30faa456c5164a45a2b62912640d15b12ad2d2639d92330a2e2a0c32c86d713ce180c52d8b4914a9279e1f382f9127d1fce1f382ed076d0ec651487f324661cec28b8a8307620f9c04a89e7194e32c24f3c6d70cb2180cafc90d7139e0f0c4e443b18cb248cc28b873b0aca117436b893f0762180c78385cf0ba24ae45a243b187660dd415d8a8305da279c6408acd17322dbc06683b099032fd4a3d8b9e93cf26c456689c89363279ca3d89b091cb01149e147f39452196436b87f305e61cec75e85648fe72a9c2868a290cb21b5c39d893f156a52dc1f386030fe62d244728b2a8fe71b5c32c860317ea173c67f81530a1a1b0ca5987f29693173c9594ab5879e4f6c02181ac94532ad45a48a2914be1cec2b282f50d221c842a181a7035200ec8e380c894531b5c17f8aa705f22a2c53a8a290c061cec54195c896932ad4919873b0a2e2a0c72c8fdf012a33bc6408ca7169234aa640c9ff13d632044c84cef8aca143434887250e421ac42a181a702761b0c6778ca728d6273a7efc73b0aca1b5c17f82f31d7b047ca4f4e5995060bec5fc8ef90786304255acab51cb248cc39d893f0a2e0f9c5418095143a256c52a806b1b060f0c52d47dba7121f6a72cc6d724ce2a9c5458a750e7624fc54183e71452180cae44ab5927e0f9c55a92330e76145c04a8a8307ce33bc65389cf19022722677c985196334ac0348b2a994f019c6954c9580d234aa640c3c300da360a5b0c0951a552ad693386c32b463042541cd3f079924fe39d83b691cb1acc09e947d27bd233e2b685750bf92226020916c867f0cfc52e4775a8260e1c19547598dba20b407591d124e64b3219fc057067d106e03388288817103c30143b18166578219fd2b9181d06e6044823e8257524c87587e4816b027c0714057919a015a04dc1350621015e02b8ca70d62))))) (q (q (q (ReplayFast.packedGroup 6 0x26c6b10882d106e03ac8fa898da4064402417c50528c91f861be82cd24d91c7624c86a28dc73adc69582131d0510be267913e857b0df491e41b385ba0e8a0d8c4612671015e02b871d057a146c2b081b1036641340a491fb0776169cb2d818d034e56a40ce944b11f24ec20d9c057036206cc38e82bd0a36158422e8563186e10bc24b8491183e4fec618442f836206cc02b871d057a1b0c28d8563186e158422e89dd085e4acc6188489183e173c85e442f87122eaa0d8c1b30e3a0af428d856108ba308c0d895a9085e124460889b117e910be38e82bd0a3606cc0d895a9184620ba0d8c71d057a146c21781b1209a0524a2583bb034e56b4adc9121039a1fb20d8c71d057a5694553851b0ac206cc2178c2308ba1b0c37187e102ae301c0d889ce8fc32f744df838125411b8e3618bdf13fe317c1c0815728221dd489987e10ff2132c18b86dc885f1c7415e851b02be10bcafe8c2303661b8cad7882f98222fd42e7898d139d1b8e38e82bd0a36057c21795fd184606cc2b0845d1fc2015c36b8605182220bc24886e313634fec60346e38fa6310c5a2841d05be1b8a4c6c2e32be120be3e98309105e26341c082df136120be1718eae8fa7173cb26442f8e3a057c61181b3057a146c2b0845d154e5694a26931b0fa626344fb842f13fd1f4e61182bd0e3a569428d856102be4c6c0d983810d86467c5dc92b3177906ce02b81b30fa6308c4178a1717a520be15e95a5154e015c61181b30fa61b0c4dc8bed178220bc5f349b9a10226e2417c38725651f4e0d9871d057a146c02b90830d861c740af81b3057a146c2b08fe100ae1cdc3e984a1086e51bc09d818f06b220bc50bd53d17c520be3598a168fa7015c15e871d1fc2146c2b081b30e6e1174ad2944d17da2f9c4e3863f09fe2ca4359912a885f107416f85d10dc506ce35981b309fe1c7415e851b0ac2117421785630fa6290c36183810dba20b407591d10e5214c49548bc2885f06cc27f82bd2b4a10bc36183810dba20b407591d10e5a1ca431f853125522f1a217c2bd252e06cc2178bcc83671acc38e82bd0a3615840d9849b092e124427f845d0fa6290c36183810dba20b48e8872d0c7e2fca3e9c4ff0d861b74417911b0fa60f0c5fc41b38d66418c0d9871d057a146c2b0845d1486272483181b3057a13fcad286c307021b7441691d10e5a18fc4e650638d6606cc1718381232d06ce61189d30e3a308c83186b309fe0e040d98bf8a0c7513435984ff0d860e048be82dd1669308e38e82bd0e6e3f825e9cbd318461b1493d4a438a960f0c2e79062942f2cf461a8a170912308a3f5cb2b0ba22fe2217c379085d1f4e27f854b096910be0ab86c509fe152c9d3906d0db906ce23b86c30a960f0c25a87e50fd610bc07591d128e61f24078872907ee14c426a81b2885f1f943f591d10fa610bc39442bd94860af48cf8ba0a32f1b0caf284cf22f944e636992fca267033c20e9138a25f0a0c528512b8ba20b84946511584a24df2840c6c32b6e1fe4a08506d905a20e43d187b706560c541cf43cd8b460f32831c509232d3dce0af8359032139360a492a494e3147c0a4944b2b5a41341dd8a70950b04b4039849c934302ec076494385ee0cfa15eca4313a21c7402b8a851c9a1b0c1c082bd128604ec4d04e6ba1ba105a4a1c6d70e8a021c28f81af2b5a4a94b129219031a24341c881591cd6243c185931120c6069418c91211ee608bc0229210857b021c28f86d71a8a1264779813b028e51bcae0894307ba4c4415e4ef3a54a17dc4194e4d97ee1c7454286c324f6303a542d04d0a2a05241dd8a47289656b44868a71a24254ea523c5152b51290e02b8bea8fb704eca37474b87223bc238ec0571c9a3bcc38e87db2012290c3a58a71252e1b0c1c08a4705c64acc1d18a812c2e1ec2523c6c3150a291c5454a7194de29c43618381148f033cadb94731059290e3a58a43148e296c361838120da20b4adb4a4794e229d436183812b6e0b8c8994a43a52e29523a5d5c714b51c7680487db0e961c7452a86c30702467c52392b31485291e8cf9297148d1d2e80487db0e3a28f452a838120da1ebc89583a28e3b1f6c804908120121f6c88a850907ca1b0c1c0912f0e3a1ac43a586dd10721edc86795eb14691c7639b850f2b3a47ec38e814d27d544be385936314b2211c3ef912ea22b28f4840d08105c6173caf85081a33e291a51ec737091e4dda3edd0090d8628f453380cf08ca420453491150a9613fc1e187db225d42068048a3d14ce119406786c321024456531929714d64454ad950818a1e28f407783e5253d28f68048a3d2b4a298a51ed009210229ac2e7847d0d8648c441a8825287a28f2840d2970e6e123c531937708ee29a41e18a8321a53bce02b8e4d20123bcc4ad8aa72012295480492db0d8648c48408a58a0db1b0c8e8947320da1cb2779cef32012256a779d00925b612448038aa714aa296c2e784751de54b6e9858a5ea593145c2448566a56711f4950c0cf2b65467e1c082cb019a0e8ca3987aea27306dc9c591388e971424897874b0db9465e25a87eb22361f2441793288db7174436d517da2661b728bac61f084945ce1658157233d44fe3fc93849de70f0c779513988ca10fa897c477083a4fe288ac38914790cc619884f6a207143c8fd50dd877a45ca1d2d20b06ea) (ReplayFast.packedGroup 6 0x1b0c61383d70c7e4fcc9c0404790660fac0238aa700ae306a4d0c4e902ba48aa48fc83300ad23ce164915a907719145d6483387d62f942a9804707d620cc9778be890670fac5f281630aa6011c28284730a92155c3ff87f90d864924925404787d626841f58ef717ca152436b81af02c6011c479883307d61b0c78484790a0a155c3ff87f92b6e2fa2419c51f010e126448f92190bee514c836809f106620ec076491f8a3e0da4953819309e65704021841291e7011c0b1851f010e14141f5815f031a04ec47991b9185123ce0238163010e147c0af818d02760fac361946f17d1011e0b183eb123e0fac8258163008e15242828f0908f2155c3ff87f914e2492c47986b12c41011e0b18047010e050c72682fd21d539360b186d71c99412e0b186d7289a3932780c5492c0d3bde1f58be2923f247c53846db8a0a151c35992650db53b9e0a4818a995711e4a364bd189c24efa3e1c5d10f852eae1e186411ded1fbe23a91b50c7e10741eb87dd273e14a43f8416397a20fac52983eb02c640245f2416387d6268436b86590e8a32ac2868be508f21fbc78087ff2416412c0b192ad17c604ec5d54bd197a23b9c1f58a52a0972f9495c8be89dcf0fac4d08be50fde1fec8e8909497a30fac77341638a0a11742ae87ff24161fe4871944b0a22054c1f586d70fb24ab409d8a89105646645b691590d621adc1fe86dd0d823d545e881632c5d2f4609d836b17a20c3476a86292386412a784c6df18593bce02b8be49dcf154c98590bc9847097c74b49a180ae30aa2e6c4611e0115a674182071d210fae61180570ad217341f589a11a623004361851b246256bc3fc9411178934c602b8c02984715a42e683eb0dae06bc2a987451daa0d6477948ad83e6018a455c057146520768cb839e8fdf582c02b45cd87d626848c28a5f0b9a015c52b45cd8b9e1732387c47f0ab91b864168c23106d0fae985927f0ad21c3c04282fd134214241f281af103a0e041c88d210d861b841f583f107e63b9caa087fb28e61fbc065815123e6509240ec70f0ad20d649504773a3de4ab429396048e1f4c2c387925314b91c3e4d08509070227fc3619197073e0dc451d8a2f1e12492483f45cd8a120e0437045cb8f5a1e322b4c5690ee64acc4d085cb00ae2cb22e5c5cb2a821ffc3fc8b35264e1ac492586b31661172e23f8473169d15a63b9856926162cca2b4c5690ee64ecc5904569a5661dcc4d0815f07024c2c32c850907ca4c6c2e685cb267e4ce4aa087fb0ffe201c8e887f90f6e0e8c1cf86c328e61cb49b186dd055622ac456870f0e1a1ac48f9856920fe2cc440e8b0b0c8e2cb41368d30a67311cc596531b8a121b8459952e987ae55043fd929b276d4b6e02b8b4c8ee726841f286d70ee6180c4d085d50dae3c1c3a2855300ae57c416f8c028ee71dcc4d092b3035e0e441c085d51de23ba434a92e925b63aaa974c5d50a121b823b9c9a10baa4acc1c087732be24b6e98582bb05a24c6c5bb47738baa142496d877325d20e8a994d3ef0f694b6e0af83e505760b4496d46e18d86210c370852527e14b6e8f992db26370314544907f0c6e0a640a394faa5b74b945ba48438d86210a8e6c04103bd46160a989a10a12578c8628197239943160a985090d86578c1c0910b105a1d9c96685290dc246148628776a5671b5c1b792a1835e0e041c98ec693434a844d050eb810e17dca74851f010e486417e833f29b6027c86e414b905a149487540478a3e052c02349b187020e7a4d0d27f136226849594cff858a0e8a4d0c6d7035e26843a28cff1de70e441c08ef099ff4c6c4d0c6d70a3e021c0d784991de60e441c08ec7193e32741b4921928a641b467f89a09de71b5c779813b25b6141428f8087035e057ca26926907260e0464f8c9d1a421c2474591b916622e7c3618f0904221b8298dd2db0a0a1b5cb12944d027646e42828b3118222e7c16485d1233e0df43b992e98f6a149c9f752db8dae3934538944d0f4e23b2959c9b117ee1b0c9d9924117862fd40af91f38a2a47ca954d34f0ce126c64d892a1954e4a82952c05714d94a862a9929f80ae2fc2946c5f70e8926c64d8927f80ae300291ec20d2aad465e28287af0f6a308e8e891f5184526c68cb89ff13614846af3882a93631b5c0d78a3b06fa26c424c923d072612a42888c9f1d8e0dbc044921905fa33fca29812d1343025c4d049b18a0a48443da91f50ab2152452b47a78a0a0de4a2789b1062e1e9a91eca3b14b61b0c87f87fb23a251cc39680cb01a618f466a8a58a4330bf4a4e52119476467c52f5203808253ea8cfc37d23d5465e8c4925314e546264ff8a54a27f019409d818a87ef0f5c22f83f6a257057cafe510182ae0e0c93f50bd80ae30b267fc4f109c217dc67f5095972e1b0c1c49608a107118406994bca0db02148365081818a250a836c2fd0259418e02e918899634374b084c4388ea4252611d49926c5307e1bc815724d92f7e01e80a3050655f41254bdd87263bc25e9c57100452ee63b39184975711fc3b24a438276518240dc81b2bde57b44c843cb81421092023c3cb224e533ca2b8046942f117c9ea49ff8a0a0e0436181532bc631ec4fbc7fb2406442a4eec9dd188217545a749dd8ba2173c5a049bf859650824dcc49722792636a258cb12bcd1e9e362815706561e9c8fa877b1319)) (q (ReplayFast.packedGroup 6 0x9160f780030489536e28b8566a46f142c91b4129825a04a40d481ad010201d409954d781de01a45b054c98e863382a59c385275151ce02894ae833f067c0de51af89620f0c55a8d22a1031cdc670506fa35e4fe282dc38127020b2c94247758d921dd27a8c4632b653b9e34586029cd70cbc1854e679c6a0c647614e5591824eb42524e459cce395472283151ea1395618f83131ca9399e7b58e670632416a65dcd7107e242724dcc3db082d26ce00e800f019126ae00d800d0191250e2d393a09183147428c84a4917f22fc16e82e1175922fe4d982df135522ee009801901cd22d600488ba9153118cada44bb861647c409b818c817b02f404388a907ce447c45a83e70316057415a8147224255c2172c63f28c902f645a80870a3e41bc172815902ba02f417981231512051c45d930e85cb021c28f818d028e41bc45a88a9010e0bcc28f84bb05ca308420b83dd018a4c3c09188bb81524e12172c8b5010e147c0c682f3018a52a41728141024652cc05490dc897712ec2cf8599295112ee043851f031a22a425d88bb07b6105c06294729177021c179851f031a22a425d88b5018a05044a18123270a17f40548e6a916b0bcc0e681d1018a0a42454d081010e0bcc53888b9137222a445a48b9839a073c1af8238916b07340e7857b0ae622ec2fe87b8915329c40e681cf0af615cc0e9808705e6147c773835f06aa17f497a87b9117222a446088b5117e118c3628549197620baa31c50528c552ce3c5916d0b3e105aa4fd415293b54540845493803a006c00893eaa91b14142e7855523461b625e9c1cd17a645b28edc6a906193c660cc8551027e091c30e91db09d23c62221d31503322f64a0b8442a8ff012c01280f100dd50962c585b107e6199c2ec47898b1a07241e287bd0f1144d673b82531d2d36c689b804122de45b414a856d0152093a26ac051011e002407344cfa84a36c21fcc4cf09aa0fe2838c38f21f9413e17191349eb7413c7ad9070a43f0d8c1db921f076551f65ec815b028e5182a39c57b0af206a40d6853d0a7206748df815d291d51b66508ca30a893e562a88f94a43f487c1cb546ba78a2f629a5c1472695210626b8840a8cf14142ae5465a5364744220526f86aa49baa30c199299648e40de545383d60ae22f4c6cd0d9616248d385e8a89f114c22b83e101c550f62908702a85300dc0f242a5809e0a940f741c183320702a12d4252852099c1348de8a85350946ea82732a71509613a827704d6373a6d8d4251b6236b413c95389b6309bc6d854259e8236e41368f64865b1b24196461d8c3a092209fc1992ae10016002813ea843574439054158a9211ec2ad53c986fe50fa652c483194947ae1cc80468a670ddc8f544d188f64f24a0d44439a02532c0a688c28877134421d85328883110c22084d326fd49a606e959aa4770d54934472f8e5a48ec222452f8c8a0dfc1659584836f06dc0da84d509ae14bc298844524761cba9fbc3f107893976142924e9caf0d849fb4e3b9cae39741908e3aa43f0d8c290815f221a46a436792bb243e458c11b9567069d4a3e171928f28a1501e0b390fca30718548c151178702445a9fdc15f0d9e0d74ae25117a3a203ac88b51d58e624752419d29b01d620ca2efc7790bbe1f7c2658442a71749243fd938a9f133e241b5464388c6190a624c50518914fe627e958ea7e7043cade53f18a3e56b29f7d56b2a41187e30f9642a607141c98153d988c64fea8cdd19b27b14e1e2869386a7d75334a6453df82c2535a9edc4ff28fd4f5628094148f8b117c3e253d38bc61bfa9dfc513277d4e061c49380a787019c59553bf8e6a1aec90f53a7870218fc9ce52b382ae4aca9c0c0eb277e4e029c5c0cf08de4e9c2ae85270a46132c0da938b2c754efe06695fea773052426353b7a6f64d5288bc1b5036e14c488b53af890255029d3c46f0ab649243fd5333827a4cca907d20f0ab94e7e2fa8706908321043d7539d81d64744395872d0a6255629c6c3810f5e1ed490291d123ea526488b538986b61c129c2c29522de0a429c0d1d101d60e2488b94289b6309c46d853598d9a1c1a9aac7fb0ab54d3e010800f029d4cfe90790f8a673167c40a53278bc61c1a992d24d2a0a1c8a709c13d241d36566ca80fd1c254c864c98069169542d639684d321694c7635888308ddb1bb427b531b8ece482c07587ff26351dee8fa877b2637471429392cca5ef141c0a983870d924cac63d852722154ace364910aa54317cc20a509589f64252932c017003a0ef407184548bd317a43805249a53603ac06781b7036a135497b522b82a606da90cd2dd229d3c262828f08a3e71f9c2ae46e18a0a1b824fbcc7b02a61414361862713ed41ee83d83f1210d10862468420a3870f0c990512f807a44ba8dcc505255933fe1be8cfea36b0de41d1518585c60b2c5d150eb84c23efa871c2d7021142f61ef92c4a15f12142ae50958d625232328c5bf0ca141fe8578fd704b2406a836c5710b061afa825c6b32c413c262a3931c9def0b5c16e8b0a9c9b4a6c07585310a5a4ee2521c48100d24c923b2c5050b9e1c3c23f87ff14861d92614d3b31785247e27880629067033c9d784d50885177e3bc80eb0fbe1feca7c43eb8e421c7c31986be82c7177c20a404782c60fac41980470a12247c615851b26161584616845d0922) (q (ReplayFast.packedGroup 6 0x3ace5b6899905c619645ae9547060e56cc7595667a22607040b3838eaccb598c94b8aa70a2e158422e95a51712268c5b68b5d060e54ec06882cb1bf9598e5b78517246559862a98a330e82015c51c55b3886e54ea90ec50b24394dae1eb95b288d7033c23583d702a64dac91b565b934a0b3c5c85657a8ae338a557cab71572173c557542d8be650b2b2ac6cf09ed50b629082b309e21c0420884190d761ae4a1656538d9a1774383559f8276567ab27c38516b9491e75c92471d8913462a484d08c1b00a430641b985f206e20b5c017004205acaed52bf80da4afa3e2c3c30f89593625784a90a7a3402b24c3350b81590e01a814ea0df04f483754619ce20c4c752522385fe532c82192fb0f72177437a9222a557141c0aa92aaa6c3463435d8d3f26c1513e5ec8396a5e30664a6594610076069a6bfc3c31afd452e23d92f09fe3069c2a1819b1fe1410ea8191650e4900ae214802a97032e0c2478b8089b30f5c26c4c23aa020f9a33dc60f0cf618ea413d44f01d11e2661187890c4658da2cec59d27411e263c4914b04c6188c1288d9b104e3b62731c5b11cc53fe62d785d9101a458415881c89cc717647fc8e629d5b14548fb4dfd9bfa3accada8eac8f13452c12c82631846188c12896371b363aa401e9643040a08a4115821d1a3e3b747448789055e37fc04f811101911e262d883f1005216443c481c90c52410ab21c6231846590cb1b564784a2077a8a5cc230c4609447378e951b363a5c01e826f22963a4ab21c2512a12366ab1fc251224558ee01b81deac7309447d755ad823e0c1a6cdd5ad1b42366c1318da6ac6f39bc73f82631ced58c62a68744ac5312cc77c5625ac4a308e13a8c22ac4b3a7c12d8edea3271a2c8c945d78b62175aac9c0372b25585e01c93feac17582c73782731d2d582e130825d1ced3a7674e82611db956b6ad68e9f04c23b7aad6c27904ca3a5a649cc93226b44d4ad6826d04ae3a5aad6cda104aa366a89acc931d2636741308ea89927582cb0b95ad04aa44d2645cc9304a6322ab0cc3e5011d585eb058e931cde58461338e96ac175204aff56078c761c4c05055ffabde57fc74f82551dbd57fe13782591d2d57c63568310abdf3a4c75882631d5157b61328e929c2714040aa8e1321fd0fe61fc92369cb3055472c540181b24b723ecc1550fb14fb61c0939c8ef34fb41e744418efa212c3bc87df019e18fc22045978b2e0f1ca0081c6abd713340bc536da6da023c01981a4abc357849fc54bb8e7252eaaf2c06908d60412af1d34709ed508e9c0875d284506460a4851503214d4e29095e2a4e719149a9452da4e6509a222c52d0889578e1b28192a5230b2c1d0472f8c8a0f5c20e872e8f4b1e9494855c78596571aaa1c19923914dfe8898017003a039a06ad38d0a3603542b1815b222612849cd80df237e2f6267ec65f0cd233f290cc0750102486221ed5430c8a1fec94d91d126fe10f2af0c7e52536285a949d29302e14e5639d8564a5974b2c9ca55cfa91e17faae6d49d0ab5572e1bf8f00ab8f465c1d155bd82a6579230cc61908490e961d28170a0fb482c83e54e98a921184a7452639f620eac7ec51e98a4202ec06095bb00e2498c8df815923d156ee9d88192ab7329c49f655b78a3a1062adac44d0ca54fde1c48a988c1b16349fb42458b66183415882448baf07bc7fc85d6ab670e040a991329fc71b0c3964d4d9fc60fc46a655af8d86518a7bac3f11ee90fa61bf86450d860fa2ad6ce931d52096c73854918c8252448cf55a98d8629129cdc15d2735568e9608558948b1acc522559ba29218548c8824aa56b174495a5597abee2d72216c4ad06210fd6216865b07e956560ad81bc98770b3417189b4903730b4575805718750b564ec82e118590b4e40d8b6d05a62cf416d898685a70b4c16a89e0ab1f044ca57439d86460e72ac2c0ab01cd40966ce80f11a3540861bb8aba8eb74084812865b204502e63ad80b8aafb057441f43cb87961512ab9c2651e3d194615683291725185e30b8650aad7057c0ad838c934305644d055678d8656daaacc699060d54ee3208645171106ee0dd96488837174420d55398a3656baa52c37f16b9463e8cb83a08bfb17fc2fe86cf231d528e08881bc9ecb3d94a5294a31f613d9679b8f6504b23c8aa95c13b17b106860d081bc9c770e9cb29481f9c76207cb1b4f4786423d1aa90c3171eb5411e7a9831b208d45fe115915483e3009c0f8917f21d91c26384965ca6e70a9c32347278c8a03449b98726a91b1b0ca4655158076230aa85c4790ab553e63a1855ea9d3191420e953f209111162698444a9234e743d7547b859a51ea9c6c51b0ac149cea3287faa3db1ebc9c691ed23a247ce2669272a3370e3c98a47038e62466a2dbc71f0e021c0c2db92c48db3057403c911e8297141436185cf291a052c36c5059a1623dac12f8fd89e9f141c8f9839e9e931664380439b87363b12732cec51c5a0c8c7694e53884e0fbc1e24e4f8a36159a721c2510c75121e32e8439090d1a5e34b94910c0538f618c831d1d01327664f8c9d09ed1c2619d87089c7338e482c8e4f06420c4c7294e399c7238f47b4831d1e9138f618a83231e9d38e671c8e3d062e390a727d0591c9e0c6c7325059864a0c7c18c90588f2b542ca95827904c636aa37ec6fd081a180a3c6c78d0f2a) (ReplayFast.packedGroup 6 0x22ae5d28469973e0e2c5c9846917b1214e0aa86c924e120a65d0873f03f60e2c5c988db11b2214c5ec8b9f0276532c2a3803b23ce28ec8e3948724ee4b5a279c853077646320fdc1fb174249a4985873b173a194c5d1863f1e1907ee27986c911b6236406c81fb17b220a49f5813b07ce2e7c1db8547148a1cd45d248538a264d820fdc2f905e607ea414c13f03f513ce1c58b9289ab34cc1068f1483f7236c46c946b033207ec00592e31a0107ee364832701b207ec0cc81650aa22c445ec8f1925c2077ca658d012c9a04ec8f88b9b173e4bec098854b2c56528c3dc8d2d09aa1eac2cc94b10c761c5c930922306d913567b28f4d062e4b547988ba50dde1bd41db446982764f6a0b2c82908d22db40cc922d17b206a406080bb11561354279885311920592429c6590af215fc1df864f11a6214a26ad62b09a922ae46288c7268e58ac4294469a94a11a41f4485389aa2d8a234c85307320e3c0e080cb01ba11a2429c167222658ac065846988d22dc21f4c3e916ed20d61c28f00905320a441a84d587d22ddc5b88b732c9e1b2426a483581b20664b1580dd02c2232c4648b7925ba124c0d28125006a4f7a414cb6307d22ddc5b8816721fa0dd488980cb2c5611a65b9846108d24a6c3fd94f7099a13567808b5c88d31184a5e864516b90fa626a846907d23acc934930b16ba2de45b994b316e11cbe42387df142d0fa61f484d508d220d48d2854d1d6620a428d815b1902214c75983e50e5e235406a472f8e762db475983e50e6e1cbc46880d48e5f1cbc759485387ca214c06a4829a34a1cec5b68eb30e6e20a44aa8a39146e1cbe3978b5c90532db441489a513460dec7f18641132920d61f484d5106a2db491984e325e120d61cc91bd09c641c2414c8290d920fe45bc482994722e440aa82e306f61422234c4d507d220a45b691a516d63acc41a8997261649a45b48b6708d251ec5ad4835a34a2dac75988350e6e2da43978b5a906b3f8441a482987d21cec87891a510691426034850b09b341f40bc44d587d23acc8d284d5261620a455c8aab156e14243628ab109b23acc7f08565141212440aa87ef1565136639d84d916d920a641491a51d660f945c288ab16da1ceca808b8f07862ad477c48aba34a2dac9858b9106f252445ae4835aa0220d2414d30b1d66154c28480470e7643c4a5b95011052055c36288ab146e28d43f78a3291571b149688ed507ce2c2a26cc6c5246220b48e893c9155113561f484d90a36158c8d28eb309aa26944b689970d8641444d144d5a34a154c26a8aab16d620a602b8b6489ab146c2b190f116da3acc1f291a509aa2ae455b8aaf0a120dec82744d58a36158c8788b6d234a3acc5bd855309aa1b141719231226246d226cc3e909b228242a991a5115628e226ccb0d1d660f948d2850b00d220a455c8aab02aa4d7c9b786c50e9e2abc39b9081195213645594829961a2e04414908101d2267c7024829961a3acc8d2882897034694759873710512c368d285532b2e25b2414ca31179a20a45b54a3182a64dec91b48359f123b523b7c1531d79173e1eb84690c7e53849b843f980d2173c2419231106a20dc3e4876f07f1235e034906e8a5f0ce427b44d59722015c5c143e989aa2d741f4852f26162a9c8d28a39172243c4a9c8fe1271a19045b683030c0a2c3424882cd0ca640e2297c3e911ae1cdc7f0852e91af0fa45ae852f21e24e348d2830708ba3acc46b88d5134a2e44b2d83e50c8228c406a8ab8946303346fe452fa34a28e21f4c3e916da43c4916966114110fa65ae852f0e6e28c41f495f7146d0fa61cc83070d862d7428d815f271a1174759947b07ca14244d182cb07d210dc5c095fd24f62e321f4c6d72a76194c5c4900d07d20d645864a3186fe0e6436b8aa71d66011c2848a312a724e345858b0d08ba124447983e9171128c651b8a0928f649a42348a348a5f2d747f0852f26163acc2b28a3708ba51ea297cfe116ba0dfc1cc8955059614bc51b83070c824114329872f259228c2397c48328f514be7f086c3252e28c48408a351466034439744d5a6f213545ae8eb3234a14bcb3789a50596592c22e84830aca1cdc5c8566fa34a13542978ab916ba0dfc9859491172114be7598b5d06fe0e6426a852f008e4c2c55b86411fc514be26a8b5d2bee14bcb37925312d959be82d82cb156e1cdc75b452f8d860e645ae82bb060e56f4840896d0a5e2aca9bcc4d526f1592e55c89a5019a4e0403490c2a6f32db439d91a516f654043618aad02a64de45ba473d8d9e0d6c39e4b8b8d9e17d41ad870689ab2e2c0b3911316f23acc1f2816d0e6e4c2c84084d51a5601a44cc4b8b97163bfe0b3911297172d7432086591dfe117499d966f16da57dc759848308d226949348b8a9fc71b0cb258fe2a8f70dfca3d4eff96ba190432c966f16da0b340658dfd060e49a408c86531dfd59be39d85652b6a3c32828d37b20a14f6e35986c527b559b636495caacd74fb48e556698a361d0c8de52378ece48da7a7c1550a0e15747a796658ff61ffc3d1920b06560c54a3b566386f64e7e9bd92848e7b146439e939eab6711c4ad950b5a3a24a6c31f8471216956ce1c08440ab2f267402b89a4888318fc22080cf036d3ace7598b6e9cb30dec72c83a29d67599428b9663154e363cad28561234a2db475995971715)))) (q (q (ReplayFast.packedGroup 6 0x58b23b9c5070ee51dd60ab877491c3152c9ab48d5a4ca036a387c5030e1d230e28392ac85671b342dd82b2914f11eca4f48a585c6307c1d185270f6a22468fa94508fbb0e3c0fd83968cbf00fc66394d127fd164e2c990ec8c9b35941048f5c8c5b11844fd45fba9fa2594547847d14f5173e2c9862c8b9b3c142e6865f0cc63c0a2e6ceb10cb63aba233c19900820734a0b8551037e4c4c271814f03523cfc461443d887a3a3c1508e84887b0a9c14d8ea087eb3a2475482a71dc105de7758ebf1d3e194474640e58ade4b9a06dc177120e036c072873b0e72243c489846d114903960bb83f5008e23ec0bb83f5120e2174072890f08de4e2c1be88da81cb154c02b890281b7036c0bb83f5008e173a06dc5cf01b603944878907087a23fc24c85cd120510f61fa80e5121e14140bb890708ce15743fd929b114e240a072c0db24ce036ca7c8177035e241c00e801701ca43c447f885d019e003c00b887b011e285a06dc3f5087a244c0bb83f5120e363c48785051206036c9e7443d92261b5c21e45cf82ee06bc483801d002e039442e80cf1c0910f647f85fb25f105de1fa85cf10f6193447d8897087a243c7ca870b0a1a241c1dd83bd0fba138c0a881670ac623c4a01891306f6473c09d863f108621147f185c9241605dc47f47dd912e10f448783f50b9e21ec7ca870b21fa0dd49b188450ff20eec28686c30dba1ac4ace95671215193644b843d121e005c46a45cf912e10f4487857907ea1b5c0ad85510a36576c2c186d50ac206640ad85510a36576c00e8017037e06f419c80e7022e4eea2c3c7dd108a173a21ec8970aa20fd436b864d112210f447f851f03322d6a21ec89107ca15441fa86d7120e0eec4708199245a413498a858716b6242c1d385470879238651b889187ea241c44888ff245a23c4362938311b522461fa890711221b0c419882f08c2240a448c8912a56242c87f87ff24160fd443d850528ee48b447848918d620eec21a464d91f6241c1fa8505106615643fd91d10c9920ce2a489028c9b1b0c46d852d8c8a0dfc396444188e211021fac3f5121e469448d43f592360fd4481890708c2152420e83bb0c9a54fc266872d06ea4634485852d01960702326c64511b5177ea329354899b11842a484cd09a6155c9de931e87eb0fd444b864d11c2241c49d846d0bbd036e3fd929b01b6236a326c91b07ea241c23088970c9a177c473464d920e225c32684610a92156c3fd93a708c215242ad87fb2536036c46e464d8afe15e432689070c7e1cd478643f587ea246c4838997125a2244419890712360fd44cb892d1149237e2a493b6914f31fc06988da914b177c46d4891914a229c9748890914f265c2ef88de914b265c44e92e91135227eaa093ed0ff50fd648d899507e922462ef88e09067191444843f587ea005c00e80e510ba154c48383bb077a227c24f851d0be6105c03288a7112e1cc41dd918d08de240c48594270ff6201c41987630c7a501408580b305762e0c465489f877646342378e03112e033c711890312160f0c47f43f5920e2174237855307760ef42518aa9155e033c44e88a51132227c17183f5284e226c400863f0a3a1044412941e955f154c2518017003a0394483885d08de15fc2bc89130c9a18fc7124aa98e6a154c2518017003a0394483885d08de2aa40678aaf11492aa62378e26932b246c1dd918d001e00845b589030aa221744838c9111e2265447d966d11b526561b18aa91329177e06986450712177c0db48a7819e2dda21ec0170af2080c007857106be0624300916d0f7222cc45386c308792d6e8f08b5a970718dc34d4b819f9e3edc1338f2891ab1cec919856509c623525bbc0d111212dae0a78bd896d31afc71c4177a71e05da5b3d1bd0e2a3e523e7c8a300ae24e21fac46d284e1ffc3e387fd0f9e151c28183d7083a0f0c1fa92e896cb3f6480e825921612d6e0ad8c80961b126c89e4ab7a5124934ace4ab389f64472557c9070afe15e432c863f0c9a128c8724aa981de241c2bf801d0af2005c0fd80d10c8a195c0738e14947f15e400b82029473152c4a24795a42a1e5251bc15b26fd28d67ad8f47208d28ce39f8e56932b007400b815b1329227e1dd918d113d285e0348d16934713f43f8499f9922466a4cbc4991c051e7e3cf8f06928b0eec8c68944932b039c0e148d5a996563c8894231846250a2469d6252c6d231e367855102ce576a3c1c53b0a6e13da315c6090b2618ac3c1862c898716842c44469845a53ea21fc04103c507ee21f8ba308d2130c46381fb07162f64aa1813b17422e4c4d48a3b02aa483487c48c788d22e941c587350a261aec263918d0776010c38f8d3f0e4a1c4487788c7258a1b3437f85e327fd231e0e68f8c88d310fc5d18469118e0e2c0fd837513522e4c5cf8ba5090a1b2427d85470e6a509ca2487fd0e16446c5ec871f11a304ec84a48c789862e82234c4c308d22e82462ce9d1b4922ae27f904a905346945df44c38e760e2c5c9843f174607ec4d491bd0a36146428b8a3b174a50745cc443f905253240cc843e81e703cc682443f90521d0c21f81bd09c646f221fc1fb117620a43a196692a0234021fbc3d7078610741fb84c3087d214e4298a1b00d22c52429c06700d628fa414c82917422e94455838b17261ce4aa18bd9147604ec8f8945910a5) (ReplayFast.packedGroup 6 0x50e403f85e10e421f7438592c5121a2414a7489009e2308bcabd4de18d121ce4a8f4dd1814609346e5d00b0e41371e2bb85dd0d7d22d668b8739116a345c317824d015b092c05681a89b6737846e882671b65345e39c958a9723152c5c84d05801253ea58fc813116b187439045b58d3e16d4351443d8e221adc38f438b9e223c4c12a8f14866f0cdc7c882531f250cde133825b1f1d08361de8f4d01b5079e370940a822f095c12a8dee81873414061811704ae345a08bc0c31fa609b46e540c384de09c412c8dc680ff01fc08b82ff0e720edc1a98f650c6e1c9423494fb0186048a08bcf5b05fe1ce41db83531e420cd41c5837504a23d9417f8739261615a45998a99143a3fc4076c13b0ee501fe79088b504a201fc0ec838b05fe1ce408b94a1076e323404f8337065e0ce4076805d2c9a13dc0f092f3097e33b20f0c7391fe1045e9308f21116a094403f81d9066e0cbc19c833506ae0d4c39c82ff2616528408788d32c9a153c7f8820d19da068c599871908a2113c27b84bf022e0fd421e9460822f2c649728b1e80ff0e2c17f87391eca078408b849303ce503403f915883cf167c2d294ea822f31e48ac924f0b3e078434d86a3022e08fc0f981f501da079c32b41e1aa0645540f0869b29d615ac2b68656916b3c841c582ff0e723d6c7c486372a0e1c941a988b508d253ec00380c328b603b27c4cf5b0e7249847b2c35320853d6e79082ff0e723d6c930833506a63a427adc2ff0e7218dca83956529ea1c941498357126e39cc30f8713188539b63718b0a841b075c68c8e71041a39b275bc5770da657a2748cb0b1d6e3a442b4820f22aa3c1a2b4c5691d6d3d3624984548bd31484b2991a70bd250f274fd00f15b9375628a8dc0886311d41e184309b5b1e246ea8dad1d6137563c48e9e9b5b094c73f4cdb99b636b26e0d1231b81079e2b681e69b83595c8fb4dad9baa36b413b95729b5b36b412f8dc09e8f17748d34f41827a4f4279fc5a92819238620e88e09e630aec08180f71b293c161a883ae9ddf3b5c1908eee9d9b16ecab48f049ceb3a1c766820b1ce93cb60348a9c9e331214a1590f89e1b1214a4e90f89e0b057c886911f0c0519ce2428672969f1b7c5a74f03a3a64b4a1a8c3511ccb0bb450d4cc9aa023f840a74a1b9776286c58b91631635286e50d8bbb9d8a3ae49238315062e38b49018ed28e8f15dc3a34b1b9d8a39d418f8e2c962f3b149f28ed2961f2c3c4c8847913152c3e242847b169d286e50d8e65229a002ca7d4a1b8082026c2b7916c8f7f1df442592d286a3286c3a087bf075a0e9c50d82ed05ea0bcc7f095011f1248cc26f84e109c6145c2b2871f0e4218c431c84a10d7e15dc354953106a245ac0ff845b0026150468047bf875a0e9c50d82ed05ea0bcc7f095011f1214fc2a18d8f237a15948f084df09c2138c3df4a95a7ee2c423dfcd01034e004c09a87bf09420d44664845a94372eec1768a1b06aa3c145884a1b97760bb478193f71e062eec1d682ed14362a5458d8153161e0d5c58f8ee50d864c0c2a48b169e070bb45888bbb05da3c0c1ab8f05870a2c82781c2ed245a0db267ec3131d852eee1d695d8961f558c67e8b0e944b288c1e18a2495830c8cb104abf81a249ca414d5390fba54e428d9315234a158c9198ac1154e15845ad84911052011c55f8ac727b22b0a414c829172a2ec49d48bba9e031b0c282882f1d7f1494a6c4ebd88ba519a759c7fb282913fe89f84fe9bab336c7a08fbb04ba37525add55d16b62f041c18ad29d43567496c91029d3b142c3e3920b260116462c8802d07893a3e32d9374889b11342504cb98ad632e2746c6b50d5d1e1e0128786976f144c27b4ac1976e2e9c8f58ac08bff167c11585fe9d0b207c04d859a806300c48b34e578ca23a42729c7d90ffd389e0af923a885b12bc2164cfd870e2a5267dccfd19f5389622695469c4714f40d444e989d2136c0c941e5845e0792152c5b10549385601c8c209c0b163c10585b10bb1380e1f280949bfb0a9c91e4de98306590a6dcc68d0949361626d9632890f03e421384869a5b16ccaa986478b96191a68bc2551bd1341668295ed1b82098c6e74d059baa3eec130901899b7336c134827104ae3cb266dccdb1b72094c6e54cdb84b209ac6d54ca9a40647da63fc56b0ada193a620c481090a3102621c4a90a8930fe00b801d01c52e4627e925c971f0cdc19c8782971b445c3fd4aaf955e11f423c89e8955f278c2428c3e946b11dcb0f444f8a9e139422785448fc70e8c8ce872a8b37166c8238f5a8f7f004c00c80e28b37548451a41ed8b361afa0e5c1ed22ba072a243caaf07de1efc3f1848697130e04a484b8585964e0406690c29707036c5bbc48f26b5239e38a959c91bb0fc46c24869803a005c07189c290ab07ec98a4817902e249c46e82cf10bd205e40b88e7059621a240bc2cd05c621521e3c3f1078d202e2c585af102e202c2ec4b6b870247b25add55d172d22d604f88b489ff11d427f4a438a16290a5a4c50d28ed13ce39884f2956715248a545978062165a557c5911ca52aa61bc902094f715245594a398a9228e246ac3bf11a9270e4e180da88d300dc2344a378512336a50bc28f2a3102be057917493f70b2c1608b6c932b142c9b449658a722d2227fc4ff238524b627f8c42920f141ca3c48f18a0e)) (q (ReplayFast.packedGroup 6 0x279e46689e68b2310ac2c84e8d8d963a327cbc11924d53e4605f96069f1f0f948d74e8f87ca535a696c2111ff134461bf95c6934313bc4d041bb8a9e06ea4b2c731243d06160c28964948b04f452246d38b5e3a3a079cd11204a03dc079441f8da6107a368d0dd0831107e27886d1083d2ade21c82b71a591cbe8918ab68a5b1914397852c9f13107495795e49e8b112c27b441d883a3d12591c3bd077e2c8a7b2c641173d3d6e0338d1c914b0de44524f4d81b6124c22942ab8556445a7a2c45f26b93d0e8eb94149e432e84969919d0a65133632284cd2b95115622a80da87ef13f422f83f69e3b0dfc5d24f138a865522788c38115c13a4e13b8da09d230dfc9484b5f8be62d7a737c5f30a3a2d7a736c37f174111161bf86450a5a111482442ab85564fb20c9c15d00e2064a731cad507862b5a401c3d708be200a6fbc5a3082937b67178ed909663b8a6f0c29319de0a526ecc13b26391d7e9fe80e1004504163af81049baf45840e448f38ba223ca6e3c15d032536eea0a87fb27022e7a453c0cb114d351601b8290906b1b2441a453f8a7e1c7a69ec4832cbd1a8628286a09a2f0d74367943c99d703f47534ce38d864002641c2f507692e062cf85a90e090afe15f918e9687370c12685689647116c06d4a3f86c64222512c0951ac922d61bf8b9e8fcf11b4a3246e386f6141c1cf86e3238116e628391cf0b7205544228849241647d40bc81030ab908de1aa85210e6a1b3c8868707076e08dc50d47a3871219049ce46e38a4a4ca2350d0af0caf1f9c9144601a9be161a2dcd2c7239d15de5128a2087d70fac2bb8f6304f236da2bbc27504ee379a1f5cdf71f0209cc8534373aafe133a17fc05d09ca1514227958485d711ccaa042659bde42c41328fd8853f469c3924189839a074c71c41818a0e568a02ac37f11b100c61b9873900620bfc17580550d120604096926106be0d8c14f86330c0218dca8181891f190dce01882eb00aa49841b1835f053e18cc300857706aa0c320c4c63306e6371a0c0c055006249841b1835f053e0bac31986010b7215dc96f873900fa060c0c081890f064d0c1f541e18d8a518a02ac03124c20d7c17586370cae015417f873906aa0784748465780aa0bac31b803124c20d7c17f87392a06370a2e0c5c10cae099c1348dec8caf375c80d45c19ed23d0c1368dba80ab0bac31b803124c20d7c17f87392a060d5412680548977094c7eb44339c6e0c8c7a143739286413219fcb81067e096c37140558ad2015219fcde11ec10cb635386d485d70bfc0188739076a49841aa836305d61a8c24980db065a1a6c39087130cad0cb639c87250ad615dc2bd86bf0a2a1c841cb815b1bb10bae39c872529ea00c4930836306be0a7ca1c86012b56371a152c35f278d0a7e0188499053e1ce41b1942c853f00c417f833f010e126428f8e271a8a1ce405e80c1097601fc10085730b0a0a7c95181490d7e3e3214fc03105fe1ce471380bd09320cfc060807f0a3e021c25d95c102923912100c0c1010e147c9888a712c2500c668b803083c355bc641812280631ce46758031007a01fe9278ce30e4900c601881e105fe39c2018c031116a078473740318e720804675807f006201540f082551ced078610088b50e7201fc675803100aa0784129961083c3080417f88b50e7201fc675803100aa2df42c78dad0c66188c058865901de0a7c15281e1004e0bac22e849b0932124c9d083b506ea0dcc1f882e906590dce809825b1f690cb65a38b4314422d04591841d0a92055421987cd0f460cb2175c2ff116a1ce403f820119d600c402a82a503c2009c5be829f0b1e36b4319865901de1a8417582e90b820cda175c3e507e60fc49d0902885d301342d894c2854b1ce403f88b505fe2df414f8dad0c66196408e810f076e0ed43509649066e3a4c2c7825b1c221b8c73183e507da4e84809429f85fe082c10b8337190607866a9825b1a8d015617f8b0b03c20a7c81d820b042e3e5c02a8d5c853f0bfc10a8213040e362c02a8faa83c30bfc7c28f450432083c69e8f1d00ab047402a93310d4100c667582ff0e72080403f83990cb203bc102925f07ce10f418681e1028a0a7c7c684c100623dac7a2837305d500c61528313203a42ac018909c854b400c83390650063163c018429f80fe1ce492f83e7087a524ca8082ff116a36b4152823d053e0474044810f041a5314174825b1cda2e02174ce6d0dc50a960e78a3f24b207dc9f5429f85fe2df410283990cb203bc11e838b023a0224087820d298a3c4479b8e09054a0a7c1744f119bc239b648688fd08e6240214fce091e6e0a7c7914dd98e324b1434d85bf0b7a1e0a675c07f2996522a482c4df09c2171a08bc117203a43ac6ec420d877e083208bc1171fb209b46e642018e720bfc482820119d60edc788812c840308049304de19702095479e46e39f9e094c80a420185fe22d439c8569040119d633a86e304b6099c74946e39ce2095473746759cee3a5c1298ea88ad353c42b48fdf203915a683582551e8908064828de10cea18bc39c807f05fe39b4585856904021b8a736c4530e7250e41f385e1087a23242c44453877a0efc22980da9bc322d403f82ff1b5a3c840b28396920b22d417f87390d12378408e83b71e2224146d68e6c920b0bfc39c83b506ea1a2424980db0936) (q (ReplayFast.packedGroup 6 0x19260328f188bbf11bc32285de853f192c324829e8be717cc38e4ecd8de6391231ac635126d311e23290e292eb48f44ba42258cc20892129c2fd20cd000612980008b730dec2dc447588ea311a65ec0ef214d32ee257921a915b162c65e416982d222b2087c10f19753a363888e8c88cf0ea423342e984220ba2100cf59040117a639885e89d1f3b34abc438b82da3a3a17fc4eb05fd0cde19b838a8f0f08443c34eaf875a3aba3e1c3850f850b2693e82c8a4cb3a743ff4b6b87022daa296c6c30a5949862378c26a35b0944a534b6b8f5e2dac07591d10a4e14948d6525f89f6557a92ec19721f5496e03492caa4af120423d8c1aa49f3c3c4e747c589fa1f12871c0cf24921d7405990e286570cac5c850bb872242ea923c2dd256d3c3e285854b027a0f0c94c932c9c6b38d4b148f0ea1af01a486b515d8d860fe2571cae32a7a2ba2845d5c52a9e457275fc15f06b2063a00ac199002a005c9b6401583324db48fc8007002a01448af4a458a1a1b0c52286b31d7d400628d93e69b47015c5ff45cd889a17326cfcd1b1d5e085c7384d1d9d56368c07e8d2099d734746758d9e92eb422c4ba4421884240024d1c4a7134546de1ae91b6a47b0e044b947c58a961f12681c0fb0202340a6c8c0ff1b2148ee9a285609d234e043d78e9094ef48ec033806b14ed48ee4f6806d12d125864b089529adb4c845154c3d88f6262219ecd6d18790cee19d833ca46f04f49a852298c5a28021e3c029078d488e232847b1865487e0879472a43b0a1c8f64c47988e313c62c845f18c5486e0cd8544826f04dc1854c3da13e35a41f890968d5f4b14357910488eb30f423a5215806e45b20cfc161033d48360cc839088ab0ef41df8454a3f30044a2051ed8146496a8f5d5d10e3d479e14d81c8a3c3003400f814e8dff1bfc2e34f498b423d22702d60b1b4126468df93cc840f26441038f9284ef09dc6f744d589aa3cdc6a98217202d22fe70288bf1aa5475e128824a923f13d448f4e1d9c3a096470748bf917e4052880d1011d51474e7e795291bc93eae2e794751f5520fe8b0931880a7014c41f51c3806e53ea4c8c20713223cda8a5c04d229546d668f8da101fe3b6a8d7cf9f1f9e0ac4851518ba2d6462a853c483155d428618180c5061126b67b3825f1fa9255e4c58b4100d2288a429c853135a255a6b6cd6d21320fcc6b34d6d87da0fbc6b54d3388ee11ec5a34bb7976e429a673cd331ada097c6a440b599ce027c05a80c900762f6258ecb1d214146767e58f5f04be423a8bad1cd03592ede7b1825f1fa12cf62548bb6963b3f3c12f8f6093c32e3c1c849918412354a45fc0f91c21024e008800901250b1e4c882c5117e0b1c4f0499193222c7459e51678a3a459c022851d137200dc8b3516b8aa2578a8b3d4fb2515457e9a39112838b4d1c0e24e059c0a35a407d8d14a20344046ff515d907a0d3a8a5c02500dd44fe7f08d8f012944c604880950a4255f288ec609156d1d363a685b28f23040c76d46ff89be1bfa122c7910489440607b8d1e89ab135469982191ec5135610a82131ad5081e26a8213040e3502876c43721d70f9425045b3854e55322d7c5af0b663e8270cc3e507a1381608180f71c31191e2d986472aad186e30d8804880b060c9e6422587e634b20ffc22503fd07be20291568003085414d858f0b623814406880f22c21e040f7800121d9439633c93aa867b0cf427b5071a0e2310623d8c408c5b18b44f945d9853616c42ec87f70f1937f63a48dfc8b9737f42e58fba997b196c65e50cb84521e2a1e2c5a50516564a05cc02d01720f12861c251249d425630f8290a0e341c423c921aa113060c0d6507da42606a2838c9f308fe278a835c5a327410b161cc82c4943f287c50850698a024cb2833c0891c5617dca555065a2c2457a828c251019132ee0199084988b32ec8554475aa2e311423a8c52a09f11d44f84a63939201b44c24a1fa54a29da4aec95d14c601ac50f4abd957a28440358a069e5b284c23b8a10935b26b40368982957b019c79649db957a55b406680d313b52af64ba8ae701a22af2825d2db16b141265eb805717c1398e02b89f09677398c56d496192d2015c4b0461f8c2a187c8c8824e85ab0b5459d4fad95be0e045f645d78cd2162c2eb46519fea41a486586511f5905de3c48176a04301a428587c724164082823c2510e46402c6d650458f123b7a134c2691ced3a4e76f8e931ced40ee1288306986b58ec0ef8041031518065768ae715c618045754ba9a8e23b1227fc4ff27f11ea636492d30f524402195c31d06552ce61c392b293af4bd432949879672261c03689d6967301a40338b38907720ec320863f175120ee41d8c34a04b0eb47725021a6ce4872164c2c928a54066322846501a256c2300c6c30c01400e1d483ab2009400641e91f88f871b0ca1f92570f853fe606d80dd041a270a12bc25104a6095c73b940f1b413f8e25494e72bae13da3f3c63f0fcd3f7e31891050be226e2563cafd0a5a2b1a58ec2cb16392b2e1bf89a8858b0b1445f4839959654e454e474f8d86143472c837b0fb251dc422874f0e5a20e433192ce9faf0dfc5d14fd380d201ac50e480b8cb6202a7ddc5b326e507c610481f0830b060c0c2445988a611627dbc5bd0659320e39c8c82890f00a424343c78b1a0f1a7d5c2112849) (ReplayFast.packedGroup 6 0x14f454482f3018a4b0c31c888921290bd688788c282d70bd40b594cb2bbe031c1b1964d06ae0d8c0cc8bd90d761bdc37386b91a024d3c00f915f22d622ec85e82fe86af0bd41b0816b245a1cd4a6592b319de3e3217ac16b17b2532c06395df245a15441ab82f50e7218dca5d87250e261c4435884c1049e24dc6f081cd045e08b40ee948506be4b84351869b097e117431e8fb706da0ef4640841702a2243c1da8f01111a24f4b018934876b3c04438436d8a764b142df916a86af05ac5ec94cb018e577c0cc922d0aa20d5c1f3835f05da23340a292b306da0ed41ba81fb0d3e119c3538631051e33b438c8f951886109448694ef22bd1a9e0a294cb018e577c3928721098212fc3898937039a08bc11693ad094a429c9a3915f0ebe279469286a700d22fda353ca8f152234f4539446782d648b41ab83e706da10f4a658467051e33f2233c16b17b20d5c1f382ed119a0db41da81fb2bbe119a34fc1452bbe216c34f846713a11a7ea6580c72bbe06642a88631051e3e3438c8f9518864d1c8af875f0849119e3928721098212fc389824f126e08bc10f822d275a41c42528fed206a0a6c7d4436d82d648b49598bd908ce52545ec83a908ce0bb414981d1088615fc49b435782d648b41b6835702d62f64a65922d262a550c87893c103064acc1d483a723c655bc7c680e50f722cca1abc16b245a0db42a9816b03322f64a65922d0aa24c54aa193c102b6061c0c192b307520e9c8f18f8d1ce613040728937275a18e438c9071094a1afc17f8cf902f31a9c27b416b9ca605e417a87390c6e52ecab287250e261a7c1ab83610e821bd437b86e71bc21a8c34d816b03a20a7c8d3893722ce127a34fc17929761ce431b872505ea394c36e92e10dfa2b74358882f15c2141c358870b0d3d1bf60bc86dd25c21bf460b81790e7218dca5d87250dba0d4c97083e70d7a1bf483c82f50d8620dc385890d121e2f2c96285e10d362e8431e9561283520de37e81790dba4b844e846fd8dba0d4c37e8507106e4a2c976483782f2320c1ba89f68dfb394c53086dd06a6394c37e46dd82f252ec39c86370e4a1c4c17a8d048d3f1b0c36e94d9106e18f48fa8ebd0d3d20be50c960f14251d962a4882e883715242a38bfe82f3394c20d835706c21d040bc87648ee304f40c04765956625ca0bcc41b06c21cd43a083571ca605e435d918d098e1e2c8f88f8c8d2718c4882920927a505e6349876520f2303c5998a5d17962ea49ea806702a614043648317285e05e23b2c76525ee4af23b2c5fb1492237c52b469393a2274c4ad898525ae26da20dce5308360f9c1a988cd0d262b844b98adf15ba2b5c5068ac90eca43d46cf8ad48d271a4c78392dc8d271a4c96e960d0a0a42bc3ff920b0ff2141437e8765237230a409d8bd48dfb4ecc5244693a5da4ba220dce5308361dc44669233272a1cec28b86fd227e2a0c3498907157a362a483c96b130225e44e795c912ed1dc620d8add08361dc47298a9907322b844838a758dbe2be2483c4850ba24b5450985492b5d1dc64be896b130225fc4bc86c32a25106e72992e70836233491993950e76145c37e913f0ee1175653e8a8b14ea01ac2ea8d7e8ee31dc450e8b35166e45745954771920e4b1c3f58770920f297c6088c0317f2019c7c7477185c23aba20dd2e71ca60e6496e8771143a2cdc59686c302a6290c8d1890716561ac409d882b25ca106a3b8d2f518321dc453052f583da4b42973d2e70aa6275402b89caa5db27549d989b6a5d3398c50149f38dbe27ca973c9d513a626144e88ce3251315244e54ab395322acc50651a38a0a4b4436e91a3215d394e1aa8e5325c60e641b1835f06aa43c49445049a0922b3a731ce6312f907b636181eca5134b74973813b02924a2496892e916421b6c5e45289982613ec2a39288a5d34f6c9d98adaa5cf4acc0d392e729f61fb2973d2c322de38e2971c0c72127051c0d64f5fa0a63d7c18d9092a5c31d0c61146358ada077431a4ab395ba2b245598ad6a5bf1d0ca8052b78292512c95b52c7982629dc96352dd982e49fc56e477182a61dc296bc1550ee24bdc4b947718a0e019c3b890f8a5ab43e40f687ff09ae5022968c6df18054b1e5fd8f8f1809106e4e78b310836304295eca49136e2c845e48ac902a64bb295bd3f122414ace8f894ad06154abe76d866d1db93c1e5708a6125ee2f3a682cde1049e3414a9b4e53872e320a6cfc5111ca5346659b836314391fae10287ea83db14142e892bd215d039607281ec8433367c7838d19043239f254ed48d153931e60408123025a123463c52a994ee34aa6a2cd452709412e8258aa2a54b58144614eb3a7023aca94cc9a7071225c2938c6df14f910be21787fe9e0f367c10a82131a4d3abe7578f06a4033d7c18c90529fe32b045a4c155169248049384cfd9dca3fc474190ef19f94a4602f94e68fd717543f55021a0421ffa945cba5180a13445e752898ab21fec570937b179d49f69548558a4ef0aa45ae526b8f462d7291ec645292d470e90191c30315400e8019072a4371e8c51d4b1385c22c4a871c3650bd1429e2bc857f0c9e114a833c641292d0b2616492d28bbf03442ef4b13859e2c4a201c6e9080540ce39c964099df520467787249eb3196c8194db19b62048a6e8c6cd25f9370e2b48dd11b851c7603382e11e31)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fc1cb40bd820e031417990c92bbe05ac1db873515120ad48df80bd244e048cb1e812c8b7f11fc0f64093812636c227fd3f91801024e0498d45049e18542b6921505310ed6474907113d2413c5004351a3b6488418642f58a7614dca4792c485db16fc83942b9a58a537210dc5150f16515ca7d8eac83d73c0c85741e9a76630620e0c5251671041e0b581070e6a0edc71d83b2820f0ed40b584ff0382041c0f48c17127e1cec6c782ed06a2025453b8d6483d3577c87892e312a22c1c4a7915f245a2f6498a885517c2316c0a083750d924064a778c64820f070427f816b2066041c0f4854d127e48cc9ca90f10e7623346c782ed06a2136c27084e30d2e025455a8f5b0ba907a61cc86de820f05ac36e83b509fe07040f595df02d640cc56e922d29962f6405880c70d860bd4167821b0f4a0d441ba8641287e211442387f90ec21e6c083850d02d6400c806940b0e8e43bc34f41078c820b3c44388850bf6289c8af915b0196172408381e905710bd647188db0ba107ae87892e303d648b45ec931510aa4f04aa181410d860dd4065943f108a211c3fc87df0d4e190c41b41eba1e207ac5628e9f1a7a2bdc577847d289a23cc55141ebabbe05ac0f587a521e20dd445088a3158a513c69e82f5237d07ae8788acf03d62b1210dc1eb179507b6361850528c6149442141c189fe05ac81981ed29962f640e08c1903da532c5ec816b206613fc0e086fd245a086c36c46fd91b6223236cca6121f21fecb288bce843713fc24281ed299602c442a93c12a860b3c065841b2b9907062a9839925a248b410d88db10aa1f740e087a52a2a032c38e887484371b0c282922d02d60b3c37e821b0f4a0d441ba8835287e152442288490ff247d495990f90db2293210dc5050f86086c52446fd8d86141498a954306ea106c41a45d18fba54520f6c4ff076a2b842a9816b20660e6437e8a750ba207b43d2837515761b0ca1f884923ea43e43af45d18d861414937841b0ba21e941ba88351575174624286c30ba2518a37ec55302d640cc1cc86fd14e91d7e36185051416284c2a488348dfb121437e83970f491bf6a4488f31575086e87c8801104a1ffc3c78485256a1c7415b821a8db35884801869f862e3fea27fc69f076a05ac81984ff0dfa1b6450090f10e7623346c7875f12cd1bf634f816b206621b44388a0323ca1cec4668d8f0ebe25a236cc3b50d3e13fc916816b13a224fc919835109f21b644d4469f93aa26a436185050d3e0e640b590330aa624dc91686d90f4a0dd4a1f884923ea53cc4e546d98f8626da34fc3b512e513fe0b59033130225f44bf896f0e761e8c1ba83b2876b0ed439a86fc876b05ac81984ff0d3e1b643d48c17127e4e5439d8d8f05da0d4425083b525511ea68788c168db32e947598c048d3f275427fc69f02d640cc27f8d308d3f13fc34f87a917411a7e0d784ff07121e8c96e44ff8d3e05ac81986d909fe1efc5d1838913ee297a3dfc505215e1fec3ff91d12702482c4d38a3a89ff05ac819926f09fe2e8c9c087fb21fe304227fd26f0a0a05ac85787fb0ffa1ffc9c0911b0f8e2e7c3df8b11289a2e6427f8b9a8f7f081450d46d98db2256c63489f68db3154c34f816b206606bc434839925c649bc4e789371352151c36185050aa6577c1c48641287e525c422847f0ff21efc557944d0db221444c847bf8a0a17449e547a982d61b76819873b119a363c36e87f311551e8e9ca873b08ba23cc36e469f835e05ac34f873b09711a7e34f87a3182d1a7e3d187a90d3e1ea43d1937b0ff6505460247a382d640cc3d18553127e1cec6c7805705da180c4ee90868f4706bc3df904902d640cc3df8bcd0f521214282855d0ff61e8c5c949a78d86054caa2960906ea1e923dfc16b20660e643df93b30dbd1efe3d493b300ae1efc5d947a9835e05ac81987a90aa643c439d88cd1b1e27923d4c16b20660e6449b89a7138a06bc4da83970f51269e0d78e63035e4ecc36189c1134e141432092990e5a21248fa94f313791efe3df941a93cb1d7c4b0493793e62812474cc4111d1241e28d8467237d23a665e8c4f08ee316246fc0c720e91b7e36f8c589157174494e488d83f623a4a8a475f8fe6180c0b5875f210e27b4afc89ea8f531ea43d24837921e2434a778c08906b1214833482fa56e47223d2c16b1e091d7e0b586dd0fe601b451246fd82d639941db46dd82d60d441db46a797ae22ac5ff469f97b63acc5ca45e58bca4d622dfce5b1cbd12fe03d94e288cf01dc6e34403877a0efc06d8c3f14510ed6964809486db14746e843618d9a147499341eb83d64b4c1c287c30f4a2112164c3850c820b2217fc4032b9d0bd636c8aee82d705ac17980c5151255c40cd82f506c60d8439a95a70d76590c6d842f582d604fc17f83531d760bfc1a9816b07ce53344f3835f2ae22a2409d82f3018a4324018813f07324b741b6871b05ea52a21b6c13f2ae24b0c96e94cd0a8614e429e80c52192187c14882f5845a048c09680cb0336065c1b682f5112e2aec5648ad701ae20d456c42f582a60bd21b6c0cb033614e443d912101ae016402e849d1eaa1b04a44836d14fe2a4c7a88a8686db5224938835794ae3d4452c42ff82d655c42a185390a7a2a2406282f305fe569ca7a920321290bfe0b58a8905fe1c6c90194a885ff05acab885430a72) (ReplayFast.packedGroup 6 0xa5a061c0c3052a02d22adce7904b63a62268c5d116ca3efc131904089573ae476283171da5100e20d855a8407080c255840310d112ae007801d019201cc06d854f133d08ee43289cf10ce4f444314203803a003c064852101b6153c64883bb095600841de80170cca2d7c1018bd3012219ac2c188d48407036c29083bb003a003c064866516be3f8482680730a9e32442bc80170406236c1b285f505e208eca4094eb071e4f041cd885f124a226447a892124be1342335c0db0a420eec00e800f019219945af8fe100e615e400b854f1922080c2558021077a2f4c048866b0b07056c2c184f70dce2f42335c017001e024422e80db077e0ef400e80e308b618f4342867d0f7222bc45e888f113e22ca2c1c58300420c3c676466580e6036c2a78c91233621a212bc7891dbe3a5c12b8ea8852f0a5c3ca80b48cc3198455d8381172d19861c4837f15a512d61e084b7096a04ec35881a7035a331c9614657928606b22abc13b035911160aa92fe87d3448c2648f3f035907ae5b589b0836f026c676416580d212049d787ff0ff21f1c90592cb281502d605a8165155905d6a6695b8816b05d405a8b75098e2dec1f481b702ca49dc4fb41b7945e05d40d380b516ea492c0ba819b1baa58ba0c0cb6b073d05d605a8b75029228bc0ba81b7030105d60db80b516ea052409d816507d2282428381eb0ab21fec3ff91d10ff2482c222870b264a05d40aa8aab0aae2c5c197cced065e3bbc73c455782ca02d45ba86b10d764e1c55c444587d2059405a8b7502922824283813b28be1ca20f5c16507d2152455841b782ca49da0c0c13b0ee60fa20b2c165030202d45ba9543145d06060c0922d07d2141c05a8b75119226645ae8b6303d61b24b278b7917b21ce42798ee502762d245bd418183022db41f494a5232e0e8c4cc89fb16b906065bd80b516ea0fa48c686bb098e0f0409d899901ba06dc585806716e215240c041b787d22dbc8c38b6311e22dc206ec48120424eba05ac65707d213ec2a385590ff6474494d81b7016a2db455681990cc228bc7098b6302ce06f45ae80cb088a2dcc06e85568cc306dc55681991192232c1f484fb0a8e156440387b7016a2db4989837502ca26642ea8b790e0619820dbc3e909f6151c2ac932b0ffe482c32b8b630cca1cc40db8a2f2352376468b466587d213ec2a385590ff649ac5bc465787d213ec2a385590ffe1fe45bd86c3247d175627d85470cae15622abc5d50aad198677b83a28bab0fa427d85470ab21ffc905813d25ca20c40b88b7b13321ac403494472869155e1f484fb0a8e156440387b7016a2db44aa8a2d06fe1752154c13d297107ee9059068816b02d41548b6e816b02d40fd835502be513488f963b02d60fa20fdca2f03f60fa42aac547238a1ffc905813d118507ee05a922d155902d60fd866503f60aa41f48b630d922de45b7899928622ab42aa8b730916593c05a847b16e102d61f484fb0a8e525c31e94cb016a33522aac6c907d213ec2a3846f16ba0e1491e41fb96c6232446583e909f6151c2aa8999090a155c3fd91d125a650c455694cb17b207eca8a455585522dbc46488cb07d2059455692f7145e587409d93db16f61cd41b184b885530aa41f485470cc215543fd91d116c64b4c5ae42a98cc20fa42a385550ff648b45ae864105524e7455646679f1a234472246618cc21b0c92083e88cc30f945bc86610cca2dec39f8a33161602543338955252a34aa333c99b1a5519960188b788cc32de4018866107d2151c33292170ff64e045ae46658cc206bc3328965134919961f492ef13391986330866502ca2662332c03112d9198655680ef28f9177e05a94ca836f41a4461928316e906560ca81b68a4711bc28394652645134e237837f0bbe14942918abf09a61c9a321c069275e120493245fba89643747aa40d981b24faa2eac9fb07450bce15d82f3068d17465b2825504de3fda25dd05909763e2c1318f328977096c13a8ff68677018419d43738a2a44aa1abc357205e40dc32e903886af0d5c333866120790d5e7ac9030868f436c332866b21cd0bce331866d21c107b66878dbd042e37e20edc1db04ea09cc6d341db9b3209e473f41b98372099c13a8eb0837339c41378e7e82d72c6c6ec8b16829736746d082671b3104a680d85c11ed255fc25d410786e636b205ed60b2a1e3812039c1070062041c0b580bd025201cc083813f25b904a6083816b0e76541a05ec7352a0d024e90d87fa80e7154c08382f302d60ad41db80c5151204fc39a95df03520ebc86481970a72066c1ba80bd0ba2052c039812918f243742469121029e20f47aa80750d82048c06581b901262bfc5848f5115f5024e0a98c7b221501ce0cd80c52192024ca638123025a44dc24e81db00e506e60b5810705e60ebc1ba80c50352066c29c90c92bbe2a240948c7921ba1174890814f107a3d540f68075068e17240dc8db08297041c179816b076e1cd42a980bd14c20e642a9816b020e0bcc1db8735017a0ebc54485d10baa0dd406281a9033604fc0a5839902d6041c17983b70e6a02f42ea80c50352066c86495df027e2a2415a83570126296ca6394cd15090d5e361816b020e0bcc1d78375018a06a4864812918f2123489080750246032c1ab414b827612c43599599029e052c23c8c7914d917569388a928ba3)) (q (ReplayFast.packedGroup 6 0x36aa1c1c73900e602d40e881cd09750bee03980b5039a073c131825b056a3dbc6ed8f1a856b00c442d8073016a0734006801b290e2404a53847b0d2254ba156c073016a0ab415a826304b60bea183c585039a007c006857303a61cec3a088cd19922da217dc24100e602d40e881cd1b5a12ec1d68f56856b24442c081d1039a15ec0e9864f11b2190479783131f890ab60e889110b0215ec32788d9055a19047ea42ad922216040e7857b0c9e23643209091055a3e8a14ac71b0b3508eeaef80b48473031405a420d8f62482c3d791d101d64b348f992ac83c72a2405a41a5801e0744a1d40e3aa06077c01e80c281b7458c3ce809a8193067491240a5801e14848f48193031647740d24099801e2a9c28d85612616469487881ad2806030408e811f254e063498689a0811f003c0d481ad028e4482010c23f267208e200ec073016a3d74801825b1f91005e00787251e9214642db400f801e008400e8017014a023c0399581019200c404c40c98ae2003c047807322b2005c010801d2b0202d42bf863b11a5023e04788fa814b023c47d807329963fe44d9408f811e032448780a51206015c44b40a5814a0eec2878b672b3903260648399011e21740238ff9112d032604780a50776032435880db01c623fc8cc813b1066589a071c08f275e10bc52140db814a0eec826887a819302941dd904d10f602941dd84c9027610d447f93af00d24b02047c08f1235029607180db041a0294064848f11a9032610680e310d102960718897041a038c0f180e3019202920f1c45d11a9032606488fb1216100cb3587fb0c7a0c1c88b40c9841a038c0078021003a005c0399581013301cc007857f003a15c406481e3013218ea0f1c073001e15c4061858305f6078a106c0db001e0efc2bf8021077a00742b88017041a01cc05a8031056a560431d83e703c6160ca938dac841b023c10680471235083644b80e39ff2217411d807301b615fc2bc820d01c6420414a88db0c9e244c04783bb2bee252c49e8bab12690a56047892912462484493953d12390836a6580b10476236c106807311f60b2c04780db077e0ef48ff87451452243c4538902841b08ec039808f052a08343a242a986fe4d8a14ad4cb0476023c146906d0e4908ee007801d0192532a106c6990d06114a101d1e30975038e06d92970912429a052c08f0f9e254204cc0db077e0ef422d408f811e02642bf85790c9d023e052808f08a6046459140a581c6083404780990afe15c431d813f07764634ac880a5003a093c1488393035a080c1cd420d814a23ea071c08f01c6031414a857f003a093a101c57111120d949a740e38afe007412595ff0169029604c808f0afe15c4039863b01b6003c1df83bd014a549c17c81e30b05029604c808f014a270c08990a6814b02642bf857100e618ec00e86648133036c5bb820301c6026404788db041a032c7fc823b124a22644908389147211cc052922a847700c404742038132023c1018887147e2492101c0e30132036c04788db1ff2124c2a783bb040632448268a3f072a23d44908b8708e642dc1c188988407023c04c803110f9038e04c808f132e00c448e4099811e3d3431e8ff9132e0eec04c893111361154b35887f209a24ba04cc099011e243c1018f4d0c7a3fe407142038132036c04788db06fe243c2818f4d0c7a3fe42a78a3908e6227ca4b88730d92324444940e38776220c44e904d2cd62ffa04cc90f011e3fe422a8896811f0264259808f047624c407189390406235c4a2423b97060262071c08f0132036c5bb8866811f0eec8c68553013212cc101823b0406141c20d85590ffe482c04c84b3011e24ac1548bfe811f242c10180e3001e005c04c84b3011e0eec2ae80690786348a2aec09911fe12ce06d83bb1cdd115628383810ef631ec424872b0c7a114c591845d01962e342ae430781962c8a101c0e310f50266071887b234a0262085c3ed1ae902e609e81708133244c10188170cd6243c3368501215e201c3b18547090a0c1c12886490cfa18f493e858b0966043408580cb0132115425283e50cf202e491b4679885648da259c66b121e121433685010a8e19f431e927d0b92192485788070ec612cc1dd806500d24eb472a892b08aa032c08480b10cf119f6324866b121e19b428090af100e1d8c24284b30776114c59184a501963c6438e810900ca02c49d685f9116e19e6215855726a11926335890f0cda14048578801104a12141dd86730cde172431e84531646395406586488cdb0eec8c6890a8cd712cc1dd88670cd6141c87f87ff241641a4222884f118e2162335d18d139d174609e93f88967144c28e84b30477273c09e823a8967038c00780170a3a023c28983bb096625344a48933090201a44608d7d127512ce071800f002e14740478513096624bc0348483094a3492259c4b30de21bdc76a44b381c6144c9a783bb1c6a1bec7168ed309663b22183c57f0ae218ec10189b3060e003c010801d002e5604061445b91aa30fc22d86790d0a1742332c24b0ba301cc05a800f0ae2456466d420380e626cc071820285f70bec4344203877646349a781ac81c7003c2bf85710406038c03980b522b21cd4056951081c7036c2a78c912336080c06d83bf0afe0ef400e8579002e038c46a824f08b6193c34286790185160e2bf801d0496) (ReplayFast.packedGroup 6 0x13c00e81750062001403980b5013a2d545a98b450fa62c6423f82c2813b43c4002803107322d3c8788005003a05d4624804f013a2d1c58a85470c820e24361949708f22d0204ed0f1000a1b5c02781af20961acc2a3948c809f00bc00e817500620014027807d15422a945518a970a8e1acc7138a9c80fb003ca35404f801e00bc00e81750062001455391e510722a84552953d153d00be878800f009e001400e802f28d62a8a027c005005e43c496d402f806200142a9802f07322d3a017c6c52482003c002801d02ea51ac0178aa1168a1f4c1c385be805f003c00e8a71000a587409d93db16610016039804f000a0d8c290818b040a2f4403e80310e6a00ba03ecb81087d015602a8f8104b63fba02ac27504c63caa002c00500aa409402a820500e602d461a81d71ea501560028055023e0074100809d00fa00c408a4055813a01f40278005006201cc05a80e300aa0eb408381158fd62fec2e98c18820f013c0c5958709822c5a071c20500e645d202ac1ed00aa097413982811e6502760028031040a01cc05a917f013a038c8ca825c81c700c410288cf000a01cc8bf80b501c609243ca40e3800a0eb4039917f0e362c5a04ec031040a180c002801d023e080203ec005040a01cc05a807d013a038ca848f8481c7075413a952521d21854402409d809e00141028073016a0eb461a809d04b609d46b1824d1f8d027600283ad00e6081461a8e7c80fb081403980b500fa0eb461a83eb01c6098413982811e5501f603980b51bf209e413990e92a063e12027c005023642240028031040a01cc04e83c5009e32e403e404f813a013c0438005040a1cd477340e39bce36dc12d82811b89027603980b5000a046c0ed800500e63eba027c005023601cc05a804f1f5e076a03ed5691ce9013e007803100e60904a1b8cb9009e184c261853e809f001401883c50242393c08a80870236013c14080050242393c08a8087023600c403980b52a5a11d463f8456809f01cc05a867b18fa115c23a952c805f08141cd8e8f210e3d7410b8d64800b041c1b18031040a01cc017919500e600140838205005e455405a84cf014600c41b188cf049500be002820500e631c40078107003a0864038807d0809001608383550062081403980e30526001465c81fc800b01cc05a8205020e038c0188363052646545be8337041e0814083807301c602d419b8cd3052652841b1835502da2df43dc820b2a46021c0c193f31e3e41ac71b842f1c0e3cec18a802f0b42013c04e83b91e6a4604354812f0d7e12c40024107840a01cc61a81068867098c7da4107820e00c41db871b00e6166c40f9437013510be2198f36884b31c4071410780e6041c05a440380e6234c05a43bf8a421c121decef11cae3b0a1cdc64d1f350ad603982ad016909de1d58073016a015415a425d84ba3dac6de82791f15097612e82772161097613a825c856b0eac15d8073016a3734799827324c50ab67728e8304b63a8a12ec2731bf5076e0ed8e9284af0fc43c341d394ea2c22062c1d3018a095c232846f18b1095e91481d393f2074c236847113e1074e4fc89ef090a314a062cc630c5a11ec62a401f8c6e02d200ec01d003e23e202ace8304ba36a200fc0c5016a0dc40e88257056a245c00f80c5016a0dc402a918e818b0ad4156816d018a00740e881cd03a6526c178836f1775095e15d8256856b0ab40b680c5039a074c39882b523c2391216cd24b139d0ab616c81cd03a60ab443c42d9803e03142c281cd0ae6074c16c86bf1212245c35992431c7a3b0216cc731039a074c48490ff0ffa446c33342b5818a1cc435d839a818b0ad400f8911112a2dac1c083a305b20aec17180b5060e031442d42b5803e00741de88ed056a466c43c42b586f61b242a986e31e9e0dc41dd82b4877b244400f83bd0a4a0efc43c85070ab22364403837f059a4a021dfc01f0aa600742c28573077d0ef61de8910877f550c9fd86bf0e8a0e6a1dec8d906fe0b3432087e2877704fc05a439b839a074c7c642ad82921fb200fc01d003e23e20c4c01d11f1007e0c4890d0736007c44a839b03120aec1569253122e07340e983a3041a04ec71c8ecd07610ab648691a5055a222c02b8880855b16140e6857303a633b43f681490d7d007e0e6801f001a074c5ec8199074e33241de82ad1a020eec2cd938d262a0d6434c9176877b0e9c1de82bb227a550c287801f001a2f6466481990a9a00740e6857303a646941df8c430e2a166c8fb836b280e2e3c1fe92d8877f44f4aa18581003610942448449222605440b3885710ee142447b43bd803e00341938bd9027633241dd850f2a8644f434c91a5122221e43a789168777007c0cc801d233634021d3d4cb0222047c91d439b803a015447c41898312243217dcd850ac106260e681d105260c1c0c481a305f607340e98cec870716042b99106831307340e8829307061c6c0c44383839a074c722430783a2073486494a101690bee00f800d034e1c6c6644293852636b405a42ad8b0a15cc8d286be803b0ab40e881cd05f60aec1d583a700390bee03980b503a207346d68569039a074c1d48294856b216c486848512210ab615682b5060e243215ac2fb0e7201cc05a81d1039a3f6415a84ba85f707440e9803110b601cc05a81cd001a006c17d8383290e24046d780b30626))) (q (q (ReplayFast.packedGroup 6 0x57c68b91a9221a051c0a0916308b60d3c00882b303fd04fe399813e816b0ae405a43299c6202d2128c2510651026612880988abb09442ae475f84a24e8a2bcc2510af11d4e12894328e9f0944ad644bb897602d23a3cd05016912ce25980b48c6b18d405a407380e602d239fc25124711cee1288dc28e5f0944638445788ae02d2393c25110251c7612891ec815b0944056425384a2094a381c25121c91bf6128872e8df73c4c05a443f887e02d237bcde1016901fe128807e8de3094458f46e784a232e236fc2511e7d1b761288dc08db30944acd46c184a255fa169c25105a505ee128817a8d6709448e646af84a24552353c25123051a7e12890428d2f09448c9469384a24eaa33dc2510cf519f6128917e8cf309448b2466d84a25032335c2512ab11876128861c86830d0405a4667a70a02d2332c2512291195e12889aa8c9f0944992464da19e02d2324c2512a0918ee128943684830944120463984a2294212ec25d016918de12895dc8c6355c405a462d84a231ca301c2512af517c612895808bd3559405a45df84a245122e9c2512a05076612881d88b7f094492645b7a88a02d22c4c25126c9161612888148a5b094440c44c384a2451a249c2512285117e128900a813b027405a44598c6202d221ec25121e50a3e14780b485170a2c05a43c984a24562141c28301690a2614480b4851b0a3405a4287850e02d2063c0c701690a1614280b484fb09f405a427f84fe02d205fc0bf01690c06128830086070944181430584a20c1217bc2f701690bc617880b485330a6405a43a78c7202d20eec1dd01690a4614880b4848f094412342ef85de02d215cc7110e32130a09fc50f098e1aec8c6843d027e1c7c39280430e264ffc24983c883af0ae405a413f9a7e1af4ace41298d76463469f8ea0804330548d2802081af035c22c402193a630540188c19008e00840e981d7027e532c93483a7016a117c06c8129186e20ec5228a6a88bf07340e883831b5904a6a65813f016a0e9c5ec926901922a9c00e80d906e2091c22f86b30a5a04a4a40907e8a5b4934194445f98962ffc5de852d18bd075e0238aa715e22bac57c86c303ae2c0c8038ac683af1b0c57c8aa724f62bc20b7c45f0786152c25387c522321f343e892550fd205bc9fc4021808e2a9ca80802103ae2ad45788acd15f100868de856509c60084a6541d7aa022c0c4a3856503ae532a1c5c2c3031d00c660a8741006201cc05a90f10e76363c2c28a0515263144034838b1a56308c8fc893f0af208a41564585982a00c491984e30b0a34c456f458580e64bc2261c6390925115600e83e9a78246a4886807d028e050402894cb08fe52ba0e9c1d3058e2fb41e3d3c100e600142ef41d3858e2bac0e9873b1609074e1638aeb0aa61cd40e94309a49641340a484c30cad0b1e56f8399262a0e3c1cc807d27824c542a8801d078e2f64a65938d0a36051c0a0809f2b6a11fc011921f00ba4eec1ac833906120b1c22a8cd91746191460543c7803a4f040cc8745221a46a402893b5022501f600e807c8343068401143a99916323a1a9d04701460a4a194c71b06a5026605a851b0a9a069c5ec81ad280614f4058832902be063404c803326f90d4e1498e7328650ca61c8858505472f645ad422d844e08bc116821f040a0f9c1a983e904a2448c8a184b10b120ea42db8edd175212c468f82a320263e4c1e3804d065220fc3dd42a389623b641e387bb22c23a2415181c88b6f3ff482990551abe3e6482b83c70546375c3dd43e9844e0f9c1a98251228609441f485b704aa09bc926950521e64c94ae194331f860c5c7fa45b784a216dca8290f3264a570ca1995ee8b6f09441f4442584a210922c4c25100fe002401e8579022d1616a8d8db3049a54722c1c073015915fe6ce826f1b4d15ee4ad8a1d00d629522bcc17b1b9515ce1318fb289b715cc26d90368ae709541378fee8ae301cc2aed1652a06542429fd2c30351136e1318fb8848b458412241b983723b7c73b826b1d51003e00789068993003ca0040d9801e0362261c00f105d12ee00788de85eb003c17a44b3801e390215cc00f0571124e007869288ff003ca77446f801e438a14fc00f053d116e007908a8843003c2104457801e1aba22ac00f2315114e007916a8887003c8af41c5801e071221fc00f1fbd107e007841e886b003c7a34405801e17a21f5c00f24110ee60079258875f003cadd40d7801e035a1cdc00f24310e1e0079346866f003c90840d5801e0352161c00f13410a9600784428503003c4c6425d801e1d4a125c00f2a29092600793b08433003caf341fd801e20f2099c00f026507b600793ea83bf003c2f841d7801e4d220b5c00f279904be007930e822b003c9624113801e46fa083c00f229d038e0079120813b003c882404f801e1622011c00f004500c62a68073016a48cc39d84db006206b40d48543242653d4926959b017900c6039873b13ce4e5405a80c1023e077c6e140218226444a002c021001e00141af82f9075e021445c82a5278a0e5a010c00506be0be404282a500e6008445c81f3005f003c06491be800b003c00e80c9000a14841b18193237e0292002c0732696077c878801d02ea00bc0028b5716b205ac017800502da3462017c00f005e00740ba800521e200c4713961d164a49145934031a1e2) (ReplayFast.packedGroup 6 0x29b48998a6e837f28c42808bf4836750443f4941302ae1b241c087370abe3f840d981fb16ee04a40df815714aa0f5c53c8a8106564fe20fdc06d0e6e157c7f0855303f609a402b9173148109a67f08a6083f728c49298bfa837f0d2c3ba8315234106ce0d9852b0a522ce2036c73700d601b42af9235002a154c0df897713c6015c4f6851906a204a44dd89cf03f650420dfc737246a06fca8089ce837f1cdc91a806b00da06fc13492531e1e27d2134c737037e01ac0369235002a25e495c8980837f1cdc035806d0a16157c91a801516ee14641a88129139e129c0df897b12e20f5c3648155240e11120dfc50b037e04f41a541bf9e1e26f20d9c6c90fe25042036c55f246a00547f0855312c2257c4a98b770a320d44094896312b2273c1eb86c902ae268ca08406b8e6e48d47f0806d12b606cc03687371fc2157c91a80950aa601ac5118a2100ae28ac094857715063f4c6c1406b85ba06cc1c0806d0e6e157c91a80151fc2154c0df806b143e2ddc9ad8a6f08ba492494241bf8e6e3f842af923516c106ce03687371fc2157c91a8095002a254c5038f2d14222af49238d870d0a123c6c68a150c8a282a036c737246a00547f0855f036601b455e8b6080db3f842af9235012a00541cc897712d601b46b2836f109a25e4279906f139d06ce84081bf0e6e157c91a8553036609a44c4898b10a2015c4c984f3249d09a60a983810e6e157c91a826907461ec490592bf139109a639b92350abe0e0493a82692456054c15d82d11392142c03692bf0ece1db49f687c90c7a10e495885c9003e1a6a134c1530eee482c95f89ed10c213cc83489ce83670e0484081bf019e48ac07587af03660e0484081bf019e48ac3bb920b0e6e157c91a80151fc2154c134846b116213cc8348b4484d3033c1c0826922222d2c9b58b50837f1cdc7f0855f246a025400a8399037e25ec5618abd06fe0e4c6bd41bf8e6e48d42af81bf057627340a9838120b614245d741bf8e6e3f842af9235012a27340df8b2e831f133c14c40918a7a48340af8ebf031a063c0198091067255f220ecb0d025506fe16e80671ab905be00e81992b2a471c221412b8e6e00565ec94cb016204eca8091bd0aca3f84271845d2226032c00a89cf0256296c082c069020904aea808015252e2fd200ac01517b2532c01d91bd09c6444c39f816f252e2fc40cc91bd09c606fc1ba84f917b204ec00f864d0e4a1c2c358812a802b46f42718bd9299600ec889873f252e3f8400a9501079e10745668199237a138c0df83752226032c2b2845d1fc2338464a8a7907ae19343859273148110764e591bd09c6444c0658bd902764fe43f2929b083a33844e6416f97b2532c01d91bd09c6444c39f80cb252e3f8400a856508ba13e46709501016204ec89286cb0e121c044fa896913fa21ac43783c302de200c47095e127ea1a944044709a52e44945fd47018e02325453f4701a7f21f9494d841d150e01a47c746cb939e2a346268bff1f123182334cc1d00d2299a31dcc8f0c7609541318cd68c77333412c8ce88713082c6a14195871219140ca872c8c33030c32494a08b1b2d6c179445b87da0fcc6a5825b1a6d03e64c3895c81eb03e4692845b01ea344a18ec585035503e607c831c84d32af44ab80571ad9052e2c6814b04da09a22c6c14b1d5209cc73843df87be15ce2f0939289bb05ec142405b813e016c011445b88b63cc469244b998da31ac2a2445b9e62340a223c6cf077d0f1e2238618877b33c467984f6860b4fbc64f41878e12061c1b740f581f603d468340f981f20c1218ecd950206364218dc31d06350ede1de8ea2876714848d543a1828e044cabe83ae872f1aac04d4363848a1dfa1afc4dd09de06321abc54725490c761ab8f71063a3d2a1abc3250fa90c6e7288e3f063639a21aacc15195630b21a8c73117150b6616c895a827304e4011434f829a12a410c844300ba114a15fc37f057d0d1e11c8982860b3cc46ca80f11ba50bce1798305204609547ee430584de15ca179d08f1f96096480842e9870e06f2163c35705e619a41a342b987d62cf2159c68b0d1e1c0211bc58d07e20ba20e9cbd92996059c8898145029a027c894805d0045029605281af000a3eb40e98bed14be27fc98d8c1903d34a0c46140a5800a02940e9cc110aaa297a052c399277e154c9688c18806339cc8eb400583fe0294018823703a600140f48bcc800b02941aa90f1000a00c450d944d094a41c4765427781b618ec04d423783fe0294002801d00e60acc937835507660edc378830504ee08dc15c809b22c6488215cc18b010601dc0b5427780e601fc8f19092846f01cc7228f8d19ca100c11b82768567029401881ff078e12e41a88bcd06be15c4722813b029230649ed8c10846f168438c86bf095a1d7a0ffc0a50e6a0d8c11b83b3078e0e5a052cbed03fe0b1c05291a50aa634c460c40a5803a0292155c6cb0d9a064e08a809d0e4502960ff82c7182a1d140c981af1f5a02944e9905b174502969dc80a506ba0dc45e6863124ba30420c0c3790301064e0ff82c7182a1d140d78fad27722dac1d08c1121fe1fec1558ba2814b1484052802f832600ba0ffcfe103fe305460c8c030a920accaa18bd9027656a460842b39f5a2f720ffcc1503fe2f349dc841b182213ec995919b15bd07fe36792bb06ba)) (q (ReplayFast.packedGroup 6 0x884119851b2ba6023c017823b018e04ba017c51b0ac640ea007c01d030a13a40a081470046003c28d8563005e40ec11d41858a36007400784e9005e3f849c684672259003e7f081850e36003c28d808f031e119c8e1400f9fc2061438a84e90a3600bc0a3854d062208ec0078a1a862318e4265911485c30b7c17089c6830b13a428d85630abe036c27481410a3615349598397062210b480081850ade0e847c881a88abf13a42cd855f0352286c007823b0146324a2afc4e9028e0674961800f22dd13a628d854d035a069caea93d70316157c274458d839a0744149420984121bf22b3c48f193913f628d854d2112060c0198619034d123e00983e121ba1282218c3950e9e1632151d38d0922271c28d801d2b4a291c2478553000a13f404782a3086113f69f08b5b027613f45f7854b8d86015ca378ae889fb306c6178d3d174d10c69c6848f000a154c0d38141028e02c424889c7003a5694523802304760b6c2188be48547146c00e95a5148e3f840d192b327c2038c33280c70abe0d9471c8e730e361d4c15144318862015c57144318c52309461c9151078613f4218854b0fa21f5c3f48799096e0c94191827a85470e44151856684e709cc6e9414d86b645c2003c007029a1c22394c37505491c260d681a7299e038a239cd330dfe11cc4c740f9802a03e2380c03d0e7d1bfe5a38c3d16811916673864504ea096c6a843898d9e146438342178e462d6c1c887130ea6159a104c2171f4e08246ba4217842e0e2237ecf6d1e2e084469a46fb9ec21a647b54529935a14a2379c47b021a1d8440094148cd7151c3b8460da4ae277a2bdc13d288d11a6005866a81670fc440788110f7a1d5430680b322950c6618c8469190e0c7c6574469862a0c4c6424231846211a43834403880615ea1a3c6f319990b1616282cd05c60d1a379cccb062632b2201ca631fa64f0a18cccdf19660c6464442958de2544414a84028db349044e7405180a2008a30cc53d09d3014c07142bf857e26a21d5ce23051258e4711803d0c3212a425784e9029e0eaa35fc22b060518667118289044e14f435981a68b0714ec25684a90b521afc3798720841f0a6c026820e8ae302fc01143ab8a7a069a1a4c3490c2a0eac2c1434980e60d241d58619075606b21a4c00b075601cc0d683490b7e41f21a4c3ab069109ce80a82731e7908b611685708d971054663865f07ba07b2249cd3904b6353a1d6d4810ce90eae1268277052b0934a4082b484ef002c649807282ef031433c400b84ee0eb40bb83ab00e6002c0d188d30e36207a13bc3ad02ee0eac0398739001609dc14a88d284ef09dc0d343ab8d8201ca1a4c0bd00e505de039800b02ee02f217cc1130a42119a0bbc6d900e500666c48d6b04c6353a005c00b0cca430c039400b8ae2087436583ab00e6002c2498176801715c417c86cb00e60d2400c800b20a2366a1a4c0730ae208741d683ab06921b2c188856f0cda366a365c0730d961b660d4819d048d1b2e402856d0cd91a965878c15169a11f44c746799d363b6c12d8e7a8ccb010401e81ac8c9b3dec13a90d8881f39ec77e82751db5102e207840b0dd244c22b3c5672339192e58e864b04c609d4794464b9fd6096c7be46459a5e098c69d463d9bea09847f5463b818a51b2294cff3215a096c7c3405580aa2eda1f3c7431daa14a496f87430aca18ec1f380730aba1cea31dc6910e49189e4c5805712d514a696f874300e618ec93396690aca189c2948691192514a6a7a82970a52069a31dc0730cf21bf41f3463584c637ea313c7430de201ca2fac6650c3a464412345d98a86175e05e86d903b515de0d48425833a10922bac6150531159e2b3826304b63dba2b3cf2504ea3f722afc0330076062a298c17b00123972295c61d0e4114a601d91c720a1109621291ac8a471914291431d8e4a007c319831c80db15d4036450986ba1012035c71f00d61c92280c37b07461ebc3da91d123ea52648e744cf9dca3c2c13a8e82880b148439884052ca615b4036c57d00d90c7639d866d0639132e1d494810c75129e0d381a9007618e222bc01f05e217d4398869a888b1524a854439a5260e8a1efc4c7181d0f5e0a98381074649b43d787b10a62474490595eb0e51083e10785d687331b3437f40178e66005a1a5c2f10c690d06a9b8292846f00a411b422d845a01ca195c50108890b46039955a80b7073c02d4299a3ae01ca134d4a1052107ee199945c837f083c2ec41b3a08e0d020cac3a708ad055e03986fa8253192c1ef406b8e220ee200ac7370abe54040359235002a2a0c59d8ef880db0ee408a872080d7055c036806b0e6e157c0948195036614641a88bc308d62f1a0d9c195025201b41c087370abe06cc16b95bd181a311c60241b3803e1c943588759181a30149b58bfa832b04a403687370abe154c2478b77147a2a0c0ca929f17f506560348195180a28d4609419582a60e043138bb88253055c03587370abe48d400a8fe1032a338409441958aa6287c39e8a4a82531cdca8081290e6e157c7f08553150606546d18a8c832b1cdc7f0806d159a29fc53c86c3019e0654520412982ae0e0403587370abe48d400a8fe1073214641a88129149a2a0c52783c32175055e39b81b309f2159c247806d0abe3f84a8084cb02ae0e040df81fb09fa2ffc8998a8083f7) (q (ReplayFast.packedGroup 6 0xdac7748eab1d323a2c7758d210dae083a0d9c54f1e89061e283920e82ff182c0df4179a44630aa068c0d10a4504be283933e81cb1b3c8c6851327121e2a06ac35d088d02d67368bea813309240c6409184660c02047d3b70a4e0702031c5f92519018611786ae80bb04f44ad4047833a108c62140318e4a02d438f40178a32179400b86b503ad00be148861f031d006e030805f2caa5972007d1a500362a9c0648a47005e18c411c81e3028e003c9618e73049e030c14b82ef29f5003e00d802f0c62150c29e854d0c3e006c01786310a7a2a9c00781e302fe146c2a691a50ac60e9c5bf8fe10e36051c2a9807d271a1244002803105160b548b79539072a194c41492b3053a011c16683630c01011e80883171ffd00c600d802f03c6003c11c90890c6214f403e91a50a9a0ca40c380311532011c59b403187261984104402f8a9a00bc0d481ad2b8614f432785d6805f146c00d8aa7148e03242b18fe100fa4e3424891a50a9a0474060811f005e09240c681a300ba00c438a845f06a61acca9c84308063193c39180310525017638b94d30a8a0934265402f8706163200dc02f00c6017400d800d20a20c1a02ec063005e3f842a6808f034e06a40a3805d0122129c14940918e2e0c4202ec00f011e069c0bf81470352018c01791a50a3610f432486b30c9e0f243a983590e2215ac36a878300ba4f045ad839105e5023e031802f0a86067404781ad0c9e46b2047c1a30332023c5ad920d033606741848063005e003c28d91a51fc20da495993e100461994128831a811f018c017800f0a36158c1ac82d30aee15740d1809880c7003c28d8563271a153411d81f9011e051c0a0817f003a008c2478063035214f4297920c80c700740fc806301aa0e4a031c08f0346018c147938d0a36158c00e8147005e08ec0a08023091e3f8438d924b2c46003c0bf8de90e2e00148d2854d2b4a105ca698545095a027421f85ad0b760da41938091058a2c4c4e3409189ce12e463b8cad19ba32fc2ca81f0811f07e411d851b0a9a06b40d38091018e066c9f8801d0045018e0fc802f001e469428d854d0b1a023c0638063034e02449f880e280c704bc8d2800f005e023c06381f90476146c2b180050366018c8cd839080c74e342c68113091e0504735817f0612146c2a6835906720cd407284f700c656d467d8346825f4694007802f011e031c2c6830903f208ec28d8563271a079409788e5028237a40bf8113091e05e420b872301aa2782047c58d061208ec28d8563271a06a40d6818f011e4b0c0a3817f091e05e20fcc00f262a085c5ad835902be007411d851b0ac646949c6854d0546097427e92a7028e0504089848f09ee12b404e81f91d6d0a8e98a821716b60a8c17081a7033658bc96142e1801e0d6400e8309054600bc8d280db19da39cc3a342a3842e007498a823b005e146c2b1938d0cca04bc089848f05460b56332800f22de0d645ad42a3a71a146c2b1800f028200741848de90cca0794472841702fe4c540178005234a15340bc872316b614ec19d85cd2ba505e62a68178842f08ec017800f0a36158c8d28fe1271a153410b81cd0cca0c24097817f02260a8c24782d50e3605e6a42858302f10b560e6800f061204ec98a802f0a36158c00291a50aa60b541ac91f108920b8216ac665262a00bc28d8563000a46942a9916f05aa036c170d0111ffe0c5c81342a3842e073411d802f001e04bc0898141061237a433281e5262a146c2b18005234a4e342a689c71a3a5204472848f082e1284151836929f61c8c29d833b2ba61134589875a8547003c8d28359054504be0e6851b035a069ca40912f025e1bdc96142d585c20e5a10bc23b005e003c28d8563234a4e3400e8217031e031c16a8369025e069c089848f001e069c0bf813b003a0c2498a802f0a36158c00291a50a9a154c1d08449199e404479c84f7062607ec7ff444985c60b344e784491876015c4d7444992f225c4a3489808743069c09d91a5003a0c2498a855306c62bb42a58ae486c73bcc5f742d5803a4c54017800f0a36158c00291a50aa60d641b182e1072e2cfc16a805715350e5e171862713250d8e0af938d0a36153466790111e720c7c1898e4b1ffe044c199848f09ed085e00e823b001e146c2b191a5271a085c0af835904ba13f495381470ace044a10bcfe10e364acc10b412f818e068c9f080e2805f003c28d85631fc24e342a6812f0e360074017823b051a0a2c0d494cb035a023c29e814702fe123c27b81fb04ba48345ad82179ebe085c7b883171e95085e190831320c104be7f0938d025e44b2031c01d028e05046f48113091e018a0c2cd79101635da097c00f0a36158c1ac8233003a06148cd903b2bea085c11d93e1025d085e9c68185001e0d64119801d23363e5c1848235044e0884102851b0ac600148d28fe101d20e5481d8449054608ecaae821703520e5c14b4217842e036c2a681a304fe151438a83630ca2417418b908e86c70e846ba90c71f4e3db47ed83630b9d0e8632d9091219a0c5c82f421799e233dc32d8cf480bb4e3402e844b295e023a0c2c00f003a089c11983590a36158c9c681852546051c10b823b091e044a1cbc24f1ce64b0a10bd2a3028e13949e0851b0ac64e3410b81a9011e06742474217828e3f842a682170e2a44520c2c00f003a) (ReplayFast.packedGroup 6 0x13f6005874e89d3002cb3344e58016428226ec00b1f59136600589da869b002c1a644d3801658c2265c00b2ad5130e005900886d3002c1b4430180160c0225cc00b184d12b60058c2a8943002c618449d80162f9a247c00b15cd11d60058c3288e7002c5f44467801629a2226c00b17dd112e0058b288893002c5e0444780162f9221fc00b14a510f60058bea86df002c1b7443180161d121c9c00b072510be0058b968843002c5d643e780162ba21b5c00b15a50c860058a0e8617002c5f6430580160daa0fdc90522f506de25488e483470f9cb1f8ced162e0c840db81a30352002c02181fb026a58fc00e809b061639ac216857d0d5a1d4c4698cc7060a445421083ca834714f429c8543034506deb1f832119da06dc25686ad085e06a483582d4836f58fc0db8320885f14e40d1c1a30bad0f9eb1f84c10777069c3f6819b22990c861908ee31cee0c94717432186423a041918e2886430c8418f8e3285e706e417981f8875b47ec11d834e81f3002c07c439d803e1cc4a8f4087810e01f213ec00b060209f2045c08b00f90e3e9fc839d17210dce622868d06790cae985812a838b02c405f80c71e1a032c0e24201a4a243da06cc37d128101f603e8bf7234a036403e8bf706e600545fc40d986e60eb45fd407d80fa03642228bf081b301f41b983e706e6201c3db801d06ce0e8c3948ad480fb01f41b9855301b22fea03ecbf906e601f43988ee511fa13cc5fa90ff0ffe482c0b6855506e20cac05c8ed515aa0eec5e1835b080501f652a820106e6154c06c800500fa0e3c1c08bfb00161cc400e85090e950e3e56a807d80160dcc2a980d9035e4c54a658bd92782007401d814108fe2fcc1c7850900fa134c5d84201885e295400e83730aa603645fd8ad5277208048e58bf4885f0dcc5c48b9888470b8c280440580160e3a1f3c2cd17310f8e20281fe8793188c39143b5827a10e2007c00b002a003a1cac7230d3a1c2c9d2437380162f8a03ecaf300fa27b2100d3c101be0e5206cc0d915aa08043618bf7276649045e1837317e9080636b8bf701b208021d6d5f717310e5606583ac81b32fdc00e83b517ea03641bf8b9881b303644e49197072a0e8a1dac6c324822fda1d6c7e717e50e861bf90ff0596494206fd3c127362f6406f81128737031c2b84397801640ea1cac2cb17310e4600e84f287071a1c3448382871b359c2158d0a871317041908323085e09b46cb4383a13a35c41f790a4838b06640e2413981c604e20bcc00b02f211ec930430380160c0a04cc01d0a4202621b3c38116d60e8a1b1c2e306fe19041d187e30f6a1494448435380160d9a176d4c1115907b628881ec855b1a3c15642b5803a004400491c7020d08b6005838c80ff29ec19193d080e7285caff40418152209a005c07300161bc400582b500e6002c03f822d007a01048f584c305d908261a982091ab50d4e131826f1a8d099639185bf0355098613082648693427c7f4825b1ef50d1e1a38fe704b63de21a3c27504c63c9a19dc51d0bc645ea0a7c54d2cb2239c0a74335866a48047304335866a38fc18a8f4a866b0c7ca5a405f87c613dc02f85c686531a0c32942fb8dea1be439242e787ce00544e3402b9e2a3e8c7cf802b1b7d09ce7b390a321523eac6b7402b8c1200aa133cc2713b22b9460d846b14c9003e0078a5e816f455c47282711ea9000e15380b705ce000c3a687a0846b5434139826704da36d2100cad523122fea0bbc45901ae0d24317903b0c2a324c22c40d78c2a1164031811f0759018e309861100c605dca4080d682ef068c17d40d781ae018c99d857d0ada44f45b440d78c22184c031857d22820bea031c61308b2183c30a862f0ada035c9f1866d02ee11642b6866d0c2a19d422c80d70ada19b42c080630336068c1cd86cb0afa450410082350761080631783492141018e31784590c26035c2b6866d0b020804b2680c10c2202ec19483490c2a36140d387ab191a046c365841309821c7c03190a081af52042c0862f0c1e1844309856d08b2185419a8cbb0cf2035c06083b481af11d406b83b4866b15342a7849d08ea19b465b432989d632ec86e431b9efe429412d8fec862711cc37f898b09022d32188ce1d1c210c1e051803d0c6d0bce01e83c90ada1d4c64941ed83da05140088cb085ab0b5436088d285c357c471c42d5852e187439142c58a7a17d213cc6c1052509861308ff704f23732130c2610c690a8e25493dd25460d7c28a824909ed0a7628a94cf0585017602e89ce853311f423d8c1480a300cc04f8050852b046c18042778d7e0a2a128c4d910820e8a00bc73306b60944a1c801684e313849f4425186b60e22101c203001d093e11d82190e11080e1278073040619b40058294849f002c7f0964d040601cc2a681ad035216142ec4203869215b4039874100165404a7a81a90ea6080a117c6910d1e4dda10bd1d30c7a09e41318dc8841f3dd4692410b821635cc1f990b882170fbc08541f18d6e1af4027414b83e2052a104c2551aa1052e83f814b207d07c683f826f04aa3fd20a5c2631f79002e0a582770146002c0398575037200f40f882988297002c039913500e6002c0fc814b0352067426e41f983f23b7c758826d1b4d07e60fc82790afd07e675482711b4107c62b683c8806f00dc86141c18a264e220dfcb5b071a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4207dc02b00ba024411e80010d3a08f402e809100020a4c32a88be8123024407d901501fe373a07dc10301fa3792048cd531ad20404685402b8d061a3c0e7822f06023b7c01583e5044a08bc180805d1dbe024474480ff01f637ac144827281f703fc07d82c31ec6379c013859304fe1dfc1228fd081f73eac10a4091860219647cf90a3213e162c4568d2d101e3f3c3c0827d0b9e1bea020d0ab1ae208447d2402b851a08bc0e883cf00564ddc143402b83a20a341e7822f0ef20c04341802b04fe44f41898d69235e214a015c68303a2455c11780fb1dbe0a341e783010cb20a5c0158273040e420420e8091015e010409142078602196418982071ad10a360e8803f236a017207dc68f01f60a1e18990a48487239461083d50b4e0b52117c1d103460bc2112cd411ad635bc6b488ad0da6203421482451a1609fc6a44215a36a162c144827f04e60894791420b83463112103c62b0df5073e17e82f703a214b406081c78d1e076a094c243058a06a2091cd411ade35a488e8d1481f708bc1e640978d2a3b92017c1ad0352150c0178665240645bc391402f835210942a185390a7a00ba04ac12301e60172039c04d0b62082c8d8400181820a3450b805d1d5239dc0009101040e347c3c880270d1a0b4c1438e9700e63b742c793370efe1e148b087f50fee479c74491fd1dc2198c150955521da4422039c0c1051a3aa402e80011a3e1e4434682d3050e3a5c06382072202285c73b932f1db2071c3bf807307ca10342008597012a5354abb8ee1048a3a2204acc9b19321bbc3748ded003a025c27b8131073501ce346834b0c090006060828d1d52326c64c805d0066000434380731bfe03ec2058eda80e71a1c01981292109000603980c1000201f404a833d040636e2039c0c100023b6450b8e771dba163c1468ea9042a0f9403980bf0b2e071c3c287f72aaa3b840e7871b1bd9073e33b8c9b193203040e783c70e2e59620e7cedb27321a92039c28d0e3a01ca000cedd0066285c73b828d1d5201748358e15243a0f942038e971db64abc00080fb1d1237fc0e783092109030617f823900e6030412681b8818308e4060964680e701cc33a42139f9a121c7074207942e081c26a95770df235847a9821320090bfe05d823909ca1a3c1239044833f004404f819e82b308e406b8e4282534fcc28f9551006616640ac9575194e1c5c094948e82b34fcc28f955105fe00740ac8050851b0c04146434b8e661292031c5a30472018c72142159cee085476e433d9db63b641f68edc865f0e0c1b943159ade426c1f890a885cf35047ce83f11f410b7e80984332059074620a833d00f9068605d80c1047215440d084430992044425785f5192506860e881cd047219d408884e8833f067c0d042d9a27a2392161c2c3060214b46d2811f0236105403e82d905be0fbc77a42df85860c046d2811f1df50b6616183011b4a046c69342c3851236920c2c1851ae908368d28203003a0c140ff820c82bb1c540ae42bf893a113418588a9088d083611694891d8d07fe20282a483cf0fc403e41c18e4e09a20aece73079504a60ae80e3058606a202ec2e7025227544e8805d2772273c2a384fb038226dc21d932b12e5070609489d5003a01740ff836507c64ee44e7852105ce2744293857d12e659ac32089a880bb0b9c4e8812913aa07fc4ad850703ce07044e7805d21fe46cc2a387fd0d62446c8c384b700fa0f0c4e541c183fe04a44ea81e70d9e463435d84c70382010c2f741e78a4e0b9c4e885072b4226dc36486e308c24a242ac412990b6083436181ff0252159c36c41298a4e083428286c312b604a4ad089b7232e1b847f8839e8253083429382bf10b614140ff8acb1352079cafb86b113a6007c1a58723022a04a44e684cd13950afe106852706e20afa106c2e713a107fe17389d105be273c0ff89d50a4e0834aa1895b130a14344e5854905b2156216fc1ff13aa1b0c173924113a10b6640387b7250e26a2106c1ff13aa0b9c293852f12e627444c292750a0a079c37086b12ace0b620ffc20d03fe26dc173852712e627443ba81eb25ee0c5c18a895b10624ee44e7420d83fe10140ff843b06a6149c4ad95a105ce41dc39889b713a226144e9850705be14020ffc01d041a0fa4106832f139e149c56581fe865f059c00e86cf033215c40de41ff8a4e256c0ff86cf05ce27444c290ff0cd6201c20187b725d60e8c16f89d2841b07fc297832f139e08344e9873107263bc2197d18d0f160cbc50d420d8a5e149c258898505be286c1ae895b00ba0e8c106897283ff00742bb895b0a1214841ae81ff06ce15f60cc93c101be06a490f93e686cf0b9c293898505be25cc1b389d08aef05b435d89cf0d620b9c02e883113a10b9e2a982e70042149c8d289d52bee26a22bac033035915c60cc8513034e06a404f834e8adb054c28395828ad70f6403e4567829214549f087088a2f145c03e455fa9b601f2230c1552cc910ee2029314836311b43f387fb21ed034e94d846101a6420c0d88e4d0875157662e847708ca01f4ad28c6681f30a4c08d82968123080c07c400b8016024214ac00b0529152e005860c84cf002c13340b5801602d213bc00b04ed06fe00581be8a8b002c330452f801625d2293c00b138d148e005881a8a37002c334435580160d52169c00b05a5) (ReplayFast.packedGroup 6 0x1cc403682fb0d4603fc1ce81170d7617cc08e807d07a60302036c0ff00da08e41ce406d826e03fc0018731022e007435a86b900da075c3a385b506c2115c14f849e826f1cc407f85e9073a000c08b801d0d6a1ae435d806f05e258d4063872100da075c29d83eb086a03ec03e9131018103fe0018731022e00a4295826080531b7c26740038e62007c00180ff0006045c38c862f003e1cc400e86bb00de0c0423781ad056a193c0bd95108007045c00e862f086a1ae41f586b50772007c39886bb290258d41268b4300de0c0433d869108de0c6c00191d500fa1624014400380de0c0402e8221001608bc001812386e2152a08bc7310e4a007c31981170246195ca40806b16861774180867b056608841cc4123822e1cc43928633003e048c180867b05661a2c110801d073201aa091c7310e4a007c07fc0ff0e75045e3988725003e01bc39d8101a90203fe298811681f71b3406380bf003a14741b689b909760e1c09b817d04621014a44833481ef147c03e40c18f3e34aa056c3f105be09541378fe680df0bdc037868f015a366c17b82fd0e5e0bdc05681c700dd02b68bc806f0d1e0bdc17e86830d2a1a6408880c1015a14b446940ad852a02c420a807d01ee02b45ef8097058503de14a841500fa02c40788bdf058602ce6a68263016503c620a807d0c9a02cc13a820e8167237486840ad815a0fcc1f68d3704ea3602056c09f04ea3ddc7c18d39090e382a04fcd8907de435204bc3f307da36041318d4a812303240bd406f8096151417b86f100de0e4c17e869f0ab501be000811b04c20f14a88404d82ce1012025c1a1299500a683d8d64804f40a41f8902e804b144c83182188007178c0fd4001834600040128027146e074408f83970002009c01281a3146e074408f80030601009e0008025004e186c014867f208a166434940298002009401381a303a2047c3428396804f000401281a30052074408f802700830934234852a805300040148097072d00a600080250222047c0138041040a088c1268edf0052048c6b7865d1ad100a60138001004a047c02088050c0e093476f8223040a04440d18ee10052425c70b8f9d0cba2ada020c0c11dc900a676f8111023e3b6c2438dfe804f00a4013800100820e5c0d181d10b32009c0ac8024808300a4013802509fa0002014ce77004a000476f852904be3f64014811f08d100a676f825f0002068c01286451fb207447e78695042604441cb40258052009401ec615015900966d080252c1500a601281da804f068c0148000804b068c0008025004e00a6348868b03a1009e0d18001004e00a433e81d08053117400082bb03aa0094311803d04f61e5c4118d1f013e36fc02681a31bc600a407781191b26012c6f380fb07e20844037875122c2554c337403d8002347c04f8025007a09dc0d1800103a216941cb80ef0232385c70d8e0d18fa1c0c12b8e0f0562387a01ecd1f004a169404f81a3008202440e8803d0e063a2405982b7055e3f52059c0f10f0e231201ec1a300790246012804b84ee0002020c0250b4a31f400040259a3e027c0d1809100023b7c0e880411dca00f40258de31f3a42641cb8211009a009403e80ef091a0bb4194909a809701f41cb80ef0232123402585910f821d5c0598e1b1c1a08448a540b38b221f043ab947f040a0c0a025c0291b26379c6df804b04220bb41948dea8083068c04881d100021a1434c8edf013e347c020820b213a42ac6f78fa5216602cc45640918002025c0488000813f00048a99045000208740d183030c5a1a440e8409184560c0a001c205043a089c115800320e5009e1cb800181220bcc01385a301fa41ac663851109520074a408b430d0e000434687170e36197c25f84eb01420cda015c41700f9009e1798091004e00ac0ac85a500e7093433a402b804e0bcc048832f00fa12640b192a1013e38ac0e895750e75009e013805d1a3e1e44754402780ba0bcc04880f701fe01cc015809105e63cdc0bb8e430b42406c013905100760c94724402785e602446668009004e407207fc5990d1203f60bb8e4281ef0bcca40809080571a34015409f83a238ac301409183f244d4353809480e70b6c16082d7084207440398d710d1a3b7c12c86c11a9101ce07781d101ee3b943468edf04d601cc38081d9052501ce188912f1c1100b61018a5e8057017480e8d710e7603dc3808e20804f32d438b9114800700ac00180270d32126406080910479009e015868d0d021a6401681b91cee3a2468f83f51dba009c039402d805600b424a809180fa455c01ecd1f1dba0fc476c402d80561a6402e9101000600f43468edf0d021964897873f005a0f940488e8907ea3b7407e8ee08123354c6a08d6b1a92162c12c817e805b01f48ab849f05ce0c5421b86090b5e00b46a98d49054e3eec3d682590f1900b632385cb05623ec2001c02b0d1a3b7c34086990cb2063c04f800300ba024468f802d1d5103f6304858b0e920722016c0fd1bce37ac2c586091bf9000e32c80ef0932455c03e82e7062a03fc6a98d0b1ace0e34016800281ff013407f9017046e404a07fc2a720ca16ca07dcde3046e379a04fc02b0d1a1a640fc40919a823e4c07e8dbe805700ac048812d03a2030411e915704a608e2048c02b03a2017445f8091007e027c07d81cd22ae2394a7285111176)) (q (ReplayFast.packedGroup 6 0x50c0c6818b2302087c113803f05060a7438a84cb076d00fe06181a5012900f656886b704360734005845905160a3c38c809d03be0f6c1af93f102864f740c580950046087c05384510b8d00e609980ab003100de0a488e4804f3a9475483171d69006638f84d31885004e009803900161de403c80190282007411d80228033004c01c877900f200740b54013804e00e400983d50b4e006401b80db19d900de013803900260f542d383cf07fe102400c87230a6e14ec2b78e39061a00dc7424013803200e401f803d09824d0435d84bd009a4c241b78013229a0ec2026c00b003a01ec127403d807e009c00c8723009a20ac01e9390809b009c06d801919d9010626081ac807f009c005863103c61304961403d80260b8201bc333066100a600590bf1dd2202c8604027ac2e0ffc20380391c2a0064a9a80270e36130401490731eba0c7c72f40298e36002c00e86bb003e0dbc182808904ba00a47aa8e83262e399a013cb17004e14448fd801d03d9009e00e800b004e097400f80291eaa08ec0fe40278a2247ec00e84a90016007c1d38459060a0d4c018808900f608cc38b8029057204c4011839b22760a4200cc039001623948ab801905160a3c142866700f6009a014c54d0a6a14dc29c854f0c75009e28881cd0016093a00cd15700321e2c03d84c111ca14440e687088033432c8ab85ab22d223940db81cd2a6a002c39287230a6e045416c80190d9a16f434e8430803314440e68053049d002e00582f3004e00dc00581c1049a00a4013803320a2002c00c803c804f009c00581b9007e009c0058072807f0204013c041007e002c01395332269010601f800b01860104054804c808300fc014805d001603ca01fc3070016324a013c00b004e010401f87210e261d4c268403f8082009c0058279004e013c005800104121cdc39880550b3e16ac26d80ad0b52052c2d5859f000201f420a803f08ba0dc4191843d089a566423940558cda0102027c3070083009c020404d8016091c0614027804e00a4036402780020dc4026802900161cec343868d004e013c126833e809f01742a58179082a53946634027801600a402680010e761a34343871b0c6601741c48027046a010c05b83d0809b002c0269481009e1a34080404fac7e00a4005933d004f000402e8415004e0b5c136854b01d101363448687039a18bc3198001001652042e9963f00c216142fb85e100fa013c03586a91c8e09b46ef8ddd07de3422013c41500fa013402a80271aad01561f683f31aa9013620a807d205e35641f7902a8083002c0fc403f8a221b72014c00b005201d4aff403d991a0ea405087170ad100a600c800b012219d200cd481001607e400587272269002e0058019017a002cae1864f0359006630e800b003204a41d582650a7217d200cc03d001700fc08f80190146117c01487230dbe002c207403f8032028c0148579009a00040059051225e00fc02080f10d2a0e5a020c0410031013608d871c80530064051817a8033002c014809700de046c00c81770d2e056403185a5013d006604b811b0052002c325801900aa013204fc0010692105403e8d4d04b6083a04bc3010052002c04b864b003201341148055822e01f48ab8054812f0c04014800b012e0c6c3478396812f05dc34b800b0452045c2d28d2500fa455c07e868f21be0fc4869405581660002014c0290d2213f2014c4fd0d3200a4392404d9fd24364131909e8033085c51b864a8017002c03e801900ba11dc24080550a962ecc04b8e91009a2bda04bc01900ba002c0918055801601f400c805d08ee120c0368c028033006404880550032002c03e80970b32168c04f811b0179027e000809f01760fbc7bb825b1fc902ee2498000813f116c000409780aa01bc00c81590179015600c806f0dce002c2ff83c522ae01f402585450726042a00cc00b00fa01d402a91570cfa006408d8d9a80ab01f414b80f9000219141f783f300aa16741a340198002025c00c809f07de098c7f240758192091a005c45d001601740378075023602ec06b80fe8177117403a800b00ba046c08b8001022202ec553806f01f633542ef88d2822f28dc08b40758016017422e8075010219f408bd63f0829020604081a881ff390c34b8df681f703ec1b8835508da118c25640fb86e20d5425c847908e9020629e85390bb101d6037808100ea03240d4819b01c617c40e68241052d02de94b845d00021054021824329ca0dc40bc404d8332532c0d386570076092c828804d033d002e077839708ba002c2a780b701f60ab4469400b81de0c041cb85f7252e11740bc81a306e210540058ec481f70b1425340c581de03142a9820301f6148c52f80ff08ca56f457c40ff98aa015c57e40fb88fa11c462b8a7915ea56f425c40b787b2153c18080fb045208ac05b84e3237503ee180822904561052074cdf11a1a37cc20a81e6819f122403e40c1a4163a749cb817080db005406092970ac6143c39b8a8300fa04ac02e82032102033c036851b09420f0c7c791f90f261364700406d80ba11ac0368466819f01f402e832107ce123c03484d907ed030694b812b0406420400a826680db017406783c301d23802001c731022e1aec35c86b5003a000c07f839d0bd204dc03682fb0d461a6c14f80c10e42075cb1a849f0a7603ea060c1370006) (q (ReplayFast.packedGroup 6 0x305418580bd1746344460c405b80a2001452f80bd166a019c024804d9fae0c2a024c001182a001452f850706160e8c3da91f50ab21494128403b86f61b2428386e30b721184a4c402d8002305405e8ba301a2302a013c07b2b7e01d2000c02d017a0084000819917b2532c8de8565027602c4271851708ba06f40658104800300ec0108bd9299604ec0cc8049061602f40b68d01009a04d41ba8ced00020a240138051817a4614185403b80a200845ec94cb007604ec0cc8049061602f40b685512c9a340497991c702de01340b083750982016c0ae87150e36113c0dd84f70a2e01a405d84391a52348c69282cb084e2ed202dcbd9299600ec0b78519267606cc05940518042532c5ec804909c213d42b090fd0042066427a81bd02da340409a805109561bac19c830480a3139c2a886e502ba1c540dd4049861602f40b680210aa212a4287801d054a2f64a658375000e44f409d8145000208ec1a7844309e2389423f805100b60e6c1c380b7234a012406180c50d7a1adc260871b029e00ac05794ff291e17f41938339040a3b3c74a8e871da20ac40e540c5a3ee006467640c386861aac187400185ae0dc40008065087102f60258020806f00dc50d40bb81de586205bc0ef21d50236077808c816703bc07340ad81de380a02ec12d00b902ae092805c80d701ac02e4087810e0172054c23900b9029e248805c814b046402e40a389360172050c12100b9027e177805c80e301c402e404b80960172037c06f00b902760a482a281370d9417c4097803a15f204ac5390c31024600e83e2802f002c0ab400d8016005a003c00d000d0226279813e810b002c2db4081801608ea00fc00b003d01f600583a680f7106403e4079882201f203ac41300f901ce245807c80db0ff403e406b811201f2031c5eb00f901862f6807c80bf01e403e40598a2201f202ac3dd00f9013e28e807c809b007412594ca808f1b145a44045896212d2020c01d075d00c60ba805c80430c2c56f800514be00c49298041179a008439980a5182900862188bbf0aa6416c0104041800a297c97b9663182a00841658733177d00c60208045182a011c8818030808f01040228c1500621c7c388850f23ee026c00c8f8c806301040228021182a001452f800b15be00746018c110986235c60c807d0a3200c2022c041000a297c26e8adf01da5632020cadf000a297c02092f7014a2f32020c00514be2b7c0108041000a297c3b786b1008a2ef435d8bbe808b0e043b440418d621d6201fc5f900f900f603e849700b9005e00e80168073125403e4037810a0172014c4652c01008e1ba88a88033004c00581cd008a16ac0db88e522ae00dc011878b03ca087c11380190d76131c15580e523e23a3401c83db0b8e00a432a8283012900a610f81e507b6171c19d86bb01ca0e440e6813f044e1444005802906da00f414789d7297e025201ec0c3017e0e1c0df40398016064a014c3e5001613bc27585370a9e552c16895b70e46128c6608c6f077a3344662828f01de0a6c3c38c748033008c005803711ca455c014828f0082002c00f8305039a2b4401c85350a6e14e400c40398016097411d82808053008c0058037060a2394022878b03ca455c28881cd007200f401484bf049d00f647291570a2216ac0db81cd001612cc39294f52272130425d81aa805300a4218915707fa008c0058037060a23942d5878b039a1a042b981150e4613040f881ad050618842a081a6807314dc29c87230982069a014c0290a9a008c0058037060a23948ab81cd035a1304ae1823b0e4609741404029802623948ab8045006e008c0f2878b040a087c113803900160a3caf992970a9a0c1428883e5036e073425d8239017e17ec0e984f700ba066c1fe8617058e0e4c2a28029030a157408180c48073002c05895f3252e0c1428881cd09ea13c413883392906117402e82a5049e56240658553007a00e460c8c0d2b66113201ec36b15be2b6417182e5211900e602b8c03088e56cc5fe4023804607bc02285ab22ae23940e6800b0f1617bc2fb85e709660b642184023807a00dc47285ab039a004c0058023096600e438f853711ca2b448ab8511036e07343c5823f03ea170c0fb85c5075a515201cd1570b5623940e6800b004612cc1ed80450a2200f40db801309821e2c11f81f50b8607dc01c828f020d00e60e6800b080a508405f8453291241da011c013007a008c3c5823f11ca13040e685ab008a455c01c81cd0a221c2464b9290807308fc28885c303e213b427a8715009a011c19681f3068a04e2011c1cd0b56239402291570a22013401e8013004609c401c8723022a170c11f916c8073002c00f828f0862125c675805c8047004c02288e522ae16ac01e8ad1036e00fc38b81cd0a220134005801f09a600e4005828f0a2207348bd8419032a0f7409a8023033a310c05580f5024e017201cc00b003e239402285ab15a207348ab8511009a0ff47aa8131009e016401c8022809f002c147803d0026025201fcad1039a1444026800b0e4614dc08a83db22f63d54098803f009e10c4340805f0735013e56881cd001608ec140820c807f0f6c7aa809500b200fa026c00b0d760aac382403d80160a24145803d098214fa01ec00b051206b201bc013008a06dc4729157006e00f4288821b1ee62b440e6800b27e2) (ReplayFast.packedGroup 6 0x154c00e8029000600041718dbb0aa6000c00094151002209429093d110621ac41df85c900c20bd41e48672805700ac02a405d8aa600a400280112772000c5e480012912175202ac55300520014886843b159101160078553005200148868bc48057154c0018001277206bc0148005002252242ea8bc8805306241848473088e01140058029027606b406380bf049202640c6802b089900a60088447282a1ff488d8189061211cc022802906d63c24226910d28621122022c189061211cc040804500a3044c0c180771435011627d854721fe1ff488d8045031206b40d3803301c6111c02f83c300fe3b62014c189005202040898bd88053111caa1847321fe1fec94d801127361274014842e801f295c21f800f004201440008003003e298428293350ff61ffc8e887f928161ac4391870b055228ea007c051001e10fa028c05100ba0154506405d94ae0084049844480ab10fc51d804b06c60082028ca5700a24694530405180a2154c00588790d86015c50694cb17b2031c05f813b0886032c4548a5901c20864a378a5a80a321e421f837507020a945064047966228742aa8a9880835914134403b8aa60014564931b03d100de00085450726194c776863f0c822e72018c519014e1582015d2ef01ed009e29091b68023080c010804b003a00c4008836b15b600145648027001644340548ae1035a04ecacc845d00ba01bc04f80010db62a62013c0110096080c1b58005159200740188adb0042021c56b93d125de04ec8d48ae08023016c0089089006d004602d81ad028e00740d480e3003a00c410180210836016c013800500222f245ff910d182614142ac87fb0ffa201c0d480eb0f6e065c5cf837d01a633fc0da8c071662032c1f08168802306a41018021035a04ec41886b10022005c00595c3035a0074886809b256600bc391828b19d9009e0d68147027600740188203004211cc01d844701024f44124811301ee0154020802708ba56649a8844d078206a4015853d0a721bb201dc03108e6080c010808727a2111a002c03b00960144193802100e2023c5068507000a000c5709489008e1b84560408f80e202bc0108003000a2c0404740af80421e9c97b8a6080e300ec00580a9003a012c0108031035a04ec03880b306f21e9c0578c128167008456d93db15c101c601d800b015206b40a3801d0062012c193802101662b6c00181a9010213ec2a380012912038c04d86c900e22a6455d82c90c82032ca4b845d015502ce01d800b015200740d681a90102065c04d8c1f057600ba057d25d035100ee01d8327016602bc05b843b016902de0598021016e50c460940b7a766008205ac02115c2585456d40af816602bc01d40b380764ee4059803b064e10ea059c02101662b6c00184fb08460002059c021114a02460018000807700ec0108005000200841b18a3a8077008401d8003004229846888a3a80eb1ac400b405180a201d4aa180750042012c0488001251e14948e04091804202440018a6106f62072048c6e3004101d60108075012102be19380ae80eb01d41938051015f00740a485150ace472400381ad06d2150c1c54091812206040104075864e01d41bc822d1dad01d6010807501231b8c5064075a7720146193802100a201d4a4491d880eb07ac56d40518042014403a86e314b501d6010837b23b10146025931506ea47647a18bfe804310f401080af016610f4010807516660b74048843b00a22972048c0b30122115452e4091812202ce21e802100ea2ccc16e8c170166297428680b481671b0c93f8add2a862f640598c0e80eb01d452e843d0176305c28680b7016b02d4361917d07461ac43d791d126c61c2c391871f003e10c205bc021016e10f205dc07514ba0246010843d00064614028407580ea024456e40b38fb63002048d543181e056c048882d0fca559c60b836526a60ecc045813b09fd0246010843d0122000405980b785962e82059c00b08760bc41ac8ea681234c541ba8021121a42d406f8c0880eb008421e81af201e49fc60b852106ca4ee40488c0f05c656cc604854f273e2f2c0af86cf069a10b427b856b00ea4e045d04075887a1ebc3f2838f18010086025802125b9016e00580a88043012c56e8003004210f45c48ba080a310f405a83a300a21ebc032806900ce2ccc01f804f087a000c00090b51812153c2b5802b003201d45e5805b015f2e8482d8adc80eb3c8421e405b8d9e0d6c0b384f722e210b4260831880a310f421c83b502760f7a026c2e32cc5012602491ef255a065c90581a90f6257ec054404989f2142c01ec03d0ac100b60008005005a002c054837902aa06b40d4813b032e1f848f78c1f0a160aec017806b00ba00f45d0402d809600140008add001646940548ae1035a04ec56b802d227a158456d892d0a2d00b68d28ae10d8a14340aa80a7007a1fbc56c40058002001400580a90a0e0554016804906f21dcc902919f027606ac0cb90fb173d01260258adb21fe201c3db8533157500b6000800500964bdc56b850702aa53cc23c87ff030e04ec2638ae10d8a48bc02c87d8800b002c00082e3090a08045548001090a0b8c100837706ea001446c81c4800b00040aa812f02764d32000c04d00b601440028a5f0002305418580bd00ea00b4100804908ba1204032803f009e15ac03d40758002)))) (q (q (ReplayFast.packedGroup 6 0x8c239401f803e111c00780170042141cb0d87ff241611ec2a4800d0896019c009800508921b3c2899443288e05440a9813b01820dac661855100da2cf2011c0170042111c00785072c361ffc905800d0af6112a00fc447001e005c010847b001a112c0338d25088e005c010847b001e004c00284490d9e00340b680ad009e32846518053011a00d42ba4017a34a004a006c00d088e003400b8001003e00841b18b9a803f007c00680051789005e006800500262f1439e8002801b002c0098017001a00fc011802706b600a48c28013009e45c4358800f004211ec35d9333116a0802014c013009e0d42013c023004211ec0068017000a003c5c982cb004e0004178840501a20dfc5e38073203d009e0028017001e008c01085072c361fec47788eb1002209440387b723a211ec00680268047004c006803f009e005c002801f11da0054000847d172610141528ac9006e508c067856b00510036009802324161ffc1758021001a003c00b802324161ffc17580210eda1d8423b8069000a005400082e321ae02c4a658ac928462e4a011c0170026008c00080150005008e23b800f00d2005c002801305c6008c01587cb0ec6435c05894cb005a2e140068ac8805b004c002800d172500ae00780690172008c23b800f00d20014009800d132a2f22011c01705c611dc007850b0042586c3ff88010f8e2094011866f00560f0c0078069002626547b2402b8c86003a011c00f00420b8c03486f3016210ac2ab80dc803f003400940178026005c2e4803f08ee003c034850b000a1124009800d004250543ff87c7241626541fd83c308e5005e00980050892003c00b806908ee003401094150ffa1ffc88d87c7241626542e88472802f004c002844906b61b3c02787070e0a1ac4009800f0e661cc435d802105324ccc23940058026005c002832b00050016002836b001e007c00b91250025001600b8013224a001200bc013002e46940024017802e0c9c0c481ff06d5005e0078017003f4bdc0104017835e00041938013001e522400b8031002200b424e93a9088d005e00081af064e004ca44804d0882127400b80cf2675005e518800e8027003c00b844d0a1a1b0c0058023004200ac000801f0066012c21780d1093a111c2a4941508f61ffc90580130892101495594ed070a07840399497101642fa009c0230042005c226801325ca11ca009c03302ce008c010804b001e005c0158001085e034424e8447282a1ffc90587c70ff211ec2a8844d0a1a0624009925b2815004e254805900e615ac27b801300c6107a019c0230042005c2268033001d00ae0118021002e1134007802b00670dac2a289f68057008c32c84310042005c226800f009643e43fd91d1085e121432082cf1f824dc4311870b0e41008e00b800b089a1b0c0c4802300560daca658bd9054a0204063813b06ea111c22180cb057e038410c946f08e500ae2a98057088d008e007832b21021cdc011836b093a11ac0518564804700e42af4017802e008400a800100560b8c0058023122e00cc0cc94cb054a020405880c706ea3014174847d019604243b087b3074500ce48a89190042003c015801500022b84602847d174a4e0406c80cd0f5e1d74410877d194a212c0134023802e0084007802b002a000417195f72b7a008c55d401380f2004c03d4023802e0084007802b002a000436183f90a2e0b8c72c95f7173615840678b931dfe501c0658023173900ae02580150002003c00580a9035a04ec0158ae11e220122015c0a9035a04ec0d481970022012c00a8001001e1b0c862923115ae1fe4496858715b62b64053913c802f002c2a98005001e141c015804b015200cc4ff86c3159222549208adb15ae152499a87fb0ffe47443fc940b259e010c35885c91532005c04f804503ba00648fb84df00b248bc000801f063a1c8c1ca81150d0215ca022c085157657dc0004043840a1dac6718059000200f40378084807b1e2c65484c480672b84788800f263631ec461813b0356065c8ef8549180900ae0158ba51e3a0b2c0078c0508f60802015c00f13fe344455d800f1a221b0c283802b07f243e435087ff06ea1fe4a0586b12832003c02c91f723f60074021813b028a04bc0a881c3019611fc0d88b9c8057003c68886c30016141c00092e5173e059400f800f02da01645cd847b0eca1ac439191f70e221c4c00c83411d0a0bc41b7402980ca01ea013c2cd0c820dfc39592870e1a57dc9e486710cde1b1c2c586250bb5004628b803c801f003c0088203004100460078027002200ac21d805c8023003c013802b0a420d7404b800f004e0044015835d14350046015801d00ca004403b808b01064ebc24080e3100e1d8c019802900222b5c4df8b9a806700449d788070ec61ffc3e38481006600a42a9801123922b6c0018061000206ac17193048067140c53d83c30d620fec2e480d480570074019830917fe00ac56d93c12996037c90f4033803a0204028855321fe201c3b18065005200440d681a7016200cc071805f00ee120408682dd165a01d453d4027801e009c02290ff0ffe1fe401480112ace0e845d2404580520044040801d008a304c6888b9e808b1454003809c805700740148011282a0c2440387b7057a2e7a013c00f008a0154015815f06ba009c0c8806182761b3c1ae815f0022) (ReplayFast.packedGroup 4 0xad470c918c8053003400580a9002a027c020818e803f00340258adb27f22b5a008c00d003e0044010401f802600fc0278029003e1ac40a6800d009600140078555159100a6006806b0016027c0548013007e012c007802706b608fc0f9802915b62e7c23981530a0e0df4ac182cd073a0002014c01d009e093a013c00d00960014009800f08922f24011d4890075007e8d9800e802b004c00a91a500410056007800d009605b4023800d00962a64009800f098e2a54076400d801e003400f801500ce005c010802300020d8c5884023802e000c0094015801e007c006800502da008c5908027002a0004171802929963bfc272810f1a3500a60068023003e009c00a80011532003c17183d6804f004c048800f0042141c0068023003e43e424282e30ff61ffc40391d124161d8c08680b1004e066458893c909ae4c1c0b94027803e0b8c0078021090a43e44038763021a02c43ff920b0a0e008c0068a99035a054c93c4023801e007c16e80230042009c87c84850ffe201c905876302e2567c0864027804602440094023801e007c16e802b07461ec490580b9005204ec009801d004e14640068023007a0eec881402b801e007c16e801d004e1512014c00f003e0b7400e80270a8a10e2013cbd9054a04ec1d24023801e0f5c56d401f803e)) (q (ReplayFast.packedGroup 3 0x3402d4003801a016c009801d0006022401040038026144c25481a90a720034001800b00020814017801d049e006c00280a5123e01bc11d80070962154c01381fd1fc500160d48539001a004c001800b047606b400e84a909624cec0558021004a1b3c0134003802600742898001040a00340258005001e449c01781a90142025499d86cf0042008c22440018012005c0098003003246340148015002e004401080010e1e201c3db87ff24161ff488d800d0096007c56d919f173d007e0079069027a007a014c015002e0084008800f088e3d042394009801a002c0548015013e063c0088013001e05b403e80290012) (q (ReplayFast.packedGroup 1 0x8400680050002081401782bb0006012c0038adb21fe201c3db85450745001e0078001000a06b409d8205005e0aec001856d254a0df42a38b9e800b) (ReplayFast.packedGroup 0 0x991a5004200140d6813b00060034025800f00020dac1ab84728003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31670 : (runProg 6 (evenMask 217) (s31670,get4 s31670 0) p31670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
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
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h63 h64 h78 h80 h87 h90 h93 h94 h102 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s31670 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,Z7639,(R u1 Z3 1)⟩,⟨Z986,Z4894,Z986,Z986⟩,⟨Z1869,(R (R (R Z5727 u29 29) u93 93) u102 102),Z1869,Z1869⟩,⟨Z2678,(R (R Z7061 u16 16) u80 80),Z2678,Z2678⟩⟩,⟨⟨Z180,(R Z4090 u102 102),(R Z7756 u28 28),Z180⟩,⟨Z1125,Z5036,Z1125,Z1125⟩,⟨Z2067,Z6148,Z2067,Z2067⟩,⟨Z2874,(R (R Z7305 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨Z369,(R (R (R Z4522 u29 29) u93 93) u102 102),Z369,Z369⟩,⟨(R Z1248 u87 87),Z5298,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u43 Z2246 43),Z6690,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3100,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3100,Z3100⟩⟩,⟨⟨Z599,Z4781,Z599,Z599⟩,⟨(R u63 Z1582 63),(R Z5481 u102 102),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2517 113),Z6865,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3489,Z7479,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,Z7662,(R u65 Z32 65)⟩,⟨Z1020,Z4943,Z1020,Z1020⟩,⟨(R u109 Z1931 109),Z5756,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2731,(R (R Z7144 u64 64) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z225 65),Z4234,(R Z7783 u94 94),(R u65 Z225 65)⟩,⟨Z1152,Z5202,Z1152,Z1152⟩,⟨(R Z2098 u102 102),(R (R Z6270 u16 16) u80 80),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2891,(R (R Z7329 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨Z398,(R Z4560 u102 102),Z398,Z398⟩,⟨(R u26 Z1325 26),(R (R Z5352 u29 29) u93 93),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2278 107),(R (R Z6771 u16 16) u80 80),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),Z7412,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4808,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (R Z5537 u29 29) u87 87) u93 93),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3547,(R Z7534 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R Z7684 u64 64),(R u65 Z69 65)⟩,⟨Z1041,(R (R Z4971 u87 87) u102 102),Z1041,Z1041⟩,⟨(R Z2020 u47 47),(R Z5792 u102 102),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u63 Z2796 63),Z7197,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u78 Z284 78),Z4302,Z7805,(R u78 Z284 78)⟩,⟨Z1204,(R (R Z5227 u87 87) u102 102),Z1204,Z1204⟩,⟨Z2201,Z6372,Z2201,Z2201⟩,⟨Z2999,(R (R Z7351 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z486 78),Z4658,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1398,(R Z5382 u102 102),Z1398,Z1398⟩,⟨(R u109 Z2326 109),(R Z6797 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3309,Z7430,Z3309,Z3309⟩⟩,⟨⟨(R Z774 u80 80),Z4844,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1731,(R (R Z5653 u29 29) u93 93),Z1731,Z1731⟩,⟨(R u113 Z2614 113),Z6959,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3641,(R Z7579 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4014,Z7710,(R u65 Z130 65)⟩,⟨Z1103,(R (R Z5009 u29 29) u93 93),Z1103,Z1103⟩,⟨Z2051,Z5840,Z2051,Z2051⟩,⟨Z2846,(R Z7257 u94 94),Z2846,Z2846⟩⟩,⟨⟨Z344,(R (R Z4392 u87 87) u102 102),Z7837,Z344⟩,⟨Z1220,(R (R Z5265 u29 29) u93 93),Z1220,Z1220⟩,⟨(R u107 Z2229 107),(R Z6500 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R (R Z7367 u16 16) u80 80) u94 94),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4743 u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1457,(R Z5426 u87 87),Z1457,Z1457⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z6839 u28 28) u94 94),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3395,(R Z7455 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R Z931 u90 90),Z4864,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1828 107),Z5699,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2661,(R Z7001 u94 94),Z2661,Z2661⟩,⟨Z3688,Z7610,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R Z7647 u28 28),(R u65 Z20 65)⟩,⟨Z992,Z4922,Z992,Z992⟩,⟨Z1878,(R (R Z5733 u29 29) u93 93),Z1878,Z1878⟩,⟨(R u49 Z2682 49),(R Z7073 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z186,Z4106,(R Z7764 u28 28),Z186⟩,⟨Z1133,Z5042,Z1133,Z1133⟩,⟨Z2080,(R Z6198 u94 94),Z2080,Z2080⟩,⟨Z2878,(R (R (R Z7311 u16 16) u80 80) u94 94),Z2878,Z2878⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4530 u29 29) u93 93),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1252 u87 87),Z5307,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2250 43),(R Z6721 u28 28),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3104,(R (R Z7392 u16 16) u80 80),Z3104,Z3104⟩⟩,⟨⟨Z611,Z4790,Z611,Z611⟩,⟨(R u63 Z1592 63),Z5490,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2521 113),Z6874,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3500,Z7484,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,Z7667,(R u1 Z39 1)⟩,⟨Z1027,Z4948,Z1027,Z1027⟩,⟨Z1959,(R Z5762 u102 102),Z1959,Z1959⟩,⟨Z2750,(R (R Z7173 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),Z4266,(R Z7788 u94 94),(R u65 Z232 65)⟩,⟨Z1157,(R Z5208 u87 87),Z1157,Z1157⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2928 113),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4580,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1371,(R (R Z5363 u29 29) u93 93),Z1371,Z1371⟩,⟨(R u45 Z2307 45),(R (R Z6775 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),Z7417,(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),(R (R (R Z4815 u29 29) u87 87) u93 93),(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110)⟩,⟨Z1658,(R Z5544 u87 87),Z1658,Z1658⟩,⟨(R u113 Z2557 113),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3579,(R Z7556 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R Z7691 u28 28),Z88⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z4991 u29 29) u93 93),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2026,Z5802,Z2026,Z2026⟩,⟨Z2816,(R Z7229 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4326 u29 29) u93 93),(R Z7811 u64 64),(R Z296 u102 102)⟩,⟨Z1208,(R (R Z5247 u29 29) u93 93),Z1208,Z1208⟩,⟨(R Z2206 u110 110),Z6440,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u78 Z498 78),Z4680,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1407,Z5386,Z1407,Z1407⟩,⟨(R u45 Z2331 45),(R Z6809 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3318,(R Z7435 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4850 u29 29) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1771,(R (R Z5657 u29 29) u93 93),Z1771,Z1771⟩,⟨Z2628,Z6965,Z2628,Z2628⟩,⟨Z3656,(R (R Z7596 u28 28) u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z159,Z4036,Z7728,Z159⟩,⟨Z1107,Z5015,Z1107,Z1107⟩,⟨Z2055,Z5853,Z2055,Z2055⟩,⟨Z2853,Z7270,Z2853,Z2853⟩⟩,⟨⟨(R Z350 u87 87),(R Z4410 u87 87),(R Z7845 u64 64),(R Z350 u87 87)⟩,⟨Z1226,Z5271,Z1226,Z1226⟩,⟨(R u107 Z2234 107),(R Z6586 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3083,(R (R Z7372 u16 16) u80 80),Z3083,Z3083⟩⟩,⟨⟨(R u107 Z558 107),Z4748,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1461 u90 90),Z5450,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u49 Z2505 49),(R Z6850 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3433,(R Z7459 u94 94),Z3433,Z3433⟩⟩,⟨⟨Z936,Z4871,Z936,Z936⟩,⟨Z1841,(R (R Z5711 u29 29) u93 93),Z1841,Z1841⟩,⟨Z2665,(R Z7005 u94 94),Z2665,Z2665⟩,⟨Z3710,Z7618,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R Z7652 u94 94),(R u65 Z24 65)⟩,⟨Z999,Z4928,Z999,Z999⟩,⟨Z1884,(R (R Z5739 u29 29) u93 93),Z1884,Z1884⟩,⟨(R u113 Z2712 113),(R Z7109 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z190,(R Z4200 u87 87),(R Z7773 u94 94),Z190⟩,⟨(R Z1142 u94 94),Z5048,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2084,(R (R Z6244 u16 16) u80 80),Z2084,Z2084⟩,⟨Z2882,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z382,(R (R Z4538 u29 29) u93 93),Z382,Z382⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R (R Z5329 u29 29) u87 87) u93 93),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2270 107),(R (R Z6732 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7398,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z615,Z4795,Z615,Z615⟩,⟨(R (R Z1621 u93 93) u127 127),Z5503,(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R u49 Z2528 49),Z6889,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3517,(R Z7492 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,Z7674,(R u1 Z45 1)⟩,⟨Z1031,Z4957,Z1031,Z1031⟩,⟨Z1966,Z5768,Z1966,Z1966⟩,⟨(R u126 Z2769 126),(R (R Z7180 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z247,Z4278,(R (R Z7793 u64 64) u94 94),Z247⟩,⟨Z1161,(R Z5214 u102 102),Z1161,Z1161⟩,⟨Z2155,Z6308,Z2155,Z2155⟩,⟨Z2946,(R (R Z7339 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),Z4604,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,(R (R Z5367 u29 29) u93 93),Z1389,Z1389⟩,⟨(R u45 Z2311 45),Z6781,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u126 Z3301 126),Z7421,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4820 u87 87),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1673 u94 94),(R Z5556 u87 87),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2579 49),(R Z6937 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3616,(R Z7569 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3986,(R (R Z7696 u28 28) u64 64),(R u65 Z115 65)⟩,⟨Z1095,Z4998,Z1095,Z1095⟩,⟨Z2038,Z5811,Z2038,Z2038⟩,⟨(R Z2836 u87 87),Z7240,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z310,Z4354,Z7819,Z310⟩,⟨Z1212,Z5254,Z1212,Z1212⟩,⟨(R u43 Z2216 43),Z6464,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3041 107),(R (R (R Z7359 u16 16) u28 28) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z512,Z4700,Z512,Z512⟩,⟨Z1412,(R Z5394 u102 102),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6814,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3351,(R Z7443 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4854 u29 29) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1780 u102 102),(R Z5664 u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2646,Z6974,Z2646,Z2646⟩,⟨Z3674,(R Z7600 u94 94),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z172,Z4040,(R (R Z7739 u28 28) u94 94),Z172⟩,⟨Z1111,Z5023,Z1111,Z1111⟩,⟨Z2059,Z6044,Z2059,Z2059⟩,⟨(R Z2865 u64 64),(R (R Z7295 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z354,(R (R Z4472 u29 29) u93 93),Z354,Z354⟩,⟨Z1240,Z5281,Z1240,Z1240⟩,⟨(R u107 Z2238 107),Z6610,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3090,(R (R (R Z7376 u16 16) u64 64) u80 80),Z3090,Z3090⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4772,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u26 Z1530 26),(R (R (R Z5456 u29 29) u93 93) u102 102),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2509 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3439,Z7466,Z3439,Z3439⟩⟩,⟨⟨Z960,(R Z4878 u102 102),Z960,Z960⟩,⟨Z1853,(R (R (R Z5717 u29 29) u93 93) u102 102),Z1853,Z1853⟩,⟨Z2670,Z7016,Z2670,Z2670⟩,⟨Z3719,(R Z7626 u64 64),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R Z7656 u94 94),(R u65 Z28 65)⟩,⟨Z1008,Z4934,Z1008,Z1008⟩,⟨Z1888,(R (R Z5747 u29 29) u93 93),Z1888,Z1888⟩,⟨(R u113 Z2719 113),(R Z7139 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4216,(R Z7777 u94 94),(R u1 Z195 1)⟩,⟨(R Z1147 u94 94),(R (R Z5197 u29 29) u93 93),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2094,(R (R (R Z6258 u16 16) u80 80) u94 94),Z2094,Z2094⟩,⟨Z2886,(R (R Z7324 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨Z389,(R (R Z4543 u29 29) u93 93),Z389,Z389⟩,⟨(R u26 Z1315 26),(R Z5334 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2274 107),(R (R Z6764 u16 16) u80 80),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3189 126),Z7406,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4802 u29 29) u93 93),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1625,(R (R (R Z5533 u29 29) u87 87) u93 93),Z1625,Z1625⟩,⟨(R u113 Z2549 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3534,(R Z7513 u94 94),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,Z7679,(R u65 Z65 65)⟩,⟨Z1036,Z4963,Z1036,Z1036⟩,⟨Z2006,Z5776,Z2006,Z2006⟩,⟨(R u126 Z2778 126),Z7191,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z272 u14 14),Z4286,Z7798,(R Z272 u14 14)⟩,⟨Z1173,Z5219,Z1173,Z1173⟩,⟨Z2178,Z6336,Z2178,Z2178⟩,⟨(R u126 Z2983 126),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z455,(R Z4632 u102 102),Z455,Z455⟩,⟨Z1393,Z5373,Z1393,Z1393⟩,⟨(R u109 Z2321 109),Z6788,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u126 Z3305 126),Z7426,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z750 u47 47),Z4839,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5566 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2604 113),Z6942,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3620,Z7573,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4004,(R Z7703 u94 94),(R u65 Z125 65)⟩,⟨Z1099,(R (R Z5005 u29 29) u93 93),Z1099,Z1099⟩,⟨Z2047,(R Z5828 u102 102),Z2047,Z2047⟩,⟨Z2840,(R Z7251 u28 28),Z2840,Z2840⟩⟩,⟨⟨Z331,(R (R (R Z4378 u29 29) u87 87) u93 93),Z7833,Z331⟩,⟨Z1216,(R (R Z5261 u29 29) u93 93),Z1216,Z1216⟩,⟨(R (R u43 Z2225 43) u47 47),Z6482,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R Z3073 u64 64),(R (R (R Z7363 u16 16) u80 80) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4739,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1447,Z5409,Z1447,Z1447⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6824,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3373,(R Z7450 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z906,(R Z4860 u102 102),Z906,Z906⟩,⟨(R u107 Z1815 107),(R Z5683 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2651,(R Z6981 u64 64),Z2651,Z2651⟩,⟨Z3680,(R (R Z7604 u64 64) u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4078 u29 29) u93 93),(R Z7749 u28 28),Z176⟩,⟨Z1115,(R Z5029 u102 102),Z1115,Z1115⟩,⟨Z2063,Z6088,Z2063,Z2063⟩,⟨Z2869,(R (R Z7299 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z360,(R (R Z4514 u29 29) u93 93),Z360,Z360⟩,⟨Z1244,(R Z5288 u102 102),Z1244,Z1244⟩,⟨Z2242,(R Z6670 u64 64),Z2242,Z2242⟩,⟨Z3096,(R (R (R Z7382 u16 16) u64 64) u80 80),Z3096,Z3096⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4776 u102 102),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1578,(R (R Z5460 u29 29) u93 93),Z1578,Z1578⟩,⟨(R u113 Z2513 113),Z6860,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3464,Z7470,Z3464,Z3464⟩⟩,⟨⟨Z982,Z4884,Z982,Z982⟩,⟨Z1862,(R (R Z5721 u29 29) u93 93),Z1862,Z1862⟩,⟨Z2674,(R Z7030 u64 64),Z2674,Z2674⟩,⟨Z3756,Z7630,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3762,(R Z7642 u64 64),(R u1 Z8 1)⟩,⟨(R Z988 u87 87),Z4895,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1873,(R (R (R Z5728 u29 29) u93 93) u102 102),Z1873,Z1873⟩,⟨Z2679,(R (R Z7065 u16 16) u80 80),Z2679,Z2679⟩⟩,⟨⟨Z181,(R Z4092 u102 102),(R (R Z7758 u28 28) u64 64),Z181⟩,⟨Z1127,Z5037,Z1127,Z1127⟩,⟨Z2068,Z6160,Z2068,Z2068⟩,⟨Z2875,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z372,(R (R (R Z4524 u29 29) u93 93) u102 102),Z372,Z372⟩,⟨(R Z1249 u87 87),Z5299,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u43 Z2247 43),Z6713,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3101,(R (R Z7388 u16 16) u80 80),Z3101,Z3101⟩⟩,⟨⟨Z605,(R Z4785 u87 87),Z605,Z605⟩,⟨Z1589,(R Z5484 u102 102),Z1589,Z1589⟩,⟨(R u113 Z2518 113),(R Z6868 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3491,Z7480,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,Z7663,(R u65 Z34 65)⟩,⟨Z1022,(R Z4944 u102 102),Z1022,Z1022⟩,⟨(R u109 Z1936 109),Z5757,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2734,Z7152,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z226 65),Z4236,(R Z7784 u94 94),(R u65 Z226 65)⟩,⟨Z1153,Z5203,Z1153,Z1153⟩,⟨(R Z2099 u102 102),(R (R Z6272 u16 16) u80 80),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2892,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R Z400 u80 80),Z4568,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u26 Z1326 26),Z5354,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u45 Z2299 45),(R (R Z6772 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7414 u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u78 Z702 78),Z4809,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z5538 u29 29) u87 87) u93 93),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z6924 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3572,(R Z7536 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,Z7685,(R u65 Z70 65)⟩,⟨(R Z1064 u29 29),(R Z4972 u87 87),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R Z2021 u47 47),Z5796,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2797,Z7200,Z2797,Z2797⟩⟩,⟨⟨Z285,(R Z4316 u87 87),(R Z7807 u64 64),Z285⟩,⟨Z1205,(R Z5228 u87 87),Z1205,Z1205⟩,⟨(R Z2202 u110 110),Z6404,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨Z489,Z4674,Z489,Z489⟩,⟨Z1399,Z5383,Z1399,Z1399⟩,⟨(R u109 Z2327 109),Z6798,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3310,Z7432,Z3310,Z3310⟩⟩,⟨⟨(R Z775 u80 80),Z4845,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1742,(R (R Z5654 u29 29) u93 93),Z1742,Z1742⟩,⟨(R u113 Z2616 113),Z6960,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3652,Z7584,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z139,Z4016,(R Z7711 u64 64),Z139⟩,⟨Z1104,Z5012,Z1104,Z1104⟩,⟨Z2052,Z5843,Z2052,Z2052⟩,⟨Z2847,(R Z7260 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R Z347 u87 87),(R Z4402 u87 87),(R Z7839 u64 64),(R Z347 u87 87)⟩,⟨Z1221,Z5268,Z1221,Z1221⟩,⟨(R u107 Z2230 107),Z6528,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R (R Z7368 u16 16) u80 80) u94 94),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4744,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1458,(R (R Z5443 u29 29) u93 93),Z1458,Z1458⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z6844 u28 28),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3399,(R Z7456 u94 94),Z3399,Z3399⟩⟩,⟨⟨Z932,(R Z4868 u102 102),Z932,Z932⟩,⟨(R u107 Z1830 107),(R (R Z5708 u29 29) u93 93),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2662,(R Z7002 u94 94),Z2662,Z2662⟩,⟨Z3691,Z7612,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,(R Z7648 u28 28),(R u65 Z21 65)⟩,⟨Z993,(R Z4923 u87 87),Z993,Z993⟩,⟨Z1879,(R (R Z5734 u29 29) u93 93),Z1879,Z1879⟩,⟨(R u49 Z2688 49),Z7077,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z187,Z4110,(R (R Z7767 u28 28) u64 64),Z187⟩,⟨Z1134,Z5043,Z1134,Z1134⟩,⟨Z2081,(R (R Z6234 u16 16) u80 80),Z2081,Z2081⟩,⟨Z2879,(R (R Z7312 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4532 u29 29) u93 93),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z5316 u29 29) u93 93),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2251 43),(R Z6722 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3105,(R (R (R Z7394 u16 16) u64 64) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R Z612 u80 80),(R Z4791 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1604,Z5491,Z1604,Z1604⟩,⟨(R u49 Z2523 49),(R Z6877 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3501,(R Z7485 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,Z7668,(R u1 Z41 1)⟩,⟨Z1028,Z4949,Z1028,Z1028⟩,⟨Z1962,(R Z5763 u102 102),Z1962,Z1962⟩,⟨(R Z2756 u62 62),(R (R Z7177 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4269 u29 29) u93 93),(R (R Z7790 u64 64) u94 94),(R u65 Z233 65)⟩,⟨Z1158,Z5210,Z1158,Z1158⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4592 u102 102),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1383 u28 28),(R (R Z5364 u29 29) u93 93),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2308 45),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),Z7418,(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z4816 u87 87),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1660,(R Z5545 u87 87),Z1660,Z1660⟩,⟨(R u113 Z2558 113),Z6933,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3599,(R Z7560 u64 64),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R Z7693 u28 28),(R u1 Z89 1)⟩,⟨(R Z1091 u87 87),Z4993,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2029,Z5803,Z2029,Z2029⟩,⟨Z2819,Z7230,Z2819,Z2819⟩⟩,⟨⟨Z300,(R (R Z4328 u29 29) u93 93),Z7813,Z300⟩,⟨Z1209,Z5249,Z1209,Z1209⟩,⟨(R u43 Z2212 43),Z6450,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3028 107),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z500,Z4684,Z500,Z500⟩,⟨Z1408,Z5387,Z1408,Z1408⟩,⟨(R u45 Z2334 45),Z6811,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3320,Z7436,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4851 u29 29) u93 93) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1772,(R (R Z5658 u29 29) u93 93),Z1772,Z1772⟩,⟨Z2636,Z6967,Z2636,Z2636⟩,⟨Z3660,(R Z7597 u94 94),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z160,Z4037,(R Z7732 u64 64),Z160⟩,⟨Z1108,Z5017,Z1108,Z1108⟩,⟨Z2056,Z5982,Z2056,Z2056⟩,⟨Z2856,(R Z7271 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4469 u29 29) u93 93),(R Z7847 u64 64),(R Z351 u87 87)⟩,⟨Z1227,Z5273,Z1227,Z1227⟩,⟨(R u107 Z2235 107),(R Z6588 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3085,(R (R Z7373 u16 16) u80 80),Z3085,Z3085⟩⟩,⟨⟨Z559,Z4768,Z559,Z559⟩,⟨(R Z1462 u90 90),Z5451,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u113 Z2506 113),(R Z6851 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3434,(R (R Z7460 u64 64) u94 94),Z3434,Z3434⟩⟩,⟨⟨Z941,Z4872,Z941,Z941⟩,⟨Z1847,(R (R Z5712 u29 29) u93 93),Z1847,Z1847⟩,⟨Z2666,(R Z7006 u94 94),Z2666,Z2666⟩,⟨Z3712,Z7619,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R Z7653 u94 94),(R u65 Z25 65)⟩,⟨Z1001,(R Z4929 u102 102),Z1001,Z1001⟩,⟨Z1885,(R (R Z5740 u29 29) u93 93),Z1885,Z1885⟩,⟨(R u113 Z2713 113),Z7112,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z191,Z4208,(R Z7774 u94 94),Z191⟩,⟨(R Z1143 u94 94),Z5051,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2085,(R (R Z6246 u16 16) u80 80),Z2085,Z2085⟩,⟨Z2883,(R (R Z7320 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z383,(R (R Z4540 u29 29) u93 93),Z383,Z383⟩,⟨(R u26 Z1312 26),(R Z5330 u87 87),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2271 107),Z6736,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7399,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z616 u80 80),Z4796,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u127 127),(R (R (R Z5521 u29 29) u87 87) u93 93),(R (R (R Z1622 u87 87) u93 93) u127 127),(R (R (R Z1622 u87 87) u93 93) u127 127)⟩,⟨(R u49 Z2529 49),(R Z6892 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3519,(R Z7503 u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,Z7675,(R u65 Z62 65)⟩,⟨Z1032,(R Z4958 u102 102),Z1032,Z1032⟩,⟨Z1967,Z5769,Z1967,Z1967⟩,⟨(R u126 Z2771 126),(R (R Z7186 u16 16) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z263,Z4280,(R (R Z7795 u64 64) u94 94),Z263⟩,⟨Z1163,Z5215,Z1163,Z1163⟩,⟨Z2175,(R Z6314 u94 94),Z2175,Z2175⟩,⟨(R u26 Z2962 26),(R (R Z7340 u16 16) u80 80),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4608,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1390,(R (R Z5368 u29 29) u93 93),Z1390,Z1390⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z6784 u94 94),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u126 Z3302 126),(R Z7422 u64 64),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4822 u87 87),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R Z5561 u87 87) u102 102),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u49 Z2588 49),Z6938,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3617,Z7570,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3990,(R Z7697 u94 94),(R u65 Z116 65)⟩,⟨Z1096,(R (R Z5002 u29 29) u93 93),Z1096,Z1096⟩,⟨Z2043,(R Z5818 u102 102),Z2043,Z2043⟩,⟨(R (R Z2837 u87 87) u127 127),Z7246,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z320,Z4356,(R Z7822 u64 64),Z320⟩,⟨Z1213,(R (R Z5258 u29 29) u93 93),Z1213,Z1213⟩,⟨(R u43 Z2222 43),Z6466,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3045 107),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u43 Z519 43),Z4734,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1444,Z5403,Z1444,Z1444⟩,⟨Z2435,(R Z6820 u94 94),Z2435,Z2435⟩,⟨Z3352,(R (R Z7444 u28 28) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4855 u29 29) u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1781,Z5668,Z1781,Z1781⟩,⟨Z2647,Z6976,Z2647,Z2647⟩,⟨Z3675,(R Z7601 u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z173,Z4056,(R (R (R Z7740 u28 28) u64 64) u94 94),Z173⟩,⟨Z1112,Z5024,Z1112,Z1112⟩,⟨Z2060,(R Z6068 u94 94),Z2060,Z2060⟩,⟨(R Z2866 u64 64),(R (R Z7296 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z356,Z4474,Z356,Z356⟩,⟨Z1241,Z5282,Z1241,Z1241⟩,⟨(R u107 Z2239 107),Z6612,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3091,(R (R Z7377 u16 16) u80 80),Z3091,Z3091⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4773 u29 29) u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1543 u14 14) u29 29) u62 62),(R (R Z5457 u29 29) u93 93),(R (R (R Z1543 u14 14) u29 29) u62 62),(R (R (R Z1543 u14 14) u29 29) u62 62)⟩,⟨(R u113 Z2510 113),Z6856,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3460,(R Z7467 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z970,(R Z4879 u102 102),Z970,Z970⟩,⟨Z1856,(R (R Z5718 u29 29) u93 93),Z1856,Z1856⟩,⟨Z2671,Z7022,Z2671,Z2671⟩,⟨Z3722,Z7627,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3818,(R Z7658 u94 94),(R u65 Z29 65)⟩,⟨(R Z1014 u28 28),(R Z4938 u87 87),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1889,(R Z5753 u102 102),Z1889,Z1889⟩,⟨(R u113 Z2720 113),(R Z7140 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4220,(R Z7779 u94 94),(R u1 Z200 1)⟩,⟨Z1149,Z5198,Z1149,Z1149⟩,⟨Z2095,(R (R (R Z6260 u16 16) u80 80) u94 94),Z2095,Z2095⟩,⟨Z2888,(R (R Z7326 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨Z391,(R (R Z4544 u29 29) u93 93),Z391,Z391⟩,⟨(R u26 Z1316 26),(R Z5335 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2275 107),(R (R Z6767 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 Z3195 126),Z7407,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4804,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1627,(R (R (R (R Z5534 u29 29) u87 87) u93 93) u102 102),Z1627,Z1627⟩,⟨(R u113 Z2550 113),(R (R Z6919 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3540,(R (R Z7530 u28 28) u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R Z7681 u64 64),(R u65 Z66 65)⟩,⟨Z1037,(R (R (R Z4968 u29 29) u87 87) u93 93),Z1037,Z1037⟩,⟨Z2008,Z5783,Z2008,Z2008⟩,⟨(R Z2783 u102 102),(R Z7192 u28 28),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u78 Z275 78),Z4294,(R Z7802 u64 64),(R u78 Z275 78)⟩,⟨Z1201,(R (R (R Z5224 u29 29) u87 87) u93 93),Z1201,Z1201⟩,⟨Z2179,Z6344,Z2179,Z2179⟩,⟨(R u126 Z2984 126),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z459,(R Z4636 u102 102),Z459,Z459⟩,⟨Z1394,(R Z5374 u102 102),Z1394,Z1394⟩,⟨(R u109 Z2323 109),Z6789,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 Z3306 126),Z7427,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z764,Z4840,Z764,Z764⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5569 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2605 113),Z6944,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3632,Z7574,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4006 u29 29) u93 93),(R (R Z7704 u64 64) u94 94),(R u65 Z126 65)⟩,⟨Z1100,(R (R Z5006 u29 29) u93 93),Z1100,Z1100⟩,⟨Z2048,(R Z5829 u102 102),Z2048,Z2048⟩,⟨Z2841,(R Z7253 u28 28),Z2841,Z2841⟩⟩,⟨⟨Z333,(R (R (R Z4380 u29 29) u87 87) u93 93),Z7834,Z333⟩,⟨Z1217,(R (R Z5262 u29 29) u93 93),Z1217,Z1217⟩,⟨(R u107 Z2226 107),Z6484,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R (R Z7364 u16 16) u80 80) u94 94),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4740 u29 29) u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1448,(R Z5419 u87 87),Z1448,Z1448⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6825,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3375,(R Z7451 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z921,Z4861,Z921,Z921⟩,⟨(R u107 Z1818 107),(R Z5684 u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2652,(R Z6983 u94 94),Z2652,Z2652⟩,⟨Z3682,Z7607,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z177,(R (R Z4080 u29 29) u93 93),(R (R Z7753 u28 28) u64 64),Z177⟩,⟨Z1121,(R Z5031 u102 102),Z1121,Z1121⟩,⟨Z2064,(R (R Z6108 u16 16) u80 80),Z2064,Z2064⟩,⟨Z2870,(R (R Z7301 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z363,(R (R Z4516 u29 29) u93 93),Z363,Z363⟩,⟨Z1245,(R Z5289 u102 102),Z1245,Z1245⟩,⟨(R u43 Z2243 43),Z6674,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3097,(R (R Z7383 u16 16) u80 80),Z3097,Z3097⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4777,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u63 Z1579 63),(R (R Z5461 u29 29) u93 93),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2514 113),(R Z6862 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3465,Z7474,Z3465,Z3465⟩⟩,⟨⟨(R Z983 u87 87),Z4885,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1863,(R (R Z5722 u29 29) u93 93),Z1863,Z1863⟩,⟨Z2675,(R Z7033 u64 64),Z2675,Z2675⟩,⟨Z3758,(R Z7633 u28 28),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R (R Z7643 u28 28) u94 94),(R u1 Z18 1)⟩,⟨Z989,Z4898,Z989,Z989⟩,⟨Z1875,(R (R (R Z5729 u29 29) u93 93) u102 102),Z1875,Z1875⟩,⟨Z2680,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2680,Z2680⟩⟩,⟨⟨Z184,Z4102,(R Z7759 u28 28),Z184⟩,⟨Z1128,Z5038,Z1128,Z1128⟩,⟨Z2069,Z6174,Z2069,Z2069⟩,⟨Z2876,(R (R Z7307 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4526 u29 29) u93 93),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1250 u87 87),Z5303,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u43 Z2248 43),(R (R Z6715 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3102,(R (R Z7389 u16 16) u80 80),Z3102,Z3102⟩⟩,⟨⟨Z606,(R (R Z4788 u29 29) u93 93),Z606,Z606⟩,⟨(R u63 Z1590 63),(R Z5485 u102 102),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2519 113),Z6870,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3496,(R Z7482 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,Z7664,(R u1 Z36 1)⟩,⟨Z1025,Z4946,Z1025,Z1025⟩,⟨(R Z1939 u102 102),Z5758,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2737,Z7160,Z2737,Z2737⟩⟩,⟨⟨(R u65 Z227 65),Z4240,(R (R Z7786 u64 64) u94 94),(R u65 Z227 65)⟩,⟨Z1154,Z5204,Z1154,Z1154⟩,⟨(R Z2101 u102 102),(R (R Z6280 u16 16) u80 80),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u49 Z2895 49),(R (R Z7332 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z401 u80 80),Z4572,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u26 Z1327 26),Z5357,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 Z2300 45),(R (R Z6773 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7415,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z4810,(R (R (R u78 Z719 78) u80 80) u110 110),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z5539 u29 29) u87 87) u93 93),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z6927 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3575,(R (R Z7538 u64 64) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R Z7686 u64 64),(R u65 Z71 65)⟩,⟨Z1065,(R Z4973 u87 87),Z1065,Z1065⟩,⟨(R Z2022 u47 47),Z5797,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u63 Z2807 63),(R Z7201 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u78 Z287 78),Z4322,Z7808,(R u78 Z287 78)⟩,⟨Z1206,(R Z5230 u87 87),Z1206,Z1206⟩,⟨(R Z2203 u110 110),Z6420,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u43 Z3009 43),(R (R (R (R Z7353 u16 16) u28 28) u80 80) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z492 78),Z4676,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1401,Z5384,Z1401,Z1401⟩,⟨(R (R u109 Z2328 109) u110 110),Z6801,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R Z3315 u127 127),(R Z7433 u64 64),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z776,Z4846,Z776,Z776⟩,⟨Z1754,(R (R (R Z5655 u29 29) u93 93) u102 102),Z1754,Z1754⟩,⟨(R u113 Z2617 113),(R Z6961 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3653,Z7585,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z141,(R Z4020 u102 102),(R Z7717 u64 64),Z141⟩,⟨Z1105,(R Z5013 u102 102),Z1105,Z1105⟩,⟨Z2053,Z5844,Z2053,Z2053⟩,⟨Z2850,(R Z7263 u94 94),Z2850,Z2850⟩⟩,⟨⟨Z348,(R Z4404 u87 87),(R Z7841 u64 64),Z348⟩,⟨Z1222,(R Z5269 u102 102),Z1222,Z1222⟩,⟨(R u107 Z2232 107),(R (R Z6568 u28 28) u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3079,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z3079,Z3079⟩⟩,⟨⟨(R u107 Z556 107),Z4746,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1459,(R Z5446 u102 102),Z1459,Z1459⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z6847 u28 28) u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3412,(R Z7457 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R Z933 u90 90),Z4869,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1837,(R (R (R Z5709 u29 29) u93 93) u102 102),Z1837,Z1837⟩,⟨Z2663,(R Z7003 u94 94),Z2663,Z2663⟩,⟨Z3707,Z7613,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R Z7649 u28 28),(R u65 Z22 65)⟩,⟨Z995,(R (R Z4926 u29 29) u93 93),Z995,Z995⟩,⟨Z1880,(R (R Z5735 u29 29) u93 93),Z1880,Z1880⟩,⟨(R u49 Z2694 49),(R Z7086 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z188,Z4112,(R (R Z7768 u28 28) u64 64),Z188⟩,⟨Z1137,Z5044,Z1137,Z1137⟩,⟨Z2082,(R (R Z6236 u16 16) u80 80),Z2082,Z2082⟩,⟨Z2880,(R (R Z7316 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4534 u29 29) u93 93),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1302 u90 90) u93 93),Z5324,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2252 43),Z6725,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R Z613 u80 80),Z4793,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1619 u87 87) u93 93),Z5495,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2525 49),(R Z6882 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3506,(R Z7488 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,Z7669,(R u1 Z42 1)⟩,⟨Z1029,(R Z4952 u87 87),Z1029,Z1029⟩,⟨Z1964,(R Z5764 u102 102),Z1964,Z1964⟩,⟨Z2757,(R (R (R Z7178 u16 16) u28 28) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4271 u29 29) u93 93),(R Z7791 u94 94),(R u65 Z237 65)⟩,⟨Z1159,(R (R Z5211 u29 29) u93 93),Z1159,Z1159⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6302,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4596,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1385 u28 28),(R (R (R Z5365 u29 29) u93 93) u102 102),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2309 45),Z6779,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),Z7419,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),(R Z4817 u87 87),(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110)⟩,⟨Z1669,(R Z5547 u87 87),Z1669,Z1669⟩,⟨Z2575,Z6934,Z2575,Z2575⟩,⟨Z3613,Z7562,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3982,(R Z7694 u28 28),(R u1 Z91 1)⟩,⟨(R Z1093 u93 93),(R Z4994 u102 102),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2032,Z5804,Z2032,Z2032⟩,⟨(R Z2834 u127 127),(R Z7238 u28 28),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z308,Z4344,Z7815,Z308⟩,⟨Z1210,(R Z5250 u102 102),Z1210,Z1210⟩,⟨(R u43 Z2213 43),(R Z6458 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3033 107),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u78 Z503 78),Z4696,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1409,(R Z5392 u102 102),Z1409,Z1409⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6812,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3322,Z7440,Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4852 u29 29) u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1778 u102 102),(R (R Z5659 u29 29) u93 93),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2642,(R Z6970 u64 64),Z2642,Z2642⟩,⟨Z3671,(R Z7598 u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z161,Z4038,(R (R Z7737 u28 28) u94 94),Z161⟩,⟨Z1109,(R Z5021 u102 102),Z1109,Z1109⟩,⟨Z2057,Z5984,Z2057,Z2057⟩,⟨Z2859,(R (R Z7293 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4470 u29 29) u93 93),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1238,Z5274,Z1238,Z1238⟩,⟨(R u107 Z2236 107),(R Z6596 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3087,(R (R Z7374 u16 16) u80 80),Z3087,Z3087⟩⟩,⟨⟨Z565,Z4769,Z565,Z565⟩,⟨(R Z1463 u90 90),(R (R Z5454 u29 29) u93 93),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u113 Z2507 113),(R Z6852 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3436,Z7463,Z3436,Z3436⟩⟩,⟨⟨Z957,Z4873,Z957,Z957⟩,⟨Z1849,(R (R Z5713 u29 29) u93 93),Z1849,Z1849⟩,⟨Z2668,(R Z7007 u94 94),Z2668,Z2668⟩,⟨Z3715,(R Z7622 u64 64),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3810,(R Z7654 u94 94),(R u65 Z26 65)⟩,⟨Z1002,Z4930,Z1002,Z1002⟩,⟨Z1886,(R (R Z5743 u29 29) u93 93),Z1886,Z1886⟩,⟨(R u113 Z2714 113),(R Z7134 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z192,(R (R Z4210 u29 29) u93 93),(R (R Z7775 u64 64) u94 94),Z192⟩,⟨(R Z1145 u94 94),(R Z5194 u87 87),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2092,(R (R Z6248 u16 16) u80 80),Z2092,Z2092⟩,⟨Z2884,(R (R (R Z7322 u16 16) u28 28) u80 80),Z2884,Z2884⟩⟩,⟨⟨Z385,(R (R Z4541 u29 29) u93 93),Z385,Z385⟩,⟨(R u26 Z1313 26),(R Z5331 u87 87),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2272 107),(R Z6739 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3185 126),(R Z7402 u94 94),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4799 u87 87),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5529 u87 87),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2530 49),Z6895,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3525,Z7507,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R Z7677 u64 64),(R u65 Z63 65)⟩,⟨Z1033,Z4959,Z1033,Z1033⟩,⟨Z1969,Z5770,Z1969,Z1969⟩,⟨Z2773,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R Z268 u14 14),(R Z4282 u102 102),(R (R Z7796 u64 64) u94 94),(R Z268 u14 14)⟩,⟨Z1164,Z5217,Z1164,Z1164⟩,⟨Z2176,(R Z6316 u94 94),Z2176,Z2176⟩,⟨(R u126 Z2973 126),(R (R Z7341 u16 16) u80 80),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4612,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1391,(R (R Z5369 u29 29) u93 93),Z1391,Z1391⟩,⟨(R u109 Z2319 109),Z6785,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 Z3303 126),Z7423,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4823 u87 87),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R Z5562 u87 87) u102 102),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2602 113),Z6940,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3618,Z7571,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3996 u87 87),(R Z7698 u94 94),(R u65 Z117 65)⟩,⟨Z1097,(R (R Z5003 u29 29) u93 93),Z1097,Z1097⟩,⟨Z2044,(R Z5819 u102 102),Z2044,Z2044⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z7247 u64 64),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z328,Z4358,Z7823,Z328⟩,⟨Z1214,(R (R Z5259 u29 29) u93 93),Z1214,Z1214⟩,⟨(R u43 Z2223 43),Z6468,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3047 u127 127),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u43 Z522 43),Z4736,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1445,Z5404,Z1445,Z1445⟩,⟨(R (R Z2456 u47 47) u64 64),Z6822,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3357,(R Z7447 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z883,(R (R Z4856 u29 29) u93 93),Z883,Z883⟩,⟨(R Z1782 u102 102),Z5676,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2648,Z6978,Z2648,Z2648⟩,⟨Z3677,(R Z7602 u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z174,(R Z4066 u87 87),(R Z7743 u28 28),Z174⟩,⟨Z1113,Z5025,Z1113,Z1113⟩,⟨Z2061,Z6070,Z2061,Z2061⟩,⟨Z2867,(R (R (R Z7297 u16 16) u28 28) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z357,Z4476,Z357,Z357⟩,⟨Z1242,(R Z5285 u102 102),Z1242,Z1242⟩,⟨(R u107 Z2240 107),Z6614,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3093,(R (R Z7378 u16 16) u80 80),Z3093,Z3093⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4774,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1572,(R (R Z5458 u29 29) u93 93),Z1572,Z1572⟩,⟨(R u113 Z2511 113),Z6858,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3462,Z7468,Z3462,Z3462⟩⟩,⟨⟨Z971,(R Z4880 u102 102),Z971,Z971⟩,⟨Z1858,(R (R Z5719 u29 29) u93 93),Z1858,Z1858⟩,⟨Z2672,Z7023,Z2672,Z2672⟩,⟨Z3724,Z7628,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3820,(R (R Z7659 u64 64) u94 94),(R u65 Z30 65)⟩,⟨Z1016,(R (R Z4941 u29 29) u93 93),Z1016,Z1016⟩,⟨(R u45 Z1892 45),Z5754,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2725 113),(R Z7141 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4224 u102 102),(R (R Z7781 u64 64) u94 94),(R u1 Z206 1)⟩,⟨Z1150,Z5199,Z1150,Z1150⟩,⟨(R Z2096 u102 102),(R (R Z6262 u16 16) u80 80),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2889,(R (R Z7327 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨Z392,Z4556,Z392,Z392⟩,⟨(R u26 Z1317 26),(R Z5336 u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2276 107),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7410 u64 64),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4805 u102 102),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R (R Z5535 u29 29) u87 87) u93 93),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z6920 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3545,(R Z7532 u94 94),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,Z7682,(R u65 Z67 65)⟩,⟨Z1038,(R Z4969 u87 87),Z1038,Z1038⟩,⟨(R Z2017 u47 47),(R Z5789 u102 102),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2787,(R Z7193 u94 94),Z2787,Z2787⟩⟩,⟨⟨Z276,Z4296,Z7803,Z276⟩,⟨Z1202,(R Z5225 u87 87),Z1202,Z1202⟩,⟨Z2195,Z6352,Z2195,Z2195⟩,⟨(R u126 Z2989 126),(R (R Z7345 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4640 u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1395,Z5378,Z1395,Z1395⟩,⟨(R u109 Z2324 109),(R Z6792 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3307,Z7428,Z3307,Z3307⟩⟩,⟨⟨(R Z772 u80 80),(R Z4841 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5573 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2612 113),(R Z6945 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3633,Z7576,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4008 u29 29) u93 93),Z7708,(R u65 Z127 65)⟩,⟨Z1101,(R (R Z5007 u29 29) u93 93),Z1101,Z1101⟩,⟨Z2049,(R Z5832 u102 102),Z2049,Z2049⟩,⟨Z2843,(R Z7255 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z335,(R Z4384 u87 87),Z7835,Z335⟩,⟨Z1218,(R (R Z5263 u29 29) u93 93),Z1218,Z1218⟩,⟨(R u107 Z2227 107),Z6486,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R (R Z7365 u16 16) u80 80) u94 94),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4741,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1449,(R (R (R Z5420 u29 29) u87 87) u93 93),Z1449,Z1449⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6828 u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3392,(R (R Z7452 u28 28) u64 64),Z3392,Z3392⟩⟩,⟨⟨Z922,Z4862,Z922,Z922⟩,⟨(R u107 Z1819 107),Z5687,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2659,(R Z6994 u28 28),Z2659,Z2659⟩,⟨Z3683,Z7608,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z178,Z4084,(R Z7754 u28 28),Z178⟩,⟨Z1122,(R Z5032 u102 102),Z1122,Z1122⟩,⟨Z2065,Z6120,Z2065,Z2065⟩,⟨Z2872,(R (R Z7302 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z365,(R (R Z4518 u29 29) u93 93),Z365,Z365⟩,⟨Z1246,Z5294,Z1246,Z1246⟩,⟨(R u43 Z2244 43),Z6678,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3098,(R (R Z7384 u16 16) u80 80),Z3098,Z3098⟩⟩,⟨⟨Z593,Z4779,Z593,Z593⟩,⟨Z1580,Z5477,Z1580,Z1580⟩,⟨(R u113 Z2515 113),Z6863,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3467,Z7475,Z3467,Z3467⟩⟩,⟨⟨(R Z984 u87 87),Z4886,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1864,(R (R (R Z5725 u29 29) u93 93) u102 102),Z1864,Z1864⟩,⟨Z2676,(R (R Z7056 u16 16) u80 80),Z2676,Z2676⟩,⟨Z3759,(R Z7634 u94 94),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R Z7646 u28 28),(R u65 Z19 65)⟩,⟨Z990,Z4921,Z990,Z990⟩,⟨Z1876,(R (R Z5732 u29 29) u93 93),Z1876,Z1876⟩,⟨Z2681,Z7070,Z2681,Z2681⟩⟩,⟨⟨Z185,Z4104,(R (R Z7762 u28 28) u64 64),Z185⟩,⟨Z1131,Z5039,Z1131,Z1131⟩,⟨Z2072,Z6190,Z2072,Z2072⟩,⟨Z2877,(R (R (R Z7310 u16 16) u28 28) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z376,(R (R Z4528 u29 29) u93 93),Z376,Z376⟩,⟨(R Z1251 u87 87),Z5304,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u43 Z2249 43),Z6719,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3103,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3103,Z3103⟩⟩,⟨⟨Z607,Z4789,Z607,Z607⟩,⟨(R u63 Z1591 63),Z5489,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2520 113),(R Z6873 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3498,Z7483,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,Z7665,(R u1 Z38 1)⟩,⟨Z1026,Z4947,Z1026,Z1026⟩,⟨Z1955,(R Z5761 u102 102),Z1955,Z1955⟩,⟨Z2746,(R Z7162 u64 64),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z231 65),(R Z4260 u87 87),(R Z7787 u94 94),(R u65 Z231 65)⟩,⟨Z1155,Z5205,Z1155,Z1155⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6284 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2921 113),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z402,Z4576,Z402,Z402⟩,⟨Z1360,Z5358,Z1360,Z1360⟩,⟨(R u45 Z2301 45),(R (R Z6774 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),Z7416,(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R Z4814 u87 87),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1656,(R (R Z5543 u87 87) u102 102),Z1656,Z1656⟩,⟨(R u113 Z2556 113),(R (R Z6928 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3578,Z7541,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z87,Z3884,(R (R Z7688 u28 28) u94 94),Z87⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z4975 u87 87),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2025,Z5798,Z2025,Z2025⟩,⟨Z2810,(R Z7228 u28 28),Z2810,Z2810⟩⟩,⟨⟨(R u78 Z290 78),Z4324,Z7809,(R u78 Z290 78)⟩,⟨Z1207,(R Z5231 u87 87),Z1207,Z1207⟩,⟨(R Z2204 u110 110),Z6428,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R u78 Z496 78),Z4678,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1404,Z5385,Z1404,Z1404⟩,⟨(R u45 Z2330 45),Z6806,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,(R Z7434 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4849 u29 29) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,(R (R Z5656 u29 29) u93 93),Z1755,Z1755⟩,⟨Z2626,(R Z6962 u94 94),Z2626,Z2626⟩,⟨Z3654,(R Z7592 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z158,Z4032,(R Z7726 u64 64),Z158⟩,⟨Z1106,Z5014,Z1106,Z1106⟩,⟨Z2054,Z5847,Z2054,Z2054⟩,⟨Z2852,(R (R Z7264 u64 64) u94 94),Z2852,Z2852⟩⟩,⟨⟨(R Z349 u87 87),(R Z4408 u87 87),Z7843,(R Z349 u87 87)⟩,⟨Z1224,Z5270,Z1224,Z1224⟩,⟨(R u107 Z2233 107),(R Z6580 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3082,(R (R Z7370 u16 16) u80 80),Z3082,Z3082⟩⟩,⟨⟨(R u107 Z557 107),Z4747,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1460 u90 90),Z5447,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R Z2486 u80 80),(R Z6849 u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3432,(R Z7458 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R Z934 u90 90),Z4870,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1840,(R (R Z5710 u29 29) u93 93),Z1840,Z1840⟩,⟨Z2664,(R Z7004 u94 94),Z2664,Z2664⟩,⟨Z3708,Z7614,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R (R Z7651 u28 28) u64 64),(R u65 Z23 65)⟩,⟨Z996,Z4927,Z996,Z996⟩,⟨Z1882,(R (R Z5738 u29 29) u93 93),Z1882,Z1882⟩,⟨(R u113 Z2708 113),(R Z7098 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z189,Z4192,(R Z7772 u94 94),Z189⟩,⟨Z1140,Z5047,Z1140,Z1140⟩,⟨Z2083,(R (R Z6242 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2881,(R (R Z7317 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨Z380,(R (R Z4536 u29 29) u93 93),Z380,Z380⟩,⟨(R Z1304 u90 90),(R Z5328 u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2269 107),(R Z6730 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R Z614 u80 80),Z4794,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u127 127),Z5496,(R (R (R Z1620 u87 87) u93 93) u127 127),(R (R (R Z1620 u87 87) u93 93) u127 127)⟩,⟨(R u49 Z2526 49),(R (R Z6885 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3510,Z7489,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,Z7673,(R u1 Z44 1)⟩,⟨Z1030,(R (R Z4955 u29 29) u93 93),Z1030,Z1030⟩,⟨Z1965,(R Z5765 u102 102),Z1965,Z1965⟩,⟨(R u126 Z2762 126),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u65 Z239 65),Z4276,(R Z7792 u94 94),(R u65 Z239 65)⟩,⟨Z1160,Z5213,Z1160,Z1160⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6306,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,(R (R Z7338 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z406,Z4600,Z406,Z406⟩,⟨Z1387,(R (R Z5366 u29 29) u93 93),Z1387,Z1387⟩,⟨(R u45 Z2310 45),Z6780,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u63 (R Z3237 u47 47) 63),Z7420,(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨Z724,(R (R Z4818 u87 87) u102 102),Z724,Z724⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5552 u87 87),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2576 49),Z6935,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3614,Z7567,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3984,(R Z7695 u28 28),(R u1 Z100 1)⟩,⟨(R (R Z1094 u87 87) u93 93),Z4996,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2035,Z5807,Z2035,Z2035⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z7239 u94 94),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z309,Z4350,(R Z7816 u64 64),Z309⟩,⟨Z1211,Z5253,Z1211,Z1211⟩,⟨(R u43 Z2214 43),Z6462,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3035 107),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z509 u90 90),Z4698,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1410,(R Z5393 u102 102),Z1410,Z1410⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6813,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3339,Z7442,Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4853 u29 29) u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1779 u102 102),(R (R Z5660 u29 29) u93 93),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2645,(R Z6973 u94 94),Z2645,Z2645⟩,⟨Z3672,(R Z7599 u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z164,Z4039,(R (R Z7738 u28 28) u94 94),Z164⟩,⟨Z1110,Z5022,Z1110,Z1110⟩,⟨Z2058,Z6000,Z2058,Z2058⟩,⟨(R Z2864 u64 64),(R (R Z7294 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z353,(R (R Z4471 u29 29) u93 93),Z353,Z353⟩,⟨Z1239,Z5280,Z1239,Z1239⟩,⟨(R u107 Z2237 107),Z6608,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3089,(R (R Z7375 u16 16) u80 80),Z3089,Z3089⟩⟩,⟨⟨Z567,(R Z4770 u87 87),Z567,Z567⟩,⟨(R Z1465 u90 90),(R (R Z5455 u29 29) u93 93),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u113 Z2508 113),(R Z6853 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3437,Z7464,Z3437,Z3437⟩⟩,⟨⟨Z959,(R Z4876 u102 102),Z959,Z959⟩,⟨Z1850,(R (R Z5714 u29 29) u93 93),Z1850,Z1850⟩,⟨Z2669,(R (R Z7008 u64 64) u94 94),Z2669,Z2669⟩,⟨Z3716,Z7623,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3811,(R Z7655 u94 94),(R u65 Z27 65)⟩,⟨Z1005,Z4931,Z1005,Z1005⟩,⟨Z1887,(R (R Z5744 u29 29) u93 93),Z1887,Z1887⟩,⟨(R u113 Z2718 113),(R Z7138 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z193,(R (R Z4212 u29 29) u93 93),(R Z7776 u94 94),Z193⟩,⟨(R Z1146 u94 94),Z5196,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2093,(R (R (R Z6256 u16 16) u28 28) u80 80),Z2093,Z2093⟩,⟨Z2885,(R (R (R Z7323 u16 16) u80 80) u94 94),Z2885,Z2885⟩⟩,⟨⟨Z386,(R (R Z4542 u29 29) u93 93),Z386,Z386⟩,⟨(R u26 Z1314 26),(R (R Z5332 u87 87) u102 102),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2273 107),(R Z6747 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3186 126),Z7403,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z618,Z4801,Z618,Z618⟩,⟨(R (R (R Z1624 u87 87) u93 93) u127 127),(R (R (R Z5532 u29 29) u87 87) u93 93),(R (R (R Z1624 u87 87) u93 93) u127 127),(R (R (R Z1624 u87 87) u93 93) u127 127)⟩,⟨(R u49 Z2532 49),Z6902,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3528,(R Z7511 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,Z7678,(R u65 Z64 65)⟩,⟨Z1034,Z4962,Z1034,Z1034⟩,⟨Z1996,Z5775,Z1996,Z1996⟩,⟨(R u126 Z2775 126),Z7190,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z270,(R Z4284 u102 102),Z7797,Z270⟩,⟨Z1167,Z5218,Z1167,Z1167⟩,⟨Z2177,Z6328,Z2177,Z2177⟩,⟨(R u126 Z2978 126),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4624 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,(R (R Z5370 u29 29) u93 93),Z1392,Z1392⟩,⟨(R u109 Z2320 109),Z6786,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u126 Z3304 126),(R Z7425 u94 94),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R Z4838 u29 29) u93 93),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R (R Z1677 u80 80) u94 94),(R (R Z5563 u87 87) u102 102),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2603 113),Z6941,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3619,Z7572,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4002,(R Z7700 u94 94),(R u65 Z118 65)⟩,⟨Z1098,(R (R (R Z5004 u29 29) u93 93) u102 102),Z1098,Z1098⟩,⟨Z2046,(R Z5820 u102 102),Z2046,Z2046⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7248 u28 28) u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z330,Z4360,(R Z7826 u64 64),Z330⟩,⟨Z1215,(R (R (R Z5260 u29 29) u93 93) u102 102),Z1215,Z1215⟩,⟨(R u43 Z2224 43),Z6478,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3052,(R (R (R Z7362 u16 16) u80 80) u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u43 Z531 43),(R Z4737 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1446,Z5405,Z1446,Z1446⟩,⟨(R (R Z2457 u16 16) u47 47),Z6823,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3359,(R Z7449 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u26 Z894 26),Z4859,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u43 Z1789 43),(R Z5682 u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2650,Z6980,Z2650,Z2650⟩,⟨Z3679,(R Z7603 u94 94),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z175,Z4074,(R (R Z7747 u28 28) u64 64),Z175⟩,⟨Z1114,Z5026,Z1114,Z1114⟩,⟨Z2062,Z6072,Z2062,Z2062⟩,⟨Z2868,(R (R (R Z7298 u16 16) u80 80) u94 94),Z2868,Z2868⟩⟩,⟨⟨Z359,Z4478,Z359,Z359⟩,⟨Z1243,(R Z5287 u102 102),Z1243,Z1243⟩,⟨(R u107 Z2241 107),Z6618,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3094,(R (R Z7380 u16 16) u80 80),Z3094,Z3094⟩⟩,⟨⟨(R Z589 u28 28),Z4775,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1577,(R (R Z5459 u29 29) u93 93),Z1577,Z1577⟩,⟨(R u113 Z2512 113),Z6859,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3463,Z7469,Z3463,Z3463⟩⟩,⟨⟨Z972,Z4883,Z972,Z972⟩,⟨Z1859,(R (R Z5720 u29 29) u93 93),Z1859,Z1859⟩,⟨Z2673,Z7027,Z2673,Z2673⟩,⟨Z3735,(R Z7629 u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3825,Z7661,(R u65 Z31 65)⟩,⟨Z1017,Z4942,Z1017,Z1017⟩,⟨(R u109 Z1930 109),Z5755,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),(R Z7142 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4232,(R Z7782 u94 94),(R u65 Z221 65)⟩,⟨Z1151,(R Z5200 u102 102),Z1151,Z1151⟩,⟨(R Z2097 u102 102),(R (R Z6264 u16 16) u80 80),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2890,(R (R Z7328 u16 16) u80 80),Z2890,Z2890⟩⟩,⟨⟨Z395,(R Z4558 u102 102),Z395,Z395⟩,⟨(R u26 Z1324 26),(R Z5337 u87 87),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2277 107),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7411,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4806,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z5536 u29 29) u87 87) u93 93),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),(R (R (R Z6922 u16 16) u28 28) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3546,(R Z7533 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,Z7683,(R u65 Z68 65)⟩,⟨Z1040,(R Z4970 u87 87),Z1040,Z1040⟩,⟨(R Z2018 u47 47),(R Z5791 u102 102),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u63 Z2795 63),Z7194,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u78 Z281 78),Z4298,Z7804,(R u78 Z281 78)⟩,⟨Z1203,(R Z5226 u87 87),Z1203,Z1203⟩,⟨Z2197,Z6354,Z2197,Z2197⟩,⟨(R Z2996 u90 90),(R (R Z7349 u16 16) u80 80),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z481 u14 14),Z4656,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1397,Z5379,Z1397,Z1397⟩,⟨(R u109 Z2325 109),Z6794,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3308,Z7429,Z3308,Z3308⟩⟩,⟨⟨(R Z773 u80 80),Z4843,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5581 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6950 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3635,(R Z7577 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4012,Z7709,(R u65 Z128 65)⟩,⟨Z1102,(R (R Z5008 u29 29) u93 93),Z1102,Z1102⟩,⟨Z2050,Z5839,Z2050,Z2050⟩,⟨Z2844,(R (R Z7256 u28 28) u64 64),Z2844,Z2844⟩⟩,⟨⟨Z341,(R Z4388 u87 87),(R Z7836 u64 64),Z341⟩,⟨Z1219,(R (R Z5264 u29 29) u93 93),Z1219,Z1219⟩,⟨(R u107 Z2228 107),(R Z6498 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3076 u28 28),(R (R (R Z7366 u16 16) u80 80) u94 94),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u107 Z548 107),Z4742,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1456,(R Z5424 u87 87),Z1456,Z1456⟩,⟨(R Z2482 u110 110),(R Z6830 u94 94),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3394,(R Z7453 u94 94),Z3394,Z3394⟩⟩,⟨⟨(R Z930 u90 90),Z4863,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1827 107),Z5694,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2660,(R Z6995 u28 28),Z2660,Z2660⟩,⟨Z3684,Z7609,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z179,Z4088,(R Z7755 u28 28),Z179⟩,⟨Z1124,(R Z5033 u102 102),Z1124,Z1124⟩,⟨Z2066,Z6124,Z2066,Z2066⟩,⟨Z2873,(R (R Z7303 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z366,(R (R Z4520 u29 29) u93 93),Z366,Z366⟩,⟨Z1247,Z5295,Z1247,Z1247⟩,⟨(R u43 Z2245 43),(R Z6685 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3099,(R (R Z7385 u16 16) u80 80),Z3099,Z3099⟩⟩,⟨⟨Z594,Z4780,Z594,Z594⟩,⟨(R u63 Z1581 63),Z5478,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u113 Z2516 113),Z6864,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3488,(R Z7478 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R Z985 u87 87),Z4890,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1867,(R (R (R Z5726 u29 29) u93 93) u102 102),Z1867,Z1867⟩,⟨Z2677,(R (R (R Z7059 u16 16) u80 80) u94 94),Z2677,Z2677⟩,⟨Z3760,Z7635,Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31670 ok31670)
