import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s24653 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473749) (lf 155653) (lf 155653)) (node (lf 127005875298439) (lf 9372081008709192351820) (lf 127005875298439) (lf 127005875298439)) (node (lf 139650863194294) (lf 9932603412) (lf 139650863194294) (lf 139650863194294)) (lf 942183)) (node (node (lf 7379454317793767399558) (lf 100065222246416) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 33538393350181) (lf 14161674320) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262142083443753096) (lf 129754184122416) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8389500973)) (node (node (lf 10035389090457605750792) (lf 105563719991326) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3288670225) (lf 76974940848136) (lf 3288670225) (lf 3288670225)) (node (lf 53331750363153) (lf 1062939679261163556) (lf 53331750363153) (lf 53331750363153)) (lf 1135041812513980596)) (node (node (lf 10330573028832560988180) (lf 9298077846437966217268) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93694038668630720082395158) (lf 127552744914956) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973286937) (lf 1098976173398392882) (lf 5973286937) (lf 5973286937)) (lf 3178761))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 1004393985495842824) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575609) (lf 8781442893991406600212) (lf 12953575609) (lf 12953575609)) (lf 7852564549)) (node (node (lf 3020038157) (lf 113259361976336) (lf 3020038157) (lf 3020038157)) (node (lf 97318390243469) (lf 1044957720103157796) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 15570108476) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1135037413527748780)) (node (node (lf 936845489248256136) (lf 100066832859176) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 133602945179827) (lf 130851011411976) (lf 133602945179827) (lf 133602945179827)) (node (lf 1008921229322158224) (lf 8560081975002093977638) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 8523849851)) (node (node (lf 253979) (lf 9298077847537477845046) (lf 253979) (lf 253979)) (node (lf 35737953558581) (lf 7010528436916257636364) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 1071984262045827132) (lf 1827037) (lf 1827037)) (lf 3440925))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289447) (lf 1004399483322499084) (lf 128104984289447) (lf 128104984289447)) (node (lf 1026932878649892996) (lf 107763145932836) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16577798375)) (node (node (lf 1171471) (lf 123155503644696) (lf 1171471) (lf 1171471)) (node (lf 4228259855) (lf 1044957720505810986) (lf 4228259855) (lf 4228259855)) (node (lf 8707854107422429315212) (lf 6494001601647080685604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449976913)) (node (node (lf 83418980840614172431630340) (lf 138549740404776) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 29140480991253) (lf 8560036922513145774088) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 828755793951522858) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16980599021)) (node (node (lf 10551960982613777399822) (lf 1687630) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288703145) (lf 882782497342455820) (lf 106115288703145) (lf 106115288703145)) (lf 8389402717) (lf 3359031))) (node (node (node (lf 110510650499207) (lf 7526956208386795044880) (lf 110510650499207) (lf 110510650499207)) (node (lf 11544125578) (lf 1004407180038225934) (lf 11544125578) (lf 11544125578)) (node (lf 57729259970569) (lf 97867943788586) (lf 57729259970569) (lf 57729259970569)) (lf 128108541313192)) (node (node (lf 927828394321764490) (lf 92369580261406) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3288703017) (lf 1044957721445335096) (lf 3288703017) (lf 3288703017)) (node (lf 44535523156041) (lf 7674638258362913259556) (lf 44535523156041) (lf 44535523156041)) (lf 9224480056519836713138)) (node (node (lf 2080563219) (lf 112161729380396) (lf 2080563219) (lf 2080563219)) (node (lf 99517816152213) (lf 78074720927756) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728711) (lf 828759092486406192) (lf 1728711) (lf 1728711)) (lf 17114718399)) (node (node (lf 125905692598437) (lf 112163608428616) (lf 125905692598437) (lf 125905692598437)) (node (lf 8389107757) (lf 129751902421006) (lf 8389107757) (lf 8389107757)) (lf 778319) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 1138821) (lf 1138821)) (node (lf 1035927981128999046) (lf 138552290541646) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1581121) (lf 134150351650836) (lf 1581121) (lf 1581121)) (lf 1990885)) (node (node (lf 10403029131) (lf 1179664) (lf 10403029131) (lf 10403029131)) (node (lf 59927477755949) (lf 15973638254) (lf 59927477755949) (lf 59927477755949)) (node (lf 15772262603) (lf 11945869362) (lf 15772262603) (lf 15772262603)) (lf 139104127639757)) (node (node (lf 114908697059469) (lf 9298077834343338311710) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751766673) (lf 8559919828922833928200) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573325) (lf 8707718976887310499876) (lf 123709085573325) (lf 123709085573325)) (lf 1135041811574325428)) (node (node (lf 101715094462601) (lf 123157382692916) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107957927) (lf 6125057699778824273932) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272265) (lf 1098979471933276216) (lf 15101272265) (lf 15101272265)) (lf 3375377))) (node (node (node (lf 11074084997) (lf 3342701) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 1004407179635572744) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 9002839851673342902292) (lf 1613893) (lf 1613893)) (lf 15638241477)) (node (node (lf 112709673787531) (lf 138548129792016) (lf 112709673787531) (lf 112709673787531)) (node (lf 792728653582860428) (lf 1004396186532397094) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 114361960628286) (lf 112713566560397) (lf 112713566560397)) (lf 1040495)) (node (node (lf 10134659219) (lf 113260972589096) (lf 10134659219) (lf 10134659219)) (node (lf 133053122248883) (lf 6493992579054663139336) (lf 133053122248883) (lf 133053122248883)) (node (lf 1990867) (lf 8560118003799113007142) (lf 1990867) (lf 1990867)) (lf 16980599019)) (node (node (lf 10671579275) (lf 138550679928886) (lf 10671579275) (lf 10671579275)) (node (lf 31339772715033) (lf 9002776796880513089548) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827019) (lf 8707800059272789360708) (lf 1827019) (lf 1827019)) (lf 3359007))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289445) (lf 950363984375562252) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302198343) (lf 130852890460196) (lf 5302198343) (lf 5302198343)) (lf 16040911047)) (node (node (lf 2080497675) (lf 105563317338136) (lf 2080497675) (lf 2080497675)) (node (lf 2886000655) (lf 116010288382000) (lf 2886000655) (lf 2886000655)) (node (lf 100949364644900102929465358) (lf 8560036937906308562980) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7449747505)) (node (node (lf 99516071190661) (lf 7527082324569524437036) (lf 99516071190661) (lf 99516071190661)) (node (lf 33538930286613) (lf 6789194527430081380360) (lf 33538930286613) (lf 33538930286613)) (node (lf 729111) (lf 855777391849996330) (lf 729111) (lf 729111)) (lf 139104664527069)) (node (node (lf 999886538786652302) (lf 139653010145376) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 864792845495992488) (lf 1098955282677465100) (lf 864792845495992488) (lf 864792845495992488)) (lf 761941) (lf 3178809))) (node (node (node (lf 92918464454789) (lf 9297870661063897497616) (lf 92918464454789) (lf 92918464454789)) (node (lf 15704875146) (lf 14161182740) (lf 15704875146) (lf 15704875146)) (node (lf 99135754527527676485861384) (lf 107763548586026) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040960235)) (node (node (lf 9346855575561) (lf 94568603549726) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477609) (lf 129757338239036) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412361) (lf 6789203550022498926628) (lf 53331750412361) (lf 53331750412361)) (lf 68727329300533)) (node (node (lf 10671562903) (lf 138550008840236) (lf 10671562903) (lf 10671562903)) (node (lf 134702591025317) (lf 6493920523659648335884) (lf 134702591025317) (lf 134702591025317)) (node (lf 2023647) (lf 936845484885508144) (lf 2023647) (lf 2023647)) (lf 17114603713)) (node (node (lf 125906229502117) (lf 123158724870216) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823350956087) (lf 8560027918612425900046) (lf 69823350956087) (lf 69823350956087)) (lf 1827023) (lf 3424585)))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 138552693194836) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738222010417) (lf 9002749779680795328532) (lf 35738222010417) (lf 35738222010417)) (lf 133056612319460)) (node (node (lf 11476787339) (lf 7527172381168909221904) (lf 11476787339) (lf 11476787339)) (node (lf 59926403915789) (lf 1004396186398179364) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053955576194228362) (lf 104465953177656) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 139104127590573)) (node (node (lf 97316510998665) (lf 123155906297886) (lf 97316510998665) (lf 97316510998665)) (node (lf 105564995944592) (lf 96766150443016) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085573265) (lf 8781695104366632828964) (lf 123709085573265) (lf 123709085573265)) (lf 8523800631)) (node (node (lf 119309428007049) (lf 113261912113206) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015642841255) (lf 738667308729532428) (lf 105015642841255) (lf 105015642841255)) (node (lf 761931) (lf 1071961172301299772) (lf 761931) (lf 761931)) (lf 3178773))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 57728186064937) (lf 1071979315988381704) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111747322053) (lf 8707800032884510294036) (lf 117111747322053) (lf 117111747322053)) (lf 15906676901)) (node (node (lf 112711552868493) (lf 6715371531134182948888) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 1004417077253636134) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323533) (lf 129755526299716) (lf 130306155323533) (lf 130306155323533)) (lf 140203773452495)) (node (node (lf 12013756563) (lf 105564391079976) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 8560027915313891016712) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 8707908129171172032550) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2072701)) (node (node (lf 1279072873453092876) (lf 113263120072776) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 94298575369917379513745432) (lf 8560081960708442816524) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1728667) (lf 8781713156148537688168) (lf 1728667) (lf 1728667)) (lf 3522847))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 101716705222793) (lf 1071979316256817164) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490512007) (lf 101166210285606) (lf 13490512007) (lf 13490512007)) (lf 9076870068535266164902)) (node (node (lf 113809185431691) (lf 9298077831044803428376) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449436175) (lf 950373882396278832) (lf 7449436175) (lf 7449436175)) (node (lf 113813078204559) (lf 765702100633337892) (lf 113813078204559) (lf 113813078204559)) (lf 1657385143260282928)) (node (node (lf 810731505810817156) (lf 1409068) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325255864341) (lf 828737102253850632) (lf 64325255864341) (lf 64325255864341)) (node (lf 581655) (lf 1062942977796046890) (lf 581655) (lf 581655)) (lf 14093884496544902398014)) (node (node (lf 8191210140077751713934) (lf 112163071557696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864792845361676440) (lf 9003074034455920082956) (lf 864792845361676440) (lf 864792845361676440)) (lf 15101305045) (lf 3408193))) (node (node (node (lf 92919001391241) (lf 7379472327789397770256) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055131661) (lf 14966669354) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 130853293113386) (lf 114912455598217) (lf 114912455598217)) (lf 16846282987)) (node (node (lf 44531361898505) (lf 98966650126366) (lf 44531361898505) (lf 44531361898505)) (node (lf 532529) (lf 1062972120357503038) (lf 532529) (lf 532529)) (node (lf 53331750412305) (lf 7010591500505180471332) (lf 53331750412305) (lf 53331750412305)) (lf 139104664576213)) (node (node (lf 12282159251) (lf 112162266251316) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476296319124) (lf 93467883945996) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2023575) (lf 1098975073886765104) (lf 2023575) (lf 2023575)) (lf 17047486656)) (node (node (lf 1026919682362613892) (lf 8265069198701746569292) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 4228309023) (lf 7010555459613533536270) (lf 4228309023) (lf 4228309023)) (lf 12986944728738600517712) (lf 3490125)))) (node (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 1004379691844468744) (lf 26940786663433) (lf 26940786663433)) (node (lf 1441187619047702576) (lf 6789194534027151147028) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7047258149)) (node (node (lf 7453250302387237781643) (lf 8265060158517142978576) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577771) (lf 1004403882979688484) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162573) (lf 134152767569976) (lf 59928820162573) (lf 59928820162573)) (lf 1135037413930598572)) (node (node (lf 792713258540826760) (lf 98967321215016) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1378164161762459699) (lf 107761266884616) (lf 1378164161762459699) (lf 1378164161762459699)) (node (lf 123709085524113) (lf 6789194543922755797030) (lf 123709085524113) (lf 123709085524113)) (lf 17114783927)) (node (node (lf 7969822186296669536392) (lf 139650191573046) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076626847213796245654) (lf 8560036924712169029644) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007691) (lf 1044949469739221052) (lf 1007691) (lf 1007691)) (lf 3490073))) (node (node (node (lf 7231862348606289805445) (lf 3277173) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716168335525) (lf 1004392886252634124) (lf 101716168335525) (lf 101716168335525)) (node (lf 125907571875973) (lf 96768029491236) (lf 125907571875973) (lf 125907571875973)) (lf 7047274535)) (node (node (lf 7527046280383705464964) (lf 9371720692151699734552) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485355) (lf 1004403883382341674) (lf 7449485355) (lf 7449485355)) (node (lf 8707854109071898132676) (lf 129757942218856) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139654017663182)) (node (node (lf 5704458261) (lf 9371873823335123632168) (lf 5704458261) (lf 5704458261)) (node (lf 64325255864371) (lf 6789149491433807593480) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 7674638261661448142890) (lf 134704470204565) (lf 134704470204565)) (lf 14020088513050675216444)) (node (node (lf 1279072875734794252) (lf 1671244) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 101717107974297) (lf 828739301277106188) (lf 101717107974297) (lf 101717107974297)) (lf 9224371956932425629850) (lf 3326247))) (node (node (node (lf 79791760605864921497911300) (lf 3473791) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118005452542083208) (lf 1004396184921784334) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1035941177416278150) (lf 127554489745446) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 128108608430249)) (node (node (lf 113810124955787) (lf 123155503644696) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449600015) (lf 1071979318672736304) (lf 7449600015) (lf 7449600015)) (node (lf 8781650092566125297806) (lf 8707628904894762926116) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577896691)) (node (node (lf 954862087250813060) (lf 7600959372857044434988) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64324987297813) (lf 1044909887320457224) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827033) (lf 8781505956480817807402) (lf 1827033) (lf 1827033)) (lf 17114816759)) (node (node (lf 10773348927599102173188) (lf 138551351017536) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8389140541) (lf 9529950222) (lf 8389140541) (lf 8389140541)) (lf 16980353237) (lf 3522881))) (node (node (node (lf 6198790635083801870468) (lf 98965710602256) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926403964965) (lf 1826876) (lf 59926403964965) (lf 59926403964965)) (node (lf 7969930299079227113608) (lf 11811651632) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15772246187)) (node (node (lf 44533509398541) (lf 105563719991326) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362477613) (lf 1062972121565462608) (lf 4362477613) (lf 4362477613)) (node (lf 6510223437) (lf 855774093315112996) (lf 6510223437) (lf 6510223437)) (lf 139104664461493)) (node (node (lf 1253401) (lf 139650057355316) (lf 1253401) (lf 1253401)) (node (lf 34638441930803) (lf 9395732492) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973385289) (lf 9003074054247129382960) (lf 5973385289) (lf 5973385289)) (lf 3326211)) (node (node (lf 10847144912192706764806) (lf 9298167931624653324364) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 106115691372703) (lf 93468420816916) (lf 106115691372703) (lf 106115691372703)) (lf 1585320401457315920) (lf 3490127))))) (node (node (node (node (node (lf 155655) (lf 3490133) (lf 155655) (lf 155655)) (node (lf 100066833784966) (lf 116562057658446) (lf 100066833784966) (lf 100066833784966)) (node (lf 139650863194270) (lf 104463537258516) (lf 139650863194270) (lf 139650863194270)) (lf 1594336947366314084)) (node (node (lf 7379454317793767399556) (lf 112159850332176) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941055082509) (lf 15570985064) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 130853695766576) (lf 1663051) (lf 1663051)) (lf 7315497005)) (node (node (lf 10035389090457605734408) (lf 109961766567966) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362477585) (lf 6051162634893771505672) (lf 4362477585) (lf 4362477585)) (node (lf 5436416017) (lf 1071946878650122276) (lf 5436416017) (lf 5436416017)) (lf 1135041812513849524)) (node (node (lf 10330573028832560988168) (lf 8265069185507607035956) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 93696104730989123407855654) (lf 129751768203276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272277) (lf 855785088431390776) (lf 15101272277) (lf 15101272277)) (lf 3211529))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061861) (lf 1004396184519131144) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575601) (lf 6789203541226405904404) (lf 12953575601) (lf 12953575601)) (lf 6778560549)) (node (node (lf 5167521805) (lf 9298086833846011674640) (lf 5167521805) (lf 5167521805)) (node (lf 130304007577765) (lf 1062972118612672548) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 15838576700) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1957999)) (node (node (lf 936845489248239752) (lf 9297978760649094119464) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 133602810945683) (lf 134149546344456) (lf 133602810945683) (lf 133602810945683)) (node (lf 1008921229187940496) (lf 801731997163995174) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 8523833451)) (node (node (lf 221203) (lf 113261912113206) (lf 221203) (lf 221203)) (node (lf 31339772813337) (lf 7231889365801174908940) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810635) (lf 1099005860212703292) (lf 1810635) (lf 1810635)) (lf 3473693))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 1004403881369075724) (lf 128104447402121) (lf 128104447402121)) (node (lf 1026937276696404100) (lf 114360215797796) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15638257863)) (node (node (lf 2080514063) (lf 1245208) (lf 2080514063) (lf 2080514063)) (node (lf 7449600049) (lf 1062972119015325738) (lf 7449600049) (lf 7449600049)) (node (lf 8707854109071898083468) (lf 6789149506826970382372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7449976881)) (node (node (lf 99516071190675) (lf 139649252048936) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987412517) (lf 8707610875103090622472) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 7010591503803715354666) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139105067245805)) (node (node (lf 10551960982613777367054) (lf 138552290541646) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115288703129) (lf 1044912086343712780) (lf 106115288703129) (lf 106115288703129)) (lf 794717) (lf 3424567))) (node (node (node (lf 92919001325703) (lf 83572547584016) (lf 92919001325703) (lf 92919001325703)) (node (lf 15704883371) (lf 1044957718626762766) (lf 15704883371) (lf 15704883371)) (node (lf 57729796874249) (lf 101166478721066) (lf 57729796874249) (lf 57729796874249)) (lf 128108407095464)) (node (node (lf 927828394321764486) (lf 92369580261406) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4362477613) (lf 1062972119954849848) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412365) (lf 8560081973902582349860) (lf 53331750412365) (lf 53331750412365)) (lf 2007157)) (node (node (lf 2080563207) (lf 8265069181109560524844) (lf 2080563207) (lf 2080563207)) (node (lf 134702322573477) (lf 6493893502061884063756) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023635) (lf 8560118009296671146032) (lf 2023635) (lf 2023635)) (lf 9408965512754617893054)) (node (node (lf 99517145063557) (lf 9298077857433082495048) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564735) (lf 130851414065166) (lf 1564735) (lf 1564735)) (lf 1040479) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 126456052375686) (lf 139651802185806) (lf 126456052375686) (lf 126456052375686)) (node (lf 35738356260921) (lf 6567779561946705330196) (lf 35738356260921) (lf 35738356260921)) (lf 1925351)) (node (node (lf 11476770955) (lf 138548129792016) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416781) (lf 15973736558) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758980235) (lf 129754318340146) (lf 13758980235) (lf 13758980235)) (lf 139104127639725)) (node (node (lf 97316511015049) (lf 113260301500446) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751733905) (lf 78074452492296) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912858316945) (lf 8781505953182282924068) (lf 114912858316945) (lf 114912858316945)) (lf 2023543)) (node (node (lf 101715094446217) (lf 9298167918430513791028) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015777091751) (lf 6272631652368769122316) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272217) (lf 9002866893062316474424) (lf 15101272217) (lf 15101272217)) (lf 3408145))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 1004417075240370184) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734412161093) (lf 855765297222090772) (lf 46734412161093) (lf 46734412161093)) (lf 15638241445)) (node (node (lf 112711552835723) (lf 139647641436176) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062946280693907620) (lf 1004399485067329574) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886871693) (lf 129755123646526) (lf 130305886871693) (lf 130305886871693)) (lf 909391)) (node (node (lf 10403094675) (lf 123156577386536) (lf 10403094675) (lf 10403094675)) (node (lf 1089971177462849682) (lf 6789140484234552836104) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1728659) (lf 8707691956389057855526) (lf 1728659) (lf 1728659)) (lf 17114816755)) (node (node (lf 86871821664394) (lf 139650191573046) (lf 86871821664394) (lf 86871821664394)) (node (lf 35737953542169) (lf 6789194529629104635916) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056415) (lf 8707908152260916215888) (lf 2056415) (lf 2056415)) (lf 3440927))) (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (node (lf 101716168319113) (lf 1004407179904008204) (lf 101716168319113) (lf 101716168319113)) (node (lf 4899528711) (lf 134151425392676) (lf 4899528711) (lf 4899528711)) (lf 16040911015)) (node (node (lf 2080497671) (lf 7600959361861928157208) (lf 2080497671) (lf 2080497671)) (node (lf 7449436199) (lf 122607358148656) (lf 7449436199) (lf 7449436199)) (node (lf 100949364644900102929432590) (lf 8707610890496253411364) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7315726417)) (node (node (lf 117108257235077) (lf 98967589650476) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325524332597) (lf 792708305234821128) (lf 64325524332597) (lf 64325524332597)) (node (lf 679959) (lf 882798990016872490) (lf 679959) (lf 679959)) (lf 1139548161054703836)) (node (node (lf 999903581552459926) (lf 2064508) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864792845495992472) (lf 8707718963693170966540) (lf 864792845495992472) (lf 864792845495992472)) (lf 8389369933) (lf 3277113))) (node (node (node (lf 110510650499205) (lf 92368640737296) (lf 110510650499205) (lf 110510650499205)) (node (lf 1417261) (lf 14966620196) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 114360618450986) (lf 128107132035271) (lf 128107132035271)) (lf 16846266603)) (node (node (lf 26939175854093) (lf 8264916051025648255006) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288670225) (lf 130856849883196) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 801730897652367396) (lf 5436465225) (lf 5436465225)) (lf 68727329169461)) (node (node (lf 10268893319) (lf 139649520484396) (lf 10268893319) (lf 10268893319)) (node (lf 134702322458773) (lf 666609714691473420) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826967) (lf 1044931877553012784) (lf 1826967) (lf 1826967)) (lf 16980385985)) (node (node (lf 810742502202318980) (lf 9298167929425630068808) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 4362592287) (lf 8707601871202370748430) (lf 4362592287) (lf 4362592287)) (lf 2089183) (lf 3375437)))) (node (node (node (node (lf 80273610948740) (lf 3408225) (lf 80273610948740) (lf 80273610948740)) (node (lf 22542605918217) (lf 138553498501216) (lf 22542605918217) (lf 22542605918217)) (node (lf 11806208975238779568176) (lf 6494019607249497178132) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7315726437)) (node (node (lf 13624270987) (lf 8265042144118633463824) (lf 13624270987) (lf 13624270987)) (node (lf 59927477723149) (lf 950356289404665892) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679437) (lf 107764488110136) (lf 1679437) (lf 1679437)) (lf 130307497500845)) (node (node (lf 114908697043081) (lf 138549069316126) (lf 114908697043081) (lf 114908697043081)) (node (lf 105564995911824) (lf 101164197019656) (lf 105564995911824) (lf 105564995911824)) (node (lf 123709085556937) (lf 6494019617145101828134) (lf 123709085556937) (lf 123709085556937)) (lf 17114783987)) (node (node (lf 828746454143238280) (lf 123157516910646) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 8560027917512914272268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007709) (lf 1098982770468175932) (lf 1007709) (lf 1007709)) (lf 3375385))) (node (node (node (lf 11074183301) (lf 3506545) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128457) (lf 1004380791624548364) (lf 57727649128457) (lf 57727649128457)) (node (lf 112713432342661) (lf 9003074038853966594068) (lf 112713432342661) (lf 112713432342661)) (lf 16443547845)) (node (node (lf 112711552835717) (lf 92369177608216) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288686631) (lf 1044957720237375526) (lf 3288686631) (lf 3288686631)) (node (lf 130306960629957) (lf 127557308317776) (lf 130306960629957) (lf 130306960629957)) (lf 1144045712696983758)) (node (node (lf 7748434236364146507923) (lf 109962437656616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286643) (lf 8707601867903835865096) (lf 33538930286643) (lf 33538930286643)) (node (lf 102762089264516544363790356) (lf 792726996932493354) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 68727329366077)) (node (node (lf 1279072875734843412) (lf 123158724870216) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 11511025036863824265240) (lf 8707655913298387664908) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 2056395) (lf 3326245))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521225897) (lf 14966439950) (lf 128105521225897) (lf 128105521225897)) (node (lf 15503843527) (lf 11140562982) (lf 15503843527) (lf 15503843527)) (lf 1908841)) (node (node (lf 87420906365063) (lf 113259898847256) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228177935) (lf 1004417077924724784) (lf 4228177935) (lf 4228177935)) (node (lf 131405532684431) (lf 7010528450110397169700) (lf 131405532684431) (lf 131405532684431)) (lf 1657385142991847472)) (node (node (lf 954846693886673028) (lf 138550008840236) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33538661720085) (lf 7010591485112017682440) (lf 33538661720085) (lf 33538661720085)) (node (lf 974871) (lf 1071950177185005610) (lf 974871) (lf 974871)) (lf 14093884496544365527102)) (node (node (lf 1351717) (lf 113262583201856) (lf 1351717) (lf 1351717)) (node (lf 4362575925) (lf 91268994875406) (lf 4362575925) (lf 4362575925)) (lf 15101305037) (lf 3440961))) (node (node (node (lf 110511187435657) (lf 7600833256674315042832) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416811) (lf 14966718512) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668971721) (lf 134151828045866) (lf 128107668971721) (lf 128107668971721)) (lf 16040943819)) (node (node (lf 44533509398543) (lf 98966650126366) (lf 44533509398543) (lf 44533509398543)) (node (lf 401425) (lf 1071972722542493758) (lf 401425) (lf 401425)) (node (lf 5436465169) (lf 8560118002699601379364) (lf 5436465169) (lf 5436465169)) (lf 139104664576181)) (node (node (lf 10671546503) (lf 113261777895476) (lf 10671546503) (lf 10671546503)) (node (lf 1098977826827436180) (lf 96766418878476) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002143725928598) (lf 8781505959779352690736) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16913268928)) (node (node (lf 1026919682631049348) (lf 113263388508236) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8523341879) (lf 936826793187835918) (lf 8523341879) (lf 8523341879)) (lf 12986944728738600517712) (lf 3359055)))) (node (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128487) (lf 1004380791356112904) (lf 57727649128487) (lf 57727649128487)) (node (lf 1441187619047669808) (lf 792714902304587796) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7852630117)) (node (node (lf 1155085) (lf 112159850332176) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 116009483075620) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 12751192124) (lf 59928551661581) (lf 59928551661581)) (lf 1067481769849749676)) (node (node (lf 936828446616682632) (lf 98967321215016) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11289920813158069854226) (lf 114358336749576) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1008921229322191048) (lf 792724797909237798) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16577781943)) (node (node (lf 972878684850667656) (lf 105565330604086) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651826838) (lf 6494019602851450667020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 614427) (lf 1062963868517138492) (lf 614427) (lf 614427)) (lf 3522841))) (node (node (node (lf 2617319431) (lf 3309941) (lf 2617319431) (lf 2617319431)) (node (lf 92919941079177) (lf 1004393985764278284) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377247941) (lf 97867541135396) (lf 125908377247941) (lf 125908377247941)) (lf 7449927751)) (node (node (lf 918828891648401546) (lf 98966247473176) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228259879) (lf 122606955495466) (lf 4228259879) (lf 4228259879)) (node (lf 8117504253868195217548) (lf 130857453863016) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139654017630414)) (node (node (lf 46732801155093) (lf 116559507521576) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661834789) (lf 747672308961034248) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002018649834406084) (lf 8560081977201117233194) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14020088513050138345532)) (node (node (lf 1302559) (lf 138552156323916) (lf 1302559) (lf 1302559)) (node (lf 106115288719529) (lf 8560117989505461846028) (lf 106115288719529) (lf 106115288719529)) (lf 1810525) (lf 3359023))) (node (node (node (lf 79791760605869319544422404) (lf 3506559) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8560118009301034123400) (lf 1004399483456716814) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1646665) (lf 129753513033766) (lf 1646665) (lf 1646665)) (lf 128108474212521)) (node (node (lf 113810124955783) (lf 138548666662936) (lf 113810124955783) (lf 113810124955783)) (node (lf 11142328850567661961230) (lf 1099000916571226162) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 8781650092566125265038) (lf 8781415881189735350308) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16846332147)) (node (node (lf 1237015) (lf 8265042159511796252716) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 1098953083654209544) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777863) (lf 8781695107665167712298) (lf 1777863) (lf 1777863)) (lf 17114816751)) (node (node (lf 10773348927599370608644) (lf 139650862661696) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4094074925) (lf 104463134605326) (lf 4094074925) (lf 4094074925)) (lf 16980353229) (lf 3547567))) (node (node (node (lf 7379382255801213173892) (lf 8264952072126085890064) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538124898317) (lf 14161526846) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560226109437932765320) (lf 104465416306736) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9224444023324234301610)) (node (node (lf 44533509398537) (lf 123155906297886) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288702993) (lf 1071979320820219984) (lf 3288702993) (lf 3288702993)) (node (lf 53331750395921) (lf 882795691481989156) (lf 53331750395921) (lf 53331750395921)) (lf 139104664330421)) (node (node (lf 31337759285257) (lf 105565196386356) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772796967) (lf 104463000387596) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385241) (lf 828760191998033970) (lf 5973385241) (lf 5973385241)) (lf 3350935)) (node (node (lf 100616656707719) (lf 9371954907919625748556) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200686117047) (lf 96766955749396) (lf 140200686117047) (lf 140200686117047)) (lf 15101272273) (lf 3375445))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3539285) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 126456052383911) (lf 123159127523406) (lf 126456052383911) (lf 126456052383911)) (node (lf 1144019871287656606) (lf 114359142055956) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1892581)) (node (node (lf 2885787659) (lf 113259361976336) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416805) (lf 15571083368) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302231115) (lf 134152230699056) (lf 5302231115) (lf 5302231115)) (lf 68726792233005)) (node (node (lf 79724190736521) (lf 8265060166213724373022) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751766697) (lf 6124949611188743929864) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510223377) (lf 1098968476816998436) (lf 6510223377) (lf 6510223377)) (lf 1103514964915290292)) (node (node (lf 10330573028832560971784) (lf 113261777895476) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 93696104730989123407855638) (lf 130851279847436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564368585) (lf 1044936275599523896) (lf 14564368585) (lf 14564368585)) (lf 3293449))) (node (node (node (lf 9463472261) (lf 3342697) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 1004399483054063624) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953526449) (lf 9002812830075578630164) (lf 12953526449) (lf 12953526449)) (lf 15906709733)) (node (node (lf 5167751181) (lf 123154966773776) (lf 5167751181) (lf 5167751181)) (node (lf 130304007577741) (lf 1071979317867429924) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 15972810812) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8523735147)) (node (node (lf 3422724115) (lf 9371765736944066543656) (lf 3422724115) (lf 3422724115)) (node (lf 133602945163411) (lf 6125057697579801018376) (lf 133602945163411) (lf 133602945163411)) (node (lf 696403) (lf 828753594928267302) (lf 696403) (lf 696403)) (lf 17114833147)) (node (node (lf 221195) (lf 9298086854736732602422) (lf 221195) (lf 221195)) (node (lf 35737953558569) (lf 8560054939110678544396) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056413) (lf 1071986461069115452) (lf 2056413) (lf 2056413)) (lf 3490077))) (node (node (node (lf 10134610055) (lf 3391869) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222821) (lf 116007872462860) (lf 101716705222821) (lf 101716705222821)) (node (lf 1026937276964839556) (lf 127554355527716) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15638257831)) (node (node (lf 43432789811215) (lf 138548666662936) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449485327) (lf 1071979318270083114) (lf 7449485327) (lf 7449485327)) (node (lf 100949364644900102929465414) (lf 747687702123823140) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7449944145)) (node (node (lf 117108257235091) (lf 9372080988917983051816) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987412501) (lf 6789167505832317108232) (lf 64324987412501) (lf 64324987412501)) (node (lf 729159) (lf 8560118005998136262698) (lf 729159) (lf 729159)) (lf 16980549869)) (node (node (lf 86441664369572064459407374) (lf 1736788) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 101716973658265) (lf 1062926485121630220) (lf 101716973658265) (lf 101716973658265)) (lf 6241820749) (lf 3506487))) (node (node (node (lf 110511187370119) (lf 6641539514444890226704) (lf 110511187370119) (lf 110511187370119)) (node (lf 128654404575370) (lf 1062972117136277518) (lf 128654404575370) (lf 128654404575370)) (node (lf 99135754527527676485877828) (lf 11408998442) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7449976939)) (node (node (lf 927828394254614662) (lf 9297915704756752678942) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3288702993) (lf 1071979319209607224) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 8707655926492527198244) (lf 5436465229) (lf 5436465229)) (lf 68727329415221)) (node (node (lf 3691241495) (lf 123156845821996) (lf 3691241495) (lf 3691241495)) (node (lf 134702322573461) (lf 81373255860236) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728663) (lf 8707691961886615994416) (lf 1728663) (lf 1728663)) (lf 17114833121)) (node (node (lf 125906229469349) (lf 8265069196502723313736) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592311) (lf 6272631653468280750094) (lf 4362592311) (lf 4362592311)) (lf 778271) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 9372081009808703979598) (lf 1384489) (lf 1384489)) (node (lf 35738356260913) (lf 6789140490831622602772) (lf 35738356260913) (lf 35738356260913)) (lf 1990887)) (node (node (lf 13624254603) (lf 7527136352371890192400) (lf 13624254603) (lf 13624254603)) (node (lf 33538124849165) (lf 16376291444) (lf 33538124849165) (lf 33538124849165)) (node (lf 15772278987) (lf 134152364916786) (lf 15772278987) (lf 15772278987)) (lf 130307900154029)) (node (node (lf 114908697059465) (lf 9298086841542593069086) (lf 114908697059465) (lf 114908697059465)) (node (lf 105564995944616) (lf 90169080578056) (lf 105564995944616) (lf 105564995944616)) (node (lf 123709085573321) (lf 9002866882067200196644) (lf 123709085573321) (lf 123709085573321)) (lf 8523800691)) (node (node (lf 119307280490633) (lf 138550545711156) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107859607) (lf 6493992581253686394892) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564270233) (lf 8707908139066776682552) (lf 14564270233) (lf 14564270233)) (lf 3457297))) (node (node (node (lf 10000375941) (lf 3408241) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 1044957718224109576) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940561512800755716) (lf 1062930883168141332) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16443613413)) (node (node (lf 95117487743109) (lf 86871619387416) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907596) (lf 1004403883113906214) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323589) (lf 130854635290686) (lf 130306155323589) (lf 130306155323589)) (lf 8523735119)) (node (node (lf 12013707411) (lf 1376296) (lf 12013707411) (lf 12013707411)) (node (lf 133052988022930) (lf 738665109706276872) (lf 133052988022930) (lf 133052988022930)) (node (lf 1744981) (lf 1044926379994873894) (lf 1744981) (lf 1744981)) (lf 17114816747)) (node (node (lf 4093812749) (lf 1572928) (lf 4093812749) (lf 4093812749)) (node (lf 31339638497305) (lf 792710504258076684) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826971) (lf 8781713142954398154832) (lf 1826971) (lf 1826971)) (lf 3473695))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160357) (lf 1044957718492545036) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893181639) (lf 93469628776486) (lf 13893181639) (lf 13893181639)) (lf 16577781927)) (node (node (lf 5301854223) (lf 109961363914776) (lf 5301854223) (lf 5301854223)) (node (lf 4228210703) (lf 950363986791481392) (lf 4228210703) (lf 4228210703)) (node (lf 114912858267791) (lf 6494019616045590200356) (lf 114912858267791) (lf 114912858267791)) (lf 7315726385)) (node (node (lf 117110136316053) (lf 9297969755648862617644) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638464533) (lf 8560081958509419560968) (lf 31339638464533) (lf 31339638464533)) (node (lf 778263) (lf 936842186350624810) (lf 778263) (lf 778263)) (lf 2089087)) (node (node (lf 999903581552459918) (lf 2080894) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 833265998702641304) (lf 8707908114877520871436) (lf 833265998702641304) (lf 833265998702641304)) (lf 761933) (lf 3350935))) (node (node (node (lf 92919001325701) (lf 7084306408210998558736) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941055131685) (lf 14966636582) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 127554758180906) (lf 128106595147913) (lf 128106595147913)) (lf 15906726091)) (node (node (lf 44531361898509) (lf 94568603549726) (lf 44531361898509) (lf 44531361898509)) (node (lf 401449) (lf 134154579509308) (lf 401449) (lf 401449)) (node (lf 44535523123217) (lf 9002812838871671652388) (lf 44535523123217) (lf 44535523123217)) (lf 13724936101522781798452)) (node (node (lf 12282175639) (lf 100067638165556) (lf 12282175639) (lf 12282175639)) (node (lf 828761849185206420) (lf 90169349013516) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 2023623) (lf 1062946276330930224) (lf 2023623) (lf 2023623)) (lf 17047716064)) (node (node (lf 1026919682631073957) (lf 138551887888456) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8523358271) (lf 765690006005432334) (lf 8523358271) (lf 8523358271)) (lf 1826975) (lf 3391821)))) (node (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 139653010145376) (lf 57727112241189) (lf 57727112241189)) (node (lf 11806208975238779568176) (lf 765693304540315668) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7852597349)) (node (node (lf 11476885643) (lf 9298059812248247402512) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292645) (lf 1004399484933111844) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 127555697705016) (lf 59928820162629) (lf 59928820162629)) (lf 139104127393965)) (node (node (lf 114910844559501) (lf 139648580960286) (lf 114910844559501) (lf 114910844559501)) (node (lf 864788446778294416) (lf 9127297032) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 114912724066449) (lf 765703200144965670) (lf 114912724066449) (lf 114912724066449)) (lf 16577880247)) (node (node (lf 972861642219094152) (lf 1490998) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653869361651925158) (lf 8707601870102859120652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761883) (lf 1062957271447273532) (lf 761883) (lf 761883)) (lf 3408153))) (node (node (node (lf 13221666949) (lf 3178869) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 14966423564) (lf 57728185999369) (lf 57728185999369)) (node (lf 125908377215173) (lf 91270471270436) (lf 125908377215173) (lf 125908377215173)) (lf 16443547813)) (node (node (lf 774698310208405636) (lf 9297915701458217795608) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228259883) (lf 1071979318001647654) (lf 4228259883) (lf 4228259883)) (node (lf 130305886822541) (lf 129756331606096) (lf 130305886822541) (lf 130305886822541)) (lf 139654017663206)) (node (node (lf 1220629) (lf 112161460944936) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 6494001586253917896712) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632852) (lf 7010555475006696325162) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14020088513050675347548)) (node (node (lf 1279072875734843404) (lf 1638472) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 106115288719541) (lf 8781442889593360089100) (lf 106115288719541) (lf 106115288719541)) (lf 1663131) (lf 3162407))) (node (node (node (lf 40133852274697) (lf 3408255) (lf 40133852274697) (lf 40133852274697)) (node (lf 6789194545579406164104) (lf 1004392886386851854) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13893165191) (lf 104464745218086) (lf 13893165191) (lf 13893165191)) (lf 7047028777)) (node (node (lf 113809185431687) (lf 9298086838244058185752) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449600039) (lf 1044957720908464176) (lf 7449600039) (lf 7449600039)) (node (lf 8781650092566125297862) (lf 7674611236765148987428) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1657384043480219696)) (node (node (lf 954862087250813074) (lf 139649520484396) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64325524299813) (lf 8560117987306438590472) (lf 64325524299813) (lf 64325524299813)) (node (lf 103367511432038938879508502) (lf 1098971775351881770) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 14093884494345342271550)) (node (node (lf 29140078370853) (lf 116561118134336) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723839311925) (lf 96766553096206) (lf 68723839311925) (lf 68723839311925)) (lf 16980386013) (lf 3473729))) (node (node (node (lf 110512261177481) (lf 8264916043329066860560) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538124898341) (lf 14966784056) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107132035209) (lf 97868346441776) (lf 128107132035209) (lf 128107132035209)) (lf 16040943787)) (node (node (lf 26939175837705) (lf 100066161770526) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288703017) (lf 1071979319612260414) (lf 3288703017) (lf 3288703017)) (node (lf 53331750395977) (lf 8707691955289546227748) (lf 53331750395977) (lf 53331750395977)) (lf 134706483601589)) (node (node (lf 12282224791) (lf 123157382692916) (lf 12282224791) (lf 12282224791)) (node (lf 1098979476296204436) (lf 97865930522636) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1777753) (lf 8707746005082144538672) (lf 1777753) (lf 1777753)) (lf 3162371)) (node (node (lf 1368103) (lf 116561923440716) (lf 1368103) (lf 1368103)) (node (lf 69823216672799) (lf 1062927584633257998) (lf 69823216672799) (lf 69823216672799)) (lf 1585320401457348696) (lf 3408207)))) (node (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174537) (lf 14966390792) (lf 31338833174537) (lf 31338833174537)) (node (lf 1441187618913452080) (lf 8560081965106489327636) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 7315693637)) (node (node (lf 1140957195) (lf 9298077826646756917264) (lf 1140957195) (lf 1140957195)) (node (lf 130303739125925) (lf 122606552842276) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 13153894460) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1135037413930401964)) (node (node (lf 7674638247921714299016) (lf 9297969753449839362088) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1378164161628233746) (lf 127552476479496) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 941365585509941392) (lf 7010555472807673069606) (lf 941365585509941392) (lf 941365585509941392)) (lf 1144050111280365750)) (node (node (lf 972878684850651272) (lf 109963377180726) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653868811560468630) (lf 6789167508031340363788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007643) (lf 1071971067906097212) (lf 1007643) (lf 1007643)) (lf 3375389))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402149) (lf 1004396184787566604) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111747289221) (lf 101166076067876) (lf 117111747289221) (lf 117111747289221)) (lf 6912794663)) (node (node (lf 918828891447050372) (lf 100065759117336) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288653839) (lf 1004407181917274154) (lf 3288653839) (lf 3288653839)) (node (lf 8707800064226900869260) (lf 130857722298476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1144045712696983758)) (node (node (lf 5704425477) (lf 123156577386536) (lf 5704425477) (lf 5704425477)) (node (lf 33538661834773) (lf 7010510420318724866056) (lf 33538661834773) (lf 33538661834773)) (node (lf 8117540287063797563540) (lf 8781442906086034505770) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 14020088509751603462204)) (node (node (lf 10551960965571011592206) (lf 139651667968076) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115288719513) (lf 8707691942095406694412) (lf 106115288719513) (lf 106115288719513)) (lf 6510321749) (lf 3457327))) (node (node (node (lf 84122371432583) (lf 3539327) (lf 84122371432583) (lf 84122371432583)) (node (lf 8560118009301034107016) (lf 1004403881503293454) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729796874309) (lf 130853024677926) (lf 57729796874309) (lf 57729796874309)) (lf 128108541542600)) (node (node (lf 711647915559436422) (lf 139648178307096) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11142328850567661928462) (lf 1004407182856798264) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 8781650092016033906830) (lf 6789194542823244169252) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443662515)) (node (node (lf 2080579607) (lf 109962706092076) (lf 2080579607) (lf 2080579607)) (node (lf 101716973740181) (lf 8560145008904202862600) (lf 101716973740181) (lf 101716973740181)) (node (lf 2023641) (lf 6789203556619568693296) (lf 2023641) (lf 2023641)) (lf 17114816703)) (node (node (lf 99517413531813) (lf 7600977402648716738632) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570810925) (lf 114358739402766) (lf 68723570810925) (lf 68723570810925)) (lf 1135030266232471756) (lf 3178821))) (node (node (node (lf 7379454313395251101828) (lf 98965710602256) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59927477723179) (lf 14966833214) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262138234951729288) (lf 114361021104176) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1941613)) (node (node (lf 10035389073414974177288) (lf 1294366) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 35737416572945) (lf 1062977070374420584) (lf 35737416572945) (lf 35737416572945)) (node (lf 5436448785) (lf 936838887815741476) (lf 5436448785) (lf 5436448785)) (lf 134705544077493)) (node (node (lf 10330428896601853558792) (lf 109963242962996) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638441930791) (lf 107761535320076) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288969) (lf 9002839868166017318962) (lf 6510288969) (lf 6510288969)) (lf 3514795)) (node (node (lf 127005875314855) (lf 138552156323916) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200686117023) (lf 97866467393556) (lf 140200686117023) (lf 140200686117023)) (lf 1013431976714764496) (lf 3391829))))) (node (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 126455112851590) (lf 9371954909019137376334) (lf 126455112851590) (lf 126455112851590)) (node (lf 139650796011678) (lf 129752305074196) (lf 139650796011678) (lf 139650796011678)) (lf 1925349)) (node (node (lf 9597722763) (lf 123154966773776) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350157) (lf 15839518828) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893214411) (lf 101167015591986) (lf 13893214411) (lf 13893214411)) (lf 110016824868412175078228012)) (node (node (lf 97316511015053) (lf 112160789856286) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318390276241) (lf 6789032397843495747592) (lf 97318390276241) (lf 97318390276241)) (node (lf 114912858317001) (lf 8560145024297365651492) (lf 114912858317001) (lf 114912858317001)) (lf 9298262528114529304756)) (node (node (lf 84122774184073) (lf 116560312827956) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123407757334) (lf 134149814779916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368537) (lf 1062950674377441336) (lf 14564368537) (lf 14564368537)) (lf 3326217))) (node (node (node (lf 10000343173) (lf 3178861) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128485) (lf 1004403881100640264) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115624272048) (lf 828743699323617300) (lf 106115624272048) (lf 106115624272048)) (lf 16443580645)) (node (node (lf 95117487743115) (lf 9298167898639304491024) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 1099000915631702052) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 16375513148) (lf 130305886871749) (lf 130305886871749)) (lf 8523735119)) (node (node (lf 3422773267) (lf 109962437656616) (lf 3422773267) (lf 3422773267)) (node (lf 100067639189650) (lf 6272631650169745866760) (lf 100067639189650) (lf 100067639189650)) (node (lf 1745107) (lf 7010591501604692099110) (lf 1745107) (lf 1745107)) (lf 16980599027)) (node (node (lf 10671579283) (lf 123157516910646) (lf 10671579283) (lf 10671579283)) (node (lf 35737953558553) (lf 8707628891700623392780) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810587) (lf 1099008059235991612) (lf 1810587) (lf 1810587)) (lf 3522845))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 97318121808009) (lf 122604942229516) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630279) (lf 129753378816036) (lf 1630279) (lf 1630279)) (lf 16577847527)) (node (node (lf 5301739535) (lf 139648178307096) (lf 5301739535) (lf 5301739535)) (node (lf 4228210727) (lf 1004403883784994864) (lf 4228210727) (lf 4228210727)) (node (lf 100948774286038799349235726) (lf 7674593222366639472676) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7449944113)) (node (node (lf 117110136283283) (lf 98967589650476) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538930286629) (lf 8560054936911655288840) (lf 33538930286629) (lf 33538930286629)) (node (lf 974937) (lf 8707691958588081111082) (lf 974937) (lf 974937)) (lf 16980484317)) (node (node (lf 105014032031887) (lf 1835104) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115288604825) (lf 1071933684510588940) (lf 106115288604825) (lf 106115288604825)) (lf 8389369941) (lf 3522871))) (node (node (node (lf 84122371432581) (lf 86871082516496) (lf 84122371432581) (lf 84122371432581)) (node (lf 128654404575370) (lf 1071979316391034894) (lf 128654404575370) (lf 128654404575370)) (node (lf 99135164195684672269221896) (lf 104465013653546) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7449960523)) (node (node (lf 1187857) (lf 9371702681051725103134) (lf 1187857) (lf 1187857)) (node (lf 401453) (lf 122608297689148) (lf 401453) (lf 401453)) (node (lf 44535523155985) (lf 8781442902787499622436) (lf 44535523155985) (lf 44535523155985)) (lf 68727329300565)) (node (node (lf 10268893331) (lf 9371954890327439704108) (lf 10268893331) (lf 10268893331)) (node (lf 101716973625493) (lf 6272559594774731063308) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827015) (lf 882802288551755824) (lf 1827015) (lf 1827015)) (lf 17114833089)) (node (node (lf 99517413499013) (lf 113263120072776) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738356211743) (lf 738668408241160206) (lf 35738356211743) (lf 35738356211743)) (lf 1843423) (lf 3408201)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 123159530176596) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356228145) (lf 738671706776043540) (lf 35738356228145) (lf 35738356228145)) (lf 1990891)) (node (node (lf 10403045515) (lf 105562780467216) (lf 10403045515) (lf 10403045515)) (node (lf 59927477723173) (lf 1004393987374891044) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893197963) (lf 12348522552) (lf 13893197963) (lf 13893197963)) (lf 139104127590605)) (node (node (lf 114910844559503) (lf 116558836432926) (lf 114910844559503) (lf 114910844559503)) (node (lf 97318323159184) (lf 93467615510536) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912858284177) (lf 8707908128071660404772) (lf 114912858284177) (lf 114912858284177)) (lf 8523800679)) (node (node (lf 119309428007061) (lf 139650057355316) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802102669479) (lf 6789140486433576091660) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008925627771322520) (lf 1062953972912341052) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3522833))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061833) (lf 1062972116733624328) (lf 31339370061833) (lf 31339370061833)) (node (lf 11953940565910847266820) (lf 1098959680723976212) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15906676933)) (node (node (lf 112709673787525) (lf 86871619387416) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062944631225090188) (lf 1004407181648838694) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 114362363281476) (lf 114912724033677) (lf 114912724033677)) (lf 140203773485263)) (node (node (lf 12013723795) (lf 139649252048936) (lf 12013723795) (lf 12013723795)) (node (lf 133053122240658) (lf 7010501413119470108680) (lf 133053122240658) (lf 133053122240658)) (node (lf 64327135043605) (lf 1098969576328626214) (lf 64327135043605) (lf 64327135043605)) (lf 1144052860663513322)) (node (node (lf 1279055281267048460) (lf 139650862661696) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 35737953443865) (lf 7231916387398939181068) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056403) (lf 9003074071839315427408) (lf 2056403) (lf 2056403)) (lf 3490079))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447385737) (lf 1062972117002059788) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503794375) (lf 96768163708966) (lf 15503794375) (lf 15503794375)) (lf 15503777959)) (node (node (lf 87420906365067) (lf 112160387203096) (lf 87420906365067) (lf 87420906365067)) (node (lf 7449600043) (lf 1004407182319927344) (lf 7449600043) (lf 7449600043)) (node (lf 131405666967695) (lf 6789167521225479897124) (lf 131405666967695) (lf 131405666967695)) (lf 7047094321)) (node (node (lf 117110136283269) (lf 100067101294636) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325255864357) (lf 6789203534629336137736) (lf 64325255864357) (lf 64325255864357)) (node (lf 974919) (lf 1044928579018129450) (lf 974919) (lf 974919)) (lf 14093884496544902529118)) (node (node (lf 999903581552427150) (lf 109964048269376) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 864792845495894168) (lf 8781713105571002810380) (lf 864792845495894168) (lf 864792845495894168)) (lf 1024093) (lf 3375425))) (node (node (node (lf 110512261111941) (lf 94567664025616) (lf 110512261111941) (lf 110512261111941)) (node (lf 33538393350187) (lf 14161362986) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107132035269) (lf 129753781469226) (lf 128107132035269) (lf 128107132035269)) (lf 15906726059)) (node (node (lf 26939175854089) (lf 9371720695450234617886) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477585) (lf 1044957721847988286) (lf 4362477585) (lf 4362477585)) (node (lf 6510223439) (lf 828752495416639524) (lf 6510223439) (lf 6510223439)) (lf 13724936101521842143284)) (node (node (lf 10671546515) (lf 100067638165556) (lf 10671546515) (lf 10671546515)) (node (lf 1098979476296319140) (lf 91268860657676) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1630359) (lf 1071953475719888944) (lf 1630359) (lf 1630359)) (lf 17047716032)) (node (node (lf 1026915284316102788) (lf 139651399532616) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 69823350956063) (lf 8707628892800135020558) (lf 69823350956063) (lf 69823350956063)) (lf 1843297) (lf 3457357)))) (node (node (node (node (lf 872488965) (lf 3473761) (lf 872488965) (lf 872488965)) (node (lf 31339370061863) (lf 139654889193596) (lf 31339370061863) (lf 31339370061863)) (node (lf 1441187619047702584) (lf 6567833605142233874452) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047258181)) (node (node (lf 13624500363) (lf 7600977371862391160848) (lf 13624500363) (lf 13624500363)) (node (lf 97318390292621) (lf 1004400584444756004) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 129754720993336) (lf 44535388872717) (lf 44535388872717)) (lf 1135037413930598604)) (node (node (lf 114910844559497) (lf 94569274638376) (lf 114910844559497) (lf 114910844559497)) (node (lf 1466419) (lf 104462731952136) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 8560054953404329705510) (lf 123709085556881) (lf 123709085556881)) (lf 17114783975)) (node (node (lf 972878684850667668) (lf 138550679928886) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653869361651925142) (lf 6789149493632830849036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 679963) (lf 1098986069003108412) (lf 679963) (lf 679963)) (lf 3424537))) (node (node (node (lf 13221798021) (lf 3195253) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824421) (lf 950349690724188172) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111478853765) (lf 93469494558756) (lf 117111478853765) (lf 117111478853765)) (lf 15369543845)) (node (node (lf 918813498284261508) (lf 94568200896536) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288686607) (lf 1004399485335765034) (lf 3288686607) (lf 3288686607)) (node (lf 130306960629901) (lf 130855843250256) (lf 130306960629901) (lf 130306960629901)) (lf 131407344877774)) (node (node (lf 3556974613) (lf 113260972589096) (lf 3556974613) (lf 3556974613)) (node (lf 31339638579221) (lf 6567788562548890320904) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311307415701) (lf 7231916403891613597738) (lf 119311307415701) (lf 119311307415701)) (lf 14020088513050675347516)) (node (node (lf 10478164998019837231116) (lf 139651399532616) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 101717107974313) (lf 9002803818478277361676) (lf 101717107974313) (lf 101717107974313)) (lf 2056347) (lf 3309863))) (node (node (node (lf 40134926016521) (lf 3441023) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560118009301034123428) (lf 1004393985898496014) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15503777927) (lf 114360350015526) (lf 15503777927) (lf 15503777927)) (lf 13282128667113555558440)) (node (node (lf 113810124972175) (lf 116558433779736) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449403407) (lf 1062972119417978928) (lf 7449403407) (lf 7449403407)) (node (lf 8191291231262545068174) (lf 8560054952304818077732) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7852679219)) (node (node (lf 954862087049461892) (lf 105564659515436) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64325524299797) (lf 8707691939896383438856) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777875) (lf 8707718980185845383210) (lf 1777875) (lf 1777875)) (lf 115457101795695841518534718)) (node (node (lf 10773348923201055662084) (lf 123158187999296) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 4362575917) (lf 101164599672846) (lf 4362575917) (lf 4362575917)) (lf 14832804045) (lf 3506497))) (node (node (node (lf 110512261243017) (lf 94567664025616) (lf 110512261243017) (lf 110512261243017)) (node (lf 24741897609229) (lf 1728572) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769540) (lf 101166881374256) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16846250155)) (node (node (lf 44531361882121) (lf 100066161770526) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416605713) (lf 1044957723055947856) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436448841) (lf 9002839860469435924516) (lf 5436448841) (lf 5436448841)) (lf 139104664461525)) (node (node (lf 12282159239) (lf 1474612) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 101164465455116) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 8707908134668730171440) (lf 6510288981) (lf 6510288981)) (lf 3293443)) (node (node (lf 3691323431) (lf 123158993305676) (lf 3691323431) (lf 3691323431)) (node (lf 8523341855) (lf 90169885884436) (lf 8523341855) (lf 8523341855)) (lf 1585320401457348688) (lf 3457359)))) (node (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 1004392885984198664) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115691389105) (lf 8707655917696434176020) (lf 106115691389105) (lf 106115691389105)) (lf 7315693605)) (node (node (lf 1140957189) (lf 8265069165716397735952) (lf 1140957189) (lf 1140957189)) (node (lf 130303739125901) (lf 1004407181514620964) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344237589254090412032012) (lf 13959299132) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9298226494919463764140)) (node (node (lf 936845489248256140) (lf 100066832859176) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 100617462112403) (lf 129751499767816) (lf 100617462112403) (lf 100617462112403)) (node (lf 1008921229322190992) (lf 7674638259462424887334) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2056315)) (node (node (lf 1269787) (lf 112162400469046) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 765688906493804556) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 1062977062656868412) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3391773))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824393) (lf 950356287794053132) (lf 97318121824393) (lf 97318121824393)) (node (lf 954875284611965060) (lf 11006345252) (lf 954875284611965060) (lf 954875284611965060)) (lf 16040927463)) (node (node (lf 918828891648401540) (lf 9297978751853001097240) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449485351) (lf 1004417077522071594) (lf 7449485351) (lf 7449485351)) (node (lf 8707854109071898132620) (lf 6272640672762163413028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7449976937)) (node (node (lf 5704687637) (lf 9371954888128416448552) (lf 5704687637) (lf 5704687637)) (node (lf 64325524299827) (lf 7674593206973476683784) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002018649834406036) (lf 9002803834970951778346) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16980599029)) (node (node (lf 10551960982613777399830) (lf 123159127523406) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 101717107875993) (lf 855760899175579660) (lf 101717107875993) (lf 101717107875993)) (lf 6510321741) (lf 3162419))) (node (node (node (lf 92918464454791) (lf 6715299469142098378768) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400875) (lf 950363984509779982) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 96768432144426) (lf 44535120437257) (lf 44535120437257)) (lf 128108541542568)) (node (node (lf 927820697673220230) (lf 6715371534432717832222) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1450033) (lf 1004417078461595704) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 792723698397610020) (lf 1712209) (lf 1712209)) (lf 16846315699)) (node (node (lf 3691192343) (lf 8265060173910305767468) (lf 3691192343) (lf 3691192343)) (node (lf 134702591025331) (lf 8707908112678497615880) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777815) (lf 801737494722134064) (lf 1777815) (lf 1777815)) (lf 17114783935)) (node (node (lf 95119098552453) (lf 8265060189303468556360) (lf 95119098552453) (lf 95119098552453)) (node (lf 8389107765) (lf 127552879132686) (lf 8389107765) (lf 8389107765)) (lf 794719) (lf 3195205))) (node (node (node (lf 7379454317793297612932) (lf 7527091316375616405520) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403964941) (lf 14161576004) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769480) (lf 127555160834096) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8389501005)) (node (node (lf 10035389090457605750796) (lf 139648580960286) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362477609) (lf 1071984269629177960) (lf 4362477609) (lf 4362477609)) (node (lf 6510223433) (lf 1044925280483246116) (lf 6510223433) (lf 6510223433)) (lf 1135041812513980628)) (node (node (lf 10330573011789929414664) (lf 112162266251316) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638307680295) (lf 114358605185036) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288921) (lf 855781789896507442) (lf 6510288921) (lf 6510288921)) (lf 3547567)) (node (node (lf 127004935774343) (lf 139651667968076) (lf 127004935774343) (lf 127004935774343)) (node (lf 140200551833759) (lf 101165002326036) (lf 140200551833759) (lf 140200551833759)) (lf 843877) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p24653 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ef2796c13903653cae2938f009d9b179417780c31d9a1062794c8450fa13c9e2e781371dea39fc0c04dcf8bc6373a792c14f028e004a791c56f0ada0e5a790c5d90e953c7e05181b09e3b121c2dc4f1b828a004a20bc3d3082d0e56187842687270e4c2b883949e331e9440d884c9b9f373c0df4f1782da3c562c381969d0f06fc743841a9e27214420c4eb58b4e168475a4f1180e637a2787c06700ba004a3e0c8530f81201e42988070aa91c5e38987170c213c362ce8ea68a7f161c29f4f0b867630f23ecc7db0fb13c2642c87f790621fda783c13903013a8e2f283f51d453c161f88dbc9e070f0c0c94f01829a14fa77fc5e307ee3a822f8c57d09fe17c277ecdb500253bee3538ef98d722a2a77bc7211d4d3bd609b83df03653bce02a817e9de318ac0f64ebd8bda0fe475e803d039d3af62f683f91d6e39ec0d380129d471c847518dbc9d4b170c75248198f9e1f5c429881b0f52206475e81be9ddf1aa43694eed8286004a72dc5271cb53bae752815d103a06fc3d8c7db0f613ba66478ca7069e30fa773c5d30a2e17f2772c83d0f853b8e2e1857f1d4a0604770c8150f2f20f43cb4ea3833a3a9a742c3e91d463aa2428ce8510a13ae675c87a89dbf133c35b4edd8e5a1cac3084edb805a054476cc01101793ab6294872b0dc11ebe3d78ead08313b5e06b84d69dab149c2eb853e9da7149c29f4ed1886214ea767cc8318be0b2c6274ecd8fae3a340e04ecb8c4a1a62208cc91082231ea764c2f108393b1e293853a9d8b206c40c4ec3825a0c9a73fc79f0f2937460d0815d1cfe06fa041cdd103010206040800701053b0617784189d7f179406181c29d7b15242fa4ebb85e2106a748c5251d213ae642988109d6f17b41fc8eb582ea072a759c1a9019e072274ac57b0a4a3a523e3c7db0f8d3ac620b8eaf90323ab640d87d69d57214c4284ea98bc61c441f487509d4f178c38883f50ea13a962bf85f49d47214442987cf082d3a8635487529d3f0bc420c4e9d889a11fa422c8471089212642487ff0a693a6e4098dbe8ffb200c40d884d0e7111a623487e78ffa211c3f347ff907a1ffa74cc5250aee14d46f38dbe9d2f211442388549d2b14d40c08e938ffa211c3ca4e918a6a1ffc41e87a103653a3e0b681969d1b206c3d7479f908e1e7a745c05102013a261f38691082e3a1e3d48e8590a61f3a741c7210e713a060d086911cff06cc73ec7a910a61e72350c5e70d4139ee0d481ca83af008c0eb4e798bae10c429e4e778116383273ac64f0c9a15ca1c7c3c9071e39662b9864f1cb139ce3078131065939c63058e6f8082081a736c02d01791e6640d87989cd7022c05a4e698c4a197a133c66f01160a7c1334e678c8a3912732c64b0d6902fe04a85b8817702ec00480be9cc719bc1314e618c661c0272fc645048238ca022c0dd008a15ca72ec12d06ca384a72dc5d10a7d396602682069caf024413247e3901e1f8a72ac0bd1ca712ac25b85b89ca304b401681509c9f18e432b4e4d88a2004a725c52f085d39262c285728ce700d43394e478cd21a62722c0470415390e09681509c83183c35a47758eea001271fc6310d3138f625a84449c77161429f47bf8966129c2dc479b907e1efa3bfc77f0f35209e3018827107e207a71cc6450cbd38de02685729c6b1f8441cc82b107138ce02382069053080c102800d0c1609a23bdc77b10511ed641f87b49c6300dc31b81f09c5f18fc32f4e2d8092134c32484589c571a5c714c66b0cda16e2713c6690d690806308801304021844009871b1c4b05dc1cd4e238c6a1b740f9800b0655385611b8e2303de18143038e149c47001c00482071c43182c1324e1f8cde099270ec0370c6e110270dc7610ee1386601b86370885385e337869a8007087c1bd848100060c6a70ac207001a0992261c55f073512f626185a30979384e36e832c9c2300dc31b81ee9c1f19e404b82669c1b19d41324e0b864e0ca4005860903e51a862e885830bf91a7634e86070d4138263c48e0790a61ea2071c6290cb90386070800d01c5381636e83630e09380e48b865512b9380612d82550c5619726ffc6dd0c4e1bfa6fec0911bf719bc13446638cc6240a6fcc5e70b1214642fe46638caa238a330c6630c0a19826fbc5e70a4e160c2b94df58436083c5984dd78bd2375a6f9c08b052e02d26f8c6750d6d29265248a4b0ae51ace33886b29bdf37340e88ded8352004a240c63903f111ee240855b08f519ce29c8633088919c633986710b7137ae2c681989bd316340cd4de79026379642387fc9bc71ffc41e87a09bc3170c0d885f31bbf1e7c42388129bbb123c26e47f98bd615cc3ac85b88efb1df43fc4ddb8c7e1ad22a6c5530a9a1d426ecc5e9089a121c28384d69baf113426d4dd5878e238a6e9cb351692087c5a646bb8cea09a235cc6bb0c161ae26e8c7a910a61e4a6e7c751033b1ebc40d885a832706742af81929b9b05bc0d381d09b971abc06f4dc98c4e19726e3c6890d1e18426e2c30309fa028c07f46918bca06846e2468b8d161a443084dc587ce36f26e1c6c50d82367a6e0c195032e01c41e44dbf8bbe15dc2de85f4933737046df899b074625ea6e0c8c9117a0e8445d4dbf87560e9c4b74dbd82ca06fa6ddc5bf09f6127a6dcc5df0a0a15fc2fc4db78afe17c26dac089011a16e26d9c12d0655) (q (ReplayFast.packedGroup 6 0x13527d6c79f108a3eb2814c5990945409e0d081b28ef312143bc50258ae2065a811c4491e7540862de857709ea10ac7d9501f81aa004a7dbcfb70a694076221862f097d3fce7f9874aa03701c40c94827904e1a1a80cc0710335405e2ad856f033140563888faea027112438450118c6e111262bccb318ae08546214dff86da37fc1ba500f8ae2066a806c7f7102d402e0b4819aa013154426350079b8e1d2a802ceab0fe61c84353874f0a9e132a801c6690d35400602082569fff0ffc0e54ffd8b661d2a7fdc7f710b21d52234c42b0b8a11a42994ff980621102784c4c51e121d3a7fbc08701713fd621481350a793fce2d984c09fe300ac03d4fef8e320ffc3b14fed89463fae3f787a29fd301ec7f3c00f02a13f963fb87ac9fc73dac2dc4f4b8dc63d2a7f0c7210e9d3f7e015802509793f7625c803108853cd625c80871e693f6e2e6879f0fda06c47ecc59b093d3f5e01680b49fab1c5419086e09fa716643a74fd19b6a02e2786ce071d563c346de4fcf804e01ea7e6c01102a105c630686fe826705c40994e0d812238327b7c6e31edd3f2e39287709f93122c25d4fc7805610fa7e2cdd100f53f0e31686989f83021c05e4f579da210c47ab4fbf87ee3d3a7dec15d034206f27ddcde70a613ee62e185f50342204470381bc9cfb39f40de4fb79bca204c2fa4fb5885614cc24e87ef10013ece2998de5102617ca3f3c5c508561f9c299477d8efa20ca7d8c16f00253ebe39087509f5b3cf439c4fab8cfe1b42099c31f02653ea631984409f4f121c26a47098d56132a381c7090c121c0a7d2c5f31bce14d27d1c16f02653e86325820a9f3f0f8c0e84f9d8a8638741ba4f998d521d527c3c62908813e0e35f84c49c4b07ec7124f239e4611e279fc0370c6e07ca79dc48509893bd63cf881a9dc7170c7cc4ebd9d8e3b4c0a784409d3300d42204df58d520fcc3aa4def8d4e13126f0c44d08ed3746013802b0a79010e0bb80430ae5214e2268478908f04d42a048418fe61faa41fc5871f0520de1d58f3a906305d475e45df8bbe3b8a2f2c5e51ba120662ef8818905717b46f748258bbe3782410c7111e7d207e2de8e989037173c77a480f86ae3e1a0ebc62303ad203610c8df4838317940e045f98bbe17e2263c5e1098d14d629285348a63149429845f78bbe17da3a8c5e30ea107162f281c4837b17940de41c38bca070a3a9c5e30ea51d3e2f1874e8eaf178c3ab44cb8bc2132a262c5e1098913262f084c88f4b206c3d2480b908220da3efc8410fbd1fbe41887ee8f1b20c43c647ed908e1fb23bcc8530ef11eee42987ba8f9b1f3441247e58f9a1f923c2c80f0f091f2e41587ca8c0720fc3014775907e1dd2301c81f0c05202641086028b3f20342cf47799016167a2aac8090aa900163bc80048be3177c2f84f9b82ca06fe2f281be9f3315fc2f9c5df0be53e5e131860f04c23e56008832c9da316142eb8ed09f2705a40e547558bc61d5229dc5d90a753b9e2f38ee69ed316347b44e7b8bda39ea702c6351c09388e1b18e229f03192c6f84ddd8bd23772370c5290dc104ce29581328bfb179c2fe45438a4e150a29ec5270a791506293854089af17a426b44d98bd2136226ac5e909a9136e2f484da89bb17a426e47638bd61d8a0e7c5ed039d07262f681c8839717b40e541cd8bda0732756c5891f011c4e3898eac9c2b0a5470a4dcd8bda37327c8c167032907462f681d09dc3113c2b94db78afe177c0c18ee11b6d3e3e24384be9f1b009403c4f8b87fe3ad237bc60d0cbd14ee29386f70a753e262f4844d0ae53e1e1a8835919dd3e160fb8c529f07065c0cd81451e1d3ace2f68eb28907120c04d84be90931bac4244f818bce174c28985fc9d231bac7484f7f83423a8a7bec84d0fe3206c3f848498a4a173c1ef88489007200c42648498e7204fc42447e78fce1192752c5df1d493dee06780d300251ea642987a91e093a462e783df1d2117d62ef85f49ef306847824f778ade11fa7bac3b9029a3c5a7b9c5e502ba06fa7b8c85108353dbe09a8ed29edb1f3c20c4f6b8e521c9c308483d8b4e16dc3a547e9907a1fa23edcee102f91e9e3ed87a69ed305a403981949d43178c7504f67834e37b276bc5ed089a143c76b4f6585d63d8e0fb8c4e9e03161c7804f61815e004a299c5250a653d7e05181b49e770f4c09b8f3b08393a5609c8e949d0f17947434f5d8f3e1f423e1c7ab107a1f0c7974f5b8fe61e2278fc5cd1e3d3d661d282ff08353d5e3a284bc9d2304fc7484f558066054a7a9c13f03653d462d3874a9e930dbc7a483708eef001440787769e9f170c0d08eeb8bca3baa780c6fb1e0114fe29385d90a7d3d3609a81b29b7b17941fa8dbc9e97149409a85349e9300cc0f743c9832606540b683c89e0b17947824f478b1a01cc0918121010e02f4018802d08f23d162b781949e871e7c3c548039036200a3c7c7db0f1d3d0602480de8fe7214c3f94185804a02d20bec1850a9205f279fc3f31e5d3cf62ce859303653cee0c08f398f2e1f4a79bc5490a8e0e1a768c5271da139e62938e789e6b00c405a4f33903a1f6420e482f906220ba29dc4350a7538ee29385d90df638ea174c2e907da106a783c57b1e0d3c0629385d91e013cc60b485ed0392066c0cb80cf1e61374e69082351ba53cc60a18f0e9e5f07dc1c347bd9062) (ReplayFast.packedGroup 6 0x2cba1c0c3830aa60e02892c66f0532395a76fc6690c963b7a238c4711c393b9e2c58ee6a2471ab43a951218b16065a195c6dd06554396012810521c9277627c89dca23f139427589de93bb13bc27f89dca23b135426e810d0a453f8e2ed8fe28aa304ac04780128a8b15142a885f31d7206fa88dc17507f2073a7fdc6a71bde1c447fd51198b0e019c0a5819499bf2eb466f82911ad9445e131826901160ac287bc66f0c620a7434d4b35997a320c3668cba96630a6c01780bc87470e8c4d34b29965233cc664821d16612ca6594821104522d02594cb55042634a2592cb29044e086c1198b2496532ca4116821516692ca687b8b289a7734ec6a78cff04da35aa69dcd3b04de0a0466b4d3b99c609d469d5115a22a33fc5e182831ad5445688a8bb105022e4a88ac28d050e338a6a8c02700fd33661ba8cd1825a0cba5cfccd919a22e7c13c8b9099a309fc6684cd9978a340413b8d50974f2e9c13d828d19b12e9e5d382751729444e083811509ad4446004801102a52f2e003800f02a52efe10a821b19bd2e865df8ba11aae09ec5e54ba184fa0a4c5d04bbf9b1e352413f8bbea21f18c40f74fa58aee3e92886c78f1039442e0518102a21318d40f64883814a0284441510796e209d45b6487f814a028443f4cd185223342882c02f03d5440e2ef83cca203028444450ff9b6a3f5a87ecddf036943ee33a8262a1f301b40318012a1ef088466050f5848e07aa612c01102ad308e6da90c70169302e763815686b30d646118ced06a2302a611c34f069a30921accd7d18460d6467450f381ae1ada878c63103d943be01681569c8b173405281b68373192c72241af835e16540dc46418c821c72876c4c90b2217ca875c73f0b7143a61fe8f7aa1cf16fc27c85f2a1cb021c05b50e3811602da870c0330a8541f62d3907d0a81437e01980370a79437630386b6a1b70f044bb5065a0ca17d24c0c82f0da125364a686810cfe25224a6c9810d062532844d089102543661f081b4a1af166426250d58dba434e3168700a0af3b1c82b8ed2a1a332843638ca4a19f3b4c763812d20af00d40a84dbd87ea415c6de44db89b613642b790cd8b6a074273cc5851cf1432e15b82c518e10af615e8c5ca193182c32e50c7805a00c429e4f7ba1763dec843d0bb039e07340b98dec980701a402f8012930f00bc84345df8bbe300c1e089871311430e04380de930f177c1e08987218536de2808db6a18b182419450c38782177c1e388ba8b6716cc25c4f799c0e3de2860c55f0ade11f24c3c3bb12de057c4c3839f20e5416682c8f9aa17f115406a84d6a17b183c38250bb834e05bc0e550b98dd6207a7dbc5bd1f6d41d619f8384a09b41342164fa3834e3e8a46bc15d20e9177e85c8c03078e235c85b89c702be0e7c2ef50b98776265285bc3c7118542d634a84c0800b027c00250b382be41d2858c1a70b7142be267851ea15b057c2ef50a989c6428e24284c8a07f04fc6174fb581860bcc07f4aa782be2a9a46bc137027e235a601d0a3078e0f041dd90a908421da43b58c03130e284409b83df1801300e3818139180625bc855903f1351300e3818fb518061bac4e54c038272300c4c74fb5827230227d8c1731f6137be27b8485089237ba7c1c4f7090a3e0c7da50ab93521bac4b74083827215ec0d08082a15322ec46b813f0ed61c0c46d86eb207d3a562e4815f1d29429e0d08f7298070fcc60150a58c1e1a6a851c3c707820552041c16501063e6a3fec7fd0a69427e342873a9a670aa4666cdfd05612e6e66690a1213e34cc1468b9aa14309b41418281173d427e13a82771759333684f8cdf171a09ec666509fa13e2e2c1438cd0a13f09c41378b909a7f35c45db827b1a7d4276019909b8c6a07ca84cd09507ee23d284bc995212b0fc41f988fea12705740418f72a12300d42224db780aa36da847c16502be22ba846c47308d615ca321c6430c8215ca845c5bd0a6911a627b8468941f235c2bf8a0ea1131fb425150878c620a9c0f950858bda17ac203418182be0602841c4211935420621585329007200c7414adb80120992553c15d11ed2a5e5538adb06aa2a5a553c33f06762a9a83fc30505611f1e3e3885ca0fb157c0e5507b82be3c1a83ccb61161603d45ea50778a0a17da831c077077e05b46f44477a0c611da793c3a31e4d41d609b85dea0d304dc834505382ca414a74dc05302f905663cf8e9a82ab05640058154904b13ec0518824a0e704e42ef50718c8a082a837cdbd1d1a216c1fa87111f3141b62bc8fb48eef1e7c0d946a5826e0e8c2ef409d8eee1a92002c0a3013a10b43f28004a0d700bc05a4eef85e63bba404c72110911a9635288088f531ea44084e3f8cde38fa834c3a30301419e0458264a0cb3c34408506380561112830c0cd0379417e40e905d8f1e040275fc3f71d7d416e2de85f2a0b33ae46df5057833a1d5282ac2f301860402829c3f11d7d4146318904f805e07ca826c7e50f65412e35886af0c2141263178440a08f004c822c1a901b207226dec1a11b79131e3f984c6a00b1a9c3908eab200a1d4c06083e3039d410e0d081be9083210425150418e061bac09f903f87be30ba804d009037940f606181c0a077183438050398916130281bd027206b377c2fa50339d8a17d2818c16b00f940be04380b4a05b05b40cd502b889a))) (q (ReplayFast.packedGroup 6 0x1a1e11386868ccb0834535820f044e29b41618a848c3f2a54512822d15a916a62d48ac7152a084455545a98b522a3c1118aac8b53085c1078a98858719140edc04104110076364820d0bd617b400e85a903b60b0c10282030cca1914020861f11fd0b0e0ed85a9003a1b242f585ed0c3e0ad4557821b057e0acc5778af522722af215ac5eb0bda425484c899883b716a400e82df0d9208340ed915905860aec15a8665155a2ad4554823122722aca332c2c3052a44aa0edc6c9003a0b7c2d485eb0bda10140ed86c922ba007230fc421080916a600e82df0d9216a41da866503b726bc10682c5056e076c898864b1572081c11780411445076e1068ae50c3e08bc0ed46658d9200742d483b522b9187e57f823115c916a62d486650c3e07a400e86c90bd617b4201820d0ad215ac1cb88f906422b74118822f15de28a473891528b5319941c585a88ccb19942b4856b22860e6a332c61f0ad215ac1ad91430739187e00e86c92276187c332820f12711996364801d14da187e106861f040a080c32280410cca2a84343c233143d19961068227044a454230fc2df16ba08341da838b11f22a7c113822515de44a4514401d803a2b0a2d4c8f914f9126616c8a52803b17a42f5801d1df10a563258204803b007453985e90bda0c2420f80e114a60b6453e401d94e6295c8af8a610d92083419885e90b5a16a42f583090d72007414a849915ca2a940f382a10c3e026457f82351462010410180790026050c099461f8d92083432281e90cbd12668af8a5306621b245308a57003a0b44538429586621b24530801d0bd217ac35c81d314360a5424c861f04560b4456044998d9217a42f586b9052a0834322820700821264114861f85a22ae224cc2d114450a56106849915c900762f485eb0d720c24106826b052a0a6414b801d15ca2a9424cc22b04522bfc0edd1291461007653585e90bce28645718a430cca187c00e81db0f661dec34384930932147c56f4a19841a17a42f3822b0452286402082070c8a293457e801d0cca187c0ed87b30ef61a1c24984990a3e2bda50cc5e90bce2864517801d0cca187c0ed87b30ef61a1c24984990a3e28aa50dc20d14ba2954115822914c644a450d4a57a2be1b242f485eb22c21ae48b18a5714ce2ad41648ac494af295c16b82cb14b1295e52b82d11551458e14a916322ca295c16c8423155d459616b8a5d042229528b1cab515ca08445525161a2be1b2452d8ac71556087c56a82d705922b6489c8ab6a2bf17a42f680e1061229ca8aeca6d042e29d289bc5690ad644da8adc047040526be539820d135e456c5318645040a081c1da804114ba08bc50d515b841a08c41198a5d14360ed453249af841a011c71982030c8a0ed4542823114e923fe514823315dd23e647f85eb0bda23e41fb89ae944328845558a2504262a52510ca21041e086450f4a21944208945474a618e6229828acc20d159e2b7410b822f046245445575157a2ae08d41148aa0a2af28b41158a1ea2ab009c03e51538c8a18425aecb5d22ae455456382110452454a8abcb5d041a2a5454c8217045e2a3c8948a1ea2ab08341078223044a2ab48948a26a2a708345ae8aab225228928a8c205040619140208a2c94cb01041014a3b94762992894c0410c8a081a364c6c90bd217ac35c8a8b124b17a42f5892492732a3c15f8aa4924b1aac49c46c995861b2404d81dd060a0f04154913b124a28ce5298a73058a2a2a492d129012228cc12a48e78782109a46fc5ed11be17ac2f688e707e2249246fc3f707e6237a470c5eb11c20fdc49748e18bda23828a7d14f14b20b64562514f859e0b34533514d85a22bd28a5c6d70dd924e63548938a293038452951478b8615f48325141847e01043258206a25f17a42f6810b01c10c661bc831891ff17ac2f683ed07d623fa57cc03b03f12b0e2f585e70ee1299656282b714cd29262f485ed22811b26364913b151528ce2f485ed007a0392364ca4914662b0c14f85e90bda0b1453280e102121b22532c6c314c91b2636486c315f12b0e5248a33147717a42f682b9057e0b145548a59008e021c0724a3394920b7c89782a9057e0b1451d9129146529862f585e70ed929262b385690bd6179c2b58559158629cc53082971492108c3b84a6194e62b0c2f485ed228a292c55e913b15ea0b4489f8a60a28b108c8a1c5eb0bda100a8a0c10501c12b0e8978ac322820a6414b85eb2286451449783eb20fe26ba8a2c3f7228717ac2f688ff11c20fb483f88f8a2832b0c520808b0d762b6416a8aab22520b6452d4ac38bd217ac5618ab7059e1ae456c4ac3a2822b0c16791430d7e2b028a1c2d505b22aa472f8a5895870b3c51e82a5158545062f485eb0d7217a42f68a51158a0b34533913f820e038289ec3b9033544ee2f485eb0d7142662f585ed21311a363468610a26317a42f58675226144e62f485eb0cea18fc35e5137876a0e6a89ac0910d7544ce0d085c30361416e2bb905aa263192c35e47b98f9a1ee2897c1dd146a0a6c1508a7114e60ae45458a73056e0acc5298a6d225b192c71951298bd217b4894512b8bd217b415a82c1158a299c894c091224f011c0724b5d96ba2b8456382271531341e1a4834d1a092d765ae8ad504562a525aec22304622a821c1c383045608a45ae4b2f87ee23a21c1cd07046a) (q (ReplayFast.packedGroup 6 0x295a252c609214912862508591094938f637d8e3c9abb358419e8d5ca1eb15742af8398a1af097412a86451b9132462118c90a0ff077483f50bd884e0fec3b64f8788de3e1a851c63103e142763378696a133189c81d865ea12b182c34b50818aba157c1cb4efb8abe157477d83988e03181c3078700a04f409c64b50698c0e183c37f50378c6a0a844d750299b1a33d41168b56a04f301c0bd8b1ea04b0a8c34e5001a0020aaa80fc2571bea0972800c607222d3d7e7d98f5e9fff0a9434e45598ab216e27ddc62d0c5e150a7d9c6090c1e1a5a7d5c63103e53e9604580b881a3034480f4f9d9c6211ea7c8c63503e13e0e1fb89c89ebf18b437f4f4588aa1372794c5e9089a295a77dc1fb00253be620384269d9b3b3412e44c38aba130a775c86f03ba3b36800807a9cef18141054e71943a11ea72fc025084e0e6c088823f008201f227ac4f508563eec2f94e4989b2137422685229c7b3b4c2c28f9c9beb01041054daf8c0e42f26d4c59d0381341e6e88194882b1054794866498631aac8514bf59e5210625f7c5890a1a3a725f5c2ff05f2245a5dbcdaf186214bc6d44b698e76164c8144b31865a0e72597c71b08a637da592c67f0cc92bfe5fa8beb04ea2fba57ec2650c0e07ca57bc6830da12bc605380ad00252ba62c381451f212b9e73486250f652b9622a851a95c72edc2978b6895c315748124adf82d6013a56ecd671ae214bc60d4ad98ab63d1256bc451009d2b5623f84790c52111244fc4fd09f2139444f4ac7829a2af2562c16d22792b060b68071077e066a55ec3c520352ae61ba836d0dba0cba55ac16b00ca0652559c077078a064a557c5890a1a17f2556c1cf039a157c2d385fc9557156c2fe4aa98a2217f42ad855f09ae16d40e44aa58b8a4202551c5cd1ebd2a860af906888d315e42344a9d87d63b32437c3c110dd2a66277911e952b1c446fa45bd8b7a3e920b7c16f03912a461a88d06951f170c81346c98c661b22543c63f1cd12a160458b3094eb00a487a4a6d81220982535c1751ffd299e2bb85bd1f651cde2c1873694c70dac84e453b8b0a14ea530c3bd02da448252ec6a721ae1d4a208c13f0821296e3d781c094b317c427f8817105e1b5252bc5271c91292e525837494ab3a442ce884894a705a40cd8a519d663c3a208c5bd0aee40da206c4110816103463b47fd8dd61ff2527c8451d0528e61f18426946b160c2e88ec6830f061c2b9496786b230a419a8c109173091c0f7480d964a22e44068cc9044a2d024b1c58d08f9256e8608de892b3154c0df41d383a62e7c1478ba691df445c15548738e3221ca475c0730b1a11e245ccb25169a338c1098d2090eb16f487e905a90e705b42b9487182ea0e6a437c1dd060a0972247c0d1091e135a3f3c4490b9a160421581390a661f9c3fd87f31f051cf627e8faa8e6f174429e46c98a72110a343c2fb0a01199639b85930e79140634086d0856f17a42f385ed11d603344b1401d803a0adc24c80e70bd217b451a8a7301d6452200ec5010d0e28e43648499003a17ac2f6842707c6199443788ee8ccb199400e85eb10de3d3c45c486f8bd217ac3548ef88ccb00742f485eb0bce259c77d89628a0328e42b58559033600743328687122e01c443744e98bd2179c274850112c613b44ad450189e214044ac44e98bd2179c43a887309d221c2524c5f71d720702519c5930b3a3baa15bc01d0cca1a1c48b8a39093217a42f682b71492021c8938254856f126400e82b71cee28ca15bc499056d28ee51d8ab715b20b4452d4a4d86ea18b4525c36d0dba1bfa515ca4b14562aec1408a90945709bc5154a4b95962a5413a8ab69473007433286c90782245c343c4991459199624c866514d61a1c53946658d9228e41da84990cc928e624c8b5c945328a451c8281051e2b5a51cca9505122a8a518c9990c3d2876018862f1c7923fe54f8ae705022b3a364c01d0d92255c24c8a7314f223fc137828914e2099c54348ff94e629e41438a3491c301440814499803a17a42f58499143a0f8c47c82b5076a44dc47086b9229d23862f485ed225e038418588e1146238cc72f860503de23fa518c5e90bda001c00480e4943b12645388a39149629f48a18a1d1462294a50eca1d146a09ec53c4a1d803a17a42f68a5314ea44bc0708a1d0616245c11a821d150a397c5364a4b94fa107c8a14a398932451455e913b2299126600e8e63093128be528828d1549126624c9145003a29e453e8a87147228bc1498a35011600bc1328df30c0e0c2c0f74a39803a17ac2f68a39165e23ba51cc01d0bd60fdc4aa4499a28a007451c8e77146229f424c8a8a94871ab44e94a39a28a0074364895711f2098c5258ae70cde0a4c5784a2384c2098c0048a22921b030c063890c8ef71dec5238a39051e293a518c5e90bda44fa517ca79150e0a3c53542b794e6294c15b8a70945b29cc53c828114d51a1e1128a1c8ccb1994539461f8d0e187a515c26d153928a65748acb050a2a72513c62b03dd2896017910e9447181c0f74a1f8116098250cc62b135f00bc0f749998c8a081249cc9391482291c1408a38927324e454a8287153924e6141828d15950b0e01481ee8487090c161477b8ef60a441468ae891ff455c54c8a27045a2b823d9c60b0d351dee54e829315451b262048ac28d0f1a1c51682251541) (ReplayFast.packedGroup 6 0x33b46c083471af90cee19d8d05066a362219dc333067633da66fc7f31d563f4a66ec135236930360fb82dc972b3374679821b19850d16606834519ed2e465c88b9505020a0c5e24b9597222ecc1468cde97230a3c148828517592e365ca8b91171a0a4c66f4b9185122e425cacce5172a0a1c6804c4198962fdc2978c40870f1c441c352298cee098a913c1691bd1476e3f98e0723b537862838de08ef316fc27d85f68bc317842df8778a44b04ac0a8522387da3e62910c40124313aee1f28ebaa43f1c643b14fd3899613242a78fd2a43b035c55485a30b4e135c2b781c8a4370ef4788521982d2073a90bc0170c26126c90ac4610859484e14e8faa98530c9c194800f0c1a082a613cc2718520d54606521187ce05940d087ae9e633cc40d38a52a41f0c0c7999076909315e4424520d8cde395a849c1392125440e0cd8427214b010411f82068b8317042fb43cba2060f2a845c57721152a962bc8aa4956b163455a416f834e05ba33cc6792149308e2938c229e4f057c79347e789ca1f9a33dc4890cf515361fb854ca40b1bac4e2495987ee1aa44ac4da982ca48122a6ce071b521532905ca0b1e1a268a6d4c0c31b513ae67868eb892b320443aace071d561d4c3aa859d12b11c1e31a870694b3195452c4ebf855a428c154454d9d56381c1fb854d1d7d2e461458b9087bb1bac1ee4eb9902217da575d0531d7217da517ca2f15d548263159207806607ca8ffc53923fd4196531912b0e953d1639a834b0e75373e1d2841a8c07180c3764a5d8eaa153c52e482187522082519c4871e89060e02981828b2b15fc0ae83f50e22419451985951b9d48163888dcea4071a0439d520180a204728ffcfc30981060e1d48182a3fb07d41cd51ed878a47b2323c6470e393e960178fa4a3f716348608198a3f30bac08051699c2218dc8b4844291c3026c47051f78e16295a8fac4c1097a121c29051f3890e13628f8c6950e953ff625e84bf0a723ff28f7c52b0a520cba8f6c0771bd53c762f48f1ca0131fcc703859d0b3240228f5c43d0a79228e06688a2a3d339e472e8ed0a3cf1f7c41151e589120992897c2fb225d2bde17d8af6a3c7121c283902aa3c301448b651df83820b6c3de87aca3bb12148edc0c520111ea63d485f28efb13ac3be50358b8640d48995193878a464a8ecc56502d63bf28ebc4530ae547561ed8e44a3a7190c32f51d18ade2b5401a8478a01f157480751cf827214d28d2c69501624692041c3f50105473609a81b0a39736d405e51c9835a12823bec2e70ef911163178444a38f09e463246c9806a1b220fdc1fb009d471626f86a0a38713fc2fc51c1857e32b28dfc5ef0ee13ea629e8fa91da540ce81987d6a37b176c0588695231946ee01981eaa00f3f5480351ab878a46aa072c1190246143c07240398b1a052c01c51b98fa21e7c79e51b78df6396a8dac6e31cb5103e205840f18f146ce2068c9aa363412c3b151858a2a4612790c6fb1e4138f62ec8e3ca35f0fac75d4fed82ba3fb28d6c3f7038146ae0ee91969e5f05941f88f2ea35318bc3168ec68f8705941f887c31e091df622480cd0ef9469e0168152a34b077418382b0a3471a0465146858b9e0f84342918f20473c6439d49b18c161a622e3c4ff09de26c21eec3dd204504ee2e3813aa343145421884baa33f0ed485e519d8832466e7ae81b4917f05740b288bea333045c189501da03a12ea8cbc071060e066c8cac25d04aa05ac838519380da05240c94e8787ce059474351918a2e1a82301c6031069463e2e680a50369382670481c088771bf421d8542a31b121c28584be9d1f0ee4747518b86220774189477d8d561df28c4c0a10369455e204876ea0471a043324feba18e02da24ec49d22ae1cd201cc4371ba2431c86f80388f5f1ebc0df4b698cfe173c05184fd036a1e8c3d387ef109e2da2270c4e12045296e1f580cd05e2296a24fc4851fd6127a8c3c0b10979018621885851c9a018423c51858162048a8c1c8191d3d2aae2e9850915563e9a8c0c5090bf945fe28c86a0a2fb162c2fe517b887628d23bec6d30efa132a8bcc3eb05e23a1a730c53d1cc23b4a8bbc3eb038145d62048772a2e7172c39d8599093945c6417884aa27f38b42b94a9d83422a727f6c1a107d606fa17fc2ff08391fee0518fed15451d463fd88011d561fbc89f87509dc31c6c7704fa585363e927e8c26b1fa145be6e88198a2db05b41df8198a2d711342878ad4a2d305b403b83bf1bd5459e1df901aa2cb1be43798610a2c7026c1544bef9c3a2fbc22051618cf212428afc3030839457630286b69cb7160c72d450d8b121134286847897df18bc15544778a1a11342c4847717dd4566329805117dd096632982589c13382407f515788521b8c51a47fd8a221a8209dc13b0ff9454e312865ca2a3143c6eb4c3189ca0334618514f89ca03340e28fe51861453609184cf023140ee302903aa29336241a98cf6a28b39d410450958c0a42528a1c6430cb9399e12a8e6704b944fe2cc849ea27b0e6c1c987150659404601b9010a2770bd464051398c0e182c32f513786ce44c601981f0a25f1a0c36a447588ea1982591c17b164544ae0198faaa25307741ba4cd999b20dba893c08701b9447e30386090e5d445e096832ca21f190c73450fd840608140258e74a14b025c1344a5788a2)))) (q (q (ReplayFast.packedGroup 6 0x18940f78237061631448178df317ae0b2463146258c0e18c464b827d0526318c8338b76859b0b341698c631c2a31421abcfbb0a863b4c25a85851ff10d461ab8c01194e0d44647435786ae2ffc1a58c0886af0d241ab8c98871f18841c7461984d61a6a1c7c52f1c9638d4377438d822a02ea162c38d071d0af61628c83057a2f8a162c619058a0b5c627461997aa0afc5e94601816a02240e445e1801a002403e40ed81da2dca03cc00d001201e22ddc3d912a516865cf8ba7052609f45c54141824a050218dc6d70635076630c81d88adb0dec300454b82ea487c2db81d083030e9c0c044c7807a430a248c1690336294c23ec10d034e072223cc3f902ea3e4c1de81a7214644f42ae8e33072e1834196446b8fe6381c0d091dc88a3144490e444582d6034c0e4403980e616342eb84311cf2145401c8479028a39340548fc8886f065c8188192886b0d946d941c3891a1372084c00f0022037a072c0e502120f0c4bb410981ca10dc1848073230a070c08480ad088a0f0c1de83c7138e01cc2c685e70ed614643818ad50ade11444e289cb0dd60f7c21a4445878e24b221bc0730612048c28c8109138d10d65768b5b1ae208cc10c8da31a5e190c104415b825606aa072c30900e637a40b3816b02b62bc408c816d244e064c0e1918501ca00240488157084e0aa415681e9088a10d4918909482b701cc0c98de902da059c0e1858d235610dc8cb4109838601cc2c681090bbe2b046f4819302ce056c05691ab02ad056e08480730612070c0ad443783be055a0adc5df1bd205ac0b392270326163456091ab01ca00240ab4109838601cc184810902ce05ac578815b023106f6375903e82b703040b4815b11fa27142bb8fb8821301cc184858d032a04240568033056201cc2c68195021200cc18480ad001237ec154410980e6070c788858d032a0f0c21b860708d6055c0848309230a45ac008800f026a06f43b3856d0d2d042609583090392124468081091ce106f621b86051e220ef41e180730b1a06540e18157001e08242358309230a04d40de80c10242046426f809b093e23f20dec5c300e616348b58195026a3c441de847d0b76068404d812309be17dc4088e07241640240de854b02ca17844cf44918256004418481c91a0209a40848f9d055511f61e1858d120e242c6ea890f090a138c406905b13ee204422384c688d73c441e180730b1a065421b86090c0e0c248c281c322d604d42f786250c4e055c008849108fa168423581210246030404d8421217623f42ddd0350a9216ea34bc5c30d2e28444fa9089140516862c68195025614ac1de85730c821d9c29585ef0bba1fe223ec5eb0eda16ac2d0874a886f3c441e180730b1a06540e18309230a42440f884370c1a113c382847d0c8a0f0c1de860d1b66055c29586430bda288448d893b1baa2a5c208456d8136039221bcf11078601cc18491850b1a06540e1909102ae0044295812b025a15b41de800f041207c48b584368d2f15dc81a88fc886f026c0398309230a16340ca81c321223c442f7865f101a11ec08481c9086e1d9c1de89211baa24ec84b861f834241622b6c1f100e60c248c2858d038645ac1588ebf0cbe19bc23e84910c221a5c2b685670e4e1b843a485b8886b01cc32f895a838701cc5748527061246142c68435015a029c5788e4d156a05ac0a68f11078e0ef44fb81c30a76176491686730e520a7c3e280470c3d1f160b58f11077a0f1c03985270b1a2b5c887810908fe39a45438643124a237c8428af48e530aac3a5872904d1187e87e8295147516ee0d08e7d2265070e2c6807315d210d45788ab5029a02b40538e4d02d63c441e389f7061246140e1449f8b8644cc3cf88130bed10de4a08935126e24f42e59088838705ac78883bd078e2ad40a681350136149c039858d0b7610dc0e18295008e43f410291510b42179c322903b1d8e187c214849e838705ac788839f156a053409a809b00e6163456b80c10212035423c86a10852127c3e28a2123ee070a3e2c99f134e268c2718c4318fa089458d449f9282246c49a8937127a172c27183df093e2a3a0e1c16507e23cbc3e28e8d038516ee2f680d321fa2b7a21bc16b1e220ef41e3852700e616346ea88f7120e07dc21b8a3121f910de56b810901aa1a84485891109c62cfc66382251a3d10d60398ae9061246142c68119245e16ec1e183c7086e3afc0488e4d13ee0ac43378697086a4254734847c93ef38c40f8862b08f910de039858d086e44640a58541213243022ddd22f00e60c24091850f0a32137c08c8ae90a4e46146f48193244e056c2b5816b0296154400980930eda030421383e30eba16e42dd88fd14920684502914f13ed29260d08a48a45f01cc18481190a76176401c922f1bd2489c213816d24631d9c203522f9e020f1c0f88d32a21f2884887880ca3bf06841fb91dea45b01cc2c6847908fa042432f864515bd48ae0398f02a1131214271867f211217da8dac779221b443407f46018f6a1e6c57c86010635428e0cd8197007a009c2a84fd38a56149c0ab4edf8976130476f8f2b8ec61db26c4cae1072d341e2c3814b1a0d360605781229afb0dac8984d019a6600cc85181f1055a181c679c09104d103d607a8b149723002406f4b8d97222e32676c5871e55213e427873899cb19dc132433b8676) (q (ReplayFast.packedGroup 6 0x4544632828918be124c24a838d18d505060108c8a824b09ac31a81ef005e454202dd1ab186e31941448c5f049231b411b8c4d0c7200646348247161e006c00a820d0c3a116c32b88230fbe1a0c6ea4019a35630dc135863700322c3c45c87e48033050463191ab186e00dc135863703e60cc4708820d002a116c02d8c7314c60d8c5fc8c6518c200640bd8289024a317c11b8c4d0076202a0a0d1ab186e09ac70882450fc9016e8d58c3704d6384402d8c4d046e1f9202dc61b235630dc1358e11041a005422d803b02822fe400c817b00b61e1c3e68c650512317c1248e4f18d915b6092856c8283186c8d58c3704d6384410680370c6e07cc00a845b06c23194630828906f6317c1248c6d0c721ee42404015a35630dc33e826b0bc22c3c3f28e4b041a092411b824518da313463186130c7200546348637006e110c0f9852d06620504639861506c23194630873306f61bbc57c87b51069185601b826b0c6e07cc0a084431c3a175c6768bf902f623342318c6b095e45420a0c331006e18dc221852d0d920d8c5fc8c61003205ec09281410ada1e4200ac7e5235630dc725824918da08dc62686390bc22c3c01d824518c60834135801b08c2319400a83310c2a31cc531836317f231840bd81251017016c2b687808c2b0cc423086130e66185432b8bf910460d84405914b18c1005633e91ab186e17843f28e4b048a09246368c65161e1184631801518e60d2c4be4e4ba35630dc33e826b1c9631b450c91509c97178458791ab186e09ac7088c6908c2392c01981eb06ce318c11a89329c97178458791ab186e09ac7088c6908c2006c3f2867d17f2322c8a84e238bae4262645ce1118d21874017903703d631cc198852f1c961f8441c8c650e661bba2f0c5e10fcb317c1448c648bc346ac61b826b005219f41239151010b0444042407b80f609fe00680b4810b178405a401584d6442453186352136413c1068015006e00a48d990d9230a2ad411b824504fe31bc603916b1972409c62d80850c7200ec02d87810f6a1dd457c812506ee388c645427f84fe2fe46348c6d18c63134230921702f600ec3f2878700b546ce106826b16ca373c5c18b7d16022ad411b82450c3a2e045b78b7708c200ec0bd805b0f061f7c8d8c683085945468a88b7916e209f45c151ad986e311c13e8c3ea34346848d5c28f238d468663782751945461658f827f161d22e601488b8a303460461b828d18c9460613d8277187d1ee63dc865690c302940508860a2d732e42308cb0a2ab31b413d8ca0a2a34544637827b19454546149827f18c9443e870910f224a0a1c8a4c27118c944965bc826f16e1443e8708c5f16e609ec63c50e184d602ea86cd0d9051609fc62f50d998de09c46404dcf96e62e0c1398b7085fb0bf46e750478366004c0cf84449b87464c009451d82d2464c1e28dc30336065c28e80630286411a860c1a11d0d427e04d92009dff3db40ce8efea13300dc870509594d616dc7f74fb19f6215ca848c3bd0e320e6a844c54d0f124152834c30b00e204627eac44909da132a3a4c74920b51c9e3938fd49d7f173c1f0909e85cb0b9475f503f8b86028417b8f52a07b04e42994f7d9efa1cea81dc309084d40ce2e491ce9e733ce40be503187b21072804c2df084d3fce2e4813903613f262ec85b89f7710243b84f9d80da06627b6c0c3235911f60b48eb308fa3c3a7a9d10d0bed3d0605090d89e770e7c0cb4f2f8a5e1ce275fc0a102053ac603881989d0f0fac81e4061886616d42d385151cf2468401c812b244a02a40308f24886716d42d38515086602bc25d4e858bb61a547f94e7d899e1ae2738c0c323bd1fe60b487f89c9b18ac8e94d7d8c6a35f271ac3611d8537ee2b9846d0335375630b921491bf1aa446f91ae9ba30fdc77f819d2085370e1e28db380ee37a2606c2eb18191f6e3ed85f49b47383c33780bf04c936867588ea49b3b03a40bf4d9983423a1a6bdc089016d35c64bb8d2fa40a272a128c19504a2065a68fc42b1369255e020915490db2fac4ab82f505f621b2675c6ab1309243e48788f28127024c06f490f92261bac4874ce996e603a45884cc787d60f9447a4c919dba46c2439c5eb10e5309e3758940936318144d849d9a0d23f0a4eac9d913aa1bac4bd4c0982ce47625f1c58b15812f5e5eb8dc31b321afc6cd4bd79b3a36843658da497a7035c88d4ba782ce0cba5cfc1a903912d6e1fc832e967f08a410e8cc4901f309c407914895eb0d546744aed867e0cea56bcad706720d3c6754ad799de0d0c6bd4ab584923bc254bc3d307423a22529c5c91ea5185600c861508c214bc2178a49a3ce195a162c2c521f928ee3f98eab1e76153c3a74a3182da0e5a510c5d3230128462e783e12405280e1f0918e93ef157485149538e423a8220bc3a1082d24ee8198418926f0fac492c1a107b21eba46fc7550f9d1a5e1ec87210d2d1fe62c587c58f8a4862266c58b02ea179c38c83ff14d63e2c90c8e7b0b6217f42b984cd1e811f1685181ca8e93337c40847298d521d52032c16b00ca37a234bc3a71d0918961f787551ed902ce6e88fa8815702ac0598012881f46cc206840f191d0b3664782cd18ee09bc14482870c490b361668c3d051e09d41468625992e318c1338b76859b18945bb827b0526318c64b912517ae0b346484625805e) (ReplayFast.packedGroup 6 0x15f427f838e9fbb05b490d43d587aa3f74392898c9d83170c59ccb391d812fd65fa873a9fbb40cc1ea83d9207a3f726d0c3a71b4140f61f2896ca06716dc535903307b23f72819c3d507d623c2025ce7500950f56796903307aa3f72819c3eb0b6e3ff453588fca0471c943b950078b0e39827fec3e513293dbe2e7871f0b4a1e7c42281b31ede1ce27eec75d19353cb639289ca816f078415482ab0d2602da162c3bf05893c2e28484871fba3e3a77fc34b0692207a775c3b90331395e1ba8745149938fe756876c8dff14a429386fe84af095c10789169c6f19a431687450d31155e2b285570335374e33486b6985f043c18945598aae1562608c1a10e423bfa576c6050c0e1ad256bc4d109a907a60f482ae93bf277c27e84f91125277e448850513bd13462f4856109a216e2548c46112f9259e20d88510ea5203e4078c111522303c1a78c2e8677259c56b833a92cf2bb44b34c11901e2a441a3834b1821005e00b80f700b12ebe096815295c72b8c5d748a38186228a6b1c2fb1e5910be230842e83af008c0eb4d298aee3c2a035c51500d534860b690909a3315ec81e43438b7e0d0a14ec29d1c7d2aa62bd9032944b035c55442a7854e289204bc09722c13326719860b1cad330e2ed9006972b0c147754b559582465a5a6c5d91ff92d2601b916895ef13f457b484b89fa44ba2e2c5c520d9082e2be91c280974214105804b1c6d1fee27d91b48b3317343fd859b0b32408c55147fb8b9a028c25187fb0fde1674425873a968306847a04b398fae3b1483b4b3587ae462241dc16922323dea18ac025205d075e311904d03ad088e019836703d508662eb91ea842f085c10c8dd3046208bc5a04219842e2ce468c82331a51085e10b82230432086c5aa4223842e2d241108d62842f085c10f821d1699083e111820f172a085c10f8ce2844720ec18a82230456348241dccc3198208c4664420f841e085441d41cb8bda16e42b281ca83db07b40f5860715b51b1e53690928d872cd484d86c30d8e32e284dcc810d7e31fa849c1cd03520982839c175227941c68388c5d05723132838c2bf056631c237bc6090ded41861f68952a06f0bdc80cc3d708313fa60ab801302d620fa7dbc0cd22ed3ac61e28eb09eef0ef40b68587203137fe0ee8dfe9e8f175c8ff4f2d814203fa78acec706d614f2789c36106c6150a785c1391f6d3bce1e39018838306840e04eaf800232024a4c57f12923abc8734deb80e637aa07ec81d0f1e03f276cc7111fc1102e409879f20e6102c66d4e95874e41ca69ec139030134e677a881299ef05740d0906099b7170c7964cd587fa3e4a57acd531a7a0a0466d45a19a9a34e41408cd48a9705a478844658caa119227ac73714c628d21acc3ff0a950d1606391f8868715dc27a434186820d6419c83430689074e0e985a092cf0cec4b38af515ad259e19d834b15ad0bfe1d782fe86830d644b38337068233da73fd1a12359393e2d785ab0ae501ae057806b0245392e88685f29c1317647634ddf9c523b2a6eacde90b1a3dda6e8d1551701322e0758b009723055c0038b909633053478a4b13a18a07c257ccc0102f62c5252ec25520e20972524c20b1c01239e18588e68d4b057c3524949874e3aea3a4c4ef0d4e1d22492c2f10f51233642c87f709c118e627e8638887310e4308483b8422358a393c0a312911bce37987268c0740cc81e86210c0520e600481f29047446c89690948ef3028c3bc8ddf035d20861de902c9017030c7dc47e59d561fcc35384f314b91f8e2ce8aa28f9b0f9c0b289248f7345fc756858b0a323d1c0398425033647440c947a99e261d4a3c8c02d1db2054a0a0c3ef02811e1e0ae8dd08ddf160477946cb8cd2457480146c9a1be426a32bc3a71d2918e60d0831981860c6231bc13f0b79186e29590b0886b1b7421a461598b208ac61a45e182be2082278cb1314ca3142257cc871e16323a24ac60d0e360cb41cb443f804e3fa21c7c5c303421ea21c6ce7f1e0d0c6e00d8dd486330bcc0518e08862b34a41138d1884e72cfc59d4183806a10fa0a0c1a10af6424a092c57f154102e62bf808582be060a02dd15b0406001c8434021a21242640f540198afe014c17584f1018e04043c4878d0fe6205c87640018cfa46ac00091ac800705ec58c400180060004139827d0cfa09ac8a88c9d18f238441248ca100321b2c64f4019822a12bc05d40158b0e3b1a001c61d000209cc13e91ab0cfa09ac8d6915118f200bc001820d048e092411b8b151942314c00d84610c720b245ec8087020e02e42498a491ba9000e33e91ab235a4544017800104fa09cc63c826b03d6286481b8ca100063004653833104d600540108681071d000e13e827318f240dc653826b005e286465081eb06620d9c1b08c8f1912000c00ac45b08c2021458a40038dae09f41398c790c3a09ac0018b1502221a0418a86ed084620d464d879b0631000e30e801b23621f8441c86810dd900068d5867d04d630dc00a845b003231a40008c6322a23194017828918be09140a081eb06ce2fe2000c67d235630dc00a845b003231a430e805b024a31cc135915118ca00bc50c828906961ccc0f781eb18da317c302814117f20d8463086d70dda20d441d87b50f361f8c0018c4d071a10b4000801b06362c3c1bb81da871b19f400c8c6904d6))) (q (q (ReplayFast.packedGroup 6 0x167475f501389f219fc7e9c2c105b21b427c2c3e11f092fce0638bf2909f1e9c371884e9f930fe41da84268d0f28448b886869e872984410813500a206bc7a181029f33326c2118c7895d714145754335825a0cd25a4c5c320ed0bde05082f7233918ce1dc8b4906ea18cc525482787fe1c64712816903a220ac2d8806d0292405c439461385e20fb43548f9920c20be43a986d30da21c3438787230c26209a6e1c1691cf6370a79bc0cd20250bf61f281f7074a0bf43e787d70f823b1479b85f49d930eac7644cdf8d5a13bc66f4f7987ee17927b0c0a91ec13d067a08f718b3a28427a2cf7910210be617c90189dcb02840d741b581420f6c0da472987ee1ca2312c6a905e21892418c58b104220c40138a609d4f3aa41d38f70979b0f0c7984a3b94762f3467f829317252f361478291178528ee5e68d0f051a367a42bc2b1055246a484e47eb901a246a39ac3f91ef5127624e87691399172e390871102ca0fd4753885510ae211477287350e763d1483a449d9aca1a8426f91910b9612744dc45cb8d4214444e0449d8d4e1c842e5867f090a28ec3f58843093935963b589ca9abb1aa43558a0c9a9b052c7f444d18b1605a40ca4093809215842dc84d1012533f65cd82a9122d085610a8d24998342fc2438ce08fb715fc3ed4c17801643ba2d0c5a1198209d460b4cc1998233f236cc6d90e3934fe1e3901a9a2b456c53281189a270a9c1e0898699c3001c00680bc998316841378ce0982f35341368d6897572eac5dccbb9177b09d41408c5e977330e41378c36975730fc5d4cc6504da31e256dcadb17522eac1448bbc97530a4c1438d6495b735845dc828b1b0d2b2e0458fc895772b6c0f74ab7997e33041378cc4948f291c68a826d1a35291e14082751a25290676d8356871b06840ae838d1fe50d2669f8349179209c46aa4349850e09bc5d4433386920ccc60c43499aba0cce1998349066e357a199cc1b0666305a51eca3d1596290413d8ab6947b291c55d82871479291e138826f148d002e008800b01793f2601280bc95e7149c7e44a5f94de2bcc1688a5e9663183438d8b30830f06347e98186a1cf003c0038156992f000464b4f839f0623ea86cc58720bd434689e839b025a2b82250c4f708561282862c00118de43146404c6f800231ba862c26d188d42c650f8b8c8c03009418a8600a13709845369093812a072282fc5d91e7e1b24704504f8bb2150a41cc26304c2181c41c4f7d8d923b1a7b6c0df2186122c7be4ddb8cd2376a72ec3f312d9395600581311ca939067038f6c9b733a944614daf8022002c05a4c2580123092690cf9504c932d631a904e992b383c13182611b5e025464a4cb1805207aa64ac5270b71323665c8cb108ba32d20b8c60502e132261b49108895f191473784ae98a30fec6904615991218546284c89991232541088c449913085410f8c3c89e3323c58a823519410ea602983a909e1321e0cb8167157130ee354894297ff141482f8db897fb14148868db897ef1afc5c044af82da37a433044778e3205d41cd8435a12a44b40e74351829a064a03cc03d01c2037c0d48f9300f10cfe1658c66867b2bb471786b915da11da19cc165229d0cae19a833917ee0d44005832a86730cd488b84350c1244c477441f1866a07c47748e5d069907c60f88335867a0cd46448bfd068e0d2c61d8d7d19190cd619a833906660cdc6538c3f1afa300219ecc8f190e12bc19e833f17fe35f464c4bfd990e32241a48bfc97ef0d447c8834c86a71834720434d86a6323c61f834d18010d4e5fb8c3d06a62ffa5fbc34706922fda774cee921260d541a58c3ca12732641a38c4a9b27176c8f841f183e20d44709800b0c3907c601991170c1207c2615c30512590d3e6c18cf921260d3c1a68d931cba30aa849cd8319f20cd46bf5091a17605d40e79073092a38ca48fc91f07e624ba82dc067032540fe34a85db23e940e62eb9038972304245c844a389fa19fc251411b8b6a169c057850b01ae12ec015811a9fb30f1c87c81929e5f170c59a9037207e067c7974f9f9da239e437181351bc53cbe0608f9e81fb03f482d4dbb9e5e36ea7e2cfc516351fc605187a50fe23f64551506d8b9e13f4051867f09462a8a209d19b0825415e1e98976a07b271c6df89c4a06705545d7836e9f5b434463c4dcfa1b2373a498cfad126139b66da8e6c9f5b0ebc1d288bc9f3b0f147ce4de38b9e3eb2585cde3154918761b18f90803f187400f842c8123024406f40f181e22c6c5ee80ef18f903c607880f301f62c2a078cb1101e22f52498c8b312620e9c490447f8c620a8c45c84ad05463864708824908fd1ece30287b2897f176c25f4fe786461b827e6c5d71e392abe2ea8aae83af117c0eb4f7d8bb612ea251c59b0b3a3df42514a0f941e15dc2bd88d89edf203c88b833a9e5b160c82b4e91a05e001c8614cdb800e3f9a39cc5771d211cae0fe839a8be3056466d43d580123f32092c3d5135a25dc79681250ed2271a092c3df0b6e17c446181371d4a204c40a879f0f2e2a3c09288fd14d626522f8c72b0e4a16dc2d28cd5206617c2208c8fd082227122f8c3df0b9e1c7c39c873b0dc634bc33f88fd0b0e26e40d08f6f1da2204c2f889b4a0670f7c42687a511fa104454789c5026a401a09dc57b02750b16162839c8c5318a43138ec6871f) (ReplayFast.packedGroup 6 0x1f421f3cc751dce11dc0d08e811d120f9c09a839f20362faa23bc8ed1226241c7b88a030fa10b8e1718cc7132a271c30f88fc8687068417883e685fb13ec051887485c7271c171917508ee3ff439285770b9217d440e878f0fb2204c6f2879f00d605a4178893b08360e7c4ca888905fa141449681dd099e26e40518dc50182031c4e084ed0a5204d489491ed0dc60d0c4da4529a1162a94371875f136a33642c685291f1113b66e681d11572067c8e644cf8b92176c34a874b0dc6207c09a81ad15723d4c29581a7018e3c744e0447780d615dc2e485f5103a1f644ca8ebb074a0e7c496854b234a2af423b89b485c7271c7fe8c750aee172449d82e312a1120e84d8c6488ef04d481089b888730bbc1718876881f05247ce42418e0606f2035c8c30a5a04e4035815520ae30020c0c889136a27041778fd51eb613b2035c06b030209021e8cead120d06061ec818107a21e74205ce071fda23f21e8c1390b9206cc1e7c1a111f906060358765139606041ec81d7827230020c0c52d1796075c1ec818100d605d41ff8719079e0e7c1cb8baf001200d4013888907a205d41ff9095039e133c06f43d187a214344da80550a062c6a1e8c0df138213cc5f943cf87b20f3c1db8c8e879f04e4444830320621f4c3cb817d00a624b20ebc3d9030201ac1ff871902ea04e42f585c908a229ac7c590951bf2073c0cf85b10b6a16dc35d8e2d1ef606cc2b987a10f3e17ec3ff87d11a3210a41e784bb03ae30145b284971371075e1ff8f7b212a0f64019802702460b7c818839f075e21c423b81fd1ba62de48c081d6879f02b40578e6d180106060c088c2873b13ac79b42538f3e2114241418180d606041ec82418eca272a0c0c1811329043e2848f8e80d701ac46188fd0816271a035c4091be201ac08788d923160ffc38c83cf061a079c7bd410f80d61024129831304a601ac2048df120460904717912d01ae043c4e3892d138213bc62b436987fe11da129c8d900d610246f8902302ea0ffc38c82410bd614b41db8871072e38948a0864b06420c7c717825314d639ec2d88dcb01be2a1c267847b0872036a129c4091be2408c717913502ea1c641ff83b7072e0c84438864b00d60c1c0838a6b1d6a067c2da85b708121dcc2e4852d06d2374c72b8dc71dae04d41ce83d70eee094a1cec96512c240844ae436983a61d2c4b288b70dc634a2035c4091be2408c0ba83ff0e3214b403588d9081e0da4896839d06b621c21b4d02302ea0ffc38c8dcd03a2169c2db81a90ee61bcc1e8835b06d20e743a5864b0cd218c430843d18de605d41ff871910e20e5c3258e05040e1d2c00386690c6208021e7c17503c60edc1cb8e25063e0f3c0678012879f05d4415406b881237c4811817507fe1c6412085eb0a5a0f3c0358a6b039e1aec2d88773150e41dc1e882a90d2a28746bd8025215e11ea1e8c40912a221b41eb8c7880d70f3c2048df1204605d41ff87190bd614b471780cf226a035c069912d073a21c41e8831f20ee004c53585b1141e2a1c03586ca9d27203467e4e2fa17237c21e7cdf107fe29ac0cf840f20ae0f3c3cf8252950f163c89f4a0f95e20aa2498c5c91e0e3a4c68c4241848223662969057118625dc81e82f107563cca1e7c5c914a606cc09c88ba84a714b4409903c8483102474a83cf081237c41ff817504821984189909d01ae433476b424184a6090443841d7987e2de464f8b151946327424d81d6879f102446c893120460f3a498c8d9150e38bc31583cf02ea1aec83b43cf88120f3c49882f118ed236646c81dd12a20f5c50748718e320ffc43848d98812236474ad0231be326544618e95138d283e1788c7891b323641ff840f876e103a46ccdf1226a102483b877311b21a545074e1b980232742978ca69be342e46f886af0c7e102470d81cd035209a483b91531bb2283a6f8c63f0d6e37c43349076a1730ffc0ba81cea0471c641ff9022a13b18fc86e8e2ea127071c7145023a0461d8a46cc95107ae23645cd4a0f932a230c4e38949929226e246cc09b21261e7c409852d141e17242fa88d90302269a849c1af0272230a83fc5651b6941de86282ab12a131d61eb8950981b313c63f822116211aee35d9135212526fe0638c0c809b05a42f5804d073509661bd8c74809b01347f783590b5e39d4719404d87fe05a4325912d040e074402685b110e507d606384f305ba040436981f500a209623d7c5a703910f9e1f381650f5d26ce09f90b88b8f171c4d985c709d626fa83ac3e507b23dc48dc8bf4830304e42bd81810f2e1f4c7b84fe587b23d427b8c2f107ca10623e6c2f10f993a560af8e94881705740d08f4f08163a925fac2f10cfe2fd27a8c8450fda19fc592852f22e5036e82280db002513b602a84ed02013bee0638fd48d632b042ad9167077e01c40b68eb32326050c7bd8efb00260e44027c0d3009d132639283ff1fde1bcc35886af03a21a2c8b28f508907173c7b88b3481ff1aac27980c70da2132407f867d090524de1788936986330c47f28cf6a0c30ffc0ba87190bd6144c5359095039e16c471685fb0ae540660ee907f21c60aaa4b4c68312d1405e2f7876c9d7f052482d4e9b8c1219725aac1dd16a91ee607287b89c93381c1fb90a6875b0eb474d47fb81461fea28fce490a3d166633f84fd0b31280e422879f1406)) (q (ReplayFast.packedGroup 6 0x28c2518b6887df0fa47fd43a58f9e1f44755879f07490f1635688cd22450ede29391a91c550e7680685f685fb13e42fb881305f31e7c3f6884505bb2c94371867f0e7645cc79e8429108d04364b681f712310326714869881231ebc2fe404b892e0bf44bb810d0122125c17883ef0a9a1f3c20d839f03423a1c3d8885d0f5a1ef4061804b081206ec20180c9152a1aa4911899505ba1c2c0b691fc81ef41bc4d4409191fa03dc24b83ed08d203242c5810d01ce012c20483b71d1e2b1409a814902860be417789cb0baa17f43548091062624b423a8c8318fe1ae432a8aaf136902460b4809107390ede0648469092e0fb42c5810d01ce012c2e48409080248848ab8f93217617540cf85fd05e20bdc63d8091062503fe1f48994812305a41e2809081ef1cc420640c9918603fc20687310662043424b84690b9204e42bd899507da0be417782e9125a1aa407b83b70f421d4c91187ff019103de20680ff092e043409c82e9125a0bbc234873107da0be44ca86a9076e1d4c20b80f6876f07741db857b0b9214b442a88591bca1e343de882f1552346418e81f50dc610a418f89c1225240cc8d380271d0a143468f89b885d30ebc0298f3905d10be64a882f91eba40da07fc331092e03fc461410d821a125c17e8976881b012c8ab414182aa3002086c10d111211a424b804b090606ec1f781410b161024178876f0baa17f428886b90d52162c6568c83080a045c5624141892e120c0dd8c7500961024461840302820e7c1d7892d060e1032241c469092e012c241858b081223f422883ed0d523cc435c8cad07721002241c469092e012c21c88c311fa17542288df913821ae44da86ad09d61f9c65b85171371103e7ac8940821b103c44484970096102408684830806326a086c4690b16125c08689951d1e132609a81c0821b125c025840906ee0fa491084690b161324228849700961ae417884190fa21e7c2768f3d026a13447b4810d0216198463f8c7d0d8a320a276c2f10d521ea2264c3c500e2402a207c8c30272070424b40ff8d2e03fa087c695021d024620781dd0a3a402c06d869500c6430c04882ae892f012c4e6447788ee27fa18ec31d06dd120e1f788fc88ef10ac4f7446980963eea1c3c07122d9049e0528139024d0e161488b78824f2c2c0d740ff8bc615ec292865702be03fc1d3871107d224c43c987950f2e201c31087c11d5637941c38127070911961eb85ba886b1c446de44178b3a3c7a20ac0b11d09104e54a88511ee110460138a5c824f18f409343b382d601740cd439d80c60e7207bc13903820f4c35483ed0af6172491187530aa61c3c386859d0e46180c4008805105e1f643bf87a70c2605fc07b8ff2874b3cf4754439d973e004a1c0c5d31e150bde63a82f712a10bf609f82fc863b3d2c1b642fd87a60702093c6d70af6178c2e485250c061bb439188350eae1e6c333831d024e167a17ccc751dca2542171c9bd154a26da0dfc517230d06761f785490a8e06fc0ce922283830bc41f6806b2372106209ec8030a6903fe2bd8d3c81931c3c38687230c0501ae35483ed1249012e035804b20ae032429687650e0634bc65340c98192271c03583d30a5a1042064c06b07a6271c6df8813103a1e7c3ec8a53033e29ac7fe8417132901ae4bb804b81921d9407f806b009610e41dc80c9027a2a7447e413d87fe1fe207fc06b00960ee4064858b02da22247738be3137224b40cb819b1e2204d402889b50197195423440c9827a03fc064804b00d605b42e4852d138e40f44dc8813103a13ec3cf87d90f1e032c4a889c709f6028c0b68dc501823ed406388fd0992270209ec43901fe03242e4852d138e40f44dc89cb05fa204c3bc80a30b3616743f688451b7503fe06489c71b7e205c417881d0f1e1f644098de50f3e20443f98e070aee45d4392804b0de6176c035816d0b92102428283030196254434a874b0dc61be42de8531026a10a407f90c111f903fe073816d07721c6443883ff2046192c1cb86a320960d8c36989c11f020aac32980ff214a47ec29040cb966a3cbc1e740c991120be4171852d138e40f44dc8811102a207470387e90fb215dc035804b03420ee40b68377066205e42e484f907d63edc8d781c1208615144e080cb019205841c08135027a37ac3ba89b50f9210ac23283b28703408453389b508521634039850f10a50be68ba852d05c6068481e8811103a381c3ec8fb707d6270417c91bd12a10b8e035804b11fa05b41dc83ff10e21ac421a404b85c61d9421c804a86e714242898a09073a27b218bc58b08ed012e4ca848305c6012c18b82f12422244c4338f710fa21e7c836890700d6162c51080e11216031c5ec431780d6162c77384770b9214b417892111226241c47183e51ee207dc5fa90750cfe0e943e787d10b3a04d47f2841508261f0424b86e30702327418b901106e5120e241806b05c63ff444489cb05e210643e8879f0f9e1fcc2c5906d099f26e42e98ead144217f44da89c109be1124063870889070b8c228806b1dce0bc44e58ffd08321f442e489b9138241d42728f5088ef0f145aa443987b2272a1f3c6930d19012e4ca82e300d6172402542538d061a044fe404b9ffa31d42c585eb04a605a42418c9b14ee1d843af8ca500960b2c629425398ea0f9c21c921111da244c4338f7104a6) (ReplayFast.packedGroup 6 0x271405989cb03ea05d402681470e3237dc223819d2322133483083d91112230c17b89c1018e1aac27984cb03023e7c3fa42f7918601346fb85d10b063ca422a89b50a0601547e241f581660bdc48981a1033a01340fa88a91d0e1eb43fb83730d4107d60d080b3009a10e40fa42f787b223f454e8889009a067447e8ee7126e057446142e98cfe0f642e786d105f220b20cec0b3087226e405989cb0b9a100c0ce8175009a174405984090ede1c646fb888907fe05d46fc90951c5a073a0cec04d0166067448989fd03420fac31c88a903eb296c3fe8a08833b01340ce890703422a7452d889b0ffa27ca0cec04d11fa0fac0bec2f10b9e2fd420c859d0fa21e7c42281b319ba2c920a3d1570167012c05989c4821f0eac09b915f0fa21f4c3cf8797035e05f404d805513de144c7ab40b3816601343b289cc816702cc0a3810f07da11941e98c750d2a0674790871f11fa07063c388c2833b013424988f3117606847b987ad1c0e1ec441787cf10ba4714309410f809a051c8c882f102ea02cc1f6810f18ea1a5482b86fb236e3c848bd8889118604d438f8f6b0d520ba43a98967165e24b442c839f138207743c687bd105e07d2087c04d028e464417880b300d613248db406b87da01342ea81c1083a11d403587cf0b3a164c3f2919d05ee103404d810e828f013405983c507da0c642328c7508d246dc0a3814f026a1aa402683cf11fa26e4461815d033a237c3aa85cd18620ebc3c9879d138224b40bf81b10a220344183909e88d302cc1e2905708cb01340e08625026a22bc8db813711e50c661e28889009a160c2ea85fd07da137c1e788fd063226e21e2c465009a0f148db80b320ae1aa43a6804d0baa070420e8a2508cf1ae46524465809a0f148db80b305e2415c23a806b0f9e1f44755879f0b3a488c55185530a8e233c41b897e878b119409a804d0b0617541f681c1111228944e090570df628d46fc86fb137226d41e2871f1d7a18bc790446581660bc409a8175009a160c29385e7038231d4232853b1dc2415c379868b1ed63c82232c04d026a070482b86fb146a26e44da88c30852028c27e80551fb61e2c885441d90c604dc43e440d91a604dc4c240b3809a119c0598ee7083902ce7808467009a10342ea8409016610762348f0108ce1194026840d09061072233c04d081a120c780816d0b060fb423383d311e63cec46f4467809a103424187370852160c24b8ee71cf2128c17883ed08321f3c3e987d51d561fa44178a9d12061aa491185030da6151c2a7866323c2119a24bc04d081a120c78085d508120bc424b80b30947189443340b38b062f8c6fc80b30791125e1f684190fa21e7c312806b0fc6241a241cf010b06175420484d10bfa3c5c82b82f118f20efc8cc44698eca22aa232c04d07a61d944c7441d8eca2a7448a440f8eca2452206c04d1e021d9409a9057081707044e642ef85de27341f684190fa21e7c0d780a313710f963568efa874317a438d91d685ff25fc54b899e85fb31e48658bd885670acc62942c58576314a105c8db074e26a20ccc59b10350136204804d0ee1033e4408867152e21f203bc91513562a5c4c7404d809627140678409041601341e782ff20ae271c2e1846911f90136293858710e61c640b685eb20460ffc324804d0ee6176403b840d0d6e134c22a8dcd1056384c0a58ed280ef05b41628396809b1c640b683ff0a4e161c439814d0772066402680771c5a209a105c0cf009627141d0820b05fa271a1d0cffd009627140678587081245d47809057138e170c59c83e5081621f41d08880881705a46e043e59ffa415c2e18b39026a052c0a28169132a22247b887d11d661e7c82343a18b860e8490788888417103c2e1820b07a60f9420588f687cb0f4c2e18a970742483c75d82f107ca219c3eb893b1d8a15f42fb890309f200e4483420b8b8623cc4b7869115d6381c43e88110bee082c27c897d007225fa207c98912222a5c4d342ff8096271406784091e021dca17ec5c3009627140a68f010b0e0bf41ec8465122626a41f581a105e22bac40c8d991152103c1cf830705fd0bf62e18f0105fa102e0d0846885ff3ac40ee807123290bf62e18587122623dc17e83e505e23b04483893b10ce00e42be8902819f033c4e388c31d4a102c40840cf88121dc417f88c3138e102402589c5019e0bc4752881d0fb210744ca817520460ffc53581cf0eb61dcc0cf80c10df63a9440e878f10261e7c2e18889166a37144a88d93137110761bb83a71ffa106a067c0cf05ff271c17f88c287af13bc46942ff9d4a20743ec90571d9225da067c4090ee2012c4e291750e4a120c4e38409132a408c35180cf07ae3c8446189510cfa1a5475282f11372205c27c8980819f0ffc0ba87190de61c9402589c511863a941788813103a1e7c3ec82ff083a24b41cf8871072e38940fe831f019e1a2c79040cf8df6254487d8497019e035c79280130d6e413c0f186690062074a24bc6fb03a220ac0cf814f231e413c21e89b88907271c24b87250096271424183d71e42230c4a886951291120e1bb8ffd0905125e1bb8ffd0872120e6d088c288eb0fb474f40e181c2030c5ec42fd8b860bf2234c3eb23050fa61d38e88821304246e642cb859632921d2c3e9074a106220bc6ad137d10367398670873b138c1ce90a88807))))) (q (q (q (ReplayFast.packedGroup 6 0x596034809d075e012c4bd80f7826e0fdc2f290a70b261ec442e8ea081eb420c647409d813a271a066d13d092a081a04ec3ef0139027e1fa8da8813b1dbc04f88c300d203344e2809d01ea03dc09ec58b10420144530813511523b9c3dc8be313fa27b4065894081ef25dc4048579136a1ee444440f594c204d44e285c901e902764e2809d0e062714653898d0342294c8558f0d0f3902760d0809d1efe25ba066c069093a0334454858b01ee208402886a109be4222066c069093a22240668a61026a173c07ac1a101ea06ca066c6a1093a304439085cf034222040b283f51dee215442d88451d1a1cec0e2867f019a226c28488a081c3027446d409f931e1dbc46e80e1013e1c0c4e283e9142e22ac77387b9138a06f40c184771b2d038603480e1142e173c0d240e18b16288407381bb01c103d62a6879c813b1bac5298f1907a501a604e83ed0ed6262404e83ed0ed624441e2809d07da1dac4b28069026e10141dd83f9084a42ec07a88a517a61ae409e86a91ade0bb4495413d8d7224fc50382ed0d5635ba034c3a3142a04dc0bc8c8f079a108421290bb01ea221c09e86a91ef636440568069229a1ae207ac179180231e40a8802d004e03d45bc4199826e300209ec3f3132502761e2876f0eda0274479809d122604dc04e85cf027a173c04e849d10ce066420183d083331274433813702f20664481413d938a243c2bd813d1229027604e8976827727140aa81d6813b272c09d809c83471c844e6413b9d5a068c390813b138a127444485991371068e2e781a3034b100c4ff41a382f2027c4e281550481027e24e88aa813b068c390809d027627142e885cf02f20fe475b90bb033e3cb4427881a813b1c8409d89c5093a160c444809d133a027c17481f4813b02744da41a3826e05e44f7858114aa271424e88ab033301540cc409f8892027a04ec71102be178c09b85810dde3c9c3c987950efe165c0d181a51d561e7c6f185551fc202740d74199962a10fc600409f8a0604dc353809f0aa61bbc3c987950fe61e7c0cc84c4813f1c84784874f0b363bd442a409d8c76112c37286e9013e0272205c57b14a90f161e283ef138d10161fc8427060a42421f7c76b07db012c4d643eb8b0e05b48038ed30e2a1b741cb43e98dd6285a1f2c6eb07a7173c74143c5878a0f4c3b643d98b0e428a1e9c8c30ede20c447e43c5938e1dbc4618995139a0f144c68e5d0b9e1c8480a885510b221143fb873b0b1619fc4bf8ee71d5a288443e897d07ca26121e2c58b07e6272c2e783c5202a271442a86eb149d0f1624e888905e61aa454a88590fee20bc39e84ce875f012c4ed43ab809623221d3c71b0e550e961df8f1686e7056c2dc434382860c7c7d1433984d609b41388c3f20a22de219bc0bb0bae308a18cd04905610c562938a5715ca15ca183c6290cbd0bc600482f086073b5470e42ff8e42284217cc5c90b9a27d217bcaed07010bc6245901c85df185c21740cf866e033a16ec4e708d50b361e18ebe803f126c00f4251820a0c52105c6270dfd06762e48d18828f16346fd410f87822e5207fc56b181103be13582cc819f08742b640b38b9e2d02051d07919d203bc64540778ba2160c15882ab01163faa035c16d1dd5013679f84f48097012c4e2819d019e013482b8f010145013620480b3019e100403b806b05ee3ff4026858301460bc4105816924421a841778c7b185e04d412840a380d6067403b80b3009a043c82b89951372230c37d91b701fe028c27e8303074e28d409a841b08523f6c3e8410f80d6067403b80b3009a0bdc07f8303028e1bec8db8a35026a10a41d2810e828f01ac03b804d0ba2160c05984091336051c4dc406b833a02cc2048ffd019e10040358f0120ae326a035c0cf033a0bc40598ffd00d631d482b89951186273434a82dc80d7033c026819d00d646dc09a840a85d328844d142dd9d4e1c7c790410f93fe237405184fd074e3f6c3e8841a80d701dc073819d05e201ac087420b85e248442098914819f033c0cec9cb0b9e10e403b8403033a26e20fac5cf0806267a0cec439092601dc026858301663ff417884190f9e1fcc267417d8dfa45ea03bc0771111033e3b2804c80ef033c02680770eca46442e88a251bf202cc4ca80b301fe26e44e089b51ff6273207fc0ff1399033e03b8889009a17448c88a251bf21a8426f80cf08723dc43e787d10fe605f44fe8a0913da1aac270417d8b9e01342c1879f0fda211416e89b8819f01342c180b31352267c4d182f10d560ba203bc04d016610240be819d1e02033c77387fd03ea1d9403b86b9080a0fac1058cad07a633aa0cec04d016605f40ce82f70eca1a443d8885d211e06848bc8a95074e237217bc0b31329067647b88af074e3aec3e78eab152a103a0bec19d016605f417b88810f9a22a217bc0b307d606840268ee70ffa082c1ec89a913fa0ce4504420b809a1ff40d080b30686296c4d1417d833a02cc02688671226331c77383d902fa241a0cec8fd016606840ce83d9041622fc8bc419d833a0bdc847893685ef02cc45e8aa7126d033e05980ce80ef3c0402685d10166219c47b87fd1bf2242c3b2890307de01da0fac0b305fe241a0cec0b31352244c1f488da8303053c10c410f809a2374087898e828f028c27e85cd22be1f443eb879f0fe23fd40d740b38096) (q (ReplayFast.packedGroup 6 0x3ec20fac1f504b908c60178037098108be1188b59045e3612118c23304622d421d7c2851b3d0a9661f828519450a5e14b90668177045415280ba875714141d542a38c620a8c45c43ab89f213fc44843a38c5e3fe21c2c37d09010cd654c89e509ee27c2188c4f711310be635486ab140d0ba63378679017e09a216ec2dd12d227e216ec6810cfe257a10ccb6516fa14bc5c341b7946a12b4350419994c22e9c89041658c12183c34c40f78cee1cba04ec58b02d2065a026c04d027601a64c4804b0ed625ea026c069013a04ec0268165036e06640bc81550bb209ac07b87410e8a0864520802d096a12ac91285591c1108660db806904d6013404e813b02ca066407b912b02f20f540a040f7827602740bc81550bb20f54034826b01ee3b6c016922504322bf4148c001194508661358a29218a47946728af28333012c4eb826b084a0c2c8dd81990482081e3a28ee8833309ac185842502f2336c76d83351ec105960bc826b0baa1dac0cc815507aa059410380f723223b6a103c17902aa081c08a86a0840f05e40aa804b040e08645e2868313a108660bc8155040e012c05289d0840f145c5a6413d850630fa07bc26b1b9e2e346729064809b01a4135809d027601340cc817907aa3f5c09e8b78809b04dc0bc804b0ed601340aa821918360bec447404d826e05e4135804d01ee081c0b28219171909066518385187d05962c185270baa179c3a08745235228d4796812b0f7e059210cc76b04d60c42103ce5b0e8a086203dc02500f507d60128ecc82770274034813b0ed906de0cc809c8283387c5cd413b82f205040db849d027506de0bc813b04d605e40db83d51fae01342c185d104d630fc5bc82912302328c33791a90d3106de135804d0b0617442f38e5b1cc21c0436d8fc3184605ae13181d28283012c4bd8179026e05040bc826b0ba2160c02683ed093a07d434e80bb171a10940db8179026e09ac026869d093a02ec10c83d502d6074a0fac179026e0fb424e826b009a1a840fa83d51fae0904135804d0b06174451a90cf040d09060bc826b07aa3f5c3808fc31e8e383c0e94219981e30b41488b6a840f0cec2568425171907d62c18737095a303c6168219050a0a4413c8c1b16d637cc60a41d7996207ac0198192834b0fe4213418396ba39620b5c70104c904f605088a481c3161c881409d813a271a04fc5871e7e1b2400a409d939a01a40b5876b034a03840d0809d013e2634390868512fd027e04e8ee7131a1c84508884d0f4a02cc43e409d8342027404f89c505f204fc0c180e70f72075c4fe813d13da02944d484f708562a941fa87110ea1075e09f83dd101221342bc87a51c8a27820c1c9c50e0609ac05d869d030622a40eb81bd8d0627f20c1c26b01761a04375888317a1027e04e826b093a02ec34e809f0306227405286831789060e0d085cf0d02172c3908a11109a1e944408a61026a475444d409f81422de204ecee7030622a42c585d30bfa137c51080a1013e0bec04e8f431349060e77381a10b9e1c843408a110b9621343d280b311023d3453040e1917603840de89c502aa1c0c0c141bd81c209ac24e80bb0d3a06d40eb886281c306840de80e1138906f62c1849d0ba617f451084df10c6027446941b7a19e0cea0d2c76b118625dc0db81a5139609ac34e89c50dd61a043818da6836f06942c585d31dce28842fe84df037a26343908a11108606dc0b4900512e506f62c585d30bfa137c5108ead138a272c40483e50af2210c48189e702d240120d2c26b009a12740d280bb0d3a06f40fa886912121a0c0eb41f58d02219c0ebc0a1178906f61358b8d03a6108c36341b7836e21920d2c9cb093a1a8426f858b1442069443381b78e421a1c353890a834b1c8450888430b16288435084df093a05a480288850d42137c0d2418384d61a7409f8183186606d6340868311a1060e37588da82d72734034816b0ede175402581b5037a0be44e283ab0b16060c6fc897b139e27442fe813f0d0613dc2e28511090a274a0c1c04b12f6060c0d0804b027e06dc3ce87a30f1a1fbc417888f13a20bec34184a105ba212c27e910b139e45644e941bd8baa012c0de87fd1bf227444e789d30d06173405284f7090a21046f741b58ede012c0da804b075625ec2ea858b009628842fe84df111e02744e941b59dce232204fc1a11e1a027c3ce85930369071609690ee834b1c84354868682d701a44e683ab02d6162c0d285d50bfa012c0de85111486119a0dec26b009602ec0c181bd111d060e025818282d705ac135804b1dce24040b481c51b5e180487784d0838b3b9c2c58a210096223c05089d30d4e1ae45e341bd85f60c445d641a582d6012c4ea8703194d060e05080a5111905ae135804b0ba201340b58ee70ffa24040b48eb31a0e290c35c80bd2136340c5e382771aa505ae0b5826b0176162c02685d106222e345cd91a91c2d05ae2c5826b0096288444782fb0622290c35c8d6e82cb38a434d40f78b0617542f38daf066e1cfc79640c5815220fc0b3816b1ec102760d080c51ac61e243c591db0f3e16440da406982ca03dc034809d030626240d281af8ed626320d2c5cf1ef204d409c89c51cb61b8c1e98e49108503de034809d01ee060e4c78069013a059450a81830ed6285a0c1c1a10816206c4e2879d1c0e3ef424e80c31155) (ReplayFast.packedGroup 6 0x4dc0e181751fde2224084815113763c7c0cf8eb682a304dc1ef87791371042608489c51d4a20543cb8137075a070c409879f1396175c293881b033e24b4155867107760e9c35b41098816272a02ac05503d2230a02ac9cd07f2040c4618173202e006409b8ea511120c641dd8151060a05d41d38817105e20743c7819d0bb217b435482f30a0a1b4402a867d03c2077c7b581090e961bc4308848d15e648947398332833b3a944098de5026e27140aa8d29033a1b8c21482f306290c6675288150f2e04dc1d6892c82a33a94409879f026e0bb44a841098d7204240a88c20862b2b7477f8c1885db0f6c77242ab8a4e3f32081c3ed1186040c0f4c1c302e700644bb41038032040c46183fd0ece04942f7871914d63e2c84a911b17a6067c351817301823a94409879f03d2206c4e1839d137507a64b9839d12e1074627784ff119505ce0ba87352236034c2da85b1217617b47b084331c5a15cc2c7843d09823b7c3348b3121e5040e8df801903a2230c75288150f2e15fc0b9810283a3446c5e980c11186273475284d11021070e75288150f2e15fc0b9caa11329040e75288111d5625b454a897881b30fcc6b9401980320fb2063ce1d063102e67318f20816f3844789401980321d9c1768103016e141419890db076a02e205bc2ed05e600643b381030386107418282ed016e07745a4881d0f1e205c41788c50a0a132c264857f05da107400c8b49102a1e5c2f78172816f0ff45a48817105e20743c781dd060a07441fe8175074e1c641cb832103ba0c1407387670556015430386a30d5623bc1ac88d50c5a37f406c80c7016d070e08182ed0a0a00643b381c30173236c77188150f2e26a405c894083870da400c410385da0bcc00c83fd05da10744618103060a0f0428285c103d207742bf8817105e20743c788150f2e17bc26584c902e70f040ee83fd1b9a2ae409a86a3060a17b44ca815f0d5605fc37789c100a226d422684db1bb221bc52e81c308e6196c0b98bcb0e2e0c520f4c1dd0a0a170440b882f103a1e3c0e8c2f30a0a1324351921f06b21cb40608cf322c62ff2081c2ed1186040c1da892d0a0a170440a87970945040e46182ed083a00641fe85050b8220543cb8103094624b2081c5050b8220743c7871902ea21c41cb832102ea141449680530602040c8858bff068a026c4dc80c113820d640e886af0c96412c0d483e704d207a2245c42518f1107600c876713960bb423789508557184476e921f0cea19a415542ed8032122c44483fd083a239c02d830909da24b41768f6289db10744ca448b80320ff424588e71111122e444801907fa1d9c20e805b125a25444ca8f85139510761da887107fa239c41140198bde0062020c3c700810fde044841c87730ee424541fb81ce0fda0bbc17703f513ae660827e89cf3c0486c43a3896a0e8a271cfe902a10ea61bb83a886570cc419544d380223952267d229192913367478c86830f009c0c344af895e266220bc3f3082d0e762df839c8127159c04944c5948e2ada23fc47f202107c619881f0894702e44ca40c783ce0dd401682a880331db400c88c280ab1414267401989a6273475288111d562a544ca8ea50d52205c417881d0f1e0ed444482f30a0a015400c84cd125900667528817105e141477782f30d5220743c78053003219545ff910b138226d40608dd9137101563548ea5102e20bc44482f30a0a1b4433e881d0f1e15fc4a88af7098a0b944dc80c700aa176c4e084a31369134e752881109a62732270c42518fd134e7558a95132a446c5e980c109a3337c4e044cf85e61322266c30503ba1322265c0c11d16399a264c6d30da2194c33e825d11c20ac2263ce9705fd13162e180a10a0a392a1becc8f19360df462944a18bb6383c73184a08237121c28590bf1e3a06a40d3811b0025128e24385071bb23cd47c744a184c6098450f80950982181c0048af30885126e0008caa892f05a43e2448b82da050c18f8d88890b05a43008fd70325120e06f804713ee0e6a240c3f908ef0b347bd43ff983e35d42978d7886870ee438c83ff068638946e1443b829a10ea0acc135029a2a3c0ac89c488df173c2374475936239a221dc5d7087511be5a488130f3e21147a040e3a1ae038a17dc2fb01422dca235c58b205911a62c5900a88cf181c8644465962231fc1168c3881c728d412e825508de1914071444b8a2e3602224c0a509ca36b408a8bce888f1fb44229172887f26d473c89c48873000458f42998532398a05dc4b1017510be3348e6485df006c177442b820a131a20ecdaf0355106e6a58c150a5e355219ac9dd066909de6a7827719fd10663378aba85072a6c56482831489104e5b58bc10a5e2f220c8d18116f1062611e840e808301040c483bd03224512207c62b1c7108be1178d6b1ac208d45a540e981d22c5213fc00704fd103613582648537022c14d906a85430a8483544058f6a1202074cb7901d22f62201c0291f2102d613580b4878b1484519852284f335046c3827919dd01161e2804487ef140c4ef432999b20ca2139c3f704e634921fbc3f704262cfc67743f7965a08445a843f599de084c69243ef99fe2cb411a8cee87d3352467c82791b1d0f9610282030c0a001c0f743dd840608140068e2087ab2f9c13c8bec87a70034004807e87a309ac13143c58bda))) (q (q (ReplayFast.packedGroup 6 0x2a544aa40f1803201f41e3842680fb00ac078807d00a2040c20f818e820703c4212801901e201f42f68f930b620104028814880fb03c421080f1084a0424081801902d2073c015807d123e2c5c63d8c5501f632a473e91c080fb04240788103003200ac2f78f930b62039c0b485ed00fa04fc1758c0c827f19842c68e4c80fb3e4c2d883c302d217b4406876d0cc201f42c68172820700ac02d40f1827e108c0788109005600640b4810300a2063e532814982a20422081c19b032637a42c38ec30cc2439c101814881e304fc211813f005600640848169163227140788a6500a20542078c42302d237a43308193026a17bc40f86e302060d840788149842e0bcc4908c7704b2313a078c0e7052a080c8ad83c501e1040e0c98143029205a40cd855b19b218343078353040a040c6798147a0e23b3a09fc02b003205a42f68f932176073c73d85b1028e00f409f842700b6063c30a80290025063e08480e7031d04fe09f8660828f051c00c816921760424073802b0336064c6f485870cc2055c019842700b618540c7cc2b061d051e00c8169039e03040848b19084e271416f8dbf103a1e3c0a3805102df14140804147803205a40e7842702122c644e28dbf102e20bc4098de50f3e15dc2f7876d01823e4c0cf85c3032637a409a881f036214cc37180a1107a19f416f87fb0a0a051c36a8e0308c21a544f04151803205a45a4850505e6207482e80c1189e0af416486bb18bd051e5a48505103a1e3c8048100827f1bdc32081468213013c444407d9f2616c42d3816900fa19842c68151032901f67c9805b03be2032027c01902d23acc02790170056170c03e83c71b663bcc038830b203615d42c38135138a003c52e8e190066138c52481a70c0a18340e481f30e0a030406b841513ba17cc40888131d5637941718749152a2642007c007001e138a03ec019031e01f409f818f00fa006480b804f0bde1084072830902d23e4c85d81cf0b4e16d406980d702122bc469941099c622bc409190b50a3501f600c80e50cc2405c18481691d66013c015810900ba019c53281c300fa05bc528407d820a333403e41c3861238c42018b13002610540b78fa321ca3402084c0e50cc20c240b4819b032604242c390ef001e080c10b832b1235063e00c81c3031e04fe210813e831f070c21281c30032013c80b802b031e10847c990bb00b6169c2d881df03c205a42f686611ed21634176418f838610840e1801902d2426c0279017005617b47c990bb039e016c2d385b101ae1ae40ef82db031e0bb4406891f122e1aa46b98d5904da342a176c6610dee190c183871d21de423409142db80323da433081e9901a24b20efc5b70b4e4424878874a838700640b481c303be042c21181ce83bf00640b4819b0b0e013c0c991bb0a961984015892d03d2055c00781de83d3001c0efc2030c29070e00c854b0cc2013c01581c314ca32c4107892c838700642a5866102d2426c027802b0336064c2c381df2376070c0ab800f04060786406892e83bf00640b4819b0b0e27140c991bb0056426c0e18157001e05bc10180c101ae20343a489288387001c01682031d25040e0b48102831b2974733825d21ae09540ff81c922a620f2027c88900320f0c2a582cd02d23acc58c89c50aee405c01585c3009e017403882030cc2070c70c8bcd1e1e11f47bd855b0aba06340b78fa307c6108c06080d7020a187419186b90ca2077c3458e85055a277412f8cb30be62edc40887bb0d7e1b3416d41df8cc200640b4909b03de18c425e8dcf13ba380c65941c38786152c038866100ba080c0b48b1908ee108c0e1818d1799070e72b8ab902de041403e82b114d9013e1e1854b059a05a47598b19138a15dc0c981350286070c185804f0026111406981ff20d2048426f85f31026379484586e3107a454c258886f0179070e1e1819302860b340b48eb303860dac7bd804f0026108c68a8445054e20f20e1c3c30326050c16684770846013c2bb915b040a048430684df065e17cc6f3831c833b21e41ef888a82e720343218e692002197a0a8d0bb02a2073c2f6805b101a198437b8643060e1c747c48b9082a335f47188033181504fe0338f7a8213340408c410383922b7c6f6404f9e62156c0b48eb30326013c77640e18c1a05c466c407d821604141078cfc805700640b483bd07f23adc0e7819f00561d9c1ec89c500fa015602a897680fb006401583bd06860da202ac739139500ae00c802b066217bc3b680e1138a01f402a40e182d20fe41de90bb20e61254070407d9d6e16dc0cf8577027e36fc40f882510261b8c4dc879f05da364c4a8405580320154444402b803205a41fc81cf1d6a42ec1de8eb7005641cc023807d1e2e341c2a8407d8b860064015807d07f20ef485d907302d212540e78eb7033e27146df88130f3e040c09a81b1084e38cc18280a11295040e0b483f9039e42ec73d8fd908f101f602a887c805717bc00c876d00aa01f40b483f91cf6073c75b8fc9029200aa03ec0551d6e05a41fc8e7b039e42ec1de80db090500ae2da83bd032e2b840c9855b0b1a0e6c72f803d228208fc241807d061e4474015903e80ab0fe485d83bd02d2152c2408a510e6a424424a819b032600cc185908104ba3a6c196401987da006402a83fd0ece049446181030bda3a94409879f02e6) (ReplayFast.packedGroup 6 0x273203ec0fd1155013e042804f0bbe12741e390db07820eec1cf89c71186235c03e404f809e24b2073c6cf1941031e28c833d2055013e02780c707860ed446189951aca1da407e89cc818f0214027849d138a031c3b5849d1396040c4bb40c781ca1dac3b489cb034625dc42489b4809f271c04280c701ce013c1cf814902a20ed44bb88fd11ae230a0a8c9cd11fa230c2ca89948293039c02783bd01ca273447e89b5228e2652063c76702110216042876b010a031c86d83c1026f1da42f7813b07be272a042c0850776265404290db026e0e7c85989c6810b04dc042814902a20ed44904151873e24ac0bc805701e1052609b8179021202141cf8377079a21ac49e815f00aa170c6db90ad026a38ec4934137a16e031e4968085810a1dac06383b5010a1d9c0a840c7810a1dac0a4839f02a20ef446189771112271c09b8053018d05464e689951112271c28280570b863ae447e41498ece02162128085139504760f380090b0617440c080d6810b04fc0848085076a02ce2f7813b07be25da042c13f021204741e18421073e2654444820d010a23f402d8f64810b06840598084823b17bc1068421027606741ef8979021a3974180811c827f1da408440859f361eac3cb88c3010a151c3e1411d9a3a20a414a915b1a6a35cc1688bf0821300e44e340db88ca036c58682331889031e2e187da806b00d40634103938a055482040fd8bc20fcc3e3901481e324f4471891b11ae22ca06dc465044e089458e406d8b8601b42fb40d79fd6215a061cd7b076d01e648d865512f901b627c88ce80d70d841818540808712e413384ba8073272c036806b0072015403c858712ee26e41ef804280d7030c035899509f23d142e040c380f23dd402a4079918601ac6dc88111c0e3ef47a78817105e404a035c0391371010e27c867f0b82204c3cf8845151e199437187ed026a150421491c9088d00e64e5806d0342010c4bb83df00f2030c036806b0071030e021901700da00e402a85d707f6230c1de83eb026a2a3c3cf88131691010e01c80550bae149c0618587087633b40a686f51cf201b480b804300d7170c5758994808717ac1fd871910e6314403580430c9e324422c40c380da00e4461857f02ba202a050c2cf194900e680b80550a4e015c0508587111223f401c80c3136a0e3c4ca40c38bd605b4628871915823962050c0571112272c46188fd1e9e0284059c3f11329028675288150f2e015c1e7807912ee23f47a783e302ba15fc02a85d70a5a0ed4050843f136a04d42c284311da214540bf836500a23c8a050cea5102e20bc4088e070afe015c47e815d1f723d3c27f82d919ee0b047e989c10a0219f48c680b112a101f602b88ad11e21a9447a40799a723a9202ac0050ece271402a85770b8617d4408806d0a9a2732002c9c5000a26cc4e5400592ee272c4e285770b8601542fa806d1022381c00290531329001603680790142271402a807d060a0b7c2bb85c30bea204c40e878f1bca141406190551f6a3ee4028816302c23c0c09a8159103e14cc3738733125a296400240a18bde467a03ec5770b8617d4409879f0166254203cc06d138a15dc02a8dbf118620543cb88130f3e204470381a1027205747de8d9d1fe5009e014802706e901564e2807d00f201b40d0876700a901f603c876700f202840368889138a36fc4088e07034201f406b8f05132d035e0d083c301ae0f844ca895120b20c2451c40d782b234fc915892d0cc23284051c655136901f62f783fb18a2467c473830900fa272c1f08950814301e43b3806d1112272c0d080a1138a36fc40b882f102a1e5c409879f1022381c2bb83e112a20c2446181391a523d3c0ae8fbd1fe605fc39980c10136014408e84df1fa502864e285f1118501f61e189c502b2064c3198e6f02e2386a03cc06d138a36fc4088729139901b602b88fc80c70aac22a8f6680af00641f6402ba37e006603c801902d200ac1fe81cf19aa069c0cf85a70ece170c4e5888908de2d242828951102620743cf878f00ae25dc03683df13660f1c0d989c5026a161c68380630329015e0b481cf01820f0c213849705be30ac2c6810100ae26d203cc01902d200ac1fe81cf01ae1d9c4e08477107613bc4bb89c51ae218da036c01902d225dc4e589b307b22712031c1cf01b601e2015c0a10846028c028810902a203c400c816900fa0f1c6d980a300da018c028810901ce00ac2f685c30bde08ec6fa8c290c0a1834326864f030e065c7d185750b0e3f642fa89c508861c140d49045103a0d040e485050a421e3c3b680c108563db407e82e51a661c9a078c07d0032028c0318051078e042401585ef0eda0544121823b1bea3e843068cd90e8a1b0a051c01900fa0f1c0b4819b0b0e27140c981350aea36cc084802b0146439c6128a5d149200cc305815704d2069c0e480f104b618fc0a340f1831206e40788b11161e0ae459040f18b8617d44098de50a663eb41798c7718fe3bfc54840a38212170c00c807d078e05a40cd85750bea20447558db301ce00ac2f791930eda06340ee80f101ce05a405181c903521212078d02f05f6040a050c01902d204240e780c101e20b7c050805102de1e3440b8b488143006403e83c702d2066c0c981350aea03c41828f93033e042401585c30bea20444098eab0f3e06c40508103929e)) (q (ReplayFast.packedGroup 6 0xe6401a860d0c163c041568f9504d100d634a8007018205b42c385d90a4e00d414f8745002a038c5f740358e8a1a54003816d0b0e1764293853f002a00d4071cac31dc1025e2c3852702da0e8404b871b1dc215cc2dc8fa908ae025478d40cd8c1609a415740c18bb205b468340b983fa43d205bc27d17c902ce059828f051a2e0a059cb6d0526311a028c26f16ce14bc5d1404f850e09ec609852f1a6d00865c58b9d04562e9200ec03900320ef41da839f000e007402b8947116e235c474401d80320ed41de83bb084a01542ec80070042015c07880b7020604a42458c3f0e8a02cc7688a412141006600e804f0616109c1f18039003a01540278f7700321d9c066404f807200643b3804f01c600e400e809f00aa17642938007084e014437d84990172042411b839309860302084c3751cfe4604084874121fe441a05cd2290171042673f81910e8243fa028c5d912ee04241ed8ee914f21d142678290809f01542c380391e0217640b68051003a027c4108135084e08fc027413580aa001c2738f01084625dc10380fc813f001c4a8401d803200e404f8767003a038e1f180cd819a22b46dc8959118d03367a788fc803b001c00e8950816f0f6c4bb40b38bb2149c3a08267027501b62ec85271736431451580a90e8a1d04255837306ad007601c801d013e01542ec8007084e033437d80b306ea04d405b806d1372204c052879f226623f205bc5d901661bec1ba814f026a04b424c86f31da2198405b80e323021d04344868f1986080405481370cc62e0209bd035093e15fc26f81d108a6123a05bd2290941007604f803900aa1d9c00380cd013a108c09b86fb0bb2007451180b70002443c7a4868f194604fe757826f18dd007637d85d90a4e00741ba814f01fa1d0417490ff173503360f88976813f00e402a85d9000e3c0404f813f1fba0334211866103e2251c056c079015904fe02a80390bb205b402885871e02001c04f8527013a108c0f88947145a03f43a082e9066e2e6a09dc9391b4503360b68f170b0e05141d980cc826f22dc4768fbf12d5040e2128103025f04bc140828f190104be61c8289188d04a633080791942198403c84e105023112078c39f0bde043c078411d8516328a087c3db03aa30fa084d05f046e130a082cb7316f20a045b640518b0e0142059c0b3016e4202081c2a5091504061458b7881fb2e3473590c481c7038c0e940e5a1f648a490f40e3943e39fa035c36300d5032e85890c48167384478a40ada22a287c69d406d9d4a01b2053cf3f1ef90276003839481234604883819080a7255c1cc4051829645ba027c16d21a20e4a003c0510ed6271c0038309009e029c0d288fd00a2014c04880551e020272029c05312ed029e029805100aa015c4bb8f010ece0542048c7671399014e02b88fd00a2014c048809d800e3efc2e18729102201b42fb91bd07ad0246028876700a6015c0038309009e109c1f189151e9e2372029c05100aa176402b8331000e0c240278587084e1d9c072809d00a6029c01a80150e8a0242053c587000e013c82d8fa880a7161c0568fa9028a014a04ec007009e1d9c18484270b0e1764058869501230ac403b8ac1080d014e05384e280a3272c02780070612014481d83fd0196024424e83f9013a014c46180b3132a03f449640b3800e013c028903b07fa273204ec04f000e014481d83fd0166032a048c09d08d205a42c58f31092201c404881051a01032e003804f00a240ec1fe876c80a304fc02889cb11fa068c0e089cc818f37e42d180c680a304fc0718007009e03943b6849d1dce271418b810114c211ac09a8051125a26d406589b88203272c1e788fd139a3a8c4ca40e392ee04dc08440e183f60eac188889280ef161c71890df1f220052003c0070186006447e800700ee030e3b589c680ef01dc44481a1139a39044088b4880ef1d9c003406f8caa27b2029c1dd01c2030c037901e807f17bc3b4813a800f001c4e54005800a262a003c1090ed2001c0298305009e109c1fc8102800f013c084812900a6077400381010b06149c2f38305023a01dc0be812f0d423ab4071810f228600fc7e7412f8a4e0774027836d157239e40979143021d04062c18100800f014c09481dd02120c1402780e10186407c7568dff000e014c0ee8305009e40647d98f5f19b105266078cfb0a5e341206bc33b1d86203a03bc5d10b0601dc00480d6825304243b485ef12ee0f7c02640c3a03e19748a9900080ef17442f380770186215a037cdff1796297432c85890bce11b4037903302a6082c36c81290ae504b61ba812d06dd001e00384108203053426640df87ea2d42060c3611da5021647d83f1132501f65678acd1cb1014e496813f00fa0214027810902920fe40ba8eb51d6e109c0e78e7b0b6216d416f80c101be157438585fd09be22244e688c300a604043c489cb1d561aa47f04149827e040a06fc5e7073644b40238e331cb2037c22985fb09a901f6496899502aa04fc027814900fa22a20aac085118505260fb83a8810b0214027810902920fe41fd810282931da43fc8103939622244e68c1111f902164968995010a042447e858b0ed2040c1f189cb1112273418087111f5e1aa442c87bd105e105c39e89c1144226e2081c04f0ff102160848995034206ec3b490971f361ec442e89cb1dee) (ReplayFast.packedGroup 6 0x2eec1088b9880a736140298cfe8133001c4a8827b051a398c66b40498082042c0398111041a001c4a880490ed2198404c8a3b117218145768e6f19762f7c16b8c58813301247738073093a3f1c10686610082045c3b58111000e254404c8ca3191a2e0c1f080a513c50266024858b0ed6010408b8073015a0834211810b155a198c2fe85a70b463b9c088800712a2040c5d0809907e23c3c1dc8128820708340208111000e254451180b2810b0f844f5407d80aa019e32a89e88093001c4a88041022202cc1068041000e22e43028e6f14ea044421180671ef6288c0038951174201f43b380491f0501f603e80490109017673786148083083400380410cc201cc02e815715ce1454091405d800e01740a883c3041a01047788951171a022c89c8264808301740a883c3041a001c0f68040815b08340038951007e01e2020c05d02a20f0c106800712a2040c04580ad1452036c0398f0f0a5601040ac807903aa043c5df8cc482b3056467f83af1ad505660ac8281051e35da0accd0f0512338a087c20d07b601e2081c05d02a20f0c106800712a24454081880d19920462081c20d00e6043c03c40ad84ce01761068151000e254402e83bd015901760038951041a05441e18103173641dc02e81579cd22b9c330844f096a12c4475405d841a05441e18007020625442628d3b101a2efc1ed805c82ab35dc6b5829317610546003895102a208340eb82cd03de18c40668151041a001c0eb82cd03de181c131415181960834003815113621a747738475041e42f410241518e8e1d143a0800702a201a4166836f1cc6109c106800712a22e6c07f8f110cc2083c1c880ad94ca02b20a8c745000e2544198833b101e3e5c88b8b9b094a03140e240c1800e25441f080c08197001c065895081bb0cc406e403f86620f6c01f414f851e0a4c5c7414d800e39fc4a84077869e01dc1a583471a19052e1148b46828b158c2b48e52827f01544c440238c46008c115845d209a076209dc5d721a6150a09bcb8516e20b3c5bd40b38166090209ac00705ce2542094c6830d022682086c89f021a13bc2798898821b227c44b850513e104262d285b281ab115406a8ade820743c40f5802f016102b61018d1507ca011c67090c50962048202ec07300e232c403c86611a75003e02e800f032501a60568069003a001c08185270b0e417c084830b021a43f484282b514f9043600e810d000e254461a8c4d04ea314a084c1030b0e02b403485d9000e254482f8b9b218e28ac862852700ae1d0403691ca8207015403440ad80d2007400389511c1e03c40f680ad2452040c08882611cc602543bd8af300a9040e05680690206015457484251a9a064a081c00712a201a400e80ad01fa48a407881ed1c1e022c04a877b15e63094212819281fb001c73140ad800e01a400e80f103da254405680fd171a483408c40fd800e00741ee81ed01160994303860b0cbe1faa056c00712a201a400e80f103da01cc33080ac81e3001c1e3830b1a7e01c400780f114ba39dc903400f801a003a078c25b24120952071c00712a201341f081af12e903761ed804c800703742978003192503765918c98819b04fc14840c180aa0132058cdcf055a2542055cd8319e209d46a140978002328c632833918f1024e2448e29097101f6628876c80ef33c41aa8d8a80a70844696404980723c0402a40358126023c02480dc802b014c03b8015062600d2029c077002a1c6c30680c102da161c78083bd00fa2084029843680fb445c21b407782da3c0430683bf0e3607f41cc91170749005638d860d02da161c7808015077e07f404b8386802b05b401a85870a4e0e8438d860d1e02176403b8015000e1d9c1de876b003a208478b810b022201f404bd117073101f635c8e7500fa0be4517407d922e0adc50d40159e02176403b80350b0e149c06080150a7e3ea404b8745015601f425f830d0cf20aba055cee710e61dc204bc111079100560a28f010bb201dc30280c101c603c400a8ee7016202ac29c903901990056060860501e23c042ec80770e3605b42c385270882005439f8ac3012e15cc157845715e103c62ec87450d2a110400a40e3861a00d2055cfcb0e9501f608b8ad8806b1c6c306860b018205b42c38f010a4e00d4273807d01560e640718ee10c8615cc12b84571a42161c2ec8527173643141d180150a7a1d0c0a28efc81c705b4293858701560e842f385a9145a245c12b82550c7e196403884e90a422bec56982bf156102ae38d8e7503fa060c516891680fb00d4273871b02da161c29383bd077e02ac73a8645071623e454f807d11fe2bbc113891681570ef4561803509ce038c0558b8d12a102ae0608035077e149c2c3816d1dc2190c38d857308ae02ac39f80e3006a149c273860b0bb236d413290c512a1038e0608035077e149c2c3816d1dc2190c38d857308ae1d14055c4e70c0a176429f8015028a062c74c880d122e02ac25a8e6319f902ae5c68f6101f900d638d860d0c0a05b42c38f010bb2149c01a80e30a7e00543a58145222e16ac7278ee11cea115c74c839901560efc89b82b081c7001c56180350c1623bc293858702da1c6c73a860d1e02176403b83bf0732038c88b816d0a4e161c38d857308ae3b8406085d90a7a3ea425480ab026243aa071c58702da149c73a83bf0e36)))) (q (q (ReplayFast.packedGroup 6 0x369a021c12f194630fc1428c7880831db4013c76b00a6010402686b906161274007800712a2010c4d88e6913b2109402e83e10182329401384f11875009e01382a32066293202ec6b91aba019c65d404380a6010402686b90616001c4a8866100ba145c2e98bd707c235740338db1051e09f4021406780de2502021cd111ab63844707804280bb013435c800712a20174032c3e12345014e020804d0d72001c4a885191d5a1dac34e805300ca28345008d5d0d061122032c3e10d02366c4ff84e51415014e0268ead0ed6001c4a8869d0d720194340805280cb001c34e86b912a201766ae81bd1979014e1f086a91b490136020830b093a013475680c6809b001c02085110ed61274026869d061619844e2800f12a2014c032806f13da01744fe4065800e2544007849d138a0104185876b009a198434e805307c21a040518d9e80a725041f0805280bb13dc3418daa809b2aac5768e47070101063b5849d00822714026805d093a177c00788b5128a0e7c0038951084200fc48d83b51246020c47284510d521ae417380d880bb003c003895100ba019434e81b52275019624e89c502720174026800f000e254434e806513fa02943418c1f0f222eca032c00705c2254202ec04d008212744e2806502720172032c00f11b50176210849d0bbe3ab43308517073e2714007800712a2017403383d300d201fc7bd803d00ca047a034c517000e25440578fdf00520502033cead0cc2145c22581231ef6019604d838d0cc60bd460e405d893a177c7568661001e001c1118bcb1aa2036a026c041000e25441f0804d00ba019424e89c5001e001c4a888dd13fe04e405282e118361e445d64065893a177c00389511d5a198417a8d6b0caa27ba02ec49d0bbe250a026c49d008201344e24053916624cc0938934809b0e7c003895107c212742ef800f01820ed434082ff108621347558799009a0bd46b6869d13623ab428b8e691ad235ac32a86c51db22672026c92120f622ca020c9cd084e1dac4e583e3000e01044a8404987c20132007c00f078e01c42ab8d3f0616001c4a884270092014c02e908501e20b340a18067158e1da487487610eba01a40398f61015201940ad80391ca6032c33d8a631c6a0794389861103fe035412d8653122227a43be8a0480e7048c08c80b10a2a26c452480471c0101a634e85dd239602c2033c071080e11a43b6405d8092003c1e3830b00b9012602480691e0201540614053943e29b408c4049801e0f1c185804900a601765f190bc80930cc402480f1001d01263b5804880a7003c19880f08083131c4a9400f801e24b2010cb27197e08746674015851e00545ab82111685005611482131a55003e00a8041041a001c00782cd07860d440c9814300421984257858d1e2201942b78067144e014c02e8b3f165a084459d405d800e254402e8229043a2e24149827b1996398c65f405d800e254402e828d052609ec5998e63164d017658182111609014e003895101be053c02e8053160d019e08a8f6115a901760038951029e014c5c78213172d014e0038951051a09ec67a8e63199d008600783c3002a001c4a8805300420174033822d1879019e5958b5104ea0a341478b45160e099c814405d8042014c00a823504562c32010c0530082108c00a800f0786064c8078351059a083400389511c2207bc1b0802108ee256c31883930cc601f43b58ee700ba08d410f8b3716862cf41bc812880bb0e4c02e822116ae2d4c5a7837f025101766938d2b07e204a2029c00f07860b3400a8041041a001c4a88053165207bc303863100ba019c10e8d8d1b0a0a4c13e8bbb052e3512033cb5f16b20a4c13e8b09052e2d1a02ecd2d1a620a4c13e8b99052e345a029c0410846005400783c30326403c106800712a20084029805d07ba456c14a807304ea019c6a2407399ae2fa41688d1080cf09d40a5405d802a003c1e1846b0091014e6c2805319fd012600e89c680430d8451883e4801f0104212800f00420054020820d000e25440eb842300ba0fbc0ea80491b0a014e1148b588093001c10681d700e601e2007c0210082005421281930092403c2118007041a44140078067018a3d840e28167072e3c44101866100fa014a033c041002a10940078193005a001c106910512a202f460b808b0b0e208410180ad01be014c59f8157087101260038ee7093a305a010c04900420054020800712a2019c2128423021e01ce00a8193000e3f744ad8dd50a9614543398ee900d225bc34e894d205223cc1f8838280cf083400389511c2246ec56c8963021d0126024805d841a44e40208007156a25440b58041084a001c55a8ecb0e8a3ba40344049841a44e40208007156a055c14b814c804301040108015008208340038951084a075c0248275051e0174114902904ce351202ecb5f04ce2d1a024c041084a001c10681d718890086106800712a210940eb8a3b004209ec146829919ad005602084250082083400380490546026400a87b300b900560208111022e01cc0248099002a0a8c1068ee700ce185400e8a64815b02b41158214815b331410f8cee802b0a8c00a80ac813301cc1068660802b0a8c106800712a2008430a800712a2299473789b10bb600541788e1f013209da010cbc3172609d414c8020815b083400387b31cd239bc02980991726) (q (ReplayFast.packedGroup 6 0x4487b8fa500be033c056829300320b4c5b040ad98b600641698be080bf027c21180af049200447d290f71c2a00640568c5b05aa32f2008c09f022e00443b580271d5a174c14e80af0536017c11884c103ca067422140ad852604ca008c09f0022025618580d88023027c14d80110a4e175c02f8499017d017e08b814100bd0066655829316f5004606a809f084602bc123842507a20474056815f012a12640088557201e055c795401181aa027c211829b015e091c1248e15084a03d40568177018e4444008839300310046056801107a2183c305811d065e0d8c0728cc30ed9006600c80e881ab035404f410d94fe29a42978a8c81d3108c21282df06fa03a4075885e803300640998b8281c3137c0868dd701c101a603489c4835f31ac64f82751885065604f876b032906b604f876b030a39a20c7c3e1112904ce5fb8b8481d72be409940b7831e0fa2010caff07aa0a3c05b401581d609cc00a81ad0042087413e8cca835b2c9c13e8b32816f02dc57f41a7a1c245420d2c1a504ea31243628c42834b31c43628c6a8347438405a84b7011236d43a080c8834345546368b8104ea0a9c622419f8ed6029a0cec5e70a4e174405fc117023a02fc056419b830a454a0cbc0491239065675680a6832719bc07c4191819a0644143828104de30dc4c38b708323317c13d827516e6261c61c418f831e09f413a8d08831f334c1478d56831b009401681928283050400492128317034c04f417782be058e07a80b281bb04b406e41578c0e065209ec3311edd035e19880d681df03bc04f41338916323a00fc01f013d042610f8384807f00fc04f40f78dbe03da082c3d1013d009e3b4802681f3103404f40839736020a079c52b02ad02665c6809881db0d8408140eb84f203ac667828f1a8d03ae13a827d19e9029605280eb16c203e45ea40eb81e603b206ecf6f01ae0c9419d40d381a60414143813c81a7041463c828d187102f60988370817331841bd8c6281631b7c39740a598fa2dfc0758bdc80ff1a0c482407d9c5218bc052405f82521302028c63100fd012e318818c8057012c013802b138d012e3b78051006e00a43b885ef00fa112c05881e3009603744bd40518ede176c0288df90ee101460cd8771032e176c28b85fd1dce3dec2ad855f1d6601f402886310e8a1d0405e80b90ab206440e3805f02ee100205cc631017a042c2af8eb30aba3dec2da81c901a6004c0c78fe71b8e04245d780b908010426099840080a301f428b85db0bfa157c25e84b9021201442da8163018a0d8c0e48fa301a63d8203ec07d0315066e70c8197a3221dc20cac60b09123f8a0c8c5ed0c36004c7b080370975063e1b3835b1f4501c61358070809b09ac026418d84d6391a072c26b01c9062e0df8950831309ac7fb418784d6121203dc26b00f5061613589b0830709ac0c2418184d62b2a0bfc26b04fd05f613583f682f709ac16e416584d605920bcc26b1fad05d6135879082e709ac19b40c984d603220b8c26b239505be1358fc0801709ac005416d84d613aa0b5c26b0f6505a61358e6c82cf09ac87f416384d632d20b0c26b20d5057e135883882bb09ac128415984d636ba0abc26b09a5055613586c682a309ac6d1414f84d6287a0a5c26b1c6d050e1358e90828309ac70f413984d6377a097c26b200504a61358f3e824f09ac4ec411d84d648a208bc26b1c1d043e1358fc2821709ac7d5410384d644aa07ac26b1cc503c613584a481bf09ac57340d984d6288a06ac26b21f5033e1358e0c818f09ac53640c584d6298a061c26b1c21030613581f2817b09ac0f740b184d60c32057c26b061d02b61358260814f09ac34e40a584d61a7a051c26b01790266158895081070aa44a8407f84d61a6203ec69512a101ce1b18361009d01c62d885ad0b6e022487f8185032501be537806f04de09b454d406f959209d454940518baa1d2a026cf15014d007e122824d049608e410683c10bbe0eec00f826b1e7e382c210804d19420e7c07a852d162a0b146b38d1b05de00ec1bf84050fb901366af8d7f0576348a00fc3db21b5001e021810518f230e4133827518bd00060038951009a0004531863522121bec70282c3135e0cc43a2805100de01c408e800712a22b6c0388e1108123e646af8c1b1ace2d2c1bc817b003e1f743f080cf0f96346c1d8840f045d007e6b69217003e055422d866080e3001c4a8828705263202037c0010e8a001c31a89af00a22de4003895100cf2dcc1448b8280a300043a280070c6a26bc16191090df63814531804d12a2108c8a881931c2a0e4c033801916f62dd45bb8b0116ca2dbc0bd837900a1019e0c98b151802323c629837d02f6014610e88b080330a4c0d68c068003001c70880010c6207bc019904f054e25444e28069000e0004318841880030134003876b00a226bc50c86050c0e001c4a89067192e000465c89c7125a08d410f843918b600640ed4051800e25445119150809b001c1118e111912413c4a88051001200bc0268e1f00cd01a670d821904f631a45fc852f18e5013e027834880cf109402ec349138a013e0278e1a809b413c0038951084a0132028c00704463844644904f12a207bc3038631084a0334833804d938a013410c828707fe0a4c571404f809e01445714053815e3dea026cadd08260a2c6168d950a5e) (ReplayFast.packedGroup 6 0x30d201ac021014e1d040b84023800a005404f40218e8e12dc053401981060d5c00bc083013e271450e8add083609b40a440158322025a008c331067639444074005813e00d40a78017084a108c002804100220c2c01a8111020e00840a687470e82027c00a80ab00ee006401c80df0706246c24c837514be05a200cc0150846004400b8005006a0454083814d00321ae401f4015802e009c00280151f06007484b4021802e00140208011013e1d1473f4015802e00d40838111084a108c00280410616004404f911b00b600843a280148043001400b8035020e108c0e685b5039e15bc88985b70b4e446c2128041022a009c008809f0e96035c02980f119b20122002c011000a027c0a78162800b005c008809f000a045404840058ece005c1858011013e00140a681851ba639a401081af034a1b146524021813e068465040058022027c048809f084a004400b830b004e041c0b687671cfe3ffc0c2848723e6376425b84b51ec239a426b814b01ba04b42ad8ec700f200141f08ca08033121c0254015816e005448f4017806a027c0a7809f006a05fc02a912700ae027c0088035004602ec0d7842500aa021c0bc834d003205fc893818702ba4384010801705be230407180eb06ea1d140a591e30089015604f8011006a008487080191cfe121c05d804b89ae47cc3248e268033008401a809f21c2121c2f4801700221d9c01180bb096e12d400c8dd909ae47cc2ad856102961d6c0b98167138a06bc0228e1a803300d404f90e1096a108c3b3816502fe056400b8011084a021c8938179009604f400c8375000a27141f08e1a8047027c0088e7e804300d4008809f00aa39fc04f84250846004401a801700421d9c057814300aa438424981590bd605940c280bb096e12d46e980630ec616bc2db866b024a04e4087833106ea0dbc66c802d00ca418c04f8023035d0196249809f02a606bc8f4802380d201140778c3f00463282031d0e10ae21d640a281cf02f901560a7809e809306bc4ba84ef12e500fe6338cad05a22f6a010c035013e053c01f8021006a027c87080170022109473f84b1096a1d140d78ee9009200b48278e5700aa21ec279898280931d143a08035013e438425584b50bb605640088425016a02242ac8e09234e015472b80e2807f008401a809f21c2176c2128423013a005c008818d1cfe12c43a081af01fe36cc2e340218eda005e01a8011084a027c2f7876b0ed201ac01f8159028601fc032801700c6162c2c191a7149a012200bc143002e0082032c5ef01160a5c6f981790c0e00c439b8a4b009301244c6401780ca005a03fc01108461094843911b005a2ae4071406b813e01ac8708ead0a122aac35082f680d73ffc0c28e271555018e7ff85d3096217f202fc09f01ea024201ac09f002200d4048404b8296043c0938701212a3c9455c4045808a14142818084808b063c27f83e1114d00d607e803480732bb40974035813e00440594017921a228c43440118846004401c8017046e027c01a804504fa316c04f82c70935011600b809f00220a4201ac011002e31bc04f401780be00e411b824704920c2c10680110846109404f80350096018c0228dd1026e005c587827b1629005e04a849300d6005c13d82ca802f00ec6338c69021212b43db8c6b0f0a118c00b406b80fe01aa04acc4d04f6314a03fc31b0fba1ed401d8109067d01ae62e8c71058e32b2031c04b0c6212c401789870932018c0d140698b8e32ba031ca8115061b1454440358c62017c01c8237061600442118425013e1d9c2ed87410e8a1a24034810b093200d4255806b00c6176c1c9831f0642330c100907f074d01ae0e581a90541018e03191ef0345018e1b88167212e29ea01ac4250022017c3a287410ece1dac01c8237048e0924185842305be00d403f4045991e318c13d8b76806b129c256809f0bb601a408584990c6200d4022843100c6478c74e835309861564098832e80c7027c35c805505f23294638827b1709011604f844300d62bcc2ad84c302620cbc1a984d50b8e02b201ac4a7095a042c24c86890bb618c41b88393008a02540508ed1015a171c7d384d900c600d2056d10116fd02862218dd502a50256295812b0f7d011631886b906a6191c35a864909ae011423f84430ab237540958152808b149c5798537011e011203fc09f0bb601a4085867d00fe0d841c980951d8e156c2ae85750dc2371c32886a30d72121c25d84df0da220cc76285f9138d025604f80950d461ae424384bb1cfa421c02a8993139210d447d4095a20204da03fc07f013d01a6034809e80bf00e418580110846027c02f90250e8a1dac3a38741012a01a6019802f006e42640344095813e220c31886190cda04bc0858499026e06247e880e10a3e2a0202fc039061600440d3809e807300e402f407f8a8601a202fc09f015e0004008842300be0f841488c651936012c050405f804e284a01cc0010071006683e85428023027c04a809f015e091c0088fa521ee3854211842500320e4c261882100be01fc8138861170501fe01983611c85017e04f84230032055400e801104be0b7c02f817b00fe1a0c3b3889913f61aa4738405f813e1dac129401980223e9470a801916f2108c212809f06fa21fa00cc09f00be033c21180111f4a43dc70a80ad05262dbc04f84231c2a))) (q (q (ReplayFast.packedGroup 6 0x1dac04f80ed0006002c00280090216005451e802100020c7c00e83f9002212b43df81ab011e047c05288a48023004404f4015800600343448104801300240c98028800300343a3809f000e000c00580050052042c0008011802a007c4e24001813e001c0028003001600343a3802902161d9c0108a3d07c61a243a080010ed612b43df8131065e183400c8011038e1ad417e82e718be09ec5b940118356023c008401999da2acc70c4011823e029443188a51e9e219a006c017013e001c00c80c3000612cc008836106b600140288165030a0a743358a3d004200cc0988b5b065e06ac8cf8391001a009c0cc81951fe2380200cc005000e00441b0809f0006002c00a89c501fa013a00bc011000e0d6c01240158bae3c4a008c003000e027c005810b1c46040c094800500ba050404f400b818a1b741b187450e0e04a409d4007800a027c0058007010602643378745021d001e00586dd000a027c01a87450022109c5168267000e0ff45ad803101e500463a2835f21a9003e1338042801700d4005800f000a004407e8006802303f42f680030bae149c04f8083095612d425883571d8e39447e4835d19a2109c306860f0dbe0ff42ac802d038e046c09086bd1bea0af2005c00f002a00d4002800b002e109c0088267000e006409f8323234e0dd200bc0350016005c1338006802f108401a8003001612d400780052176099c00b401987f20ca2007c0350006003c25b800a801f00d402f803504ce000c25884b5001e001404f8a2b000e01bc0498cd51ca61d04058400f801e001404f85a7026200640418071077a0f0c19340198b6e16b42d885a702a1005601a8003000a027c2f387690ed6174c00c917d0962020c00a80f702a100663b580270ed217bc01a8003000a027c01b80191c7e06dc0cd89c50bbe0f2c0408389101a065c613802280331dac0138035000a027c0ca819b01fa006469d4037806e04b41ba80350ed6027c0b28003000a109c0db8b5b2222064c01c4037876a002c01a876b013e05940138159065d00d600280ca80671efc03e40318cd61cba016c02d02ce175c5d74015802a0a0c143828d152500960028426804329bc0108a4504de28fa010c27b04e22b2200ac0150505007e0398082802b28fc1408a36801700140c54003813e002c87b8003000a034a005c03f0016027c0b580f1014e000c00280830c6200043a387410e8a1844097866d003e443c012802901820f0401080148053020c04f9099006e00cc02e4021813e443c04180c1004200a4098812b06e100a6041809f005227140a9804e805300a4026402188e23e1c08c825b008e0082014c55b0b0a146c06884dc804b027c0018a3d01e205ac04186310c2219b40538e2915e614ac4e290111eaa013a00ac0f102d6020c31886110cda04bc08f8123007a00a403a80c10042005456b83348043023c2a880bd0355007e04f8005001e443a005c005013e029c2f6816b01e2000c04186310002007c308812f084e1d1c173800b05fa2b24849400b85ce317c2f6827b147e2ed471482d1038e2d8a001c09f21c2000c01280a3001617b475985650069002e04f90e10006044c053816b01e20094051808903020444010800b00ea0a9c0034021813e168431886110e8e00560108c9e8017027c00180250146438400783d3014e1dac0058335002a17a42b080348007027c8708031005e028c0b78631025e011400180890bd237742b08040808b02242f68eb30aca0102001c09f006200bc87082a70616029c022863102d604bc3b38f6b004e028c044808d001e3be400e82f91182000c0ba8a8b15e5000e04f80a7008a00c44c382a70e8a43841858a851c7a271450e80028063099c04f80a721c2003c0058005145601bc3a387410e8a00d40b483570062005a022c267084a344c5d5809e807f067c04f4023989632141408ca68007000c6008bf904de2fea010c0211c522b4c1378abe804329bc1378ad0802b137c03d8c03091e02a419a4007829a001c3168745000a027c03780831456029c0c28041004200546e48061024d00560028083029a001c3a2809f014e12c42d0814b00290086002809f010605340038745014e12c42d0810f0cd60614010814b00de28ac0b381271cf2372400acd3b0d9e1b1401f4007800a027c011814d01060084003806f1456109c00a81670b6e1d743a0911f008100fe57a803f1add01060108e29019218643a08e52802b0dd400a40398046027c0a68005000e1dac0c280191a7606548a940198072027c002808300421dac05384b122fa12d451a85a1030a1da40378a2b0ca61b3c362825d03ea16246f08159234e060c00c80890d662bd401fc27519cd00e604f8005010600843b580a7096245f425a8a35035a34ec0bf81590022469c7c6837508f601e2011c09f029a00140418021000e01bc51590e102b212d401183c300721d040b38357002d00e600380050106008c1e1809f02fe0f047c683b5029a06141048e6903d1005e041809f138a469c01c8016800f0014041814d013e001c010801906ae271450e8039977a3102003c00f000a020c0168007084240cc04f814d145601bc01a8023004e01b40b2919f19b1001e0028083005a008c04d809f00de28ac0a6842711ce0ed401080350152056c7298741030a24b409c8d3b000e036c113821b03b6) (ReplayFast.packedGroup 3 0x1e043c187b50fbe07e42ff842c801b093c005c6cf18d90026002809f019a001c15380090476313c005815d17a9002e00282c918bd002604f8005000e033400184b118fa344c21382a7001208f40058761028d002e6ed8146801331fc12d86c519061d842174007800a027c003800900160a1c13d8c5e8017452463c4009a24a2dca003c09f000a03f40038ca319020a1c5c14007800e0a4c0334007820231e2000c0090262001c000802f0112004c04f800302fe06ac874802a801300041338001013e001c001800b01da12dc1ab89c50c62000c25a8005013e386c086804114e209bc5394001802e00343a080070e8e)) (q (ReplayFast.packedGroup 2 0x2a140b080f90cea320c36186c108ce145463e4003800a001c000800f013d00060038005013e033400184b1000231e45d48c3f18ca0a9c64f82b3047a039a000c005013e03340018493000e12c425a800117720a9c689820d001209bc6358c69001a2c3c07d845f0022313411e800a8023006c01d80b900b2) (ReplayFast.packedGroup 0 0x3ed000a04d400380010006099c640808b013e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24653 : (runProg 6 (evenMask 217) (s24653,get4 s24653 0) p24653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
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
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h29 h56 h60 h64 h78 h80 h87 h93 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4541 u29 29) u60 60) u93 93) u124 124)
  have u81 := (R (R (R (R Z4542 u29 29) u60 60) u93 93) u124 124)
  have u33 := (R (R (R (R Z4543 u29 29) u60 60) u93 93) u124 124)
  have u97 := (R (R (R (R Z4544 u29 29) u60 60) u93 93) u124 124)
  have u14 := (R (R (R (R (R Z5145 u29 29) u60 60) u78 78) u93 93) u124 124)
  have good : Claims4 f s24653 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z982,Z5837,Z982,Z982⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R (R Z7179 u16 16) u80 80) u94 94),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,(R u49 Z2496 49)⟩,⟨⟨Z192,(R (R Z4846 u60 60) u124 124),Z192,Z192⟩,⟨Z1106,(R (R Z6270 u16 16) u80 80),Z1106,Z1106⟩,⟨Z1889,(R (R Z7339 u16 16) u80 80),Z1889,Z1889⟩,(R u56 Z2749 56)⟩,⟨⟨(R Z378 u16 16),(R (R Z5274 u60 60) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 Z1220 56),(R (R Z6715 u16 16) u80 80),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2067,(R Z7457 u94 94),Z2067,Z2067⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z588 u16 16),Z5630,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1381,(R (R Z6927 u16 16) u80 80),Z1381,Z1381⟩,⟨(R u43 Z2251 43),(R Z7703 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z999,Z5976,Z999,Z999⟩,⟨(R u128 Z1658 128),Z7235,(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u49 Z2530 49)⟩,⟨⟨(R u14 Z261 14),(R (R Z4886 u60 60) u124 124),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1133,Z6332,Z1133,Z1133⟩,⟨Z1966,(R (R (R Z7365 u16 16) u80 80) u94 94),Z1966,Z1966⟩,(R Z2786 u120 120)⟩,⟨⟨(R Z404 u80 80),(R (R Z5360 u60 60) u124 124),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1284,(R (R Z6776 u16 16) u80 80),Z1284,Z1284⟩,⟨(R Z2100 u120 120),Z7507,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z5685,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1414,Z6963,Z1414,Z1414⟩,⟨(R u109 Z2313 109),(R Z7788 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1022,Z6056,Z1022,Z1022⟩,⟨(R Z1780 u97 97),(R (R Z7300 u16 16) u80 80),(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u113 Z2603 113)⟩,⟨⟨Z300,(R (R Z5007 u29 29) u93 93),Z300,Z300⟩,⟨(R u23 Z1156 23),Z6432,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1994,Z7399,Z1994,Z1994⟩,(R u56 Z2843 56)⟩,⟨⟨Z483,(R (R Z5415 u60 60) u124 124),Z483,Z483⟩,⟨Z1315,Z6801,Z1315,Z1315⟩,⟨Z2205,(R Z7588 u94 94),Z2205,Z2205⟩,(R u128 Z3186 128)⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z5735 u29 29) u60 60) u93 93) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1450,(R Z7002 u94 94),Z1450,Z1450⟩,(R u45 Z2332 45),Z3572⟩⟩,⟨⟨⟨Z174,Z4743,Z174,Z174⟩,⟨(R (R (R Z1089 u81 81) u87 87) u93 93),Z6140,(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,⟨Z1853,(R (R Z7321 u16 16) u80 80),Z1853,Z1853⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨(R Z350 u87 87),(R (R Z5197 u29 29) u93 93),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1202 23),Z6552,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2050,Z7428,Z2050,Z2050⟩,Z2942⟩,⟨⟨(R u43 Z525 43),(R (R Z5485 u60 60) u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1341,(R (R Z6885 u16 16) u80 80),Z1341,Z1341⟩,⟨(R u107 Z2232 107),(R Z7643 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 Z3246 128)⟩,⟨⟨Z922,(R (R Z5793 u60 60) u124 124),Z922,Z922⟩,⟨(R u14 Z1539 14),(R (R Z7064 u16 16) u80 80),(R u14 Z1539 14),(R u14 Z1539 14)⟩,(R u45 (R u43 Z2393 43) 45),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z986 u81 81),(R (R Z5850 u60 60) u124 124),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1625,(R (R Z7186 u16 16) u80 80),Z1625,Z1625⟩,(R u113 Z2508 113)⟩,⟨⟨(R u65 Z225 65),(R (R (R (R Z4856 u29 29) u60 60) u93 93) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1110,(R (R Z6282 u16 16) u80 80),Z1110,Z1110⟩,⟨(R u109 Z1924 109),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2768⟩,⟨⟨Z383,Z5290,Z383,Z383⟩,⟨Z1241,Z6726,Z1241,Z1241⟩,⟨Z2077,Z7464,Z2077,Z2077⟩,(R Z2998 u124 124)⟩,⟨⟨Z599,(R (R Z5644 u60 60) u124 124),Z599,Z599⟩,⟨Z1388,Z6932,Z1388,Z1388⟩,⟨(R u107 Z2273 107),(R Z7739 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3817,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1003,Z6000,Z1003,Z1003⟩,⟨Z1731,Z7255,Z1731,Z1731⟩,(R u113 Z2551 113)⟩,⟨⟨Z277,(R (R Z4901 u60 60) u124 124),Z277,Z277⟩,⟨(R Z1142 u94 94),Z6352,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1976,(R (R Z7371 u16 16) u80 80),Z1976,Z1976⟩,(R u56 (R u23 Z2796 23) 56)⟩,⟨⟨(R u65 Z434 65),(R (R Z5366 u29 29) u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1302 u81 81) u93 93),Z6781,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7526,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u109 Z659 109),(R (R Z5705 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1421,Z6969,Z1421,Z1421⟩,⟨(R u109 Z2319 109),Z7819,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1028,Z6070,Z1028,Z1028⟩,⟨(R u43 Z1789 43),(R (R Z7304 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u23 Z314 23),(R (R Z5018 u60 60) u124 124),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1160 23),(R Z6458 u94 94),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2020,Z7406,Z2020,Z2020⟩,(R u56 Z2850 56)⟩,⟨⟨Z499,Z5435,Z499,Z499⟩,⟨Z1319,Z6819,Z1319,Z1319⟩,⟨(R u43 Z2214 43),(R Z7597 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3201⟩,⟨⟨(R Z772 u80 80),(R (R Z5746 u29 29) u93 93),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1461 u124 124),(R Z7007 u94 94),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u45 (R u14 Z2336 14) 45),Z3581⟩⟩,⟨⟨⟨Z179,Z4782,Z179,Z179⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R Z6170 u16 16) u80 80),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨Z1863,(R (R Z7325 u16 16) u80 80),Z1863,Z1863⟩,(R u113 Z2708 113)⟩,⟨⟨Z354,(R (R Z5211 u29 29) u93 93),Z354,Z354⟩,⟨(R u23 Z1206 23),(R Z6588 u94 94),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2054,Z7434,Z2054,Z2054⟩,Z2964⟩,⟨⟨(R u107 Z545 107),(R (R Z5506 u60 60) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1348,Z6905,Z1348,Z1348⟩,⟨(R u107 Z2236 107),(R Z7654 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u128 Z3300 128)⟩,⟨⟨Z927,(R (R Z5808 u60 60) u124 124),Z927,Z927⟩,⟨Z1579,Z7077,Z1579,Z1579⟩,(R u109 (R u107 Z2419 107) 109),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z991,(R (R Z5860 u60 60) u124 124),Z991,Z991⟩,⟨Z1636,Z7200,Z1636,Z1636⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨(R u65 Z232 65),Z4868,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1114,Z6300,Z1114,Z1114⟩,⟨(R Z1939 u97 97),(R (R Z7354 u16 16) u80 80),(R Z1939 u97 97),(R Z1939 u97 97)⟩,Z2778⟩,⟨⟨Z391,(R (R Z5304 u60 60) u124 124),Z391,Z391⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z6767 u16 16) u80 80),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2084,Z7480,Z2084,Z2084⟩,(R u43 Z3018 43)⟩,⟨⟨Z611,(R (R Z5656 u29 29) u93 93),Z611,Z611⟩,⟨Z1397,(R Z6937 u94 94),Z1397,Z1397⟩,⟨(R u45 Z2299 45),(R Z7773 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1007,Z6020,Z1007,Z1007⟩,⟨Z1768,Z7279,Z1768,Z1768⟩,(R u113 Z2555 113)⟩,⟨⟨Z289,Z4940,Z289,Z289⟩,⟨(R Z1147 u94 94),Z6380,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1985,(R (R Z7379 u16 16) u80 80),Z1985,Z1985⟩,Z2830⟩,⟨⟨(R u65 Z449 65),(R (R Z5379 u60 60) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1307,Z6788,Z1307,Z1307⟩,⟨Z2176,Z7557,Z2176,Z2176⟩,Z3158⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z5718 u29 29) u93 93),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1434,Z6977,Z1434,Z1434⟩,⟨(R u109 Z2324 109),Z7843,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3467⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨Z1032,Z6092,Z1032,Z1032⟩,⟨(R u107 Z1819 107),(R (R Z7310 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2626⟩,⟨⟨Z330,Z5034,Z330,Z330⟩,⟨(R u23 Z1164 23),Z6470,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2035,(R Z7414 u94 94),Z2035,Z2035⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R Z506 u78 78),(R (R (R (R Z5461 u29 29) u60 60) u93 93) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1323,(R Z6839 u94 94),Z1323,Z1323⟩,⟨(R u43 Z2223 43),(R Z7601 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3234 u64 64)⟩,⟨⟨Z776,(R (R Z5765 u60 60) u124 124),Z776,Z776⟩,⟨(R Z1465 u124 124),Z7032,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u109 Z2356 109),Z3615⟩⟩,⟨⟨⟨Z184,Z4804,Z184,Z184⟩,⟨Z1098,(R (R Z6244 u16 16) u80 80),Z1098,Z1098⟩,⟨Z1876,(R (R Z7329 u16 16) u80 80),Z1876,Z1876⟩,(R u113 Z2718 113)⟩,⟨⟨Z360,(R (R Z5236 u29 29) u93 93),Z360,Z360⟩,⟨(R u56 (R u23 Z1210 23) 56),Z6616,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z2058,Z7445,Z2058,Z2058⟩,Z2978⟩,⟨⟨(R u107 Z554 107),(R (R Z5600 u29 29) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1356 u94 94),(R (R Z6919 u16 16) u80 80),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2240 107),(R Z7658 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨(R Z933 u81 81),Z5818,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u23 Z1589 23),Z7110,(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R Z2456 u64 64),Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z995,Z5956,Z995,Z995⟩,⟨(R (R Z1649 u16 16) u64 64),Z7228,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u49 Z2526 49)⟩,⟨⟨Z244,Z4878,Z244,Z244⟩,⟨Z1125,Z6312,Z1125,Z1125⟩,⟨Z1959,(R (R Z7360 u16 16) u80 80),Z1959,Z1959⟩,(R Z2782 u120 120)⟩,⟨⟨(R Z400 u80 80),(R (R Z5341 u29 29) u93 93),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1276 u17 17) u29 29),(R (R Z6772 u16 16) u80 80),(R (R Z1276 u17 17) u29 29),(R (R Z1276 u17 17) u29 29)⟩,⟨Z2093,Z7502,Z2093,Z2093⟩,(R u107 Z3044 107)⟩,⟨⟨Z615,(R (R Z5662 u29 29) u93 93),Z615,Z615⟩,⟨Z1410,Z6954,Z1410,Z1410⟩,⟨(R u45 Z2309 45),(R Z7782 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3437⟩⟩,⟨⟨⟨Z87,Z3847,Z87,Z87⟩,⟨Z1017,Z6044,Z1017,Z1017⟩,⟨Z1773,(R (R Z7295 u16 16) u80 80),Z1773,Z1773⟩,(R u49 Z2579 49)⟩,⟨⟨Z296,Z4965,Z296,Z296⟩,⟨(R u23 Z1152 23),Z6412,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1990,(R (R Z7388 u16 16) u80 80),Z1990,Z1990⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨(R u14 Z472 14),Z5402,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1311,Z6796,Z1311,Z1311⟩,⟨Z2201,Z7572,Z2201,Z2201⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R u14 Z697 14) u16 16),(R (R (R (R Z5729 u29 29) u60 60) u93 93) u124 124),(R (R u14 Z697 14) u16 16),(R (R u14 Z697 14) u16 16)⟩,⟨Z1442,(R Z6992 u94 94),Z1442,Z1442⟩,(R u109 Z2328 109),Z3506⟩⟩,⟨⟨⟨Z164,Z3884,Z164,Z164⟩,⟨Z1039,Z6120,Z1039,Z1039⟩,⟨(R Z1833 u97 97),(R (R Z7315 u16 16) u80 80),(R Z1833 u97 97),(R Z1833 u97 97)⟩,Z2664⟩,⟨⟨Z341,(R (R Z5048 u60 60) u124 124),Z341,Z341⟩,⟨(R u23 Z1168 23),Z6484,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2046,Z7419,Z2046,Z2046⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z511 u78 78),Z5474,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1327,(R Z6851 u94 94),Z1327,Z1327⟩,⟨(R u107 Z2227 107),Z7609,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u128 Z3238 128)⟩,⟨⟨(R Z907 u17 17),(R (R Z5786 u60 60) u124 124),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u14 Z1535 14),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u14 Z1535 14),(R u14 Z1535 14)⟩,(R u109 Z2361 109),Z3619⟩⟩,⟨⟨⟨Z188,(R (R Z4827 u29 29) u93 93),Z188,Z188⟩,⟨Z1102,(R (R (R Z6260 u16 16) u80 80) u94 94),Z1102,Z1102⟩,⟨Z1885,(R (R (R Z7334 u16 16) u80 80) u94 94),Z1885,Z1885⟩,(R u113 Z2726 113)⟩,⟨⟨Z369,(R (R Z5258 u29 29) u93 93),Z369,Z369⟩,⟨(R u56 Z1216 56),Z6660,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2063 56),(R Z7453 u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z2990⟩,⟨⟨Z565,(R (R Z5607 u29 29) u93 93),Z565,Z565⟩,⟨Z1361,(R (R (R Z6923 u16 16) u80 80) u94 94),Z1361,Z1361⟩,⟨(R u43 Z2244 43),Z7683,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3327⟩,⟨⟨(R Z960 u17 17),Z5830,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1604,(R (R Z7175 u16 16) u80 80),Z1604,Z1604⟩,(R (R Z2460 u16 16) u64 64),Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3713,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z983 u81 81) u87 87),(R (R Z5840 u60 60) u124 124),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z7180 u16 16) u80 80),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨Z193,(R (R Z4851 u29 29) u93 93),Z193,Z193⟩,⟨Z1107,(R (R Z6274 u16 16) u80 80),Z1107,Z1107⟩,⟨Z1890,(R (R Z7340 u16 16) u80 80),Z1890,Z1890⟩,(R u56 Z2750 56)⟩,⟨⟨(R Z379 u16 16),(R (R Z5282 u60 60) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u56 Z1221 56),Z6716,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2068 56),(R Z7458 u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z590 u16 16),Z5633,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1382,(R (R Z6928 u16 16) u80 80),Z1382,Z1382⟩,⟨(R u107 Z2269 107),(R Z7733 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1000,Z5980,Z1000,Z1000⟩,⟨(R u128 Z1660 128),Z7238,(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u49 Z2532 49)⟩,⟨⟨(R u14 Z262 14),Z4887,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1134,Z6336,Z1134,Z1134⟩,⟨Z1967,(R (R (R Z7366 u16 16) u80 80) u94 94),Z1967,Z1967⟩,Z2787⟩,⟨⟨(R Z405 u80 80),Z5361,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1290,(R (R Z6777 u16 16) u80 80),Z1290,Z1290⟩,⟨(R Z2101 u120 120),(R Z7513 u94 94),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z5690 u60 60) u124 124),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1416,Z6964,Z1416,Z1416⟩,⟨(R u109 Z2315 109),(R Z7789 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,Z6064,Z1025,Z1025⟩,⟨(R Z1781 u97 97),(R (R Z7301 u16 16) u80 80),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u23 Z308 23),(R (R (R (R Z5009 u29 29) u60 60) u93 93) u124 124),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1157 23),Z6436,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1995,Z7401,Z1995,Z1995⟩,(R u56 Z2844 56)⟩,⟨⟨Z488,(R (R Z5416 u60 60) u124 124),Z488,Z488⟩,⟨Z1316,Z6802,Z1316,Z1316⟩,⟨Z2206,Z7589,Z2206,Z2206⟩,Z3189⟩,⟨⟨(R Z749 u16 16),(R (R Z5736 u29 29) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1451,(R Z7004 u94 94),Z1451,Z1451⟩,(R u45 (R u14 Z2333 14) 45),Z3575⟩⟩,⟨⟨⟨Z175,(R (R Z4748 u60 60) u124 124),Z175,Z175⟩,⟨(R (R (R Z1090 u81 81) u87 87) u93 93),Z6152,(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,⟨Z1856,(R (R Z7322 u16 16) u80 80),Z1856,Z1856⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R Z351 u87 87),(R (R Z5205 u60 60) u124 124),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1203 23),Z6556,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2051,Z7429,Z2051,Z2051⟩,Z2946⟩,⟨⟨(R u43 Z530 43),Z5489,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1342,Z6889,Z1342,Z1342⟩,⟨(R u107 Z2233 107),Z7647,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3263⟩,⟨⟨Z923,Z5794,Z923,Z923⟩,⟨Z1572,(R (R Z7065 u16 16) u80 80),Z1572,Z1572⟩,(R u45 (R u43 Z2394 43) 45),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z988 u81 81) u87 87),(R (R Z5851 u60 60) u124 124),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1626,Z7191,Z1626,Z1626⟩,(R u113 Z2511 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4857 u29 29) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1111,(R (R Z6284 u16 16) u80 80),Z1111,Z1111⟩,⟨(R u109 Z1925 109),(R (R Z7349 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2769⟩,⟨⟨Z385,(R (R Z5295 u60 60) u124 124),Z385,Z385⟩,⟨Z1244,(R (R Z6732 u16 16) u80 80),Z1244,Z1244⟩,⟨Z2079,Z7465,Z2079,Z2079⟩,Z2999⟩,⟨⟨Z605,Z5645,Z605,Z605⟩,⟨Z1391,Z6933,Z1391,Z1391⟩,⟨(R u107 Z2275 107),Z7746,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1004,Z6008,Z1004,Z1004⟩,⟨Z1742,(R Z7257 u94 94),Z1742,Z1742⟩,(R u113 Z2552 113)⟩,⟨⟨Z283,(R (R Z4902 u60 60) u124 124),Z283,Z283⟩,⟨(R Z1143 u94 94),Z6356,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1979,(R (R Z7373 u16 16) u80 80),Z1979,Z1979⟩,(R u56 (R u23 Z2797 23) 56)⟩,⟨⟨(R u65 Z437 65),(R (R Z5368 u29 29) u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1304 u81 81),Z6783,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7527,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5706 u60 60) u124 124),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1425,Z6972,Z1425,Z1425⟩,⟨(R u109 Z2320 109),Z7833,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1029,Z6072,Z1029,Z1029⟩,⟨(R u43 Z1793 43),(R (R Z7305 u16 16) u80 80),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u23 Z317 23),Z5022,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1161 23),(R Z6460 u94 94),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2021,Z7407,Z2021,Z2021⟩,(R u56 Z2852 56)⟩,⟨⟨Z500,(R (R Z5440 u60 60) u124 124),Z500,Z500⟩,⟨Z1320,(R Z6820 u94 94),Z1320,Z1320⟩,⟨(R u43 Z2218 43),(R Z7598 u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z773 u80 80),(R (R (R (R Z5750 u29 29) u60 60) u93 93) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1462 u124 124),Z7012,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 Z2337 45),Z3585⟩⟩,⟨⟨⟨Z180,(R (R Z4788 u29 29) u93 93),Z180,Z180⟩,⟨Z1095,(R (R Z6236 u16 16) u80 80),Z1095,Z1095⟩,⟨Z1869,(R (R Z7326 u16 16) u80 80),Z1869,Z1869⟩,(R u113 Z2712 113)⟩,⟨⟨Z356,Z5217,Z356,Z356⟩,⟨(R u23 Z1207 23),(R Z6592 u94 94),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u56 Z2055 56),(R Z7435 u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z2965⟩,⟨⟨(R u107 Z547 107),(R (R Z5507 u60 60) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1353,(R Z6908 u94 94),Z1353,Z1353⟩,⟨(R u107 Z2237 107),(R Z7655 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u128 Z3306 128)⟩,⟨⟨(R Z930 u81 81),Z5809,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u23 Z1580 23),Z7078,(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u109 (R u107 Z2420 107) 109),Z3671⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3759,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z992,(R (R Z5866 u60 60) u124 124),Z992,Z992⟩,⟨(R Z1646 u16 16),Z7215,(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u49 Z2523 49)⟩,⟨⟨(R u65 Z233 65),Z4871,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1115,Z6302,Z1115,Z1115⟩,⟨Z1943,(R (R Z7355 u16 16) u80 80),Z1943,Z1943⟩,Z2779⟩,⟨⟨Z392,(R (R Z5310 u60 60) u124 124),Z392,Z392⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R Z6769 u16 16) u80 80),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2086,Z7489,Z2086,Z2086⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z612 u80 80),(R (R Z5658 u29 29) u93 93),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1407,Z6941,Z1407,Z1407⟩,⟨(R u45 Z2300 45),(R Z7774 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1008,Z6032,Z1008,Z1008⟩,⟨Z1770,Z7288,Z1770,Z1770⟩,(R u113 Z2556 113)⟩,⟨⟨Z292,(R (R Z4949 u60 60) u124 124),Z292,Z292⟩,⟨(R u23 Z1149 23),Z6384,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1986,(R (R Z7383 u16 16) u80 80),Z1986,Z1986⟩,(R Z2834 u120 120)⟩,⟨⟨Z455,(R (R Z5387 u60 60) u124 124),Z455,Z455⟩,⟨Z1308,Z6789,Z1308,Z1308⟩,⟨Z2177,(R Z7569 u94 94),Z2177,Z2177⟩,Z3176⟩,⟨⟨(R (R u14 Z694 14) u16 16),(R (R Z5720 u29 29) u93 93),(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,⟨(R Z1437 u60 60),Z6978,(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u109 Z2325 109),Z3496⟩⟩,⟨⟨⟨Z158,Z3881,Z158,Z158⟩,⟨Z1033,(R (R Z6108 u16 16) u80 80),Z1033,Z1033⟩,⟨(R u107 Z1827 107),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2628⟩,⟨⟨Z331,(R (R Z5039 u60 60) u124 124),Z331,Z331⟩,⟨(R u23 Z1165 23),Z6472,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2041,Z7415,Z2041,Z2041⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R Z507 u78 78),(R (R Z5462 u29 29) u93 93),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1324,Z6840,Z1324,Z1324⟩,⟨(R u43 Z2224 43),(R Z7602 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3235 u64 64)⟩,⟨⟨Z883,(R (R Z5771 u60 60) u124 124),Z883,Z883⟩,⟨(R u14 Z1531 14),(R (R Z7054 u16 16) u80 80),(R u14 Z1531 14),(R u14 Z1531 14)⟩,(R u109 Z2357 109),Z3616⟩⟩,⟨⟨⟨Z185,Z4806,Z185,Z185⟩,⟨Z1099,(R (R Z6248 u16 16) u80 80),Z1099,Z1099⟩,⟨Z1880,(R (R Z7330 u16 16) u80 80),Z1880,Z1880⟩,(R u113 Z2719 113)⟩,⟨⟨Z363,(R (R Z5244 u60 60) u124 124),Z363,Z363⟩,⟨(R u56 (R u23 Z1211 23) 56),Z6618,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R u56 Z2059 56),Z7448,(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z2979⟩,⟨⟨(R u107 Z556 107),(R (R Z5601 u29 29) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1358 u94 94),(R (R Z6920 u16 16) u80 80),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2241 107),Z7664,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨(R Z934 u81 81),(R (R Z5820 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u23 Z1590 23),(R Z7139 u94 94),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R Z2457 u16 16),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z996,Z5960,Z996,Z996⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7229 u94 94),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2527 49)⟩,⟨⟨Z247,(R (R Z4880 u60 60) u124 124),Z247,Z247⟩,⟨Z1127,(R Z6314 u94 94),Z1127,Z1127⟩,⟨Z1962,(R (R (R Z7362 u16 16) u80 80) u94 94),Z1962,Z1962⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z401 u80 80),(R (R Z5349 u60 60) u124 124),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1278 u17 17),(R (R Z6773 u16 16) u80 80),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R Z2096 u120 120),(R Z7503 u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z616 u80 80),(R (R Z5669 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1411,Z6959,Z1411,Z1411⟩,⟨(R u45 Z2310 45),(R Z7783 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3848,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1018,Z6048,Z1018,Z1018⟩,⟨Z1774,(R (R Z7296 u16 16) u80 80),Z1774,Z1774⟩,(R u49 Z2587 49)⟩,⟨⟨(R Z297 u78 78),(R (R Z4988 u60 60) u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1153 23),(R Z6416 u94 94),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1991,(R (R Z7389 u16 16) u80 80),Z1991,Z1991⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨Z475,(R (R Z5405 u60 60) u124 124),Z475,Z475⟩,⟨Z1312,(R Z6797 u94 94),Z1312,Z1312⟩,⟨Z2202,Z7573,Z2202,Z2202⟩,(R Z3182 u64 64)⟩,⟨⟨Z724,(R (R Z5730 u29 29) u93 93),Z724,Z724⟩,⟨Z1444,Z6996,Z1444,Z1444⟩,Z2329,Z3536⟩⟩,⟨⟨⟨Z165,Z3885,Z165,Z165⟩,⟨Z1040,Z6124,Z1040,Z1040⟩,⟨Z1837,(R (R Z7316 u16 16) u80 80),Z1837,Z1837⟩,Z2670⟩,⟨⟨Z344,(R (R Z5054 u60 60) u124 124),Z344,Z344⟩,⟨(R u23 Z1172 23),Z6528,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2047,Z7420,Z2047,Z2047⟩,(R u113 Z2924 113)⟩,⟨⟨Z512,Z5476,Z512,Z512⟩,⟨Z1335,(R Z6854 u94 94),Z1335,Z1335⟩,⟨(R u107 Z2228 107),Z7624,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 Z3239 128)⟩,⟨⟨(R Z908 u17 17),(R (R Z5787 u60 60) u124 124),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u14 Z1536 14),(R (R Z7060 u16 16) u80 80),(R u14 Z1536 14),(R u14 Z1536 14)⟩,(R u109 Z2363 109),Z3620⟩⟩,⟨⟨⟨Z189,Z4833,Z189,Z189⟩,⟨Z1103,(R (R Z6262 u16 16) u80 80),Z1103,Z1103⟩,⟨Z1886,(R (R Z7335 u16 16) u80 80),Z1886,Z1886⟩,Z2731⟩,⟨⟨Z372,(R (R Z5263 u29 29) u93 93),Z372,Z372⟩,⟨(R u56 Z1217 56),Z6664,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2064,(R Z7454 u94 94),Z2064,Z2064⟩,Z2991⟩,⟨⟨Z579,(R (R Z5614 u60 60) u124 124),Z579,Z579⟩,⟨Z1362,(R (R Z6924 u16 16) u80 80),Z1362,Z1362⟩,⟨(R u43 Z2246 43),(R Z7688 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3328⟩,⟨⟨Z970,Z5831,Z970,Z970⟩,⟨Z1605,(R (R Z7176 u16 16) u80 80),Z1605,Z1605⟩,(R u128 Z2478 128),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3715,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z984 u81 81) u87 87),(R (R Z5844 u60 60) u124 124),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R Z1623 u87 87),(R (R Z7182 u16 16) u80 80),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u113 Z2506 113)⟩,⟨⟨(R u1 Z200 1),(R (R Z4852 u29 29) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1108,(R (R Z6276 u16 16) u80 80),Z1108,Z1108⟩,⟨(R u45 Z1892 45),(R (R Z7341 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2754⟩,⟨⟨Z380,Z5287,Z380,Z380⟩,⟨Z1238,Z6717,Z1238,Z1238⟩,⟨(R u56 Z2069 56),(R Z7459 u94 94),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z591 u16 16),(R (R Z5635 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1383,(R (R Z6929 u16 16) u80 80),Z1383,Z1383⟩,⟨(R u107 Z2270 107),(R Z7736 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1001,Z5984,Z1001,Z1001⟩,⟨(R u128 Z1669 128),Z7246,(R u128 Z1669 128),(R u128 Z1669 128)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u14 Z267 14),(R (R Z4895 u60 60) u124 124),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1137,Z6340,Z1137,Z1137⟩,⟨Z1969,(R (R (R Z7367 u16 16) u80 80) u94 94),Z1969,Z1969⟩,(R u56 Z2789 56)⟩,⟨⟨(R u1 Z414 1),Z5362,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1296,Z6779,Z1296,Z1296⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7522 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z5691,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1418,Z6966,Z1418,Z1418⟩,⟨(R u109 Z2316 109),(R Z7791 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1026,(R Z6066 u94 94),Z1026,Z1026⟩,⟨(R Z1782 u97 97),(R (R Z7302 u16 16) u80 80),(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u113 Z2605 113)⟩,⟨⟨Z309,(R (R Z5010 u29 29) u93 93),Z309,Z309⟩,⟨(R u23 Z1158 23),Z6440,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2017,(R Z7402 u94 94),Z2017,Z2017⟩,(R u56 Z2846 56)⟩,⟨⟨Z489,Z5417,Z489,Z489⟩,⟨Z1317,Z6808,Z1317,Z1317⟩,⟨(R u43 Z2212 43),Z7592,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u128 Z3195 128)⟩,⟨⟨Z750,(R (R (R (R Z5740 u29 29) u60 60) u93 93) u124 124),Z750,Z750⟩,⟨Z1453,(R Z7005 u94 94),Z1453,Z1453⟩,(R u45 Z2334 45),Z3578⟩⟩,⟨⟨⟨Z176,Z4771,Z176,Z176⟩,⟨(R (R Z1091 u81 81) u87 87),Z6156,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1858,(R (R (R Z7323 u16 16) u80 80) u94 94),Z1858,Z1858⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z352 u87 87),Z5206,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1204 23),Z6560,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u56 Z2052 56),Z7430,(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z2953⟩,⟨⟨(R u43 Z531 43),(R (R Z5500 u60 60) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1343,(R (R Z6901 u16 16) u80 80),Z1343,Z1343⟩,⟨(R u107 Z2234 107),Z7648,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 Z3293 128)⟩,⟨⟨Z924,Z5797,Z924,Z924⟩,⟨(R u23 Z1577 23),Z7069,(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u45 (R u43 Z2395 43) 45),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,Z5852,Z989,Z989⟩,⟨Z1627,Z7192,Z1627,Z1627⟩,(R u113 Z2512 113)⟩,⟨⟨(R u65 Z227 65),Z4860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1112,(R (R Z6286 u16 16) u80 80),Z1112,Z1112⟩,⟨(R u109 Z1930 109),(R (R Z7351 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2770⟩,⟨⟨Z386,Z5296,Z386,Z386⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z6764 u16 16) u80 80),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2080,Z7466,Z2080,Z2080⟩,(R u43 Z3011 43)⟩,⟨⟨Z606,(R (R Z5650 u60 60) u124 124),Z606,Z606⟩,⟨Z1394,Z6934,Z1394,Z1394⟩,⟨(R u107 Z2277 107),Z7759,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1005,Z6012,Z1005,Z1005⟩,⟨(R Z1754 u33 33),(R Z7261 u94 94),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u113 Z2553 113)⟩,⟨⟨Z285,(R (R Z4926 u29 29) u93 93),Z285,Z285⟩,⟨(R Z1145 u94 94),Z6364,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1981,(R (R Z7374 u16 16) u80 80),Z1981,Z1981⟩,(R u23 Z2807 23)⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5370 u29 29) u60 60) u93 93) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1305 u81 81) u93 93),(R Z6784 u94 94),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2155,(R Z7534 u94 94),Z2155,Z2155⟩,(R u109 Z3145 109)⟩,⟨⟨(R u14 Z688 14),(R (R (R (R Z5714 u29 29) u60 60) u93 93) u124 124),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1427,(R Z6973 u94 94),Z1427,Z1427⟩,⟨(R u109 Z2321 109),Z7837,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1030,Z6084,Z1030,Z1030⟩,⟨(R u107 Z1815 107),(R (R Z7307 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u23 Z320 23),(R (R Z5026 u60 60) u124 124),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1162 23),Z6462,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2029,Z7411,Z2029,Z2029⟩,(R u56 Z2853 56)⟩,⟨⟨Z501,Z5441,Z501,Z501⟩,⟨Z1321,Z6824,Z1321,Z1321⟩,⟨(R u43 Z2221 43),(R Z7599 u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3211⟩,⟨⟨(R Z774 u80 80),(R (R (R (R Z5751 u29 29) u60 60) u93 93) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1463 u124 124),Z7027,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u45 (R u14 Z2338 14) 45),Z3613⟩⟩,⟨⟨⟨Z181,Z4789,Z181,Z181⟩,⟨Z1096,(R (R Z6240 u16 16) u80 80),Z1096,Z1096⟩,⟨Z1873,(R (R Z7327 u16 16) u80 80),Z1873,Z1873⟩,(R u113 Z2713 113)⟩,⟨⟨Z357,(R (R Z5219 u60 60) u124 124),Z357,Z357⟩,⟨(R u56 (R u23 Z1208 23) 56),(R Z6594 u94 94),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z2056,Z7442,Z2056,Z2056⟩,(R Z2968 u60 60)⟩,⟨⟨(R u107 Z548 107),(R (R Z5587 u29 29) u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1354 u94 94),(R (R Z6917 u16 16) u80 80),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2238 107),(R Z7656 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨(R Z931 u81 81),(R (R Z5814 u60 60) u124 124),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u23 Z1581 23),(R Z7098 u94 94),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u109 (R u107 Z2421 107) 109),Z3672⟩⟩⟩,⟨⟨⟨⟨Z35,Z3760,Z35,Z35⟩,⟨Z993,(R (R Z5867 u60 60) u124 124),Z993,Z993⟩,⟨(R Z1647 u64 64),(R Z7218 u94 94),(R Z1647 u64 64),(R Z1647 u64 64)⟩,(R u49 Z2524 49)⟩,⟨⟨(R u65 Z237 65),Z4874,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1122,Z6304,Z1122,Z1122⟩,⟨Z1955,(R (R Z7357 u16 16) u80 80),Z1955,Z1955⟩,Z2780⟩,⟨⟨Z395,(R (R Z5311 u60 60) u124 124),Z395,Z395⟩,⟨(R Z1253 u120 120),(R (R (R Z6770 u16 16) u80 80) u94 94),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2088,(R Z7492 u94 94),Z2088,Z2088⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z613 u80 80),(R (R (R (R Z5660 u29 29) u60 60) u93 93) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1408,Z6942,Z1408,Z1408⟩,⟨(R u45 Z2301 45),(R Z7778 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3842,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1009,(R (R Z6040 u16 16) u80 80),Z1009,Z1009⟩,⟨Z1771,(R (R Z7293 u16 16) u80 80),Z1771,Z1771⟩,(R u113 Z2557 113)⟩,⟨⟨(R Z294 u78 78),Z4950,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1150 23),Z6392,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1988,(R (R Z7384 u16 16) u80 80),Z1988,Z1988⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨Z459,(R (R Z5394 u60 60) u124 124),Z459,Z459⟩,⟨Z1309,Z6794,Z1309,Z1309⟩,⟨Z2178,Z7570,Z2178,Z2178⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R u14 Z695 14) u16 16),(R (R (R (R Z5722 u29 29) u60 60) u93 93) u124 124),(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,⟨Z1440,Z6979,Z1440,Z1440⟩,(R u109 Z2326 109),Z3498⟩⟩,⟨⟨⟨Z159,Z3882,Z159,Z159⟩,⟨Z1036,Z6112,Z1036,Z1036⟩,⟨(R u107 Z1828 107),(R (R Z7312 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u56 Z2647 56)⟩,⟨⟨Z333,Z5040,Z333,Z333⟩,⟨(R u23 Z1166 23),Z6476,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2043,Z7417,Z2043,Z2043⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R Z508 u78 78),(R (R Z5463 u29 29) u93 93),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1325,Z6843,Z1325,Z1325⟩,⟨(R u43 Z2225 43),(R Z7603 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3236 u64 64)⟩,⟨⟨Z894,(R (R Z5776 u60 60) u124 124),Z894,Z894⟩,⟨Z1532,(R (R Z7056 u16 16) u80 80),Z1532,Z1532⟩,(R u109 Z2358 109),Z3617⟩⟩,⟨⟨⟨Z186,Z4808,Z186,Z186⟩,⟨Z1100,(R (R Z6256 u16 16) u80 80),Z1100,Z1100⟩,⟨Z1882,(R (R Z7332 u16 16) u80 80),Z1882,Z1882⟩,(R u113 Z2720 113)⟩,⟨⟨Z365,(R (R Z5247 u29 29) u93 93),Z365,Z365⟩,⟨(R u56 Z1214 56),Z6620,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2060,Z7449,Z2060,Z2060⟩,Z2982⟩,⟨⟨(R u107 Z557 107),(R (R Z5603 u29 29) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1359 u94 94),(R (R Z6921 u16 16) u80 80),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2242,Z7669,Z2242,Z2242⟩,Z3317⟩,⟨⟨Z936,(R (R Z5825 u60 60) u124 124),Z936,Z936⟩,⟨Z1591,(R Z7141 u94 94),Z1591,Z1591⟩,(R (R Z2458 u16 16) u64 64),Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z997,(R (R Z5968 u16 16) u80 80),Z997,Z997⟩,⟨(R (R Z1651 u16 16) u64 64),Z7233,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R u49 Z2528 49)⟩,⟨⟨(R u14 Z249 14),Z4881,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1128,(R Z6316 u94 94),Z1128,Z1128⟩,⟨Z1964,(R (R (R Z7363 u16 16) u80 80) u94 94),Z1964,Z1964⟩,(R Z2784 u120 120)⟩,⟨⟨Z402,Z5350,Z402,Z402⟩,⟨(R (R Z1279 u17 17) u29 29),(R (R Z6774 u16 16) u80 80),(R (R Z1279 u17 17) u29 29),(R (R Z1279 u17 17) u29 29)⟩,⟨(R Z2098 u120 120),Z7504,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z617 u80 80),(R (R Z5677 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1412,Z6961,Z1412,Z1412⟩,⟨(R u45 Z2311 45),(R Z7784 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1019,Z6052,Z1019,Z1019⟩,⟨Z1775,(R (R Z7297 u16 16) u80 80),Z1775,Z1775⟩,(R u49 Z2591 49)⟩,⟨⟨(R Z298 u78 78),(R (R Z4999 u60 60) u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1154 23),Z6420,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1992,(R (R Z7392 u16 16) u80 80),Z1992,Z1992⟩,(R Z2839 u87 87)⟩,⟨⟨(R u14 Z477 14),(R (R Z5409 u60 60) u124 124),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1313,Z6798,Z1313,Z1313⟩,⟨Z2203,Z7575,Z2203,Z2203⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z5731 u29 29) u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1445,Z6997,Z1445,Z1445⟩,(R u45 Z2330 45),Z3540⟩⟩,⟨⟨⟨Z172,Z3886,Z172,Z172⟩,⟨Z1041,Z6132,Z1041,Z1041⟩,⟨Z1849,(R (R Z7317 u16 16) u80 80),Z1849,Z1849⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R Z347 u87 87),(R (R Z5055 u60 60) u124 124),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1173 23),Z6540,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2048,Z7424,Z2048,Z2048⟩,(R u113 Z2928 113)⟩,⟨⟨(R u43 Z519 43),(R (R Z5478 u60 60) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1336,Z6858,Z1336,Z1336⟩,⟨(R u107 Z2229 107),Z7633,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 Z3241 128)⟩,⟨⟨Z920,Z5789,Z920,Z920⟩,⟨Z1537,(R (R Z7062 u16 16) u80 80),Z1537,Z1537⟩,(R Z2381 u78 78),Z3632⟩⟩,⟨⟨⟨Z190,(R (R Z4835 u60 60) u124 124),Z190,Z190⟩,⟨Z1104,(R (R Z6264 u16 16) u80 80),Z1104,Z1104⟩,⟨Z1887,(R (R Z7337 u16 16) u80 80),Z1887,Z1887⟩,Z2734⟩,⟨⟨(R Z375 u16 16),(R (R (R (R Z5265 u29 29) u60 60) u93 93) u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1218,Z6676,Z1218,Z1218⟩,⟨(R u56 Z2065 56),(R Z7455 u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z2992⟩,⟨⟨(R Z586 u16 16),(R (R Z5622 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1365,(R (R Z6925 u16 16) u80 80),Z1365,Z1365⟩,⟨(R u43 Z2247 43),Z7695,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3337⟩,⟨⟨Z971,(R (R Z5835 u60 60) u124 124),Z971,Z971⟩,⟨Z1608,(R (R Z7177 u16 16) u80 80),Z1608,Z1608⟩,(R Z2483 u80 80),Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z985 u81 81) u87 87),Z5846,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z7184 u16 16) u80 80),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,(R u113 Z2507 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4854 u29 29) u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1109,(R (R Z6280 u16 16) u80 80),Z1109,Z1109⟩,⟨(R u109 Z1918 109),(R (R Z7343 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2759⟩,⟨⟨Z382,(R (R Z5289 u60 60) u124 124),Z382,Z382⟩,⟨Z1239,Z6721,Z1239,Z1239⟩,⟨Z2076,Z7463,Z2076,Z2076⟩,Z2997⟩,⟨⟨Z593,(R (R Z5640 u60 60) u124 124),Z593,Z593⟩,⟨Z1385,(R (R Z6930 u16 16) u80 80),Z1385,Z1385⟩,⟨(R u107 Z2272 107),(R Z7737 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1002,Z5992,Z1002,Z1002⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z7248 u94 94),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,(R u113 Z2550 113)⟩,⟨⟨Z276,Z4896,Z276,Z276⟩,⟨Z1140,Z6344,Z1140,Z1140⟩,⟨Z1975,(R (R (R Z7368 u16 16) u80 80) u94 94),Z1975,Z1975⟩,(R u56 Z2795 56)⟩,⟨⟨(R u1 Z423 1),(R (R Z5364 u29 29) u93 93),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1301 u81 81) u93 93),Z6780,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7523,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u109 Z657 109),(R (R Z5699 u60 60) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1419,Z6967,Z1419,Z1419⟩,⟨(R u109 Z2317 109),(R Z7792 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1027,(R Z6068 u94 94),Z1027,Z1027⟩,⟨Z1784,(R (R Z7303 u16 16) u80 80),Z1784,Z1784⟩,(R u113 Z2612 113)⟩,⟨⟨(R u23 Z310 23),(R (R Z5011 u29 29) u93 93),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1159 23),Z6456,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2018,Z7405,Z2018,Z2018⟩,(R u56 Z2847 56)⟩,⟨⟨Z495,(R (R Z5432 u29 29) u93 93),Z495,Z495⟩,⟨Z1318,Z6813,Z1318,Z1318⟩,⟨(R u43 Z2213 43),Z7593,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u128 Z3198 128)⟩,⟨⟨Z764,(R (R (R (R Z5744 u29 29) u60 60) u93 93) u124 124),Z764,Z764⟩,⟨Z1456,(R Z7006 u94 94),Z1456,Z1456⟩,(R u45 Z2335 45),Z3579⟩⟩,⟨⟨⟨Z178,(R (R Z4781 u60 60) u124 124),Z178,Z178⟩,⟨(R (R Z1093 u81 81) u93 93),Z6160,(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1859,(R (R Z7324 u16 16) u80 80),Z1859,Z1859⟩,(R u49 Z2693 49)⟩,⟨⟨Z353,Z5207,Z353,Z353⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z6572 u94 94),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z2053,Z7431,Z2053,Z2053⟩,Z2963⟩,⟨⟨(R u107 Z542 107),Z5502,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1347,Z6904,Z1347,Z1347⟩,⟨(R u107 Z2235 107),(R Z7653 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u128 Z3294 128)⟩,⟨⟨Z926,(R (R Z5799 u60 60) u124 124),Z926,Z926⟩,⟨Z1578,(R Z7073 u94 94),Z1578,Z1578⟩,(R u109 (R u107 Z2409 107) 109),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,(R (R Z5854 u60 60) u124 124),Z990,Z990⟩,⟨Z1630,(R Z7193 u94 94),Z1630,Z1630⟩,(R u113 Z2515 113)⟩,⟨⟨(R u65 Z231 65),(R (R Z4865 u60 60) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1113,Z6296,Z1113,Z1113⟩,⟨(R u109 Z1931 109),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2777⟩,⟨⟨Z389,(R (R Z5300 u60 60) u124 124),Z389,Z389⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z6766 u16 16) u80 80),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2082,Z7479,Z2082,Z2082⟩,(R u43 Z3016 43)⟩,⟨⟨Z607,(R (R Z5651 u60 60) u124 124),Z607,Z607⟩,⟨Z1395,Z6936,Z1395,Z1395⟩,⟨(R Z2294 u124 124),(R Z7772 u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1006,Z6016,Z1006,Z1006⟩,⟨(R Z1755 u33 33),(R Z7263 u94 94),(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u113 Z2554 113)⟩,⟨⟨Z286,(R (R Z4934 u60 60) u124 124),Z286,Z286⟩,⟨(R Z1146 u94 94),Z6372,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1982,(R (R Z7377 u16 16) u80 80),Z1982,Z1982⟩,Z2827⟩,⟨⟨(R u65 Z446 65),(R (R Z5372 u29 29) u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1306 u81 81) u93 93),Z6785,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2175,(R Z7537 u94 94),Z2175,Z2175⟩,(R Z3153 u93 93)⟩,⟨⟨(R (R u14 Z692 14) u16 16),(R (R Z5716 u29 29) u93 93),(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,⟨Z1430,Z6975,Z1430,Z1430⟩,⟨(R u109 Z2323 109),Z7838,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3465⟩⟩,⟨⟨⟨Z139,Z3879,Z139,Z139⟩,⟨Z1031,Z6088,Z1031,Z1031⟩,⟨(R u107 Z1818 107),(R (R Z7308 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2617 113)⟩,⟨⟨Z328,(R (R Z5033 u60 60) u124 124),Z328,Z328⟩,⟨(R u23 Z1163 23),Z6464,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2032,Z7413,Z2032,Z2032⟩,(R u56 Z2859 56)⟩,⟨⟨Z505,(R (R Z5443 u29 29) u93 93),Z505,Z505⟩,⟨Z1322,Z6829,Z1322,Z1322⟩,⟨(R u43 Z2222 43),(R Z7600 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z775 u80 80),(R (R Z5758 u60 60) u124 124),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1464 u124 124),Z7031,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u45 (R u14 Z2339 14) 45),Z3614⟩⟩,⟨⟨⟨Z183,(R (R Z4802 u29 29) u93 93),Z183,Z183⟩,⟨Z1097,(R (R Z6242 u16 16) u80 80),Z1097,Z1097⟩,⟨Z1875,(R (R Z7328 u16 16) u80 80),Z1875,Z1875⟩,(R u113 Z2714 113)⟩,⟨⟨Z359,Z5221,Z359,Z359⟩,⟨(R u23 Z1209 23),Z6612,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u56 Z2057 56),(R Z7444 u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R Z2972 u60 60)⟩,⟨⟨(R u107 Z551 107),(R (R Z5595 u60 60) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1355 u94 94),(R (R Z6918 u16 16) u80 80),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2239 107),(R Z7657 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨(R Z932 u81 81),(R (R Z5815 u60 60) u124 124),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1582,Z7103,Z1582,Z1582⟩,Z2435,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3761,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z994,(R (R Z5872 u60 60) u124 124),Z994,Z994⟩,⟨(R (R Z1648 u16 16) u64 64),Z7227,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u49 Z2525 49)⟩,⟨⟨(R u65 Z239 65),Z4876,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1124,Z6308,Z1124,Z1124⟩,⟨Z1956,(R (R Z7358 u16 16) u80 80),Z1956,Z1956⟩,(R Z2781 u120 120)⟩,⟨⟨Z398,(R (R Z5324 u60 60) u124 124),Z398,Z398⟩,⟨Z1254,(R (R Z6771 u16 16) u80 80),Z1254,Z1254⟩,⟨Z2090,Z7496,Z2090,Z2090⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z614 u80 80),(R (R Z5661 u29 29) u93 93),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1409,Z6949,Z1409,Z1409⟩,⟨(R u45 Z2308 45),(R Z7780 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3843,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1016,Z6042,Z1016,Z1016⟩,⟨Z1772,(R (R Z7294 u16 16) u80 80),Z1772,Z1772⟩,(R u113 Z2558 113)⟩,⟨⟨(R Z295 u78 78),(R (R Z4963 u60 60) u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1151 23),Z6404,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1989,(R (R Z7385 u16 16) u80 80),Z1989,Z1989⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨(R u14 Z471 14),(R (R Z5400 u60 60) u124 124),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1310,Z6795,Z1310,Z1310⟩,⟨Z2196,Z7571,Z2196,Z2196⟩,(R Z3180 u64 64)⟩,⟨⟨(R u14 Z696 14),(R (R Z5724 u29 29) u93 93),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1441,Z6980,Z1441,Z1441⟩,(R u109 Z2327 109),Z3505⟩⟩,⟨⟨⟨Z160,Z3883,Z160,Z160⟩,⟨Z1037,Z6116,Z1037,Z1037⟩,⟨(R u107 Z1830 107),(R (R Z7314 u16 16) u80 80),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R Z2652 u60 60)⟩,⟨⟨Z335,(R (R Z5044 u60 60) u124 124),Z335,Z335⟩,⟨(R u23 Z1167 23),Z6480,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2044,Z7418,Z2044,Z2044⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z510 u78 78),(R (R Z5470 u60 60) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1326,Z6844,Z1326,Z1326⟩,⟨(R u107 Z2226 107),Z7608,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3237⟩,⟨⟨(R Z906 u17 17),(R (R Z5780 u60 60) u124 124),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u14 Z1533 14),(R (R Z7058 u16 16) u80 80),(R u14 Z1533 14),(R u14 Z1533 14)⟩,(R u109 Z2360 109),Z3618⟩⟩,⟨⟨⟨Z187,(R (R Z4810 u60 60) u124 124),Z187,Z187⟩,⟨Z1101,(R (R (R Z6258 u16 16) u80 80) u94 94),Z1101,Z1101⟩,⟨Z1884,(R (R Z7333 u16 16) u80 80),Z1884,Z1884⟩,(R u113 Z2725 113)⟩,⟨⟨Z366,(R (R Z5255 u60 60) u124 124),Z366,Z366⟩,⟨Z1215,Z6656,Z1215,Z1215⟩,⟨(R u56 Z2061 56),Z7451,(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z2989⟩,⟨⟨(R u107 Z558 107),(R (R (R (R Z5605 u29 29) u60 60) u93 93) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1360,(R (R Z6922 u16 16) u80 80),Z1360,Z1360⟩,⟨(R u43 Z2243 43),Z7678,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3325⟩,⟨⟨(R u23 Z941 23),(R (R Z5829 u60 60) u124 124),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u23 Z1592 23),(R (R Z7173 u16 16) u80 80),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R (R Z2459 u16 16) u64 64),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z998,Z5972,Z998,Z998⟩,⟨Z1656,Z7234,Z1656,Z1656⟩,(R u49 Z2529 49)⟩,⟨⟨(R u14 Z258 14),Z4884,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1131,Z6320,Z1131,Z1131⟩,⟨Z1965,(R (R (R Z7364 u16 16) u80 80) u94 94),Z1965,Z1965⟩,Z2785⟩,⟨⟨(R Z403 u80 80),(R (R Z5352 u29 29) u93 93),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1283,(R (R Z6775 u16 16) u80 80),Z1283,Z1283⟩,⟨(R Z2099 u120 120),Z7506,(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3105⟩,⟨⟨Z618,(R (R Z5684 u60 60) u124 124),Z618,Z618⟩,⟨Z1413,(R Z6962 u94 94),Z1413,Z1413⟩,⟨(R u45 Z2312 45),(R Z7787 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1021,Z6054,Z1021,Z1021⟩,⟨(R Z1779 u97 97),(R (R (R Z7298 u16 16) u80 80) u94 94),(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z299 u78 78),Z5000,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1155 23),Z6428,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1993,Z7398,Z1993,Z1993⟩,(R u56 Z2841 56)⟩,⟨⟨(R u14 Z478 14),Z5411,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1314,Z6800,Z1314,Z1314⟩,⟨Z2204,Z7576,Z2204,Z2204⟩,(R u128 Z3185 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z5733 u29 29) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1447,(R Z7001 u94 94),Z1447,Z1447⟩,(R u45 Z2331 45),Z3553⟩⟩,⟨⟨⟨Z173,Z4739,Z173,Z173⟩,⟨Z1042,Z6138,Z1042,Z1042⟩,⟨Z1850,(R (R Z7320 u16 16) u80 80),Z1850,Z1850⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R Z349 u87 87),Z5196,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1201,Z6548,Z1201,Z1201⟩,⟨Z2049,(R Z7425 u94 94),Z2049,Z2049⟩,(R u113 Z2937 113)⟩,⟨⟨(R u43 Z522 43),Z5483,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1337,Z6874,Z1337,Z1337⟩,⟨(R u107 Z2230 107),(R Z7634 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 Z3244 128)⟩,⟨⟨Z921,Z5791,Z921,Z921⟩,⟨(R u14 Z1538 14),(R (R Z7063 u16 16) u80 80),(R u14 Z1538 14),(R u14 Z1538 14)⟩,(R u45 (R u43 Z2383 43) 45),Z3633⟩⟩,⟨⟨⟨Z191,Z4841,Z191,Z191⟩,⟨Z1105,(R (R Z6266 u16 16) u80 80),Z1105,Z1105⟩,⟨Z1888,(R (R Z7338 u16 16) u80 80),Z1888,Z1888⟩,(R u56 Z2748 56)⟩,⟨⟨(R Z377 u16 16),(R (R Z5267 u29 29) u93 93),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1219 56),Z6680,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2066 56),(R Z7456 u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z587 u16 16),(R (R Z5629 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1371,(R (R Z6926 u16 16) u80 80),Z1371,Z1371⟩,⟨(R u43 Z2249 43),(R Z7697 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3339⟩,⟨⟨Z972,(R (R Z5836 u60 60) u124 124),Z972,Z972⟩,⟨Z1617,(R (R Z7178 u16 16) u80 80),Z1617,Z1617⟩,(R u49 Z2490 49),Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24653 ok24653)
