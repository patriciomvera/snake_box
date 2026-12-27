import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s28095 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 91277957943850287122169870) (lf 8265006119719660945432) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5302231115) (lf 116009617293350) (lf 5302231115) (lf 5302231115)) (node (lf 16040943823) (lf 1071946878650122276) (lf 16040943823) (lf 16040943823))) (node (node (lf 109961364447364) (lf 918841536971112478) (lf 109961364447364) (lf 109961364447364)) (node (lf 31339772796967) (lf 9298086841542593069086) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 1062972120357503038) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926621122665) (lf 828755793951522858) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1253401) (lf 10201530392) (lf 1253401) (lf 1253401)) (node (lf 8389107771) (lf 900815591039369262) (lf 8389107771) (lf 8389107771)) (node (lf 2056347) (lf 8707691939896383438856) (lf 2056347) (lf 2056347)) (node (lf 3219847) (lf 882806686598266936) (lf 3219847) (lf 3219847))) (node (node (lf 819750800901554310) (lf 112163608428616) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1153027620231119024) (lf 1004380791356112904) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547813) (lf 8707718964792682594318) (lf 16443547813) (lf 16443547813)) (lf 3293511))) (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 131404458746027) (lf 9298167903037351002136) (lf 131404458746027) (lf 131404458746027)) (node (lf 12249052440094493458500) (lf 950373881993625642) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15906709713) (lf 9445804912619148918820) (lf 15906709713) (lf 15906709713))) (node (node (lf 96217938911371) (lf 1135014320159031342) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015642742935) (lf 95665967710248) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827033) (lf 1153055659991761012) (lf 1827033) (lf 1827033)) (node (lf 16980598971) (lf 1153014971685634090) (lf 16980598971) (lf 16980598971))) (node (node (lf 972878684850651272) (lf 11677319208) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 69823216705583) (lf 7822284280641524072506) (lf 69823216705583) (lf 69823216705583)) (node (lf 8657838161) (lf 8707745983091911983112) (lf 8657838161) (lf 8657838161)) (node (lf 3424537) (lf 9003074058645175894072) (lf 3424537) (lf 3424537))) (node (node (lf 26940786647049) (lf 138552290541646) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377247941) (lf 950349690858405902) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 9445561709443177447444) (lf 15503777959) (lf 15503777959)) (lf 3424597))) (node (node (node (lf 1613957) (lf 13087801408) (lf 1613957) (lf 1613957)) (node (lf 4362477609) (lf 8264925058224903012382) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092566125297862) (lf 1004417077924724784) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111830139851395719213236274) (lf 828753594928267302) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12013723795) (lf 107215269593152) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023577) (lf 105561572507688) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901717) (lf 9445471630853560107016) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245805) (lf 828759092486406192) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86441664369572064459407374) (lf 112161863598126) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911243935) (lf 900825487046672448) (lf 105015911243935) (lf 105015911243935)) (node (lf 1876163) (lf 6272559595874242691086) (lf 1876163) (lf 1876163)) (node (lf 3326247) (lf 1062977062656868412) (lf 3326247) (lf 3326247))) (node (node (lf 1053944579064422562) (lf 7379409281792660979736) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15503777927) (lf 116008409333780) (lf 15503777927) (lf 15503777927)) (node (lf 109412288176133265261412394) (lf 6494019616045590200356) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3440993))) (node (node (node (lf 11208417415) (lf 16912769148) (lf 11208417415) (lf 11208417415)) (node (lf 12416606357) (lf 7379562407478526738462) (lf 12416606357) (lf 12416606357)) (node (lf 15101206735) (lf 116011630624828) (lf 15101206735) (lf 15101206735)) (node (lf 139104664576213) (lf 8560226090190170095654) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295441557) (lf 1135030264486920288) (lf 14295441557) (lf 14295441557)) (node (lf 34638576115755) (lf 8456699944) (lf 34638576115755) (lf 34638576115755)) (node (lf 761931) (lf 8707628889501600137224) (lf 761931) (lf 761931)) (node (lf 70927023841377) (lf 9002866888664269963312) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1400995) (lf 105565599039546) (lf 1400995) (lf 1400995)) (node (lf 70922862583857) (lf 9298077857433082495048) (lf 70922862583857) (lf 70922862583857)) (node (lf 7047258181) (lf 792711603769704462) (lf 7047258181) (lf 7047258181)) (node (lf 3211577) (lf 9445777908613570691140) (lf 3211577) (lf 3211577))) (node (node (lf 34637904994347) (lf 6862972505321892069400) (lf 34637904994347) (lf 34637904994347)) (node (lf 110514274869385) (lf 1004407181514620964) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726093) (lf 8781442902787499622436) (lf 15906726093) (lf 15906726093)) (lf 3195245)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318524510351) (lf 7822320290746845429784) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893214411) (lf 1062972118746890278) (lf 13893214411) (lf 13893214411)) (node (lf 16040714415) (lf 8560145024297365651492) (lf 16040714415) (lf 16040714415))) (node (node (lf 1400971) (lf 107212987940894) (lf 1400971) (lf 1400971)) (node (lf 65425170161703) (lf 1008893186003435550) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704470204565) (lf 1062965523690389572) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926621024313) (lf 8560118005998136262698) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 3825410069) (lf 95668115193886) (lf 3825410069) (lf 3825410069)) (node (lf 35738356244527) (lf 1135002771931463726) (lf 35738356244527) (lf 35738356244527)) (node (lf 8389402717) (lf 882780298319200264) (lf 8389402717) (lf 8389402717)) (node (lf 3326211) (lf 1071957873766400056) (lf 3326211) (lf 3326211))) (node (node (lf 8486322024707295297670) (lf 13422755912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565315) (lf 950352988990685192) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 6272631656766815633428) (lf 7449944167) (lf 7449944167)) (lf 3457353))) (node (node (node (lf 1409359877) (lf 10940039198) (lf 1409359877) (lf 1409359877)) (node (lf 131403384938639) (lf 783713199668396062) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980293) (lf 1062965521945559082) (lf 13758980293) (lf 13758980293)) (node (lf 15906513073) (lf 8560054953404329705510) (lf 15906513073) (lf 15906513073))) (node (node (lf 113811198697607) (lf 1008913531129298998) (lf 113811198697607) (lf 113811198697607)) (node (lf 9076626847213796245654) (lf 100063611633704) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728711) (lf 7674512142180183867400) (lf 1728711) (lf 1728711)) (node (lf 2072701) (lf 9445588743135569625130) (lf 2072701) (lf 2072701))) (node (node (lf 1269907) (lf 13422362664) (lf 1269907) (lf 1269907)) (node (lf 69823216672799) (lf 8265042167208377647162) (lf 69823216672799) (lf 69823216672799)) (node (lf 140752589668568) (lf 8707800026287440527368) (lf 140752589668568) (lf 140752589668568)) (node (lf 3490079) (lf 1062953972912341052) (lf 3490079) (lf 3490079))) (node (node (lf 57727112224777) (lf 138552693194836) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 1004396184921784334) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500738633) (lf 1153002877057728532) (lf 66527500738633) (lf 66527500738633)) (lf 3359063))) (node (node (node (lf 1105927) (lf 13825761358) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 6863008537417445982238) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 1153037514895786032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 9002839861568947552294) (lf 16846315699) (lf 16846315699))) (node (node (lf 46730922074131) (lf 107215269642304) (lf 46730922074131) (lf 46730922074131)) (node (lf 11511308769138242404376) (lf 109959216431144) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 6510288921) (lf 7674593206973476683784) (lf 6510288921) (lf 6510288921)) (node (lf 140754468946156) (lf 8707691961886615994416) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 999903581552427150) (lf 11677925422) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 864796144299327646) (lf 8265069192104676802624) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1892547) (lf 6272631653468280750094) (lf 1892547) (lf 1892547)) (node (lf 3326251) (lf 1071986461069115452) (lf 3326251) (lf 3326251))) (node (node (lf 3288686629) (lf 711652312061558808) (lf 3288686629) (lf 3288686629)) (node (lf 57729259987013) (lf 950352990869733412) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 7674611236765148987428) (lf 15906726059) (lf 15906726059)) (lf 3162467))) (node (node (node (lf 40133852209159) (lf 878288798956634136) (lf 40133852209159) (lf 40133852209159)) (node (lf 16443138197) (lf 9298023791147809767454) (lf 16443138197) (lf 16443138197)) (node (lf 15101206729) (lf 127558314950716) (lf 15101206729) (lf 15101206729)) (node (lf 16980549845) (lf 8781713119864653971494) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080579607) (lf 138551552360572) (lf 2080579607) (lf 2080579607)) (node (lf 138001528610995) (lf 819750797746552878) (lf 138001528610995) (lf 138001528610995)) (node (lf 679963) (lf 792708305234821128) (lf 679963) (lf 679963)) (node (lf 70927023611969) (lf 9445669811227397324848) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10773348921001831055364) (lf 123157785346106) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4362575921) (lf 1135019264605880396) (lf 4362575921) (lf 4362575921)) (node (lf 7315693605) (lf 801718803024461838) (lf 7315693605) (lf 7315693605)) (node (lf 3277119) (lf 9445804936808404729936) (lf 3277119) (lf 3277119))) (node (node (lf 61026184060967) (lf 7084369463003828371480) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595131529) (lf 1044951123033391140) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484301) (lf 828752495416639524) (lf 16980484301) (lf 16980484301)) (lf 3244399)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 131403519221927) (lf 8265060162915189489688) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893197963) (lf 950357389318963242) (lf 13893197963) (lf 13893197963)) (node (lf 16040960177) (lf 8560226089090658467876) (lf 16040960177) (lf 16040960177))) (node (node (lf 11476885643) (lf 112163272884264) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957927) (lf 819750793317302312) (lf 101717107957927) (lf 101717107957927)) (node (lf 9002984002601856041108) (lf 1071984269629177960) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 113643749955258445145505848) (lf 9445561721537805353002) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 101715094462601) (lf 109961766567966) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823350956087) (lf 8264979114614571089974) (lf 69823350956087) (lf 69823350956087)) (node (lf 794719) (lf 1071931485487333384) (lf 794719) (lf 794719)) (node (lf 3227913) (lf 8707718987882426777656) (lf 3227913) (lf 3227913))) (node (node (lf 57727112241189) (lf 116561923440716) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 1004403881100640264) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 747678906030800916) (lf 6912794663) (lf 6912794663)) (lf 3457357))) (node (node (node (lf 4630683653) (lf 11678277678) (lf 4630683653) (lf 4630683653)) (node (lf 8781442908838841073806) (lf 900806791724859422) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15906480325) (lf 1098994318964588586) (lf 15906480325) (lf 15906480325)) (node (lf 17248690353) (lf 6789194543922755797030) (lf 17248690353) (lf 17248690353))) (node (node (lf 927837190347636870) (lf 1008913531397734458) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 35737953558569) (lf 102263037575208) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023647) (lf 6789140484234552836104) (lf 2023647) (lf 2023647)) (node (lf 70926889492541) (lf 8707908131370195288106) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10671579275) (lf 15033172008) (lf 10671579275) (lf 10671579275)) (node (lf 106115691405495) (lf 9298167921729048674362) (lf 106115691405495) (lf 106115691405495)) (node (lf 876645) (lf 8707908112678497615880) (lf 876645) (lf 876645)) (node (lf 3260709) (lf 936856480001851452) (lf 3260709) (lf 3260709))) (node (node (lf 57728185999369) (lf 15033417824) (lf 57728185999369) (lf 57728185999369)) (node (lf 6912811079) (lf 1004407180038225934) (lf 6912811079) (lf 6912811079)) (node (lf 13282128667113555558440) (lf 6789149506826970382372) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490135))) (node (node (node (lf 4765048839) (lf 14227767363) (lf 4765048839) (lf 4765048839)) (node (lf 11289920815357025861650) (lf 819742002056183838) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53331750412361) (lf 116010825252920) (lf 53331750412361) (lf 53331750412361)) (node (lf 66528306159701) (lf 936839987327369254) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1243039678052057092) (lf 112163273293900) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106115288719513) (lf 112158642372648) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272277) (lf 9445480638052814864392) (lf 15101272277) (lf 15101272277)) (node (lf 70927023726655) (lf 936845484885508144) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 6510092319) (lf 105565330604086) (lf 6510092319) (lf 6510092319)) (node (lf 1581121) (lf 1008911877701107776) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 747675607495917582) (lf 1925283) (lf 1925283)) (node (lf 3162419) (lf 1153055653616320572) (lf 3162419) (lf 3162419))) (node (node (lf 7315218469) (lf 819738698689347608) (lf 7315218469) (lf 7315218469)) (node (lf 57729796874309) (lf 950357388916310052) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846250155) (lf 9445498667844487168036) (lf 16846250155) (lf 16846250155)) (lf 3342691))) (node (node (node (lf 9740205152082650513412) (lf 878307490654584856) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16443023509) (lf 8265042151815214858270) (lf 16443023509) (lf 16443023509)) (node (lf 679955) (lf 129757338239036) (lf 679955) (lf 679955)) (node (lf 8121147447) (lf 792726996932493354) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671562903) (lf 100065759117336) (lf 10671562903) (lf 10671562903)) (node (lf 138001260109995) (lf 8264979110216524578862) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827019) (lf 8707655911099364409352) (lf 1827019) (lf 1827019)) (node (lf 70926620958785) (lf 9445795912016963928112) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 88859811120685952419553314) (lf 109964048269376) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8657575993) (lf 1135020364251758670) (lf 8657575993) (lf 8657575993)) (node (lf 15906709733) (lf 855761998687207438) (lf 15906709733) (lf 15906709733)) (node (lf 3522881) (lf 9445831973799331790956) (lf 3522881) (lf 3522881))) (node (node (lf 61026049810471) (lf 8264961083723387158552) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906121) (lf 1071972720797663268) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826438324303) (lf 8707691955289546227748) (lf 69826438324303) (lf 69826438324303)) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 105015105904807) (lf 8265096191712208519192) (lf 105015105904807) (lf 105015105904807)) (node (lf 59928820162635) (lf 122606955495466) (lf 59928820162635) (lf 59928820162635)) (node (lf 17248936145) (lf 8781695104366632828964) (lf 17248936145) (lf 17248936145))) (node (node (lf 13691338884) (lf 138549404860456) (lf 13691338884) (lf 13691338884)) (node (lf 101717107859607) (lf 918829986595848232) (lf 101717107859607) (lf 101717107859607)) (node (lf 974937) (lf 1099008066416705644) (lf 974937) (lf 974937)) (node (lf 8389615675) (lf 1044928579018129450) (lf 8389615675) (lf 8389615675))) (node (node (lf 972861642219094152) (lf 123155906297886) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576148527) (lf 8265096208204882935862) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843423) (lf 8707718961494147710984) (lf 1843423) (lf 1843423)) (node (lf 3178773) (lf 9445669815625443835960) (lf 3178773) (lf 3178773))) (node (node (lf 31338833174537) (lf 13691240524) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115943859833552900) (lf 1044957718224109576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 9445498659048394145812) (lf 15638257831) (lf 15638257831)) (lf 3457359))) (node (node (node (lf 11074084997) (lf 13087752250) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 6862972508620426952734) (lf 1450033) (lf 1450033)) (node (lf 61028331806735) (lf 116010288382000) (lf 61028331806735) (lf 61028331806735)) (node (lf 1153052362329948336) (lf 8560081975002093977638) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 3422724115) (lf 918841539252813888) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136297) (lf 954868679756480552) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002143725928598) (lf 7674584199774221926408) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 114852675792889672658288700) (lf 9003074050948594499626) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269909) (lf 100067235512366) (lf 1269909) (lf 1269909)) (node (lf 106115691372703) (lf 7600959383852160712768) (lf 106115691372703) (lf 106115691372703)) (node (lf 106994141370981130044981282) (lf 8781713103371979554824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 1044949469739221052) (lf 3211559) (lf 3211559))) (node (node (lf 90068884532267569981440010) (lf 711652306692849688) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15503794375) (lf 1062972117136277518) (lf 15503794375) (lf 15503794375)) (node (lf 1925227) (lf 8560036937906308562980) (lf 1925227) (lf 1925227)) (lf 3490139))) (node (node (node (lf 13355786375) (lf 15033172035) (lf 13355786375) (lf 13355786375)) (node (lf 16308986035) (lf 7822257243650597011486) (lf 16308986035) (lf 16308986035)) (node (lf 123709085573325) (lf 1062972119954849848) (lf 123709085573325) (lf 123709085573325)) (node (lf 13724936103172250681444) (lf 1098969576328626214) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268876933) (lf 116561319805012) (lf 10268876933) (lf 10268876933)) (node (lf 34638710399027) (lf 123153356161064) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272217) (lf 7010528434717234380808) (lf 15101272217) (lf 15101272217)) (node (lf 115457138711701987074490430) (lf 1098975073886765104) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 352291) (lf 123157516910646) (lf 352291) (lf 352291)) (node (lf 70922862583869) (lf 105561572966464) (lf 70922862583869) (lf 70922862583869)) (node (lf 8929278100447367282850) (lf 765690006005432334) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309875) (lf 8781713133058793504830) (lf 3309875) (lf 3309875))) (node (node (lf 7315365937) (lf 927825091356852248) (lf 7315365937) (lf 7315365937)) (node (lf 57729796874249) (lf 116009483075620) (lf 57729796874249) (lf 57729796874249)) (node (lf 8389501035) (lf 7010555471708161441828) (lf 8389501035) (lf 8389501035)) (lf 3260777))) (node (node (node (lf 83572078723204) (lf 107212585238552) (lf 83572078723204) (lf 83572078723204)) (node (lf 134152365310100) (lf 918821193455861790) (lf 134152365310100) (lf 134152365310100)) (node (lf 1728659) (lf 140746078969916) (lf 1728659) (lf 1728659)) (node (lf 135805928259766) (lf 8707655929791062081578) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12282159251) (lf 112160387203096) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998013082) (lf 8265006131814288850990) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056403) (lf 828737102253850632) (lf 2056403) (lf 2056403)) (node (lf 17248821441) (lf 1044932977064640562) (lf 17248821441) (lf 17248821441))) (node (node (lf 100617059360903) (lf 123158187999296) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197744825) (lf 123153759010912) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443613413) (lf 1062927584633257998) (lf 16443613413) (lf 16443613413)) (lf 3227973)) (node (node (lf 34637770711055) (lf 7527109335172172431384) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262138234951729288) (lf 1153044111160246308) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13503584176538450182190) (lf 882795691481989156) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3506553) (lf 90119) (lf 90119)) (node (lf 91277957943850287122137102) (lf 864774699392434200) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7181279307) (lf 122606687060006) (lf 7181279307) (lf 7181279307)) (node (lf 16040943791) (lf 1098968476816998436) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885804043) (lf 954870333990141982) (lf 2885804043) (lf 2885804043)) (node (lf 34638441930791) (lf 8265096195010743402526) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632852) (lf 1071979319612260414) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926621122617) (lf 7010591503803715354666) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 13745439023113) (lf 138548666662936) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389140541) (lf 1008901982096457774) (lf 8389140541) (lf 8389140541)) (node (lf 1126021966727823514) (lf 9002839845076273135624) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3252619) (lf 936849882932019256) (lf 3252619) (lf 3252619))) (node (node (lf 1035927981531652258) (lf 113263120072776) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 140750441922744) (lf 950349690455752712) (lf 140750441922744) (lf 140750441922744)) (node (lf 15369543845) (lf 9445669792535699652622) (lf 15369543845) (lf 15369543845)) (lf 3375433))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 131403384971407) (lf 1008889887871205400) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124504285802504266) (lf 1004417077522071594) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15906709681) (lf 6494019617145101828134) (lf 15906709681) (lf 15906709681))) (node (node (lf 113810124955787) (lf 878307492667850806) (lf 113810124955787) (lf 113810124955787)) (node (lf 7010591510958326464662) (lf 837769590141796392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777863) (lf 639585917903945736) (lf 1777863) (lf 1777863)) (node (lf 16846315707) (lf 8560145027595900534826) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 12214255656) (lf 1269787) (lf 1269787)) (node (lf 69823216705567) (lf 864793391090106426) (lf 69823216705567) (lf 69823216705567)) (node (lf 106390194929471084095537232) (lf 9002893888271801679880) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3522841) (lf 9445795916415010439224) (lf 3522841) (lf 3522841))) (node (node (lf 57727649128485) (lf 13825458254) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172896167502018) (lf 1004392886386851854) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870068535266164902) (lf 855765297222090772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473749))) (node (node (node (lf 11074183301) (lf 13423370312) (lf 11074183301) (lf 11074183301)) (node (lf 1369129474381430824) (lf 783713204634501150) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8191291231262545068174) (lf 1044957720908464176) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 7674674288259443916838) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013756563) (lf 1135012670153392192) (lf 12013756563) (lf 12013756563)) (node (lf 66524279021593) (lf 918844280247222312) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973385241) (lf 6494001586253917896712) (lf 5973385241) (lf 5973385241)) (node (lf 141304224719085) (lf 7010591507102250238000) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 999886538786652302) (lf 113261375242286) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 105015642808479) (lf 8265060184905422045248) (lf 105015642808479) (lf 105015642808479)) (node (lf 1876131) (lf 6493920524759159963662) (lf 1876131) (lf 1876131)) (node (lf 3195179) (lf 1071984262045827132) (lf 3195179) (lf 3195179))) (node (node (lf 1053937981793255562) (lf 7526983234382605828120) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8486430125394151096454) (lf 1062965520469164052) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960235) (lf 6789167521225479897124) (lf 16040960235) (lf 16040960235)) (lf 3473761))) (node (node (node (lf 13356032135) (lf 16913031292) (lf 13356032135) (lf 13356032135)) (node (lf 16443187379) (lf 7527136360068471586846) (lf 16443187379) (lf 16443187379)) (node (lf 123709085556937) (lf 122608700391484) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980549875) (lf 9445669805729839185958) (lf 16980549875) (lf 16980549875))) (node (node (lf 1220741) (lf 123158389571680) (lf 1220741) (lf 1220741)) (node (lf 94905178124558541550665754) (lf 138546921832488) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007709) (lf 9002776794681489833992) (lf 1007709) (lf 1007709)) (node (lf 70927023841345) (lf 9445615768031868780592) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1466531) (lf 109963645616186) (lf 1466531) (lf 1466531)) (node (lf 8657575999) (lf 1135017065582624840) (lf 8657575999) (lf 8657575999)) (node (lf 7047258149) (lf 7231916388498450808846) (lf 7047258149) (lf 7047258149)) (node (lf 3277113) (lf 9445795923012080205892) (lf 3277113) (lf 3277113))) (node (node (lf 26941189349391) (lf 7379481339386699038744) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912455614601) (lf 950367284521107492) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127639757) (lf 9002803831672416895012) (lf 139104127639757) (lf 139104127639757)) (lf 3309933)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 131403519221931) (lf 8265042148516679974936) (lf 131403519221931) (lf 131403519221931)) (node (lf 15772262603) (lf 1071979318001647654) (lf 15772262603) (lf 15772262603)) (node (lf 1076488969238724782) (lf 8707718976887310499876) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1663115) (lf 105564055535656) (lf 1663115) (lf 1663115)) (node (lf 93696104730989123407855638) (lf 9298167906335885885470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098997070630109380) (lf 1153037516237963332) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 113643749955258445950943320) (lf 8707691958588081111082) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3825410057) (lf 100066161770526) (lf 3825410057) (lf 3825410057)) (node (lf 35738356244511) (lf 95665968316462) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 936823494652952584) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 1098979471933276216) (lf 3350935) (lf 3350935))) (node (node (lf 26940786663461) (lf 138551887888456) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 1004396184519131144) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 6493992585651732906004) (lf 7047274567) (lf 7047274567)) (lf 3375437))) (node (node (node (lf 2483101701) (lf 13087522846) (lf 2483101701) (lf 2483101701)) (node (lf 131404458745999) (lf 819741997224230942) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906480331) (lf 1062972119015325738) (lf 15906480331) (lf 15906480331)) (node (lf 17248886993) (lf 8707628905994274553894) (lf 17248886993) (lf 17248886993))) (node (node (lf 113811198828687) (lf 1135014320695902262) (lf 113811198828687) (lf 113811198828687)) (node (lf 9076653869361651826838) (lf 100064014286888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023635) (lf 6125057697579801018376) (lf 2023635) (lf 2023635)) (node (lf 70926889607277) (lf 9445615764733333897258) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1269899) (lf 13690830888) (lf 1269899) (lf 1269899)) (node (lf 69823216607263) (lf 900822188511789114) (lf 69823216607263) (lf 69823216607263)) (node (lf 140752589668560) (lf 8781587002582412951560) (lf 140752589668560) (lf 140752589668560)) (node (lf 3178789) (lf 1071961172301299772) (lf 3178789) (lf 3178789))) (node (node (lf 31339370061833) (lf 14228111444) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670172895966150788) (lf 1004403881503293454) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500509225) (lf 9445615752638705991700) (lf 66527500509225) (lf 66527500509225)) (lf 3408215))) (node (node (node (lf 1006706695) (lf 13826023502) (lf 1006706695) (lf 1006706695)) (node (lf 11289668611578869858322) (lf 7084369466302363254814) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1712209) (lf 1153044111965552688) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 9445561719338782097446) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46730922074117) (lf 1135017070347386952) (lf 46730922074117) (lf 46730922074117)) (node (lf 11511308769138242289688) (lf 1135017065582231592) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 8120901705) (lf 8560036922513145774088) (lf 8120901705) (lf 8120901705)) (node (lf 139105000128748) (lf 9445561724836340236336) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 8191210140077751713934) (lf 138550143057966) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864796144299262110) (lf 927847084408291392) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1892515) (lf 6493992582353198022670) (lf 1892515) (lf 1892515)) (node (lf 3457327) (lf 1099008059235991612) (lf 3457327) (lf 3457327))) (node (node (lf 4094042155) (lf 9297870665461944008728) (lf 4094042155) (lf 4094042155)) (node (lf 40136939708425) (lf 1004396186398179364) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846282987) (lf 8560054952304818077732) (lf 16846282987) (lf 16846282987)) (lf 3195235))) (node (node (node (lf 40133852209157) (lf 878297595049787416) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416491669) (lf 864777998329970718) (lf 12416491669) (lf 12416491669)) (node (lf 1008921229322191048) (lf 129749620514876) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16443547861) (lf 9003074048749571244070) (lf 16443547861) (lf 16443547861))) (node (node (lf 3691192343) (lf 86871619387416) (lf 3691192343) (lf 3691192343)) (node (lf 105015911211163) (lf 9297978763947629002798) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007691) (lf 7010555456314998652936) (lf 1007691) (lf 1007691)) (node (lf 70926889590881) (lf 8707908134668730171440) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 125355399856260) (lf 12483231802) (lf 125355399856260) (lf 125355399856260)) (node (lf 8657575997) (lf 1008919574282502222) (lf 8657575997) (lf 8657575997)) (node (lf 7852564549) (lf 828740400788733966) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 9445831958406169002064) (lf 3350935) (lf 3350935))) (node (node (lf 61026184060943) (lf 7379517368183718068248) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668971721) (lf 1044957720103157796) (lf 128107668971721) (lf 128107668971721)) (node (lf 139104127590605) (lf 7010591500505180471332) (lf 139104127590605) (lf 139104127590605)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 105015240155279) (lf 918817894920978456) (lf 105015240155279) (lf 105015240155279)) (node (lf 8634004080183119200394) (lf 950360687853895722) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17248936169) (lf 8707800041680603316260) (lf 17248936169) (lf 17248936169))) (node (node (lf 13624500363) (lf 116561319460904) (lf 13624500363) (lf 13624500363)) (node (lf 105015777091751) (lf 837765192095219752) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098995421161226388) (lf 1153049062921994344) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056315) (lf 855777391849996330) (lf 2056315) (lf 2056315))) (node (node (lf 101715094446217) (lf 112160789856286) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356146207) (lf 837769594705231926) (lf 35738356146207) (lf 35738356146207)) (node (lf 778319) (lf 1098953083654209544) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 9445588750832151019576) (lf 3293449) (lf 3293449))) (node (node (lf 31339370061863) (lf 123158993305676) (lf 31339370061863) (lf 31339370061863)) (node (lf 46734412161093) (lf 74772361216008) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 6494019607249497178132) (lf 16040927463) (lf 16040927463)) (lf 3359055))) (node (node (node (lf 4630814725) (lf 13087653934) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715651726) (lf 1008893184392364062) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062963875027697860) (lf 1153037514493132842) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1153052362330144976) (lf 792724797909237798) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 927837191354310794) (lf 102265521160250) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 35737953558553) (lf 900825483422728232) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826967) (lf 738665109706276872) (lf 1826967) (lf 1826967)) (node (lf 68727329366077) (lf 8781695107665167712298) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550660251) (lf 983080) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405487) (lf 1008908579568877626) (lf 106115691405487) (lf 106115691405487)) (node (lf 876647) (lf 8781695088973470040072) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 1044942872669356092) (lf 3309861) (lf 3309861))) (node (node (lf 1400875) (lf 16912449656) (lf 1400875) (lf 1400875)) (node (lf 4899528711) (lf 1004417075643023374) (lf 4899528711) (lf 4899528711)) (node (lf 15638257865) (lf 747687702123823140) (lf 15638257865) (lf 15638257865)) (lf 3359067))) (node (node (node (lf 9597689991) (lf 14228676692) (lf 9597689991) (lf 9597689991)) (node (lf 12550856883) (lf 7084387480700872769566) (lf 12550856883) (lf 12550856883)) (node (lf 53331750395977) (lf 122607895019576) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329415253) (lf 1044926379994873894) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1243039678253408260) (lf 1008922877850550356) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12953526425) (lf 113258154016808) (lf 12953526425) (lf 12953526425)) (node (lf 14564368585) (lf 6494019600652427411464) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186634747998) (lf 1044931877553012784) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 6510092313) (lf 109963377180726) (lf 6510092313) (lf 6510092313)) (node (lf 35738356260921) (lf 9298167925027583557696) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990851) (lf 8707610878401625505806) (lf 1990851) (lf 1990851)) (node (lf 3195187) (lf 8707800055974254477374) (lf 3195187) (lf 3195187))) (node (node (lf 7315365931) (lf 837753097467265048) (lf 7315365931) (lf 7315365931)) (node (lf 44535120437257) (lf 950360687451242532) (lf 44535120437257) (lf 44535120437257)) (node (lf 15772246187) (lf 6567833613938326896676) (lf 15772246187) (lf 15772246187)) (lf 3178857))) (node (node (node (lf 79791760605869319544422404) (lf 954870333587488792) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101167016476820) (lf 900806794946347038) (lf 101167016476820) (lf 101167016476820)) (node (lf 1745107) (lf 130856849883196) (lf 1745107) (lf 1745107)) (node (lf 8523800631) (lf 7010555475006696325162) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893319) (lf 102264782405656) (lf 10268893319) (lf 10268893319)) (node (lf 855786745484361882) (lf 837765196256067630) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056415) (lf 9445525674049088651272) (lf 2056415) (lf 2056415)) (node (lf 17249050849) (lf 9445804919216218685488) (lf 17249050849) (lf 17249050849))) (node (node (lf 88859811084653856798556166) (lf 112163071557696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8657575985) (lf 1008922872817385556) (lf 8657575985) (lf 8657575985)) (node (lf 16443580645) (lf 882783596854083598) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 9445831974898843418734) (lf 3547567) (lf 3547567))) (node (node (lf 34637770743823) (lf 819738703118647320) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560262142083443769540) (lf 1071979317867429924) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 69826438324271) (lf 8781478931584518651940) (lf 69826438324271) (lf 69826438324271)) (lf 3178869)))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 96218744414351) (lf 954846691940007960) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710789) (lf 950363986388828202) (lf 59928551710789) (lf 59928551710789)) (node (lf 17248936113) (lf 9445777891021384646692) (lf 17248936113) (lf 17248936113))) (node (node (lf 1171471) (lf 138551552344104) (lf 1171471) (lf 1171471)) (node (lf 135802102669479) (lf 1008901980485435432) (lf 135802102669479) (lf 135802102669479)) (node (lf 974919) (lf 1153051261139943532) (lf 974919) (lf 974919)) (node (lf 8523833403) (lf 1062942977796046890) (lf 8523833403) (lf 8523833403))) (node (node (lf 972878684850667668) (lf 10604183582) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 34638576148511) (lf 954863185017077814) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827023) (lf 9445588724443871952904) (lf 1827023) (lf 1827023)) (node (lf 3277077) (lf 8707908139066776682552) (lf 3277077) (lf 3277077))) (node (node (lf 57728185999399) (lf 116562057658446) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747322053) (lf 1062972116733624328) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 792714902304587796) (lf 16577847527) (lf 16577847527)) (lf 3293521))) (node (node (node (lf 13221568645) (lf 12885426211) (lf 13221568645) (lf 13221568645)) (node (lf 3288719401) (lf 7084333437505344225310) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929465414) (lf 122607358148656) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1153052362061512880) (lf 8707655927592038826022) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 10134659219) (lf 954870336271843392) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 1008911876090232872) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777753) (lf 8560027915313891016712) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672121417788) (lf 9445795908718429044778) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1261716) (lf 102266258800686) (lf 1261716) (lf 1261716)) (node (lf 106115691307167) (lf 8265042170506912530496) (lf 106115691307167) (lf 106115691307167)) (node (lf 1892581) (lf 9003074032256896827400) (lf 1892581) (lf 1892581)) (node (lf 3227943) (lf 1062963868517138492) (lf 3227943) (lf 3227943))) (node (node (lf 102816082649227) (lf 6715326495137909162008) (lf 102816082649227) (lf 102816082649227)) (node (lf 13490512007) (lf 1071979316391034894) (lf 13490512007) (lf 13490512007)) (node (lf 7449976939) (lf 8707610890496253411364) (lf 7449976939) (lf 7449976939)) (lf 3318163))) (node (node (node (lf 10134610055) (lf 15033983072) (lf 10134610055) (lf 10134610055)) (node (lf 133603213631667) (lf 8264979101420431556638) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027448525) (lf 1071979319209607224) (lf 14027448525) (lf 14027448525)) (node (lf 13724918087124272316500) (lf 1153012772662378534) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1253525) (lf 123158389522528) (lf 1253525) (lf 1253525)) (node (lf 34638710399019) (lf 1135030259721961512) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564270233) (lf 7231889363602151653384) (lf 14564270233) (lf 14564270233)) (node (lf 115457101795695841518534718) (lf 1153018270220517424) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 417827) (lf 12214796342) (lf 417827) (lf 417827)) (node (lf 4362592313) (lf 1135012667670364224) (lf 4362592313) (lf 4362592313)) (node (lf 1876069) (lf 7231889366900686536718) (lf 1876069) (lf 1876069)) (node (lf 3326259) (lf 9003074061943710777406) (lf 3326259) (lf 3326259))) (node (node (lf 7315365925) (lf 954846689523728408) (lf 7315365925) (lf 7315365925)) (node (lf 99135754527527676485877828) (lf 90166329311268) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8389501005) (lf 7674638258362913259556) (lf 8389501005) (lf 8389501005)) (lf 3309929))) (node (node (node (lf 900803497552822404) (lf 1135014318682636312) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134152767963284) (lf 9298077834343338311710) (lf 134152767963284) (lf 134152767963284)) (node (lf 1744981) (lf 140751649374268) (lf 1744981) (lf 1744981)) (node (lf 70926621139061) (lf 8781442906086034505770) (lf 70926621139061) (lf 70926621139061))) (node (node (lf 10671546503) (lf 113259898847256) (lf 10671546503) (lf 10671546503)) (node (lf 1126002723126591642) (lf 864786794020339758) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728667) (lf 7010591485112017682440) (lf 1728667) (lf 1728667)) (node (lf 141304157438144) (lf 1153019369732145202) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 127005875364007) (lf 12885884992) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197744817) (lf 1135030259856408672) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676933) (lf 1071934784022216718) (lf 15906676933) (lf 15906676933)) (lf 3260741)) (node (node (lf 61027123585063) (lf 7822257240352062128152) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560262142083443769480) (lf 950352991003951142) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13503516619794991923246) (lf 936838887815741476) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3375481))))) (node (node (node (node (node (lf 155655) (lf 3539321) (lf 155655) (lf 155655)) (node (lf 97318524510375) (lf 9298023787849274884120) (lf 97318524510375) (lf 97318524510375)) (node (lf 5167996939) (lf 1004407181648838694) (lf 5167996939) (lf 5167996939)) (node (lf 16040911055) (lf 1153011673150750756) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171595) (lf 1134996726899245086) (lf 1171595) (lf 1171595)) (node (lf 34638307680295) (lf 954849990474891294) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974708232082422267924) (lf 1153037515835310142) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 66528306077753) (lf 7231952432688632627242) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3825410071) (lf 10201579544) (lf 3825410071) (lf 3825410071)) (node (lf 1564735) (lf 9298167915131978907694) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 9445561702846107680776) (lf 6510321749) (lf 6510321749)) (node (lf 3293443) (lf 1044936275599523896) (lf 3293443) (lf 3293443))) (node (node (lf 1035923583015338118) (lf 116561655005256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 140750441922736) (lf 1004392885984198664) (lf 140750441922736) (lf 140750441922736)) (node (lf 9003074085041038983332) (lf 8781713106670514438158) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408201))) (node (node (node (lf 7158066364012550996100) (lf 10939990040) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015105872015) (lf 1134990677303558168) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249124504285802504260) (lf 1044951123436044330) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 17248919761) (lf 6789167522324991524902) (lf 17248919761) (lf 17248919761))) (node (node (lf 96217938911367) (lf 918841538581725238) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651925158) (lf 864791188308672552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023641) (lf 7674485120582419595272) (lf 2023641) (lf 2023641)) (node (lf 16846250171) (lf 8707718980185845383210) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959676955) (lf 12482723880) (lf 3959676955) (lf 3959676955)) (node (lf 34638307647519) (lf 9298023806540972556346) (lf 34638307647519) (lf 34638307647519)) (node (lf 1153045214564909264) (lf 9445615746041636225032) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359007) (lf 882809985133166652) (lf 3359007) (lf 3359007))) (node (node (lf 31338833158153) (lf 123159530176596) (lf 31338833158153) (lf 31338833158153)) (node (lf 7822338331541218279556) (lf 1004393985898496014) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 1044916484390223892) (lf 1908841) (lf 1908841)) (lf 3490133))) (node (node (node (lf 13221666949) (lf 13691543628) (lf 13221666949) (lf 13221666949)) (node (lf 12953460911) (lf 9297942726354516951070) (lf 12953460911) (lf 12953460911)) (node (lf 8781650092566125297806) (lf 1062965522348212272) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846332147) (lf 8560118003799113007142) (lf 16846332147) (lf 16846332147))) (node (node (lf 7748434236364146507923) (lf 1135014321366990912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511056563710617518104) (lf 927851479636181032) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6510288969) (lf 6789149491433807593480) (lf 6510288969) (lf 6510288969)) (node (lf 1153060609606975724) (lf 7674674293757002055728) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 999903581552459926) (lf 116559910174766) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7084410014100092207262) (lf 918839885153534016) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1925351) (lf 666610814203101198) (lf 1925351) (lf 1925351)) (node (lf 3244331) (lf 1099005860212703292) (lf 3244331) (lf 3244331))) (node (node (lf 1053944578863022218) (lf 7822131139562495524888) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1646665) (lf 1153037513016737812) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 765702100633337892) (lf 16846266603) (lf 16846266603)) (lf 3490145))) (node (node (node (lf 7305658333200028598407) (lf 1335422) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12013838485) (lf 7822284265248361283614) (lf 12013838485) (lf 12013838485)) (node (lf 14027432137) (lf 122609505796156) (lf 14027432137) (lf 14027432137)) (node (lf 16443662549) (lf 8707908129171172032550) (lf 16443662549) (lf 16443662549))) (node (node (lf 14295408773) (lf 138551552344184) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124558541550600218) (lf 6863008546213539004462) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 680011) (lf 9445498652451324379144) (lf 680011) (lf 680011)) (node (lf 70927023808609) (lf 8560226095687728234544) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1351717) (lf 112162668904506) (lf 1351717) (lf 1351717)) (node (lf 4362575929) (lf 1135017065716875336) (lf 4362575929) (lf 4362575929)) (node (lf 7852630117) (lf 8707655914397899292686) (lf 7852630117) (lf 7852630117)) (node (lf 3391803) (lf 9445831951809099235396) (lf 3391803) (lf 3391803))) (node (node (lf 61026184060971) (lf 9297942723055982067736) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107132035269) (lf 950373881590972452) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980484325) (lf 9445525689442251440164) (lf 16980484325) (lf 16980484325)) (lf 3162479)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 105015240155303) (lf 900803496411463704) (lf 105015240155303) (lf 105015240155303)) (node (lf 13758980235) (lf 950356289807319082) (lf 13758980235) (lf 13758980235)) (node (lf 16040960233) (lf 9445588739837034741796) (lf 16040960233) (lf 16040960233))) (node (node (lf 10403045515) (lf 109962102112296) (lf 10403045515) (lf 10403045515)) (node (lf 93696104730989123407757334) (lf 1008893186406088734) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 972894631594852500) (lf 1062972121565462608) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 113643749955258445950812216) (lf 8781478934883053535274) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5973155865) (lf 102265185058846) (lf 5973155865) (lf 5973155865)) (node (lf 69823350956091) (lf 1135002772065714222) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369941) (lf 1044909887320457224) (lf 8389369941) (lf 8389369941)) (node (lf 3547567) (lf 1153022668267028536) (lf 3547567) (lf 3547567))) (node (node (lf 31338833174565) (lf 13422805064) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 792708306778325000) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 738671706776043540) (lf 7047274535) (lf 7047274535)) (lf 3391821))) (node (node (node (lf 4630585349) (lf 1335336) (lf 4630585349) (lf 4630585349)) (node (lf 7010555477762724118670) (lf 837756396002148382) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432133) (lf 1071972721200316458) (lf 14027432133) (lf 14027432133)) (node (lf 17248886961) (lf 9002776811174164250662) (lf 17248886961) (lf 17248886961))) (node (node (lf 783713206178758790) (lf 878307492936286266) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653868811560468630) (lf 900822184887795752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728663) (lf 6272631650169745866760) (lf 1728663) (lf 1728663)) (node (lf 70926889558125) (lf 8707800044979138199594) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1532059) (lf 13825065000) (lf 1532059) (lf 1532059)) (node (lf 96114251527134608856891438) (lf 8265096210403906191418) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1153045214564909264) (lf 9002947931467330224136) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195173) (lf 1098982770468175932) (lf 3195173) (lf 3195173))) (node (node (lf 57728186064937) (lf 15033368672) (lf 57728186064937) (lf 57728186064937)) (node (lf 1630279) (lf 116008006680590) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 6272640672762163413028) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3424599))) (node (node (node (lf 2617319431) (lf 14227767331) (lf 2617319431) (lf 2617319431)) (node (lf 11289920815357227327522) (lf 7822239229252087496734) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 44535523156041) (lf 1062965522482430002) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007157) (lf 855775192826740774) (lf 2007157) (lf 2007157))) (node (node (lf 1243006692703223812) (lf 109964250038344) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12953526455) (lf 1008918473160097832) (lf 12953526455) (lf 12953526455)) (node (lf 5973286937) (lf 8707610875103090622472) (lf 5973286937) (lf 5973286937)) (node (lf 140754468897004) (lf 855780690384879664) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 4362330137) (lf 11677974574) (lf 4362330137) (lf 4362330137)) (node (lf 864796144030826654) (lf 9298086860234290741312) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990891) (lf 738668408241160206) (lf 1990891) (lf 1990891)) (node (lf 3178801) (lf 1153051255569743932) (lf 3178801) (lf 3178801))) (node (node (lf 7315267627) (lf 711652312464211992) (lf 7315267627) (lf 7315267627)) (node (lf 57729796874311) (lf 950356289404665892) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 8707628904894762926116) (lf 16040943819) (lf 16040943819)) (lf 3228003))) (node (node (node (lf 40134926082057) (lf 878301993096364056) (lf 40134926082057) (lf 40134926082057)) (node (lf 16443187365) (lf 7600959365160463040542) (lf 16443187365) (lf 16443187365)) (node (lf 1728595) (lf 129756532932668) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980628) (lf 9445795906519405789222) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3691241495) (lf 10200875032) (lf 3691241495) (lf 3691241495)) (node (lf 138001528610987) (lf 819750798149206062) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007643) (lf 7674638242969750470664) (lf 1007643) (lf 1007643)) (node (lf 70926889590849) (lf 8781713125362212110384) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1368103) (lf 138550948364346) (lf 1368103) (lf 1368103)) (node (lf 4362543153) (lf 1008919574685155406) (lf 4362543153) (lf 4362543153)) (node (lf 7852564517) (lf 8707691943194918322190) (lf 7852564517) (lf 7852564517)) (node (lf 3375425) (lf 9003074085033454960744) (lf 3375425) (lf 3375425))) (node (node (lf 34637770743847) (lf 7527091320773662916632) (lf 34637770743847) (lf 34637770743847)) (node (lf 119311039013001) (lf 1062965521542905892) (lf 119311039013001) (lf 119311039013001)) (node (lf 1135037413930598604) (lf 7674674287159932289060) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3342703)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 131404458762415) (lf 9298077831044803428376) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679437) (lf 1004403883382341674) (lf 1679437) (lf 1679437)) (node (lf 16040927441) (lf 9445669804630327558180) (lf 16040927441) (lf 16040927441))) (node (node (lf 1679499) (lf 123156241842216) (lf 1679499) (lf 1679499)) (node (lf 105015777091735) (lf 864786790262095912) (lf 105015777091735) (lf 105015777091735)) (node (lf 778329) (lf 1071986468652433516) (lf 778329) (lf 778329)) (node (lf 8523849851) (lf 882798990016872490) (lf 8523849851) (lf 8523849851))) (node (node (lf 119309428007049) (lf 113260301500446) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823350956079) (lf 864791192469504054) (lf 69823350956079) (lf 69823350956079)) (node (lf 1040479) (lf 1152996279987961864) (lf 1040479) (lf 1040479)) (node (lf 3326217) (lf 9445615772429915291704) (lf 3326217) (lf 3326217))) (node (node (lf 26940786663433) (lf 13691191372) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 116007604027400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 765693304540315668) (lf 16577798375) (lf 16577798375)) (lf 3408207))) (node (node (node (lf 1122437) (lf 13087719478) (lf 1122437) (lf 1122437)) (node (lf 8781505959783715618958) (lf 86869874638878) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695823) (lf 1153044111562899498) (lf 1695823) (lf 1695823)) (node (lf 1153052362330144944) (lf 7231916401692590342182) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 927837191354310790) (lf 107214866989114) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 66524816023607) (lf 918839882200645672) (lf 66524816023607) (lf 66524816023607)) (node (lf 1630359) (lf 7010501413119470108680) (lf 1630359) (lf 1630359)) (node (lf 114852675792889672658419804) (lf 9003056036550084984874) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627475) (lf 16912449576) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405471) (lf 1135009369001230394) (lf 106115691405471) (lf 106115691405471)) (node (lf 942183) (lf 9003056017858387312648) (lf 942183) (lf 942183)) (node (lf 3326245) (lf 1062957271447273532) (lf 3326245) (lf 3326245))) (node (node (lf 3959808043) (lf 1032312) (lf 3959808043) (lf 3959808043)) (node (lf 98531217785703672605851654) (lf 1044957718626762766) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241481) (lf 7010510435711887654948) (lf 15638241481) (lf 15638241481)) (lf 3391835))) (node (node (node (lf 10134560903) (lf 15033172003) (lf 10134560903) (lf 10134560903)) (node (lf 12282388627) (lf 7379535385880762466334) (lf 12282388627) (lf 12282388627)) (node (lf 1513262256791076940) (lf 1044957721445335096) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 68727597867093) (lf 1062940778772791334) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268876947) (lf 1135023667417153620) (lf 10268876947) (lf 10268876947)) (node (lf 105565532897432) (lf 1008922871206674472) (lf 105565532897432) (lf 105565532897432)) (node (lf 14564368537) (lf 6789167505832317108232) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634616894) (lf 1062946276330930224) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 303139) (lf 112162400469046) (lf 303139) (lf 303139)) (node (lf 35738356260913) (lf 1008911878103760960) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990819) (lf 6494019603950962294798) (lf 1990819) (lf 1990819)) (node (lf 3227955) (lf 8707908142365311565886) (lf 3227955) (lf 3227955))) (node (node (lf 4094042149) (lf 864774695634141208) (lf 4094042149) (lf 4094042149)) (node (lf 48933166948361) (lf 1004403882979688484) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 6789194542823244169252) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211625))) (node (node (node (lf 110511187370119) (lf 1008895936929988632) (lf 110511187370119) (lf 110511187370119)) (node (lf 134152768077988) (lf 9298059819944828796958) (lf 134152768077988) (lf 134152768077988)) (node (lf 1728707) (lf 134154579509308) (lf 1728707) (lf 1728707)) (node (lf 16577880247) (lf 7674638261661448142890) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282175639) (lf 105563317338136) (lf 12282175639) (lf 12282175639)) (node (lf 1126004372998078634) (lf 9297996778346138517550) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826971) (lf 801715504489578504) (lf 1826971) (lf 1826971)) (node (lf 17249050817) (lf 9445831940813982957616) (lf 17249050817) (lf 17249050817))) (node (node (lf 88859811120682653817520134) (lf 113262583201856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 96718788228421268288241712) (lf 1135023662652391508) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638241477) (lf 936826793187835918) (lf 15638241477) (lf 15638241477)) (lf 3178821)) (node (node (lf 61027123585067) (lf 7084387477402337886232) (lf 61027123585067) (lf 61027123585067)) (node (lf 7969930299079227113608) (lf 1099000915631702052) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 61029808201775) (lf 9445561718239270469668) (lf 61029808201775) (lf 61029808201775)) (lf 3195253)))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 131403384971431) (lf 954846692342661144) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 1004407181917274154) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040730801) (lf 9003074047650059616292) (lf 16040730801) (lf 16040730801))) (node (node (lf 43433863667727) (lf 878307492130979886) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015642841255) (lf 95665565057064) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038938879508502) (lf 1153051261945249900) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980599027) (lf 1071950177185005610) (lf 16980599027) (lf 16980599027))) (node (node (lf 7969822186296669536392) (lf 138549069316126) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823216705591) (lf 1008906380545622070) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826975) (lf 7674728314962298044424) (lf 1826975) (lf 1826975)) (node (lf 3293461) (lf 9445777902016500924472) (lf 3293461) (lf 3293461))) (node (node (lf 57727112241161) (lf 123159127523406) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 1071979315988381704) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 7010555462912068419604) (lf 16040911015) (lf 16040911015)) (lf 3375445))) (node (node (node (lf 1220741) (lf 12886237248) (lf 1220741) (lf 1220741)) (node (lf 4362477615) (lf 7379481342685233922078) (lf 4362477615) (lf 4362477615)) (node (lf 100948774286038799349235726) (lf 1004407182319927344) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1153051262549885104) (lf 9445525690541763067942) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 10403094675) (lf 1008911880586788928) (lf 10403094675) (lf 10403094675)) (node (lf 35737953443865) (lf 105561169854504) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288981) (lf 8707601867903835865096) (lf 6510288981) (lf 6510288981)) (node (lf 114852675792886373586534460) (lf 9003083058147849257002) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1302559) (lf 105564793733166) (lf 1302559) (lf 1302559)) (node (lf 105015911309487) (lf 900825486644019264) (lf 105015911309487) (lf 105015911309487)) (node (lf 1925349) (lf 9445795890026731372552) (lf 1925349) (lf 1925349)) (node (lf 3260711) (lf 1071971067906097212) (lf 3260711) (lf 3260711))) (node (node (lf 129205167055019) (lf 6862900447727854010392) (lf 129205167055019) (lf 129205167055019)) (node (lf 15503843527) (lf 1153044109683851278) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 8781397866791225835556) (lf 7315742763) (lf 7315742763)) (lf 3375457))) (node (node (node (lf 11208351879) (lf 1335416) (lf 11208351879) (lf 11208351879)) (node (lf 8929061901273685835922) (lf 9297996769550045495326) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573321) (lf 1153044112502423608) (lf 123709085573321) (lf 123709085573321)) (node (lf 13724936101522781798484) (lf 8707718977986822127654) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14295441557) (lf 1135030259721961507) (lf 14295441557) (lf 14295441557)) (node (lf 34638710399003) (lf 123153758814248) (lf 34638710399003) (lf 34638710399003)) (node (lf 778333) (lf 7674611221371986198536) (lf 778333) (lf 778333)) (node (lf 2105473) (lf 7231979457584931782704) (lf 2105473) (lf 2105473))) (node (node (lf 1351843) (lf 138550679928886) (lf 1351843) (lf 1351843)) (node (lf 70922862583865) (lf 8265060189303468556360) (lf 70922862583865) (lf 70922862583865)) (node (lf 7315726437) (lf 8707628892800135020558) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 9445795919713545322558) (lf 3359031) (lf 3359031))) (node (node (lf 1433647) (lf 83570937102360) (lf 1433647) (lf 1433647)) (node (lf 99135164195684672269221896) (lf 122606552842276) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13429788191944845590604) (lf 8560081973902582349860) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3342697))) (node (node (node (lf 109960357789828) (lf 107212585287704) (lf 109960357789828) (lf 109960357789828)) (node (lf 1499191) (lf 918821193858514974) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 140746079068220) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926621139049) (lf 9002803834970951778346) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 12282224791) (lf 116558433779736) (lf 12282224791) (lf 12282224791)) (node (lf 4362575931) (lf 9298023799943902789678) (lf 4362575931) (lf 4362575931)) (node (lf 2056395) (lf 7674674271766769500168) (lf 2056395) (lf 2056395)) (node (lf 3162371) (lf 8560145031993947045938) (lf 3162371) (lf 3162371))) (node (node (lf 127005338427527) (lf 138551351017536) (lf 127005338427527) (lf 127005338427527)) (node (lf 141300197695665) (lf 138546921832568) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676901) (lf 1098956382189092878) (lf 15906676901) (lf 15906676901)) (lf 3293509)) (node (node (lf 61026049777679) (lf 8264979098121896673304) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443753096) (lf 1004399485067329574) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13503584176538449985582) (lf 1044925280483246116) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3408249))))) (node (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 105015240155307) (lf 864774699795087384) (lf 105015240155307) (lf 105015240155307)) (node (lf 7181295691) (lf 1044957720237375526) (lf 7181295691) (lf 7181295691)) (node (lf 16040911023) (lf 7231979450987862016036) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269899) (lf 1135014319085289502) (lf 1269899) (lf 1269899)) (node (lf 34638307581975) (lf 954849990877544478) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704738771141) (lf 1153044112905076798) (lf 134704738771141) (lf 134704738771141)) (node (lf 70926621024345) (lf 7674674290458467172394) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1677893641) (lf 10603528222) (lf 1677893641) (lf 1677893641)) (node (lf 35738356244535) (lf 1008901982499110958) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321741) (lf 855758700152324104) (lf 6510321741) (lf 6510321741)) (node (lf 3318163) (lf 1062950674377441336) (lf 3318163) (lf 3318163))) (node (node (lf 1035927981061849222) (lf 123158724870216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 140750441873584) (lf 1004393985495842824) (lf 140750441873584) (lf 140750441873584)) (node (lf 1892455) (lf 9445795893325266255886) (lf 1892455) (lf 1892455)) (lf 3424585))) (node (node (node (lf 1089541) (lf 13087473688) (lf 1089541) (lf 1089541)) (node (lf 131404458746023) (lf 1134990677437808664) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432139) (lf 1044957720505810986) (lf 14027432139) (lf 14027432139)) (node (lf 17248919729) (lf 765703200144965670) (lf 17248919729) (lf 17248919729))) (node (node (lf 113810124955783) (lf 1008906383028650038) (lf 113810124955783) (lf 113810124955783)) (node (lf 9076653869361651925142) (lf 954863182198259752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777815) (lf 666607515668217864) (lf 1777815) (lf 1777815)) (node (lf 1135045111048913082) (lf 9002866885365735079978) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 1302683) (lf 12885426216) (lf 1302683) (lf 1302683)) (node (lf 69823216672815) (lf 864793391492759610) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709958062288) (lf 8560226073697495678984) (lf 123709958062288) (lf 123709958062288)) (node (lf 3440927) (lf 1044939574134423612) (lf 3440927) (lf 3440927))) (node (node (lf 57728185999397) (lf 14228062292) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412634141899923931268) (lf 950352989393338382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 1062930883168141332) (lf 66527500755017) (lf 66527500755017)) (lf 3539285))) (node (node (node (lf 13221798021) (lf 13691805772) (lf 13221798021) (lf 13221798021)) (node (lf 12886352046) (lf 783713205037154334) (lf 12886352046) (lf 12886352046)) (node (lf 8781650092566125265038) (lf 1062972119417978928) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 8707691956389057855526) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 105564056043584) (lf 1220629) (lf 1220629)) (node (lf 11511308769138242404392) (lf 1008916274136809512) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8120967257) (lf 747672308961034248) (lf 8120967257) (lf 8120967257)) (node (lf 140754468946164) (lf 8560118009296671146032) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 999903581552459918) (lf 123156980039726) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864796144299327662) (lf 918839885556187200) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1990887) (lf 6125057700878335901710) (lf 1990887) (lf 1990887)) (node (lf 3260715) (lf 1153049056546455612) (lf 3260715) (lf 3260715))) (node (node (lf 8633913991695749628042) (lf 8264852997332330070040) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535120453701) (lf 1004393987374891044) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726091) (lf 7010528450110397169700) (lf 15906726091) (lf 15906726091)) (lf 3514795))) (node (node (node (lf 1122313) (lf 1597566) (lf 1122313) (lf 1122313)) (node (lf 16443138213) (lf 864777997927317534) (lf 16443138213) (lf 16443138213)) (node (lf 15101206733) (lf 127557509644348) (lf 15101206733) (lf 15101206733)) (node (lf 16980549861) (lf 8781695105466144456742) (lf 16980549861) (lf 16980549861))) (node (node (lf 1745045) (lf 13087260792) (lf 1745045) (lf 1745045)) (node (lf 105015911276715) (lf 7084369475098456277038) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007699) (lf 6789194527430081380360) (lf 1007699) (lf 1007699)) (node (lf 70927023808577) (lf 8707800048277673082928) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 2751766533) (lf 116560715481146) (lf 2751766533) (lf 2751766533)) (node (lf 70922862567481) (lf 1008918474770874444) (lf 70922862567481) (lf 70922862567481)) (node (lf 7315693637) (lf 9002803819577788989454) (lf 7315693637) (lf 7315693637)) (node (lf 3522875) (lf 9445777915210640457808) (lf 3522875) (lf 3522875))) (node (node (lf 26941189316623) (lf 783709906502271000) (lf 26941189316623) (lf 26941189316623)) (node (lf 119310502109321) (lf 1004417077119418404) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676941) (lf 801730897652367396) (lf 15906676941) (lf 15906676941)) (lf 3211631)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 97318524477583) (lf 900803496814116888) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772278987) (lf 1004399485335765034) (lf 15772278987) (lf 15772278987)) (node (lf 17248936173) (lf 9445615761434799013924) (lf 17248936173) (lf 17248936173))) (node (node (lf 11476787339) (lf 109964249595944) (lf 11476787339) (lf 11476787339)) (node (lf 105015777091763) (lf 1134993975838441502) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098997070630109332) (lf 1062977069569114216) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 113643491687329514818043960) (lf 9002839863767970807850) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84628054252196339615170568) (lf 105563719991326) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738356211743) (lf 7084387493895012302902) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389369933) (lf 1062924286098374664) (lf 8389369933) (lf 8389369933)) (node (lf 3178761) (lf 7674701319752812838968) (lf 3178761) (lf 3178761))) (node (node (lf 22542605918217) (lf 113263388508236) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 1004399483054063624) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 9445471637450629873684) (lf 7449927719) (lf 7449927719)) (lf 3440973))) (node (node (node (lf 2483200005) (lf 1597480) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959783715651750) (lf 864777994169024542) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906513101) (lf 1071979318270083114) (lf 15906513101) (lf 15906513101)) (node (lf 15638077617) (lf 9445498668943998795814) (lf 15638077617) (lf 15638077617))) (node (node (lf 927828394254614662) (lf 900827140340645946) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1515577) (lf 1008908577555300392) (lf 1515577) (lf 1515577)) (node (lf 1827015) (lf 6493992579054663139336) (lf 1827015) (lf 1827015)) (node (lf 70926889558077) (lf 9445669807928862441514) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10671579283) (lf 14227767336) (lf 10671579283) (lf 10671579283)) (node (lf 96114251527134608856825886) (lf 1008908579166224442) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 843877) (lf 9445669789237164769288) (lf 843877) (lf 843877)) (node (lf 3227941) (lf 1153025966801928252) (lf 3227941) (lf 3227941))) (node (node (lf 57727649128457) (lf 138553498501216) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302198343) (lf 122605076447246) (lf 5302198343) (lf 5302198343)) (node (lf 13282196222757368004648) (lf 6494001601647080685604) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3473751))) (node (node (node (lf 2617368583) (lf 14228414548) (lf 2617368583) (lf 2617368583)) (node (lf 11289920813158002606098) (lf 8264961087021922041886) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53331750412365) (lf 1153044112099770418) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727597867123) (lf 882796790993616934) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182981044251920580612) (lf 1135019269370642508) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416639129) (lf 112158239719464) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 8781397851398063046664) (lf 8120901657) (lf 8120901657)) (node (lf 70927023792239) (lf 882802288551755824) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 6509813785) (lf 102266795671606) (lf 6509813785) (lf 6509813785)) (node (lf 860289795624386718) (lf 927847084810944576) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1925315) (lf 8707601871202370748430) (lf 1925315) (lf 1925315)) (node (lf 3244337) (lf 1153052355081388092) (lf 3244337) (lf 3244337))) (node (node (lf 4093992997) (lf 783709901133512728) (lf 4093992997) (lf 4093992997)) (node (lf 57729259986953) (lf 1004399484933111844) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 9002776810074652622884) (lf 16040943787) (lf 16040943787)) (lf 3309923))) (node (node (node (lf 9740061028098481635332) (lf 878304192119652376) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16443187349) (lf 7822320294045380313118) (lf 16443187349) (lf 16443187349)) (node (lf 696403) (lf 129749620613180) (lf 696403) (lf 696403)) (node (lf 8523817079) (lf 6789194546121779052586) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893331) (lf 95667712540696) (lf 10268893331) (lf 10268893331)) (node (lf 102816351084699) (lf 7084387489496965791790) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608356753915930) (lf 8560081958509419560968) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926889394241) (lf 9003074054247129382960) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 30239724216359) (lf 12483280954) (lf 30239724216359) (lf 30239724216359)) (node (lf 70922862534705) (lf 1135020364117508174) (lf 70922862534705) (lf 70922862534705)) (node (lf 6778560549) (lf 9445561706144642564110) (lf 6778560549) (lf 6778560549)) (node (lf 3440961) (lf 9445795942803289505896) (lf 3440961) (lf 3440961))) (node (node (lf 25841409253391) (lf 7822239225953552613400) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035209) (lf 1062972118612672548) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 8560118002699601379364) (lf 1957999) (lf 1957999)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 131403519221903) (lf 8265069170114444247064) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388921925) (lf 116009885728810) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040927409) (lf 8707908128071660404772) (lf 16040927409) (lf 16040927409))) (node (node (lf 1679493) (lf 10939727912) (lf 1679493) (lf 1679493)) (node (lf 135802505339063) (lf 900815587817930792) (lf 135802505339063) (lf 135802505339063)) (node (lf 729159) (lf 1099008065611399276) (lf 729159) (lf 729159)) (node (lf 8389615731) (lf 936842186350624810) (lf 8389615731) (lf 8389615731))) (node (node (lf 828746454143238280) (lf 116558836432926) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823350956063) (lf 900819989488533558) (lf 69823350956063) (lf 69823350956063)) (node (lf 778271) (lf 7674701293364533772296) (lf 778271) (lf 778271)) (node (lf 3293455) (lf 8707800052675719594040) (lf 3293455) (lf 3293455))) (node (node (lf 57727649128487) (lf 138552156323916) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 122604673794056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 7010528441314304147476) (lf 15638257863) (lf 15638257863)) (lf 3440975))) (node (node (node (lf 10000343173) (lf 12483584058) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959233624260750) (lf 6715398556030482104350) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523106831) (lf 1004403883784994864) (lf 44535523106831) (lf 44535523106831)) (node (lf 1071986469257216176) (lf 7674638259462424887334) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1204243) (lf 900827140743299136) (lf 1204243) (lf 1204243)) (node (lf 31339772715033) (lf 927847081589604392) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023575) (lf 7231862342004387381256) (lf 2023575) (lf 2023575)) (node (lf 114852675792889672658419772) (lf 9445777894319919530026) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627467) (lf 1032232) (lf 12550627467) (lf 12550627467)) (node (lf 106115691372719) (lf 1135009369135480890) (lf 106115691372719) (lf 106115691372719)) (node (lf 942187) (lf 9445777875628221857800) (lf 942187) (lf 942187)) (node (lf 3162407) (lf 1153029265336860732) (lf 3162407) (lf 3162407))) (node (node (lf 7181000715) (lf 16912466044) (lf 7181000715) (lf 7181000715)) (node (lf 13893181639) (lf 1062965520066510862) (lf 13893181639) (lf 13893181639)) (node (lf 128108541542600) (lf 7674593222366639472676) (lf 128108541542600) (lf 128108541542600)) (lf 3440987))) (node (node (node (lf 11208302727) (lf 15033720928) (lf 11208302727) (lf 11208302727)) (node (lf 16308953267) (lf 7527109338470707314718) (lf 16308953267) (lf 16308953267)) (node (lf 114912858317001) (lf 1062965522885083192) (lf 114912858317001) (lf 114912858317001)) (node (lf 66528306045013) (lf 1071947978161750054) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1220755) (lf 116559172321364) (lf 1220755) (lf 1220755)) (node (lf 1531963) (lf 116556286296104) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 765686707470549000) (lf 15101272265) (lf 15101272265)) (node (lf 115457138711704186097745982) (lf 1071953475719888944) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 319523) (lf 116560447045686) (lf 319523) (lf 319523)) (node (lf 4362592317) (lf 1135012667536113728) (lf 4362592317) (lf 4362592317)) (node (lf 1597603) (lf 6789167509130851991566) (lf 1597603) (lf 1597603)) (node (lf 3277107) (lf 9445777905315035807806) (lf 3277107) (lf 3277107))) (node (node (lf 7315267621) (lf 918817891967893528) (lf 7315267621) (lf 7315267621)) (node (lf 57729259970569) (lf 90165524004900) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 792723698397610020) (lf 1941613) (lf 1941613)) (lf 3228009))) (node (node (node (lf 110511187370117) (lf 1008913529116033048) (lf 110511187370117) (lf 110511187370117)) (node (lf 134152768077972) (lf 900806795349000222) (lf 134152768077972) (lf 134152768077972)) (node (lf 1990867) (lf 134155384815676) (lf 1990867) (lf 1990867)) (node (lf 16577781943) (lf 8560081977201117233194) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671546515) (lf 109961363914776) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078618) (lf 837765196658720814) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728715) (lf 7674647250169005228040) (lf 1728715) (lf 1728715)) (node (lf 141304224555201) (lf 828760191998033970) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 88859811120685952352403462) (lf 116561118134336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691389105) (lf 1135030259722158176) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241445) (lf 1044913185855340558) (lf 15638241445) (lf 15638241445)) (lf 3195205)) (node (node (lf 61026049810447) (lf 7379535382582227583000) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560226109437932765320) (lf 1153037514090479652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826438094895) (lf 855774093315112996) (lf 69826438094895) (lf 69826438094895)) (lf 3309941)))) (node (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 105015105904783) (lf 1008889887468552216) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114947140) (lf 950367284923760682) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248919785) (lf 9445795905419894161444) (lf 17248919785) (lf 17248919785))) (node (node (lf 9961448981879698046982) (lf 1008901984982138926) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 135802505322675) (lf 1135002771930857512) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777875) (lf 1153055659186454644) (lf 1777875) (lf 1777875)) (node (lf 16980599019) (lf 1098971775351881770) (lf 16980599019) (lf 16980599019))) (node (node (lf 972878684850667656) (lf 10604232734) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 34638576082975) (lf 1135007170112225334) (lf 34638576082975) (lf 34638576082975)) (node (lf 1843297) (lf 8560172030501967134728) (lf 1843297) (lf 1843297)) (node (lf 3375385) (lf 8781713129760258621496) (lf 3375385) (lf 3375385))) (node (node (lf 31339370061861) (lf 13825409102) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111478853765) (lf 1153044109281198088) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 828743699323617300) (lf 16577781927) (lf 16577781927)) (lf 3391829))) (node (node (node (lf 1351813) (lf 12885450816) (lf 1351813) (lf 1351813)) (node (lf 35737416622121) (lf 7822203200455068467230) (lf 35737416622121) (lf 35737416622121)) (node (lf 131405666967695) (lf 1004410480854859824) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852679219) (lf 801731997163995174) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013707411) (lf 1008913531800387648) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 1135012667535654952) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973385289) (lf 8781388844198808289288) (lf 5973385289) (lf 5973385289)) (node (lf 141304224768245) (lf 9445831937515448074282) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 4228112399) (lf 109962840309806) (lf 4228112399) (lf 4228112399)) (node (lf 105015911309471) (lf 9298059838636526469184) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990885) (lf 9445831918823750402056) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 1153035862406725692) (lf 3309863) (lf 3309863))) (node (node (lf 837765199679471754) (lf 7084261376612771282968) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893165191) (lf 950352989795991572) (lf 13893165191) (lf 13893165191)) (node (lf 7449960491) (lf 9445480653445977653284) (lf 7449960491) (lf 7449960491)) (lf 3408225))) (node (node (node (lf 13355835527) (lf 1597560) (lf 13355835527) (lf 13355835527)) (node (lf 12416606373) (lf 837756400565698590) (lf 12416606373) (lf 12416606373)) (node (lf 14027448521) (lf 122608297689148) (lf 14027448521) (lf 14027448521)) (node (lf 13724936103172250566740) (lf 9445588740936546369574) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10268876933) (lf 1135030259721961539) (lf 10268876933) (lf 10268876933)) (node (lf 33539064487979) (lf 138546787581992) (lf 33539064487979) (lf 33539064487979)) (node (lf 761939) (lf 8560054936911655288840) (lf 761939) (lf 761939)) (node (lf 70927023841401) (lf 8707718983484380266544) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1368227) (lf 12214845494) (lf 1368227) (lf 1368227)) (node (lf 4362592305) (lf 918844283200045128) (lf 4362592305) (lf 4362592305)) (node (lf 7852597349) (lf 9002776797980024717326) (lf 7852597349) (lf 7852597349)) (node (lf 3424567) (lf 9003056050843736145988) (lf 3424567) (lf 3424567))) (node (node (lf 26941189349415) (lf 83571339755544) (lf 26941189349415) (lf 26941189349415)) (node (lf 99135754527527676485877768) (lf 950363985986175012) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16980484331) (lf 8707655926492527198244) (lf 16980484331) (lf 16980484331)) (lf 3391851))) (node (node (node (lf 109961364447366) (lf 89620801191966) (lf 109961364447366) (lf 109961364447366)) (node (lf 34638441930803) (lf 8265069173412979130398) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974726248130400632900) (lf 140752454680636) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528440295481) (lf 9445525692740786323498) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12282159239) (lf 123155503644696) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311931) (lf 864786794422992942) (lf 68723839311931) (lf 68723839311931)) (node (lf 1663131) (lf 8560117987306438590472) (lf 1663131) (lf 1663131)) (node (lf 3187075) (lf 855785088431390776) (lf 3187075) (lf 3187075))) (node (node (lf 127005875298439) (lf 12885934144) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115624272048) (lf 116009886015530) (lf 106115624272048) (lf 106115624272048)) (node (lf 16443547845) (lf 1152999578522845198) (lf 16443547845) (lf 16443547845)) (lf 3342661)) (node (node (lf 61027123585039) (lf 837753102030815256) (lf 61027123585039) (lf 61027123585039)) (node (lf 1663051) (lf 1004403883113906214) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 1062939679261163556) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p28095 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f4467b8d2f0fa233dc1d58d2d0c7e093c65c856d03ba055413f8cdd00063324108820f0e3a34ac652808303721d143fc87550f9a094400383fd0a71000e13f8cdd0fa233dc1d58d2d0c7e093c65c8ced1a2e07740aa8285049a1d5c3f5873d0e8e34a465282171a5616fc2c780029a53020c0278fd1037109fe3e88cf7075634b431f824f197233b468b81dd02aa0824102820b194a33246958285009e163c126827f02ed0eae1278cb9075615a42b18d290c46349a38ec20504221c7466e43fd8b12349c31181d11a510eae1d583fd1a5134be16c8d0a87fb093c6978cb887570eac3118d2707fa342a0b4c15502d11cee39d86d10ff21fa42fc43fd99da345c3e88cf7049e32e40aa81cf19ba08241028ca51992013c142819107fa3f4c0b4400382ee000c0dc4ced9a1633b47ea8cdc99db093c65c82070ec31d846764fdf807a00927ecc5991fb13f7604885029f7302247dc47d782c61f5a7edc00b01313f6602e81889faf083c2cc870299fb023c67e4fd5849e073c65c4fd18a6605da3e8c24f19721f446948d2f83b6342a3bec7bb0ef933f610481c28fa3058c7e885c90fa202240e147d199fa342c17387d1040a082c6978cc89fa71c043954d2f9a56345c1278cb90c46189c1228d271a5e06441ac86d115813f461278cb919ba073c6854fcf84c204ea7e6c42b0a053f2e0c88cc89f7b1b445ad4f8f8852140a68ec6d10bf133f60b1824f1972342c0e781db19ba34a4654c0890b9207123fbc38908fa0e5a3f9c1630a8a15340c4801704b91f5e00a801d0312151c12e43ab8af2093c65c8027006600bc68e8ca9071612241d547d199da093c65c876183aa342a3a8c4d309711d0e03181868e4701147c741378ff21f5a09ac137026a009238ec5bf1a551c662e885028a6f14dc121470d87160eae21883aa8acb0e242b5847d0731093e0ae8565049e33b42be8d2903b2342a383c8070ea11976386872281a3197406887070fed017e02f84b88e170e2c1d5470380ba0612380c8070e6d1bf6381873a8cbf14e438587d08cb717142e385028a6f1cdc403874c859320243a1424f8a6e0b2468b820d02ba15941278ca90b0234b429b8fb50aee0fdc38e871919fa349c342855b0a763ddc66e87611a3a00c41c4815d03060614024805d194a020c38087f31a2e0a7467b80b90c7e002432d865f0df91c0613e824f1952160469685371f6a15dc1fb871d0e3233f469386850ab61d841648d17053a1c027bbc15d040a1fd40b5853b0a7a3ef23b0c15d02b2056c66e8cf7040a1fd40b5853b0a7a060c12987608feb002c00681850a8a070a3f9c2db1a151d8610281c08593093c7da8d1d1f8a34b438c8cfd02ba00fc0b585770afa349c69486851f9a0b24685470199ee18fc7e5865b0ea2197e40387f2859332a423e856b19fa0d4c359865f0fea1c043b08f7705913f362be8d290a7614dc0ae827d0306081466e81d31a153f2e05c824a9f9304b417b4fc782ba05aa29bc5371a5a3f162c0875382ba159229bccc902ba14dc3a98d268a6f342c29b86b30d5e34a43138d2e8a6f1c6467e86850abe066c2c685370b5d3f0e1c580470b060e9a38ec47b08fa347432cc38b008e160c1d445378e3233f4342855f049e32a43ea87010fc21fd432f865908f611f429b8d1d0716011c2c183ab082a10c42ee8d288dff1cdc37f87d30b5d1c1e383871c9f8305743a9c5770acb00fc0b5424f82ba010c1278d290afa05aa13fc73910121d4a127c0430e3233f40ae826504e2342c67b8d2d0d66056c31f856502d614ec29e85771a4e1a1432c87f30dfe1cdc3a8824f199209fc12682d705be337404481c484ff09f413f8183041a345a127c15b03360a041274fbf89aa047a127c3fd000a093a7dec185002a070a7ddc4a705553ede269848e8ef31fe43bc471982ba3ed468e8fb7001a009c0218ca904be09b467b8d2d1a16056c05c863f08fa034438c86ff0ea2094416b82df05b2337468b8fb9840e06fa7dbcfb51a3a05740b5826b04be09b429e855b0afa32a467b8d2d1a1634a405c847d02b618fc359865d0fe61bfc3a8825105ae0b7c16c8cdd1a2e081c0e04fb582ba011c2c1816a8e5f1fe43974fb38ba6024c0e24fb18e061f3429c4faf8b9e070a7d6c4d10a4d1c9e0ac804f03de05ca392c8190e4902d624e872710021eb2059c0b3002a02d24e8c2bf056a0b044e849e985720b0c4f44fab809a16340b94fa991ee25c40a689109f4f128424f812b1f4b024c2814fa39f4634143408d029f471a243428d3e9f4318142ac4f9f811e17240e347898fde1e227cec197031632ea7cdc51908b210242214f99824e050a7cbc5d103853e5617d8f938d4a1a8c2ac4f91826200921fec58d02e90fde1fe84a307ed3e3e1c584890afe0eaa7c6c5cd0b96140a7c5c129025600927c4c4db023d3e1e3df8f85901e1e7a7c1c40108413e0635086ca9eff10242194f7d9986339c0cd8cee9ef7173c0e342f58e521f1c4104121837e070c09685d10ba6140a08bc121094e045a179c2f50a020bca544c5890b7e17ea2f5c2290311178e2f185eb0ab1299e0998144943f133c15d868c940725ec4d689c982a2246a26ec4dd14ce2d440a78a0289bb2724544814d143d1256237849509ba120a7bcc127028927260a9815113913dde654810919f93dd6043808b0a05) (q (ReplayFast.packedGroup 6 0x10f2404c5050dd619542918f870905201e2498fc304f520067c284808fff1c143da47f98d361b521dac3b50f691fd62ba83a68fe3100421d47ef84a60a8a3f6c05909711fae2eb86b48fcb03e401247e1883e10ec3c9878a8fbf170c7d0412182c204823eec67320791f3e2c48d1c8f970afc4f447c7832a3e723b9c19d1f5517ae0b087f4849b057c2f5415b82b60932128c15b04a1092e0ad824a82e7055c0b9417782ae05da0b8c15702e106e60ac81b8872b0e241ca439787120e5a1ccc389073112162378484887b144c21e448388de120a23fc46f08fd148e28885228dab145436a41418a2e050236bc5150dad1b4e28a86d28db7145436d443b8a2610ea3b3c7730ecd1ec63e387b08f031f1c3c047118ff21c423d9c8090f651dde40487768e5b202439647c990121f823c8c7ef0f211eae40087aa8f7720043ff4641901e19022e0c80f0b811eb640787ac8f1b203c3c647af90321eba3b5c76b0fd91ee63b587dc8eff1dac3bf43b58f760ed23cdc7bb0f351c5e3dd87168e271eec38947698fd61da23b1c7eb0ec51c6e3f5871a8a73201c29c47b7900e1f92320c7f10c8117063ef85c08a731f2429c47b58f9e14e23d9c7cb0a7113be3db84ee8f631ee427747af8f6613ba3d6c7b509dd12763d7849c8f571eb424e47818f621272384c7ab09390ed63c083b480131c24004507f8b1a05d60ab81748737134c1cd507d824e03c40a246d98a2a1b6250fc671143d04c628e81308e6f11cc39b50038a32400a2b2c0310ac93f660af8fd899fb058467e470382be1c0a2a8c1610aa13e6628e8f989f3f05847cf4f9782c23e5a7bdc1611ef50e8e1c583a287530e2c1d4464b88ee192a062c4790189061e0af81868313057c0c441bf82c206fa295c5190a55149e28c8526830b057c0c2418382be060a0c0c15f0301124e2398492891b11cc246449188e61242209c38f08250e961c583a4874f0e2c1d344438a36110a296c5190a590f0e1c683c2838f05840e341c182c207020e2c1610389070e0b081c2888b146c22244418a361102223c51b088d112628d84489973093c65c425d82c609720a4c51d0291050e28e8142828b14740a2446389ae118a654c16119513f5e0af8fd69f6705847d9507b8a32135c2348526a0f3049c07e8343029714740a54f798a3a3de20a3c51d028d41de808868ca0eb00d403c50678a121a543379066891f11cc073848ea0e7179433386cca0e312dc08d4813833a36ca231c51908c51e963d28812a0df0ebc7c183dd0f0b1e143c6446388c6149a833c4c70dd6419a836c2b90ce21a32835c2a50d7141a622c8432a0cf203435c5065859e40ca831c0c702351d5e3ab8374a0c316ac348505f8d3e1a742ac505d8a021b2a3c3c8010f0d41662f29058a0b70d0c16a50598bbe1562294c5190de614a282bc6910ff6205e40c8515102e1b52401c69b0a2a0c7433986d48ecb200c3b250558572414e3388690a0a31194319504989aa41223c1c7930f0512062378480999f1474667504f8a3214a2826c3af07bd412e0ae827482d709d40b582768e0b00243dd8704a09319a40405047836233020b5c04302d5411625a81188f4b1f1c3d250438a32333e26c8528997f34cc65f8191199d1e4e40c8792a0831a847f44fe582c23f9281fc6f30a4940f61939038873711cc1cd471d88e61c7281dc6670d951d1628e874494cf1474533408188e602027bece3903623df281cc16f051940de40f874b8fde1d2a406c68d054b0a944065025a04a1a327efc0d71fbd40d637a82450701403623980e720190a9640787fc85470a8c25b82a4a067037407a903189aa046a817c46f0caa120a247c669091d332628e8cc8a05b1364815c0f5059e3fea814c43f0165409e12982cf04ed40967c287fca04719bc3aa4fb788e63eda810c80f0ec9407e237839308fd407634a8d2aa03700d404c475d90321d7280cc12d1fe6405e137813aa02b036c809c12d027540467f087faa01f0ebc3d4c8190f521272806c4d5091d149628c846909ae14923b8c7730ee1402e063813aa013207c3ccc7ef0f31401e12480eb051540161698116a0071bdc294425b9f26096a800c1271fcd34a623b850284b70cf417b82f904b634a27ffcf7500493ff605080249ff7036c08d4ff98d3a1b1a362c5df0d3e1b127fbc51d066a299a7fac5010d8d1d7e400875e8e4320043904ff38d421b1a3abc757102d3fc60fb8ed6891711cc247439b8736122a7f7c47309151f163e387c481030374247407f80fe002c0404fed84a60bca7f5c69905fe1ae27f4c25305ed3f9e28e833901fa05123cfc8030f3d3f962e481c29fc71ef47f0c819102d3f5612982a69fa31a847d7c5e90d913eb628a867306221b52697c0db027534b606e813a9a57145433983290da934a60de855881ab036406a80249a2f0edc1fd4cf7901e20323d0c7a10d7220044084ced8f3e1e16407878499bb20043d04cc9867e03f453347558a2a1a5437187550daa32964068803901e206a3e8c0f102351f3607a811a8e531f1c39447618f8a1f1c401475790321db23aac6e30e8f1a5435c474581e2299a3a1c5191f5904c609881448e6f134c246471d873612322a8c089043a3eba1fec737100e1c3a1d5c5a10b3e12e213fc15f0b421d0a003c5510a8a015c0c24003849e32e43b08ced1a2e) (ReplayFast.packedGroup 6 0xc7418d8a348c83190438451a58a3a28b48d28ab0a37314748dbca9315420c8c51451b5862e2ac28d9c10b00dd46c6167811ea35f163c0b951a3a3460d2a563c51d0cb92b165638ac5089e2b0a8d6c085015d46ae28d85cf0b3a182a8d4c2cd0555469e0478f7aa34b0ca455151a389ea13cc12982faa34305cc8cfc5b1233b1ee43a0519b80a602ba7fdc2d31ff5466648391979262053c476519589ea04ea8c9c2650275464628c851d155e28b40a789d2a31f0b7c8b0518d84e204ea8c5c59d0e0546268c48c55186e068c5ea5189a312310c0d38bcea313067c0d68beaa30f023c10d81c280c7018c02e8442a30b172467e51838446070a8c0c0710efe1c528bfc5f70dad45f61d784510879181630283bd08813eae36f8faaa2f70fa42ba803b0751109625f8424a2f313142288522817b02f40468024892f207c41087990f8a10ec24b8522a2ef082c0e1517581ba12326f7d1731bde36e40cc8cbaa2e745cc0c681a5199545ce67f818f1c8945762bd857f0d99330e66181a3032e06bc6554cc3a2ba06a40c88cc2a2bb45746575171a2e23a646fe81c91da545c68b881cb03aa372a8b8cddd039e39da8b7c5cf21cd02fe13d80bf04b945b675b81cf1c3545ae0c881971bad45a67398dd9039e3b328b3d16722d2382c0ec8df6a2d307540eb8f28a2cf376476f81db1d9945962be8fc6a2c7458c17082d91d31458e79382df1d4545864b4915f91e6053c486515d833a36ba126c59d0499456e268904e8d4b04cc17b82f30d4a051a3fcc66f0ff145662838522a29f141c2298522a10f029c0518024887f18f421f86349ffb421c3df40e5a272453c7bc8127028e039407d8ffc8da71b7c34a868d20221b4a8abc411004945562238445096a13fc0a5471d89a61c728a9c4d307f545461939084a19f00f486750858bee0ebc20090850db5364e66981071b253e4689c8149028e03ec7c8514f9ef244e409384a701f6051c2468085008200928a6c6990d71452e04280b0a2930cd41c251478d36205a8a2d1030d8d450e27e8432a2830cd409982f6a27f04cc0a3513d894e12d41fc51218cde448289dc6f51f5d44e609780f7028944de093813aa26b16c403891338e261f6a898c6a105ed40f607d903ca25f13042658a08a01f144c80743df8a260ebc1ef512d8156051a895c6951a551096285839308492cde0da8ea8963f176c35d48058ce219bc58f47a78f4e2cdc3728b308f4f1b7c3758b328e3f07240eb81d51d351a3e0e781d11da9197632e868f06560c84524468f946e0c8c572465d892a0c741948a38892b0c9418c832714bd1216263912a879311bc1e4879d0f4e3e143d4865d0ffa043c1e7868e879311bc24a8485225a043c38f865d0f5220141e4512d87960f5c3d487fb0d1d3f8e7f18522a25713042678a18a253142c24145958b2e165425c51278a0a120a5b9ca1b09922dca87bc57321ed44863729120a24b073c0ea8e7ea1bb437408751238bd2026240bc8170a4544663379118a2431414855511f8a1642aa88ecc9d0d66328288dc39309011e963d28746a23319c44af51178d2a41dc36a4b1b8cde19c458d47618d1a1d8429151158cde19c458e51138caa42aa888c901221f246c0a789aca21b26dc37289aea2170bdc7cb82f2a1ab0e4c86a510988c214aa883c4c10caa1434855510588ce14aa881c50102751cde1cf80e50e6d1e2681f84670bd21e247d751018bd23dfa3efc6c70d9a13f434e87de902f205c3de50ff8bd210ca3efc7df088143f632a868ca1f7003403d40098efe002287cc08f004943de2b886cca1eb02ac22450f38a721dd2878c5cf043a070a877c6290a5943b623086090c7543ae34d83210da943a612c8558a1cf02240e150e58c12438e22d8444a1c3015c83a50df871e140a86ec06707ed436e2c0866c87930f2434750d9837605e40124fd5894e12941988fd4a1af0cc4820c12d20811ed63da877d0729420e2bd83a6884b11fc8418424a1ab142c7c1908308fd434e3c58422a1a319cc3d5881c902b15fc1d147678ece2052867c041091943361db8440a19710043d750c98c9a1b1a863c0410749431602090c38afe0ea2860c3af0fe142fe0a590bd81420294012424d80ba093285dc5ab20a942e67c5813a9eff116c7bf4fa18ce63e8285bc64d1fe542d62c1870aa16703c47cc47c38f321f0a858c0410e1542be2f48465086613f436550ad89a2123a855d025090542a6084868ca14f039c24650a580820e9a851c7a50d69402621d90090da542860538f98a13f021404c509d8136422622f9088a13703f47cc5099884613ac35a5097807601ea84ac05300f51e2627e843300820ea233ac67504ae192a300c4eb0da512767ba809887bf12743c483de881f103c3008440a1271104848c6010ab11a963528cfca11f1a5433786d29a5734ac8088a1e99db151c33640f999da11fa062c0f90189423601a8099002a01ea845c69b0cde1b9436a50538576414a844c3b708851f961d7843c81ff03fc3f24f879f0e11fa843c78d08454216804843aa1071e443d147b18f622082840c0e70cd91e161ed8785083d40f607b80249f5719bc7d0c6950da93e760a18133068d09562538f98818b09540624d1d8afe0e9a4f4c4090881206633884c308de19542868a1f0ff61ff43d48f85079611fa407c3af0802))) (q (q (ReplayFast.packedGroup 6 0x7640ea8bee958b146c25785190942187c31285e50bd20da46348c65091e1c345628c62980f1b7428d84af0a32128461d8b9d0c3e18942f28c410bd2310c247870d187e2b161f983d115892f5626e835109e614645e386fb14ca479430f86cb04de404a532c25f04d609b427986cb04f217947e344dd8a3a0d448ef834909ba0b3c14984f509e6146453286fb17aa04ec80b826b0d9632a430f91e523220bf461d8c1917ff07245ee4bd586a2137428c8a650df613d4279921e94cb14741a891df06921374167828f069614645e3820717aa29946278c7f231e30d25eac4f509e646a25e3cbc706d20dac6254bc798760dcc63f437186e20dac1b28c5c86e3314c1b88c7e89bb137488e44f198e230ec0eb8bdc89bb137428e835123be0d2c279820709e22f1c31686c923c22faa5e3c62309e314741a891df239a0d2c10384dd17aa13c45e3862723c231fc61a81cf17f12f1e2798627232a1b1a278c4b123be14741a8834b041a12bc10a85a30692473412b8163040e137427984f10baa2f1c60386c90cce15643188bfe980f477c28e83510696081c28c91e10df62faa5ffc02100260e2c219809897d731fc61a81d319392f1e1a884f3178d2f561a884f3007e3f1c133857d178f1b2c61b91e1192631dc62e8ca10d0a2b7a26ec51d06a2477c1a584f30966128488e91cd041a2f545e3803f1f8e099c132857d0d96046c26e4bd5a23a13d427986230276036c31686c909b92f1e5ea8bc717d606346034bc78336069c5e34bd597fe31540c88bd4a3bf477c90d9227a44e32046548c1d039e2f84914c03f22c9489e0e981db183a2f84912c089038a488e01f92218a7a3f1a90dc35723bd2e762798c470d96076c5ce51df86a2317c8ef921b18be0d6c629521f8c4e405c365521d811206fa26ec3510a32147453286fb09ba317290dc2cf0a32486c90e8151062e288a90ec51d137a0c344e6521b8a3214740a9814d14b60c3454644dd857e137290cc293242f16640c152158c7e094256cd2150dce1ba456c52158a322b743788ae0a3c3478437486ef15c5484e2bb91f0a42308641a6520f8d961bea8f8c0391f8d473625884b30a3a47325c8d1f117222f528f3c7b70fa52e465c881a918a930de27986cb0a321bea5cccc37173206845f54c378346479a5c7c59d030d2e1661b8b85179e06945c74b858356067c5c24c37986e2f540d08b90a41b0c141bf520b85860ae447852098d6244323d3c7a71669481e19b837ea32b09a48ca417d8a9205f40125205979e2e3c0d48c42a407015c03c51cb8b32061a8dfc4af0942166431083f50b6d447688e8369237d447661d836d18a5299628c91cb223a1bbc3718b7894c329941c98a60a403247c185896ea3bf14748ef920123b247568ea8a6aa403477c28e8a4b162a2c3e1918b0e97fb480461b8bcf031a2ff2900d201178e067c5ff52018326062c5ea51ff8b32015c0c349e58a3214745828a45029e2792886c519221a26ca8f3c1af1709474e6298bdd031a069c0d291e7180546a680b86c6a23b146488e91cb16fa1ba45bb511d8a3228ee5ad8b530dca2d5a51cc51b15fa2d6c2fb8b4c862714741898a3923a628ea648c59d0305316e28c8b0d160a1b945844aeb8a3a2c34522832915d52e761368bce970f316c0d381a5192244745ce4b8197562e8c0d381a5176a44745c04af7896212cc8d44aef80ba0602529c2cd173d28e65298313862628e2529c51d1476294c1958b2695cf2b9c5fe8b8f031e2f3a573cae7031606545c24ae7970e06845e34a3b8a3a2bfc5778fe91475250e28d89429477291c51d8311146d291e18b832915cd28e628e8a4715ee0c5c51c4a478a3a0c2c1868a4695db14745638a47237a2bb28fec439151147ee37786e3160d47e628c91f9160e1bac58551f98dc247de36f8b029fd313d42798fe8a3eb2be43708afea3e72f7461d818b180547c68f881b1034a2faa8f8cb99034e2e128f7c59923b547b68c491f123de30dc0c681a523d947c68c48bcf17aa064c0d58bc7223a2e128f7c18b033e06845ff911d172147b68c48bfd223a2e3a8f4d1e917f12e6e5cd8b96a3d7015c0c24c5998b2314a8f4cbdd0d622fba8f3c1830302166402b8b98973f015c0c04b9b97361ac45cf511d80ae32662cc818498ef326463b8c7f0d5a31c262ccc590d62317264cd11d0d621abc64c51e5a3ca479c5e381a3180d479e0cb818b17d547965e78c4303222ff28f1d1e30dc21b7c56c51e395be1b9456d4c41988218946254a2b809601c2514c51d23c628ac51483291521478e28e8a3515420c945554a2b86560c9c51551bb94522a6c0a789cea37346e48dd832b063e2ac28ddc51d146a0c8451651a58a3a0b348d291bb14560c8c5554fd39fa647028f0c51915ba1b8c56d51df8a3a477c524c31706220c3452451df8a3a477c589830b14a1477e28e8307061e297a8eec4f509e612c4259851d05ee0aa41a651db830a006c2ac51d986520c745294aef8a3a2bbc51d832315fd475e02691aea3ab0c6c59351d3863e0c8453551d180ae473e2ce8184a39b0d2c1a4820d05510c4e28e831506260c2452f51cb8a321b9c5bdc6f10dda2dea8e4c51b0a3a02148cd51c78a36147405951c58b1216c28e1c2e70691470602781fd235d468e28e91a3069946fe1b28c36a37b0c6c57b51bb8a3a) (ReplayFast.packedGroup 6 0x2fce5f9885a9807004c010854117e62fd407380990f12216a5ffc38717fb18a42954bf58026008409d850122461b225f9c14f104d2fbe28086c8975734cc733818f1c311f1e6618bab0f8e36e40d08cca97d70bac2814be18cf212e25eac33707092f3e573838497971a843644bbd871e11d45ddc12d17731a842814bb588b62ece1c5838f21fd2ec626a9174975f049c28148e7975e1bc437488e6975f230437288c89757330c6778ddd031e38e25d4cae705f52e961998384974722e41c988ba97332344466839311b12e460e88e81171702240e244118822110a5c3c4bd0a452e1628690a30905099e13382f2970312241d446bd8dc63eb235bc6b709c61af2404c4c710112dae04785cf23052c4e1d4843295db2b9c1bf44b1854e28a42788aeb15ce12c41bf4aeb95d62bb460c81d517952bb60e58bfe95d730ec5e781cf181d2b9e044864b9fca0ccc65444b189620a9c27a84f30c962f1c8d4851923c6310c57086eb15b9192e2588a29054e13d4279837915d630fc8d244b1854e2bb45fe91e515ce13c42b8803514520b4c27a84f3096201fc03c80150032006c04c85e10276405c2d982610c952bd62b985b695db28a415384f115da0b348f68b8523120cdc8e4860d1fd232a41194aed854e13c457a8b990b32061c5768af78016005404c4af594520a9c01a805723fe01e4169918889e313c457a81d503b6311a57acbcf03b22fba576c571086246fa386c0410af61c32575cbe118be075461e4a398c0e180c2ac42a7854e0914514c4af0a3a243c25784f50a3225e40a7813b01b623d2502c30122c127962908b4892df30d40e78c7e9287053c482449586460ca44a7431392de0c6c4af42a7928613d427989e5060a0be41898495059a2bdc8e3815f096212cc1538257237228145c08a29182a2f2c0d28c41034e2e2c61380070ae247ba514c4f509e60c1417c91b903e628a402b81850b3228e4563c2db127528e66298c69034e2f72514cb911452073c5cb81a518a528a65ee81d30c462fba502c94309ea13cc4f2830505f20c4c24a82cd096212cc8c982a6892b14745638aed170e125418f8b12928727944a18a05238e2ea2502c943140a28a457591c7177a2bd45d98521147218445dd8623177a2eac28d8519176a1a245818b790bee2daa51cca39175d2bd68e38baf0c5228e60e98bb8940b250c5028a29a38e2ec24a1c9e509ea13cc4a18a0505f2489c62f4a0593ca0ddc8d1494393ca250c5028a29147207dc60a8c3515ea30ac9148bcb095e146428e8623184e162434481a70ac616bc3ec8763173b443c1654af593ca28e40fb8c19186a13cc2eb86b10d924432514c943140a2794279861118821b245f58a29183248246154a2983de2bd40e98c0314522f7257ac611181228a45f74a0593ca2bac60e861b14092bae4f2837b2345250e4f28af515d62e744a184390c4e18c46468c2303a631925cec9e5173a31fc61a8beb039e48a45fc4aff95f22bfc3728afa973b14645cdc94d12921b944a34af589e6184430d86c917d647e462d4aeb93ca28e66178c73039e074c5f99229192928a628d859d030a182c0059220940b07dc64149e589ba28e427989e50d9228148e38aeb175e31fc51481ff03f231cc8d58c0295d7471c50289e514722bac5dc8af503fe07e464a91ab18112bd664e84f30d9228a68fc8a2895d7471c51c8a0509e6279436484f503b62bac5148c77060247a413382f712752bae5758ba31eee45bc5d281fb17752bae0ff81f922de2fcc7bb8c0a945314745758a45161a3fa41918af4940b13cc4f286c91472317c6408c870d62076c8b791c717c2320c5d88f77180a07f462d49e5947213d4279813b011206fc17b826513ca317c64081db17c1279651c8a0509ea04ec2798089037e0bdc13282690d963fa48e3916f01b60df45cd89e523a628a25cdc51d177232540ff813f121127960ed8ba317e62fd40ff86b313c92e1e28e8aed092a2b1c5284a6984ca0bda502ca3909ea13cc0448fe5037e0bdc502813b04d230da502c4af09ea13cc28c851d0d9204ec06d826918ee2d4c534814f14092d2e2fb8b4a9473137451c837b048d28e65ea8f7709e61b2451c91e902c212bc25984a101123ee40e18b9d000e0cc4149811f173631640d2810b13a928e65ea91ab1eee058425780891f722e74198829314722afc5c38bf2988714648f18ae297ab058427a8fb905ce310c1bd91dd202e2f52621cc4306ee091a621c0891fca13cc36481c30a9a14f40b08fb905ce12840b5866d219e3f1c0b084f301123ee47f281c305ce1b2429e854d04e6420413a4c0785f213760448fe4895f12bc1b8911d09ba0d441238627180e465461b464b8c961562620cc41183207446384c41839e076c615477382ae1dca61fcfcf05ed2f5627985190c4e483a257c4af09ba30fc5ea4c0789ea13cc6034c3f89ea13cc09d8261180f0bdc10382fa97ab12bc1a8824694cb0c0c56544af895e13741a884f51f9e29925cccb9924092e760c18ad98a8a070a532c4f509e6147417b82fb05264842257c4dd06a212bc258851914ca00440098035007e00f45738ad9178e1bec5ce85df0c1e187c36185e50b4643a413c4b9d89e230fc5ce4ad98a322b625e3cc4b17f2075463f4ac584d604ea532cbd5178e0d4428c86fb14ca301c56284f1187f)) (q (ReplayFast.packedGroup 6 0x141c22985230f821eec52f87bd1fc2105440389cb0dea463c4e289cd1f0e432440186a11379201e33889c10f821eec52f8415100e41b44dc48078c9a195440389c494bf0abc52f51df898e477c8ac84531221477e3e087bb18ca24442d58906a28b053c26385072152148c3de901320c142a622988f69f770eec7dd90a911d543761c8847d21b942a68a2901323b2287c32690a9123945168a28a1f202647663fd8fe122be200c48f51458c9a19547db8916a127279c4fd4fbb9f76404c84950a98dea4512849c14f098e240c1d890610f7a45648f488fca0c33f848af880312853eee0a79061098e3eec3fd906d232d424627f813aa0c3193432a8fb711f93eee7f0901d1285297e83089b8944f0abc34643bb877623ac1dd91e121523edc332866b0c9a134c61b891f098e20a451391590896113c48a813b076e13fc22086052121289e33787c10f761a34161890693cf1a648ec476793fe279c51385db06021a640da87670d6d0eee26384150776471c8e9814f120a19bc28388f714be23ca3a8c4a51f750eee85484c70a0e105439b84d31f6e30dc3358665238e474c4a1866f029e457c09d882506461a6c27a84ff02563e2c40b80ff0776112c227875111f619dc84940c582520312854d0a923be478648f841512160b348e9915f098e141c48891e108a63f8a8efd1df240a10548e991c6980f301c3645205a3d24772854d0a9239147e63468109225147be8908eb08ecf1d9c1724a5d98963eac34d8a5ca15342a448b91df829e23f2854c2cd082a474c263850723be112c22791e9123e23ac48689150cde478440d881d1f0a1eec854891d0dea04ec1c384ff0a02433430886c8a1531954854902e8d6b0e0c37a86b51239478634d866f23c147b6122837ea3d3131c2838511029e457c4a18323024a1a6c625881b1f0a106c1ed8903082e1bd409d847f23cb140486451df882a474c16684c70a0e148c3de8fe123ba477c337915f0d3647868758c4b060a0dfc1228908a3bf10548e9891f23bb131c28385230f7a3f844a1915f23b70c8c3fc51d986022c7a8e9c2cd0662094c1798273239b022401f80988d6b195435a51c99216471e0a788f0a37f09141c250778dea3fca601c45f20ed1f4606d80f11f320b4c80287d100a600d460151b981ce44da8d8d09f1f311ad634a85db0d6902ee09380bb1ef146ae22785f71ed102ee0a38085017546a60bd85a2a34b0ec438683f6a347136c815500581b640128cac4db232700d4155919180ae01f284cc0db2131106e67b8f850a1e130432a847f08360f6a7c3c45307263e1c291509989aa020469683a71f151ffe3ff848a8837106c35a47ff89a6201a3c6ccf70f1a143c2ed9098891f05741394405882a02621d9c64d20190ec6269848e819706d417240c98902032c06483db0f5611fc201840507660ec432b86510ffd463e0738669100d451e2c086ca94bf114c528c323228d29265248a5114bd46263268655197e27ba68bc4d708ba345a8c1c33d0fdd45de15286b4a2eb377c3478e78a2af3ae47a581cf1c3944be338866f1629353e6bc8d4f039e3572890ce8b0d0a3ae288ec38d08ea12e2838c53d0a8a16da7b0c49f095a046a7abc4a520e13b8607980649dbb0e4c2d58f609a37346c7ab81a91c1930be07a8c2f023d36766ce835f06ae368e7678ed908fa366a6cecda306d23b846ce847d1db9368e6d18f2508fa3cb2822c4a320893b2e765836506da3b6a765cecb06d23c32761cec306ca0d6c1b68ecc9d87447476183691dfd44761af83571d8129461858a50a21f014c886c03500f902065d884d5010143fe094816304ba154c7c550e9935e054448e50a7922e05444d243db88de142c3d640f981f20f6a851c0f5236141de30490cc970b13045c2506984f609cc323825c929f0c2c187894e910b22144438024874f03cc03a8118810302042bf90cf074d3f3e18682ff1f9d414e1a08a669fbf3f7c09d50418cde0c5c3aa50258caa130433783171f9e3eac1b290769fd304b47eac0e70275399e809803d1ccd3f3e337850b0caa1d527dcc50f0726310a733c6a105f238660dd80989bbb0cf48204dbd8c9a32fa699c4a30a4d330e3268655135632fe26880e70915328607e83431ef1327617e8374992b139c6254c938a16446a05dc0fb01760092528c307061a2942646c8eb190f054447f4c8382be476a369c66f0da5320626391208f131bcc3c4417d82be05f263bc31123b1291e1958a4698e703dc0a1468f83921a3a5b9c48516e531962679052989f1b9c6274b878a0a2e1a5c0c57f17011af634a86bc98c7173c8bb4c5f899e44ba62ec2cd1fa9316e0b08fb898b303c47fb4c5589a21232629c4d92005313e34d830d189719bc36a4c47888e11141df91568ea311cc3a84c438caa409423f443b88a20ebc21d480d8cde20343a347e188021f82620c27b04e6191c3364c3f826614745dc4c3d8266050a61bc38b214d239647286ef0dd62302472c8c50de2239261ac6f722b530be25282a88f4312f428686550dd61e842414c2b85a60dfa613c01300420262611c81b19ee1ad260ec38b071e41a260cc4d708ba149a60ac3370469303e2688fee98170e2c26890a697572eac65f819d035236f2604c6a70a052e1632a8b8497eb1bd45fa4c058a362ef2601c4db00f92fd660180db17e9) (ReplayFast.packedGroup 6 0x255a43ad119220e0c044b34495892a04f416e86f90a560e1c314862f10ea23743428f470d663dba46ec5db1ee1201e4ed82b913dd125635480e704de038c41484150e46193409e82dd018e143c37c907b0a56413c1c38383093e18a43178305092a317443a88dd100e237e50e89df1dba283a46ec2bb05862a9c4e38aaa90eb176c7914495882a1aa424a88598c8a1a9a24ac51909390c4e24a831290ab014c03c46578d2a195a414c53d0a9a19b23efcf1b1be206a468047a18212369a3c6c03510111d9e2bf90b08d6b134420a813b219e04ac04c43b5827a0ed232bcc231f551946250850289df458c77e44198af215ec24943bb8a2e04f416e86f920f6404c295915b18be04ec091812b077601fc27784188b17162c32a88fc8b1719c462f868d0ff63f8480e890489df105409d812b013200fc00586f922b60b3415781290a56112c809907b09de193413c825d0a7e151c2db81870b161f1c12283771a360c9419491bc8b17195449744ef8ce21a343c687fc883304f416e86f9202604ec095851720f614ac8ad812307760b34157840398be44644a98fb912ad0eee28786a9082a0e1c1c182450c520c148468099007e09ec32683bb0ece1a547d5881b19ee106c84943bb8776176c0858d3c877736840838d0485bb0eec1da891911d60b740638419057613bc48e90770c9a247c6408402892f100422785f7092e1b62277c4c70ce2141c486891d105220ac37a91d9143e193436686c7123e179434984fd20be0c7440b844b089e181448a44198832247486b890a8833247448580e3059a1bd41c18337083112163269128883310544868909120e06d416188091d210b7616e88eb0ce2031c15d91070805105e2e481c085bb0b7448f890b098e141c063833101ce0b3448b902f19ba204435a42dd923e243434a86a9098e141c28880c705ba100e073891685bb40bc3d084190f3a0b747f08a5c876b0eec20a84ef076a053c2428417025a100c4814417877613bc1da80c7029e131c283851701ce23f4237906112861e743de848122b2457c20b81250d361ec44014587889e4562242c0c7029e131c28380e7120a21d480e43b591fe0eec2778485082a0ed409689af08071bd483b86a113e21b2419984dd04d20bea1dac4ef0576133c1dd848501da19c428b80c701ce26c419487df08de142c855858b0ca2195c8b08bf30c9a1bd4839885510b2215c092869b10061b1c40d881d20be3e141ed875f0f56161c88d840108060a3402883b48b1719c415d850b099e42ac32b865108de0ca4076851711be237459881250d36200c40d881d1f0a0f6c3dd875f0f56446c200840318ca0a34028858b07691f7e19482bb099e03b43388b2d100620743dd87210ebe2b54632810f033a0a32242c0c70a1e1f7c511901d10363e140738485205e28623efc671018e0aec88380e7134913be3ef84ef238d10662638507083113be1dd87df137213ba4f8c12d0dea1a847338c0693730cc420a80e304a60bcc404c089013113be0a784ef059a031c4a180e71206297c19b866f098e141c28b915f11de23f4092869b21d6477440d8f8507b6105c24044ef829e031c07384ef0d2a202243ac81b1f0a40bc47e4809a2be23f418087a089df131c283851713fe28740928699083311bc404902f170a106466e84ee8fff058454f889b21b11f7e1dd87ff13e2288c06387df13fa04b419880e704a6435c50c82f714421a4c4dc47df90ea21dc28b80c7024a0c8c34d8c4b10363e1407384851432142c20d83db2252446c51084010c9a282c37a9073142e117c1db87de944f289c1c347ff87761ffc538895921ae26ba538c3bb01ce031c4d889a5138f1a544dcc5db17091ffe3ff80c701ce45844d789b9060a1f041919035059a2c724dcc12501d2133c28b89b10d36312c4d2881b1042142c7c283db0e52446c1ff84010282261c84e899c8fff039c28784cf018e26e43ff830523da1f023ffc50f099e145c3ff81250d3226c47d5881b083626924dcc2af059a44548898b188fff2ccc5968fab0f3e40ba3e0c7c106460cac57847c196660c7c58343bb87761f043ff89c7202629c454586f514b62a34401881d0f7626e450f4a7194b62a34401881d0f76319450f864d0caa28cc54185ab1f6e29c23ffc7c10776404c3ff49bd8af219b23ffc7ff11fe45844de89b0a1930a2c326824904ed3eee7508e7f03aa37424dec2bb13791ffe47f8fbb1666407434a8d2b103a193432a87bb165a31947db87fe9f771a644d8901d1a56207432686550f7631944d291971f6e2ca62d589868f830eec48c83bb0f8223fa52fc6f5070526f633784cf06461a6c625881d135e1eec37a868d1373479409d47ff965216ac55747c187761f043ff8959059a133c20a91d322c226c433783230d36312c40d881d135e3e143dd86f5231e04ec4d28501219247e2212c5d708491ffe3ff8958900f1a547d585db18451ffe1668807137226c434c8125099e145c20a866f06463eac40d881d08361eec4d2868d0c9a1ffa3e0c3bb0f822564166841523a6201c8b089bd048a26c419189af128e1bd40da8f1318b63a424dec3870dea26ba4dcc41523a645823e0c3bb100e26e426787c122c226c43378323222d26e632686551f6e2692403c2c3232d1f0620a91d312b10eee1dd8fbb228a131c33891df1382)))) (q (q (q (ReplayFast.packedGroup 6 0x3b4192903887371c74137839a93f73eac3cfc79f080525560858cd68b47187c2d1439f80a60092187c95502a20b741878c19205a40541cf430f82a20b744aa830f13f620743dd866f029a23e462e846308ba317c47e868d0a1a0d948204965898243f24aac30f13f6208c3b8814d02a204f4646901512d224c415f8241163121162658fb8861f308c18784d9190e054480a82dd0daa0e7e423895512ca21141cf89910982143432a8a23054a3faa1cfcbb101020e7c84c476f899642ea187cc23190e054409e80db05ba25644c982b5061e40544b482ff126209041ba876f0f76330c85384c1197d330e806871d0c9a261c265906c997f19545114c87984640b40a889b098bb193432a8cbf11f9308e0a689049833136436a4c0983ee06e2603c02b02d12e164d4898b0726265a5a6c0df022d2cc601f80892442070a3e6c2cf0f992c3e063910695ab0174056479187261e44510c44d21811e8e0968d2c8ec3031c201c50d08051b56233852688bb119c3a144598a1a3faa20dc4591a6627a21edc4c70ec10b7622e8a2105ba105436a42dd85ba0f6c4bb845d1442105420d86d5a0f6020220dc45d14420f6c8169015170a106c15a8956883726ac4c284cb15aa24ba1edc2dd0f46288422e902d202a410c26c8527225e1184379897f11be258428b81250d361b5440d841b07b610045a648df86522c3a3c8ca190f211e8e3d18a2108ba405426c852720860c5c285846f08c21bcc81288de8f47288422e902d1662288422e902d170a410c26086f312be19c43d189b6970b41ec5104b31857e0ad455547a39f7226323c8c4c10a1611fa210c79d0f463f843c884210da92cb606d9026964f15ec1d14b1f84820dd258cc30b1939288622e8a2113620c5c80a89691262313c15f875785fa09043ab4a1d848224c2500c50f06062c7a4dcc6670cc61562100d03704011eb61ff87ac88bb0b7450089b901922c6422e8905143a40fc47b4a1d91f6113426584010de642b447e846f0a160e4c50e88f30d423fcc326847f0d921e8c2eb8791083d287628b812514392c6622e8aa78de644224dcc2dd1372280222ec0c908ba240a541c5d30825117683d845c93f70c5c7d5445d8a1e26e4064845d18be23f448288f70726195418b8fab0f3e11fa4dcc0c911e9117620a883e8793135c1db845d07e903260a6907b07920aec0648415025a20fc09d80c713721a8409689510de6377412986c909ba0bea1e4c0c90792271e06390128793271c0648415107e25dc4b880e9099e145c4bf866f0de642dc1e449c78192105441f812d0276031c4dcc97d12ee271c4bf483f81ce20ee26890cf137103260a680c912c11ad62bd857107e5032635a90ad0192049428b897f183225dc34d832313f625d2064c97f12e220fc41d80c912ed1ad60a686b512f903261c9850b08de049407484cf0a2e19bc06446b58d6a2a0c4b0897f12ee106c191881b18952a2e0e48e0495071a5434c8b2694e33e940904a5d8e360332511c671056a1a32500ca2305ba321c50049e78a1e279a511c14d1441122e073848a8d7309ec2bc8c408cd7195435c448b8cd6122a510c2dd12f10f061e085a2943b1a6c3d88c4e94331e643d14a0b8756061a33cc5490aa619e488e49db8aa6153c1c78c0885bb105416e80db200a00d404c812b0275274e224861908850ed604283b4884313ac210468b81de009220dc517024a1a6420d43b580a602b216ec2dd14161a2c1da48df8a2e25b459689a0808f011c85a468b93b6286448184150dee400c26b8a230a5612ec88486290c5e1b34364864d0d261404350813b11be031c337826f07060c144e98c4b103620747c287bb22521a2c2d58a089433276c50c90030dee135c03f8415144614ac26791090c521b34364864d0a021a8409d8a8b018e19bc55382c3223e2b5250cc9db0df241ec295807f0c5e24d452e898a93b7288448190030dee28741c284bb09ae0abc46e83052212274c4ed890493f711bc2858b1893bf0e4c4fd49db91e6286447b49d38a2e276c4e989d913be11bc2858b2c944310545108a8320061bdc46e84d7070a01fc5118305055e2a2c884866f099e145c5538ad508de142c538896313062cb6092869b163310043d88c4a95ab259c50c8984954f03a4497846f0a2e24a4496892508020ebc092869b07b61c22545c937135629c44c64a838df241ec03f8935082a26a4863898b14e30e4c0368d2494bb16ac0368d36943316ac50c4a23a2ba0e8a510c6f9070d032634d83231896206c40e8f850191287637b8386943319bc34d832320ad2376096901304c2237205fc0bf04e9285e04280ac941f14f429f86a68833124c7db84192149282e35a83b493fb14ec33c49f18302060c03083aa93df3d2c77781d51c3926e6268848b1a3a315235ac0e70d69254e09c8502928715fc85248dd8d420bec17b8ae706f21b2243ac1d51c3d201e2e481c48feb1fd4191831b16391fd659983291621162e40382bb12ad1256161892e87770f943fa42dd85ba0eea201c4c1205d0b7609e82dd0df2413c24f907b01ce125488482af0a32031c20a88dd01c60984166858b013220247ba82f30d260ccc295844b0caa2c6c2018cc3130a266c8a889448b17195403f88750b16462243ac875130a24bc0368d1491bb0abc06382cd2232441c47e89ab2256) (ReplayFast.packedGroup 6 0x1b64276869312ce09444ab81b7122e316419a813311fa401c17b425180d225dc19888dd1e2506de3ae872501da43f40fe8140816b01a437a897680d3407405a86dd00d248b448b40b580d2245c28f80b51352269c24a82dd132102d64d38069240a245a035c517075e027405a908480d3269c18789570ce20ad4429884d10a2213c83d8985099631944d486ed192a26ac183880f0a2a0c4434a8fa112ce23f468e881b103a208407585a90b4e1eec390875f0516404c346863f018e038c08780bb00d201ac1e783410f022514272847104a21d643ad87050cbe17642f981b70b81325663289a9061e255c3cc881f0d7a26aa632c9a720f62614265830f12ae19c424a8529154e264425384d9133611347bc8f9911fa144c1d78401060a026c075843d13561e5c3cc86e70f56207c64a430f934e03f46508f791992251418289ab12ce313c37388230ee240b447e82c12476327201bc4d9006e436a183c957134e429c18389ab1f42207c1878799122e319447e880f81e248e47cc844b08ce118404d907b1322266c407898498cb0bfc4ab8307134e0ad47d088230ee20dd440e875f0f7603ac63290fd032e24ba01bc037028948ee11f892ea14f429c4d5523989b2149a853c9a5214e054c47e80f11f3241f44ab83110dd2142434a86a906a2269c37d84c7056a437c68e844b0b4a48e480a8346a473084c115863aa46f468c4c2433f867e41f280ec9a5203a05448e38916a46303f47bc522f86820bda804c6c9225e48d27c4c0f300ea3e2224ac5e90f12269424a86cb0d9a140437a9008892b1e244d285e913560254917813b24621a8435f912f134e1b9406d826f11fa125481c52359e9a3814919c1d11d4148c69178789134a44ec804d00912ed48be3c48501024e44ec8538976a45b410c0a688fca03b054c47e500982a634bc47e478988ce17a437986c90d9a1e2427e901c944f1bcc2f48991207e261428f91090a56269c4cd8629135619bc51383850c9a40247f98966a0130c14337869b210a251419d8d2b85ba245a513c5e913221bcc884899b080240fc4c283af0a5618a422589a718a623f451390090bee25141c283370676255c6958916944f1bcc29586292212266c81f898518a623f4266869b12ce0e14513830506661b642fb8944944f20743dd852b134e18a4513440f88b63dfc20786052457179c2ac515981fa0512871c44f22b2438c3de47b587121ed2913c1c306660712910c21b0b321c0a90fc8fd125e01b44c2521b8aea0ea2908c41d07a60e52907c4d90a5909fe253829900c309fc0c38061097123964729209917e238437688da9fa70fa48ee4f9d9fa605a21a6cf9d06994816376830ea3f30054006807ca3db47b437286eb136d47b64d886df135d47a600a800d00f136ae019802f1b55479642a805320fa02ba1f8c11507e201fa2b6c56d005e05a28f0c56302d1477e0c68168a2ab02ac8aa51dd8aea16da8ecc6f9221144b619d912c9ff712d42518ffaa3a7014c8a551c7824e34ba8dec973122605444c951b5831e068471e4c8d991a23d28cbcd1507ae3cda8c4c01f0022026205ec017003a02c201bc11f0236014c01b80bc837f023c0df51838aba16341ec85b0a2bf15843b99151872a1ddc39c51458ade32fa897c5d10389036689b80f101b246c25d4c12d175144ae28e8127215544a626782c10d19449e19c911f859a0e0a88ec2d12065446e28081291ee9080e0b78202a22b110422283bf0159444e02781e702e543fe0938146a1fb19cc14650e58ba20702871c5130a0e432a86fc6730dd2205a58cc67105722c62273c5710b6d02d627684e7016a050286dc0f1029143661eb8394a1330b9c7bd50118ba6070a649d09904ed2df680886bc968304b404a910a967f2cfc37086ef16812d665ac86ef16f9292609690fe929f253c5244c73897a449a3f9c4bf19250e9e26d83a6825f04bc63947d7853a086417387d70fe6071a40cc0eb103142162269084a1af19cc8a8506f889a41ba2eac40b0ba92d961dc83f2967f2cfc3748b6496fb2d5c3748b7c8d771a5435d50c18d4244ea5accb590dc22d5a3eec2b70fb942ee54a809d156d40762bf843284b70cf480e825a93af0b0415f89d6a16b3c541eb8f1c8cc716d433150b1894e0ab2856c32b1f55198e2d985588bc7178c33185590cce178a855c47521bd427628486baa133436c13950939e963a7c0e68ed8a0ef11444ba47478a121d1a830c5e908ca10ca82bc1792305123e0b1848ea09b1024222477b8e361dea820c40921c540e67868f2303a63a4281bc51b0812116c3028f7f0bce17847c9502f88124392813c09d13414096217842b088140760bd82349fff1ddc3ea4feb81fe0aaa062c0d701893ee6204845721993ede28d86051f2715647c98d28883319a407384190d99349e6938e11031e39827d2c5ab20993dd625680f31ffd0bd617a8140892f141c24b4efd8f2e1e1c1ee448582c605741398275018e121276ec57b0e15399e538809103852e06015856902d101160228b809bbb1dac3a04da1861646d2566c2dd15993476337905693f31f243f346758bd23e022f1c6750bc61b2a4efc9df13f1330e2ce8c82997f1cb40b4442383b2108a643c30b062e2caa4ecc19523ad273e4e7809d13b131760b1816105e50f761d7844d07b9308e0dd82369633)) (q (ReplayFast.packedGroup 6 0xebc07c4dd9841206fa695c33723d533ae6758ec51c86062c6f64ceb99d6376c0c98db699d706340cf8e368fdb00b43f64c9d836e331a64ac0db091d32167198d6103de39c2632c293192102d613180b481cb0cec0724c53a02644dc1a74ba5848a2e925c9c45f2199151e2b9866d0a8e16da5c6d04305a92dce0938b1ba3622c6601e813a946b0e4c8374717889614aa04fc1ef009e1c9c04f87170e7d0eee21683ba945b15d48524a278b1a066c02781ef0dfd279e10891ce935712e414d8a0a934b16344d249a98b1216c43e9870103e21dca4d3c58d033a26962d8919d0e4d266e0208f8f093926463db85fa930b06744c24957806a0214887821712ae3ee404c49858b1a0f5c2b3919f0ee51fde01887f692ef1594018847d01a5259e02a811100f1255e10991e4928b06442c6804f234124be8bd83e9201a01fa48bc0b92429213e8a287d48f27163437f477b8a9a17b2069c77b01a5034623e8031017218fc06844eb841e2b52271c03500f5138642787f288a31b94263845109c245f43c987990f7a207c29184e318951386263866f09d6138440b48fd81ba44da429cf990a3a006c0108679194202c2428c0d5226d180632a866f222d106633480e70926106421886cc887745e42fb87bd0f263f84300843a909f1e743c98a20909b1bdc29545cd8996195486a44978dd20c5424b44138b9a104a407c3210bee1a6c36d431f901e0c7c1908a34901f28b41958ab08ff7058c0af82a28fdb158486c45358a6a05d23eec7dd1b6e067469347dd82ca06a469346ff8dfe05ca3cfc6e70cde1b623c4cf4f1d4207c472d47878a1a19548114765936a1b844d6475f92f21b844bf475da17a087c89c475b9f6617247ee81c48eb3006400f80b08e4b03c40a14705921e1a6616e89728d1f03cc3f6465f85ba24aa046c08d024e02ba1d2c08107490f0e1f18059078517ce0af81610461170617081ed050a2b921a2c0f501e20d122d4c0ef1ee9169e2d3871f0d1e39c22d3cdd71bfe07346e2451781ea0b4c8159005094a4652276cf0d1c0a063472d44e984d2404a26fc0c7226d1256259911a88e3003c12e4423866a0ce412e428b85161a243418f4485173d443428f46836f06940cc8db2816b46141be86cc80d71e7c7d0406983d217ea01bc423134e00dc034897708e223f426781b7060a0ccc1988335128a255c4d58b1b122e03ac14589a9016a1b944d2903f0f1226144c8806b2212266a05ac28b1352269c23888fd00d225dc01b81b70662255c15d89ab066625141828423016a1fec85b8a1e851700dc0348977036e26ac4d3847111fa0cc44ab80eb066a245c1998945215a20743af828a836f26ac4d3806912ee108c01b8383125e137c4a282cd12ae0e1415381b7122e2c643af881d215a12520dbc92f12ae25140b78423134e00dc03489770266051425389ab064e06dc36f86e51352400c4d244df80d225dc21191be892b40644d44471a02a00da211c037202a01a44bb84230df22692211c03700d225dc47e8853109e053c48b833504a244da1e7cf7706fd0c1e198825305e60b343f7820506fd036619a838281771be4292403781b226940348977017626a4801806912ee03644d280bb135200dc36e896709ae26141838917224e14ac4d5895708961a6c55387891336264486b8945061f0cec8df430781b2269401b86dd0a5603644d2806912ee02ec4d48c5311fa135c4c289a7099e112c1878991060e1e3c3c38aa7133624bc90f8fa4861f02ec24a89a8860f03644d284d700d225dc05d89a9134e314c4b3830708c2266a183c44b11fa03a44c284cf00d225dc20089ab0cde0c8c0358945048a24bc90f807f0b560f7c26f8b9308462e3205dc037134e1b7c4d54037934e03644d2896700d225dc429884f017612ec26784cb200623f44c289a905a6118c34c899113ce0c1c40589171fc203c401b89ab060a312a05dc0d9017626a424a89911a5603644d2806912ee1bdc62988fd12ce449c4d58957100620743dd8a1f0c9a289c36640bb81b2269403489770176245c183810f13210c1e06c82dc821f1be488240cb8642032c3b290ea817701a44bb80d9134a26ac337851512ce1a64429884f2002049c3e8895711fa04ec18e8803057603ac06380e3103620744108d1d0176408467b87210676279c08789451322032c23184e9130a0f3c3c040d981b226aa146c13b04a3038c05d40d981b21b944d340d992ce09444ab8803103a1d7c3dd8673063a147c034897701b20abc169892f11fa269c5b9905501d6053c3ee828d122e25140ce8191032e0cec1228dd919d643fc01c885481b301a44bb80d9128a09144b3825112ae200c40e875f0f7619cc18e8307122e03b40a788fd01b6269c263892f05724324836430786760dfa06cc96704a2255c401881d0ebe0c7406c88fd01d60a2e3ee892e84a301a44bb825101ea01a44bb82cd12ce400406d90052056245c7ab84db0646464c06c83371289094647e814f2002245a06cc0db01b244dc48b40d992ce04944d380d91352032c810881b23b626aa06cc0d904a201a4169897684a301a44bb86f500d225dc1c189ab00d225dc62989a5092a26442838967134e131c0ee869b0cde0d3c40b8453246d036624a80d8836f32144f88e5e81971a6418080ca816b3f8405a875d00d225dc3378c4b21d6) (ReplayFast.packedGroup 6 0x19c445f82c124122384063910701ce234a26fccc9105501ae4158cc900d510f632a86d280d701ac425885f105610ec2a484a702661f0c28986d50716154c2a0801b209e139461b86dd0df222dc33688bb10e223144518ba309c6195440c8d2280d710ec035835105a901ae42f843b1056212c2a484a700d6413c318852680d7302c36a81330f86149c225846918be004c00d807b0aa61504336854f0c02147480980c71d860c141a084df111e01ac3f8843d1a0501ae436887d00d621ca300c6ed0dce23a22a7c2c1056a21b22a4c82b0042006c82980b11879137e289887b11aa22ac4508805119623a423780eb0bee0ebc3d5881d0f3d10ee415851d01e210ec26f84d90fd5137e415843b18b203c405a851d10be0e3c23a88bf11c61b9c6648745115219e418282b5097613544698601187e238221dc82b016a0d145d988b0816b20ac05a843a89a70abc83140b596f20d1405a883889373fbc138848c816b0cd489f8cc9016a008400d80b1048a004c00d807b0a9215040c385b7105e3f1c3e340b5816a19341c58869112202d442f851d087b00dc32a8892816b3154413803710be400405a8505098e137c2418f850ffa287c41a443b90560d1421d88ad09360d14415843b10be212c078907d1f320c1404d843d115e114445a443d9056136c429443b816a217c425854f087a23243379019118a142461b84a709a622dc21d9053113910f62a7838b176210f22a7c51f20321bec433884110c6154c2a090190cda00dc05a885f0caa153c0a988a5202a21aa452ce43104d153e425854f0a9207742fb860b1ee5226e2fb83150db102d6473885f0dca0d1445a885f0dca1bac36e80b511d1210e7fe85868fe301b442147c38a320e3c23a8bb88937054c4374499889e141c24c849b0a461f0c3f84893977a218a448c34510711fae66486788f3311f46d3434590be0d1442587eb114a1e6437c852b0896302c272810f006e210c43185cd108d223e44788931122173444d48cf8dbe238a3ccc7990fd62fca452c79917ea0d12443c8d90caa23a23f5c867068a3b141c58bb10f32212c337869b024a0e2c1c7885b006e131c28286e508de294487191db17ea112c423881b10c610cc67b86550fd5220e0b7823b1c451e664158799110e220a444ce971cea07546e44887868a1bd4187838b071e221c87f83cd111241846134889868a1bd4009802122461b34187801b0a9240040c4854f0c1644dc425807b04e222244178bab0bee219a444c5490a8216da443c021003602c2442c9db2006129c5bd488385ae049c28e888188ea276a43cc505006d1e665bc8345868a1e6483d885a8f3321043cc843c90d3134c7f74799868a210426d88531df913961c58013071a006c26b8469215910f60a98826868b21041a28843087a1b743798c0b09ca217c2a982d70a9e1a9c895851f0026008c010801b0f32233c16e88848f33154c16b854f0d4e44ac902888111123f3c44144e58aa60b5c2a786a72256302c233923909ca21ec43c920510d1139617e885f029a221c44490ab110510f6882843d2086209a21ec43d20d912be37382dc887b212c818904f0a56129c2258f990136217c26683af0a2612bc21e84e50802234445286e720a912be3cc881f095d42ae186878697671364429c0f110a50d16421885b068a212c46d8bb31081402685b8036976713142c387bd1fc2217c257cc4f10cd0d16423885b095e008400d80b110820b5c0a98efd21fe209c0938345028512be420885b095e0b5c2a785530d4e44ac77e44af9082236c2f49009095e2ecc864500985fa0b5c00980210a823f1c80450859d423b6c0e68f4c97672ecc16b854f0042071400985410036186431886bf225642ac0578139046608c41a4829d05264212864c85b10821b2c0a9910301b6209a85bc0e70925236e42090b711ce236a85bc6f10dce238a856c07907e931562698c36981f31541388c0e9f0f12f47c34b7981e22de2853cfc504ed42167e38272a0df061c11b4b798042006c5bc4efd82a220aa270c3930986138451081071df941b60a6882aa0ab03ac8688802a0970e2c1c78432a063008400d80fd194202c47cc50198d424062811c3931a4940760968348a033147409990aaa00f14645de4b7b9ef23e6419d914a892313542484b79a0fa3e6419d80b096b70b441c045ff89f213cc25c45fd8b92461a184cb0706122cca299c5fd0a6617fa5aacb5516b22de25aacb7b16b61bac5aa46c58d8a3fbc1c585589fb7083c38147498ed61d227d2c55f07ae1fda1d2c42d074927f60218fc68f5f144c20087af21a5190e32189fd0cd90f361e6893b8df21e0e882904f094e2dca390c0851fb6452a1eec3af072610041ee878308790f3619a833b12761f441e640e181c240c2264d1b9006d0f3619d89471f4a44dc063833906760c148dc893911de19cc34d8511099203ac01b894908de141437282bb1896320440b8d1d1036207422585a51f0a1c843d58481079a437449f4fa586762532584cb090dca1bac5864b0996161b84584416ba09605aa64ac2d319293e8636f8600828f32cc0ca8db2816b04cc3508335028e0e0c17b82f9016a45227c7c81f0f32288251ac50b14693dd6281842709393d5e26c8528892303842484ec589b21be48274e5f88d21d0a721c0f120a503e625f8393089a))) (q (q (ReplayFast.packedGroup 6 0xb2a08fcc1706ca00045fd810d185a153c5c4859d02be11dc23a84a9093e047c2e185590ae215e42bd8c251862307c1fc868507ae2cf208fc00117f60434616854f1712069430d8c29182e13e461986c90d622afa086c10d09ee12a42f7824b027a047c1408631088202ca140c281049617bc0868c1700022fec27b84a9174e11241a68c250b3247ac5c481a505890d3625484f70bde11245d382810496043460b81a7058b0d9485d4281823e092c09e800117f60dec60d813f05022e9a08fc24b0bde04340008bfb055e13dc25484ad093e30cc23686d118360e5c1628fd70cf22e9c2248b89023e069408589ce858b127c619904f182e0d9c125813d184a158c0d385890d1216bc3ec87630589092e2f7800117f613dc254834d090a11247eb8c25034e092c2558c32849712a427b85ef049612161a6810d08da14bc5c481a515a62a842fa84850c5a3092297c34d08da04340008bfb00ae47ac2cc8c25034e2b4c3188c210872452c5d3446d821a00045fd8c3308da47ac2cc8c25034e12ae3448ae088db2e240d28936869b0d342f784f709520e5c619824b069a0e5c619810d182e18b461281a708da0d9454a44858ac611cc242446d8c5a30942fb846c890b2e2401591e10e6a1ee42d785b10d0a0f141eb8c31218a307a236c1a712590e5e0868c1700022fec1b3839708da16648f58b89034a2a542fb8ab688db30943448b4b15f50e5e60b83670bde00045fd84f7095211247eb8c250d1225ea1a6c5ef00022fec27b84a9069a306c1bd8c33072e11247eb8c25034e1a244994397821a00045fd84fb095a0e5c0a18fe715dd0e5e1a68c1b093e0dec8278c33021a305c1cb85f714fe1484610862910e10e5e24f837b209e30cc4a386e514850d3660b86d11866189c4384281810a13aa125c6310881056e1f7910c821b091460b800117f6083460d835309f612b4107814b174e0844616813f145e29ac0d386d1184a18b461941058d0a24ca05ac3d715910006239824b02b61ccc38984ab183e00cc05a82811822058c000839f171201340824001831a056c2558c1f00662e9c7ce8c2d000202d413e8c170e621d8c1b2810d058f0754606410d89f612b40a1849f021a413c30b82c5986630943448b9c821b08541bd834c820b06348d940b5982e056c2558c1f00661cc43b1818d06ca02d416382c5177e0404085810d020a00f45c484fb095a127c1cb8c2510aa01fc0a183ef0a4e46621cbc7330efa1cac38082af16fe11b483f867f00920144027807b0e122e9c1e28f85073e0e542428396816b0d9405a44ab8e6a1ee43998713031a11cc02084ab184a45ec90d8b89078a00ac026810b00e512ae23980410b1a16c42d783c50d0a430c618415b88e6056c239824a800311cc000824b8ade15a460f870d1851000600087390e5a11cc0add1df0066307c386800590e2305a000cc1b0506063423980050e0e1cac000907f02ea309429791df006600ac60f917b171100060c68473000201348ef91e1171215bc612917b183d001660b8c1b050612ac15784ad02da0aac0c684fb09f211dc23c82f904ba304416c824b02b6001429a439f806a11d423c8085073d21ce4388bed03a62f22438c1db039e30a2328c49f0ca121be2c791c110db37742fd486b88e6140a434c01b004202b2429cb5510721b9436f8b52909712fc80f4295852a0a5c2ff484187262dd241ccb550dd21b9c3718b76906b26cc37189b487c30bb45f543c387720f841e18432905f409c4a547f18a12131c7f187f084ff12dc13f4745805a457a2b5c50d0e8903462b580d081f3142c07c48278ace48421d8c3b1231d20662838f86873315bc1cc4805844e31923fbc56b0fed1fc636f908e8fd7088484c409381262a0a3e1c09320211e7e60e806a8e072ed403545f384361c0c2a2918684b717cc12d474783b62e423a2c4c11885195e36f86568da71b843a3468d862e237a1ccc033073119e62cc8d2b23fd18060bd82aa8a9f015c4f3434f868e0f341a7454980821c342189153210508a6114918a89cb07c40fd8e8289bf137c2728ddb032e3842272c19103163b9226fce611c6e068c6db41938326137c7be81ad0356332a26fc193198a38c40d78e448327064c26f8195032e33fa26fc19319ce067476341938326066c0cc8cee828b147428184ad028900360b0800d0042023c7c844cfa15223fa21dc43b1cd207ac6a9443b83d2079c6c244059b5e37840fe8d4a868b478c49b41098446469a05ac109058901ae05a806b068a2fcc80a8890868b004c0108405021e211a05ac841016a01ac42f920510c502d605a806b068a054442d434580d62fd442040b5a00e2242035c34500d620ac05a88b1024e147423a89db0876129c294443b868a01ac23a882b0a3a049c05a88b113b61bcc4158127068a01ac23a851d13b6217c21d886f09be22b416088b50dce44ac3498f79060a312c40e87bb099e19bc346864d0026008489186cc89bf20ac1a280b500d622c4093851d08ea006c442406b887602d4415851d10be01ac43b8bbd11c2137c8008ff71152129c33882bb186e234c27280c7119e441a272d1371055137e03580b5105614745de88e110be10ec43b84cf117e482416084df115219c4272854f11a615244b2454f8a3a2ef4470838b09261934511854996fa238a272c8771152) (ReplayFast.packedGroup 6 0xc8c4fa4b2385ba2b22531c5d10d4d29865308a6296432c84591865516492de67c086cb225e1c7a205c40b1f66489c5354b59841241e23bdc1951b7d19de29f877a8c0319dc3004b57924e01b44b84b559d4204247a74b1186420c9c5884b538df2456a348c37906f63b02126cf4f049a35fa338c671056a1a425a8c23d12412abe0da8b1102de2aba5a5c6851da52cf64a3823f126127ae4f5839313d92c9e3799104884b19342124b0b8ade05a21e1c3b707850e9602083a480d3163c0344b038882311a3ecc3510fb11fc637587f095f713047d0427f895a09fa578c19d23052a4e1c68a92904f00b441343bb80820eea207c409081d26a662e8250909f00bc42745a9833a26a2259c4b30b51291e3508ba88613291c184409f8106027a4a2c563128927fe0fb91fc8fbb019c3ee45cd889a17323aec1610eb92736481920511d50c2e4ff830b13992b8621c81fd10dd121607a8484913717dc7c7889a95a710045694a938a82154c5494adf9e123a040fb8d6a95bb456c01b4ad3889a1f92558c21d0c15126603f8d14892f17dc24c8496955707042d34aa9888601aa1eec4bf089a0f72552c51321952a8e1b78efe946f0c5451b4a9391460e3c87a806a95232c7456e816f160d295e79c8dfb03223942523c315061a2bc251bc3510622291c51b4a5594aa0e4c52b47a586864562241c7a5090529ce1c98a72951b252411f8932951735847f88e709507109c2814a7fa2f610ca535c4fd09fe0bda52dd07103891b6e092869b06461b6a46cc45b2202457430248d791b2235c0124a4f866e40d2524c5e12455290e26e88e29483024c1f04a3b9f86126a416c15d02be1f1c4164813902632ca51cc1911c81279e68a8e0503523d1a4efc93313be279a504cd03033a39224fbc9f70de21ba458549f7960e1b9c58149e7957a2aec3728ac093bf1bc43738adc91d322a40c5818f13b5239e0e48e9e9113222447481cf11cd23a64748dfa869b065c0f3853706992776026858d2269276e67481cf19a527666cd81c91b29275674e81eb1ab1274635082fa939f1a7412e48e99112072c6ed48e79d2e072476848e39f76238c5458eda91c744940e58de488830e341c7844100d523865f786cd202e0e1a38fc5a70e3e23840e581d91b9923866ef81d31b811c7e2d3871f03b645d246fc08911a732a489786c88feb1fd45278a5b063a2a32468c6070b6618ea467c44111972dac30487c308850b2e16583f291930224913484b8a16212a45fc16111463dea45ac9df13ed22c620b90e50d9122be019856f1f3922b64568de91d02072476048ad915a39bc0ea8dc2915b073c0e58dd48cc31a7433086c6915736b46d781cb1b6522a64548e27039238ca454c1d5039e388a451c60900d628e23e0c8a30f8229041908a8c838f08d40e3460589fa181482f48a583ce389a451c7c114b5228685e8f90913b194480148938b2a16da448c53b19d9223e1d591ea910b2fbc697487d84e641a409d801714910c7e18f91b690f721ec5488a93063a2a8243dc87b06420c64555487b95460c9c558487785a601fa36dc441088617bc04d82f50db521c618890de90a7143434a86e3058219bc32a906b12c91f6615989d10fb120e67478e910d023a223ecc2bd056227ca3d3c0fd068642fa3b1c127207a42847ef47459372417c3634733991a1ccc0a9814d12311cce4bc814f121d0ff604780b085670acc4ea89d113b90ace1598aa505762af2159c2b313a22aa2037c06f07fa475a395cd131a2a1ab468747099e5e3bec1708ea08a6b14d466345af8aba16ec2d791e70bf11bfe027858d03ce1bfa29ac5351ca519fe8b18ef8849b093472d467983de07dc72b45f599d206747694535835236ca297cc0500d512ae10f81be890b0b3c08e4477843606fa0b8c1e902e111d613e82d487f70fec647446d9786325c23e8c8887f7325c3428c56872f2f640d18c6686d7065c1a6436788e612a424f8edd164e00ec1fd42258526089457741898b3a089c0c441718b1e05c216ccfff0b6100060008bc91f8a0b64618836700022f240218c31171212a424f8fb504d63f1c60f8c130aee30941fc8685036202d21b3c00117920d9c7e08c2486cf2efc0008bc91f6a307c23e82d9095a127c08c84a9093e0b642d283f91712307c1eb8473020e282216cc367182600045e484fb09f20dac1388c3123e2484c29d857d04ca309460b86cb1852304417d86850d662b7c59a819b05fa0b645fd8b571836015c8f58337030d0dae5df8367182600045e4847323e2484c7da8581184a307c618847d0d0a2b5c0cd8bfb1ec243821b3c001179209b4618826b177e47c47da857d04be307c6148c1718221acc068434d8b1a444a165c03b1db90b1e2b181910b1a16c2086c4fb027500160f489d880030434000862700090b16429883916b22d42000c001182d0a060c78f9c8497127c827413d87ae1d12000cc33000204f4326810d0d5e21c408f84f90d8e30cc1b58a3a800304f4326810d0002304c27d84f9093e0ddc1be8c1b05f230cc363904f182e1abc23b8479059a097460882d90f4d04f66188001182613ec80b411f893e189c877410d981a075460b4001982e0b1c0008bfb02be11dc23a810d185a16742a78b890056069408f8351000a170c2ac855b0ae215e40b48c2518621cc434287630216)) (q (ReplayFast.packedGroup 6 0xdac37f812d0e723dd43bb86a30d4a09b41358f510aca36a2352c15d1e1a0a2c34cc581114517f60699213014104f602b815a81a704f491480d2897310bc004413d9e9a034c68a8edb210a04f479f84b922de15440ee8e5b1f823d1c3b9919d15e112e67a78fb5097104f668a8009082a10b479b84b91e9e45bc2a881dd1cb604f434c44b99e6e159c68a8009082a3f047a381af026f465c3f681119ffe4712069cd150012028476d8e05034200ac20a842f08623cfc79b856f07a60e54471877f0e2a28ac0388d7f009a17f472d40098012034c08884991c09044635280d3006a02643118f47010a202475087d30c22158c79f8d7f002a31ec63f8f4f087207dc54487e9026e209c0d3819100fa47a47868e5b09b6044425c48278b1216c41e291f88fa718a4352d22901a600d440488e281a748a40698f4713ce1a9479f8d1518f631fc613918901b20fdc020857b0a9212741dc85c520be17b2069c62301a51a9631480d3a452034a2c8c02d0ac228ac89991c481b30f6449440d391c620240448807007a404a004c009006a03647e280991f6a3d448fc91e91e6e0f1408080db1b5211f43fb803101a5036606c8e0489730b3c505429b853612e206ccf4d006a202491940b992ce01f41f183ed135502867a68edb03ae3812004c0a11a2a1a9401f88271f823d1c06c819d03623f147da8fc71cb63c347a88f370a763ddc12f826b071200b47ed8ea11df636a46bf8159010602e47d2804b0011036668a851f1e9a03641e28fc11e8e157401f880901323a840428d7f0b22269c72d4591807e026400a880918f631fc7e28fc70d9a14ec29e853f030e06141068fed0d4e127206ccfc31e6e3f047a3855d007e202404c8ea1010a16f46bf804b0b22036479f459188d618742c884351e9e1f4c2c481f71321209e352803f10124212387cbcb11bd03667e180d91e6e00b48c0882680d300146ee80688d4b3d3470286a503ae3b6a352ce051a2a3d3463d8c7f03a23a8404486a5031e2142352cf4d1c0a0744750808918c63d3c2b48d150d4a0f143878f3f101200f40208da91e6e18bc7a3884f23891c3e1e281d11d4202246318f4f005631ec63f844b109635fc02580710e1e1c048e088519cb60814090484b8112318c67e82090ba6433439046a59e9a15a43528f3f101200f40208da91e6e213c2c846a58d4a3cdc36bc04110111a9606c8f4d083a2b0a2c8c62f0c3a3d1c7a783d7238912662be91f084cf0f441ca41738af6429206cc3d907a63d1c5168f3681430364050849904ce05cc91488e3025a2c6470c41739e9a3b6c0b9908484cf2ff4821852500fe34547a68bcb0b221a9472d820d040a0bcc75086d71f6a099c79b8c0f1ea2487c23e876d84ca36a236bc1d11c091a960c7819d1c0a1a667e08f468b2334542c88ea103a238147e08fb51e8e465c56585db158516460ee82050412082c72d8d7f1e9e16ec8e0886f0e7210e43968f3f0c5e3d1c4c28f371f6a2e04702449981b212642c884dd2452238a2c8cc7b18fe4214270c08902411266821852500fe091c82791d922b614ac86384a70c5e3cdc5b98f4709c2465c48843198b9a24b20b9c1d71c0a00fc70c40d9931e0284664898f01420364187897906823cbc4d8831112b103664c780a102e60cd406c91490d4a0af6130901282e725e459e82471db501462c8805102e506fe7c2884a8143126409380a1209e129c58d4189807a0262050c499031232840c48499014206fc1878914837f0c3c4bc40a18932062485980a1015602940358698831312640c482bd1db606fc18c83091e5e3b2c14989471cb607a40ef8b54857b12640c4894706320c2479789691362471c47f88510d363cbc11c8931057a3c341ba82930eda396c7f081f10dad0c660c4900112f1093601a8854837f426c0c4c319037e3b6c1c283cd049a3a840c48f9f021218d47a78fd914a906266bf81891f3106fe18c89f1037e2bbc7508e5b155e251a4f8cc7b18fe35fc7cc90ff094e0f344f88e5b03de21420c4c0fb03d6079c7a781891cb529560f48e5a947f03140124319868e3cbc184831916222be2428cc5b1d410c665998b1d06322c1a34cc85710a1126624c8698924b258c0368924947b24fc03689209383243c49e809d12e924563ec82d51e191a66592907b22b6431c79b89150d32298248ad15b218e3cdc8218a7316f9197e06d87328933263c8218525209e442426890c71e6e126427082451db60e1c03f8d1516f6041c6d4826b1c0a068432f893289c302cc6bf8037122a0e4c54344998a4a413c26890c71e6e12ec29591092086296453e8a550d3612641228edb070e0e14157830500fe347468a9197035e28c224ccf37138202cc6bf84e11db61264317807f1e5e3d1c8cb83211479263e542891892832b344994915928202744c744e1806e244448a8913147e07ac270449986ee126251fca3d072628fa542c993135929ce0a68b7a8d331a644bd4a5994f229cc5424a5594aa29625bec913006e0e4c4884b7b92020b7447c4a8785ba262253eca7d150e0e4c53b44999e1a042c24c424d83be078c0f2824c964b24644c98a02940f34bc802850113eb00d424e499385ba264a4e0c9c3138a0e4c4e049bf861a2432185c30b137e2434186891e937f2d5c4df430b93ea3684643831700da0c2a4facb57140e) (ReplayFast.packedGroup 6 0x18e40348009011a109c76b8dd71daa05b46b08569005607ac7ce8e3283d7002403481ea85b30f8490e41eb9dae30e461d85a70112048410c91670da224da0b6ced50b7630e461d85a701120dcc0b68e3280d300240468427085a10541c0806905b237fc6fc8d4d0b76159c0f5832d1b66163c00282438e721d0438087c90ed61d342ee85f90dc6090a196c00917b213c42d38089024208648b386d106c20e144bf42d98012075c13381eb065a395416c8004865b10b40eb8f35001215bc0f581d718da00ac27885a70112048410c916706c2090c3a7872f02d10a261c2813f121d01a61c084f10896169c044806917b237fc1b985bb02da36ca034c38109e2169c044802b03ae31b46378c6b1e6a15bc1b98e55000a01a439c8777072a0f2c1ea8121000a1cf43b481e90136022410f836b22ce16e420385f106c207143f282d70f2e0cbc19680ed05121eaa1b9c477230e0dcc0998718811b023431a439987ae16421b9c21b15a902865168f34811b0024050808d1bae3b5476b802b0ad20dcc76a8ed70b7630e461d85a7011205b61b58120819b02dc066408d81420024046816c87033d240eb8e00811b169c404803d00160224034843501190dce7ce8d6086d7163c0ee821f23ae1cec8b3435d8b1e21b48eb416d82da0d746bc843b1e920b648e0435d83ae380400281e905b31c043a68373048501a62d382d91e9200140f480690e8216e43b581c30a66087c368916685b3075c70085bb00d10236046813a837306e46d942c9a1ee04de82f86c8814300242d380a11bae37fc7008db30be635340f581370432459c36882d8826f166490b8185243a17ac54c80170bb61c3c3ff40a1801213c42d381b90b3217cc13380a1059208648b3813704fe0e140a4813f06c628ba16cc70f15c6176c56842c998721382050c0090b4e17cc133859909e2028413f82c90432459c1b08385029204fc51742c981123e5c90b9219243a0a447e440a1809600ac0eb8f071e920dbc0f580a10485099e6b081d71af106e671981d71ca904de1c08ec11dae3b34368835d1581034e49b89270dc624d2050c74f0e2246ca004c137001218440504009826e02840048f4d05b23d1c2ae841504b63a840ac85bd04ce38140dc8fc51f6a3d4479b8389059234542a78e5b0b1a034a164cfb51e6e06740d887ed1cb63c343ba880504d6097c3838da91df61c2448b41b984ce381401f825b1d4216f42ae841506d634542a78e5b1f6a163479b81b9048e187479f83d1134a35fc1da87d110a906e67da8f371f8a3d442a78e5b04b63a840ee8957042a35fc04187270e720b243bb81b90aca1db4384436b84ce381420a83991cb6187479f8af10faa1ddc3f6836a8733019c108859d030a3ed40248f37232e1fb4016918085b304dc0508f4d1f823814133d23304b7082c8b7415585b21fb209bc137245204dc0048e0507323d1c0aa8e5b085e10c412d8f3f1e6e1df41e887db058d096e2b18415085e10c479f8f370066099a0aacf4f07323d1c2c48e050ac604dc0508009082a0554750842f08623cfc79b803307a20e543ba877d0f6e1f6c4ff85b11afe096c4f3415582aa04da1ccc1370c4602820b3c56f0066063c02683d322a246ba0aac0a1040a137209bcf4f0142002420a8f4d0b7604dc0aa8ea102b20744702803f1f823f148f88f471ea23ed42ad85891e6e0e240b3839901a6396a0b3cf3707123d347a78f471ea210541cc8e5b0f12059c024804f00fa35fc7dc895722950e6602b905100f905567a685bb082a055490991f11eee3ed47a3853d0ab6160472d8f370b1233f47a88157071235fc02781fd02ce034e0cd8f0d04d6097c0698da882cf055c2c485bb235e1e4c39c87c90f66193c2ee41559e9a16ec63d8c7f1c0a15a40448121041208146bf8e5b02aa3d1c0c884b882ab381401a808918f631fc09082051cb6163c1048d7f009e081c79781dd0ad216ec20a8c7918fa15440b384ed0c5e0fc44b38f3f0b2a10e42fd87e90fce1bf43bc87c902ee17741438289050a05547e98f3682ab05541c48399072a1ecc25f8653078e1a5c32045518ad216ec25cc4b90aa23cda25cc0331f3904de7a78f4d0b76002420a8d150972165c75081591f823d1c2ae85891f6a3cdc8cb8137005a1ed40d88fc51e1a3d4412f863f1df5165e68a8f4d0b76028400484151eee396c7e08f470aba067409b855198f631fc2a844b99a2a381425c85971cb5154621685511e7e2b846bf45979e9e063c7a681d11d4200ac2b485971f3a35fa2cbc0a118f631fc2a8c20909c112e67a684b91c0904de68a81371e6d12e60e88ea1011202841028c7b18fe048212dc20f00a6452c7dc910e81a73bec2b2863f21e5028606992290141034e06984b91e7e02840048e0504b63d1c471855116d610c426e8e5b1afe3cdc0ee840f87a2251212dc0a10c1a034e25c8f3f0142034c004844109323d3c76d841518f631fc70288e308623cdc019856f04b63d1c0d1811187a204441ca425b885632a41f085c902c213740448035086215c412d823500a604d47e68f930d46165c20791e484b715c40b084dd00ae47fc9108035195204d412d44b9897202821b5cfb51e6d02862fe863d0bfa028406980091e9a3d1c2ae8edb0072105463d8c7f085a3cdc31a9085011215445b5916f0b9e396c6bf81c5032e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18f4233834b0d9212e431e846100d63b4c81f86a10d9a08742c0905f0b3a3f0c7678ed320860a2403f8ec119d2064c34480b4843b087413f4223865e410c2b2863d08ce11a40348ed31daa00cc0048257043a3f0c767915b04463b641368ec10d1211dc56b8acf07262b22111c6810d5a164c4208b68843b077482185a71bae0874111915b218e38cc6b08ecf128a0f5c8468ce884af410c233846108d23b5412b8fc31d9e01fc67483d70b2215a42c9c6810d5a2d8a2c8c4d1147515a676c88291122182a12bc5a70112095c155456787ba2dba2b2c03309720cba155c2ab0aa320d437686e7136d13b612c82f6887f063c674432f80120d2c019832f0c0e180c304806b0702104e4dc86cc865f00240198069065e154476a8ed30aba13b461c8c3b22de39c42098d6107022fbc36686c90d3a0a242c08f8d1d821a245138cc31c65104e769843f08260e1c499826d0d023b622a8c03300123f04276c27f17960e02197c009069600cc197860700be41cc162432f80660cbc00444138452474c719819d19d10cbe197840786c60b12197c32f04fd0dce09b838086c32d745af86eb16c10d2e0ae81610b4d09fe2d385cf155501a601980690d921a74366827f06c20d2a1b7c36f0316065c6fe436f9b66068c729436182ba1a621a5c27f0c1201ac30386c90b961b342d38161137109fe36686c90b962f2c5558bef2319090e4fb8afe83c714ec29e8f7f0c1505e648289030dc223fa0abd03d1f31052e81e814a81ff1d7c4be406980d2002407f810f070103fe88282c480d301a407f8033001205e4304815703c60dac1c041e380d60574019803f0356413c25184a7070e078c1c241ab870200220abc009006603fc034815702f305e431e81ab239a090c1b5828723a2034a121c03f02ba0e0482784610946129c1c3838500d6078e4028372835740a40938ac5070d05e620385250701034e0698d5903be35420abc22b0709034e0f188a480d303fc0198009058a1494203863d08c2055c00482c5208601fc7e1815d007e456c8e6806905aa09b4135817901a60cb4121417980d605e485c415780120b1401980ff0a4a101c31e84610066101c00482c5208601fc7e191cd02ae06ac03482d504da09ac12f827f21360d2c4e08361151a3c9c3408f2c835700fc035815d045202148148127209e40f409d84a51ef209ac13282a9068d055e0968ac500d306ac0ab806906de1a2455e44078b2615dc2db437384d6019485c42ab92fe101c4be40ff806600242d3808901fe095e2e7922707090426169919881ff0b1482182ab05aa14948ad807f0b4e03fc2a3813d01a503fe062852522b6431c821807f0a3202240b0852b0c2a11842c2806b09da095c13c80e301fe0094827849f0946129403282ad1482042212bc25304ae22fa155c2c50a4a456c821807f0b4e02242e785ef097218f409e8461082613b4155864d1122182c1108373156a2ae45598abd0f222ada155c08904f609d409c80d70fd6413c25284a70ca20aac178864904b913b62e7859d156112e630a852a88ef06c40cd8ce91c6610ee01c9202880f1b7c4bd417182e22aec0b88abf0dd62af202fc2c511b604da02dc0af00b6017a060c0c104b900ce0198fc10c690f5616280088797259c1c343c7926624dc3728930848734241218b84872b24b447d806d13050e068f6876513650dce1b08aa286d7410c292807e86c72fbc8c686cc865b06bc0ca8e5280b7016c05740d18486344c65380d119e90a2613686cc850f2c2458391f716090a1663a8c6108fa2f0213fcd791ae635146be8d6904cf1ab406842439a1e1ab468941eb82f228fa0f2d1f515f906e601f909e835706e468681ab1e0906e60d781ad19f105c649986ed0de22b6a0abcf07028f0734740408d93aa07940f18d7a80d33a640e68f408067169c019814700d202340ab8e3322d63b4c31c8c391876090a0abc06902e202360468069828e33a400481470b4e375c019818f1c6606a476981a51d8201a49108c3b0b3209fc6b081491d9a0e1409f8363121d051e01984f1028e055c0f581b922d6062c6fe8bd90b4e18e4121c0890242109c0ad83ef00a608d41f08a5a83d7051c0ab81718b4e015c01a808902c201e403e8fb900d605b606a90b882af019c0f541478b4e00cc028813d02da06840d58de900d2459c278859904fe17cc1208d4d02920a2205cc057006a02e209ec13d196606bc6fe413d83460684686406984324862028c1470342062c663403380d201446748639011a3b5476b8dd70ad230e461d85a7011210b40908ecf006600d40448635027a099c10f836a811b00d440485a680a318e41c08009065a10b420a80690b4e0224278839517b237fc6598df90ace048402883c71a9a07742dd8db30b1e090c8e040518b4e02242788bd9024207746ff842d1bf2159c1c485bb17b62f5c2138415043e0dcc8b38db30da202340ab858f0bf237f43f487e70b5e1bf47d887c90d0e19f4340817100a2177414282870d5619021cac42d03ae343c79a80330ade0e5413383c7827a18d2133c2671f3a06e21cac5a7011213c40eb8c6d085a3cd4213841506e606e40468f41058e0f1488742c78ade00cc1ca8fff058d0dae029845b08ca02bc83e9094865f2f2c162432d80d207ae2d38809006a05b665981d71a1d02361f7910e80d3) (ReplayFast.packedGroup 6 0x10cc1ce869d1fa2096c05a82470c2e169c1e281dd042e085445185930ca6058c4a28de71b8a0b8441b41379f5e1a7c46c860a81a33ebc3668bef09fa011621980450275017e019832f009618748258009048e181c301805f02ba104c162405f80960cbc12382110c0e0024162832f0c3a0024019904b0c2e025c7d786cd09fa10cc86183a1026e165400c807c809700cc004804b08ca18cc2da85b302aa03440af805e82ab058402f40d18066012c23286331f82002405a82c5065e00cc02584650c663f040048223048e16cc2da904b1f723ebc7e8813709fa277c0b1843307d20a840c78e011b8a379c0688d4d0426194c36882e11165034621c8848809f1c3c0688593009e02d2068c0091f5e3f44387869f0d2e169c05a827f0d1215743c940738a3a1cca02cc5a7016a07e42ae858d07ae0552025c03302f218cc2168009012e1054197824703ba0fb40808059041a08141079191080e194c2c985a703f211ac016804b07ae1fb43ba877f0f6e1c5403981a91c0237fc2dd87ce80b30fb40198179012e034403e910f00b205c41ea424f89720eac782818d1bf905c68598033065e091c0048faf1fa21c3c36682371f8a0d242d389df0756045414a40d187da00cc197824703ba05e4319842d0012093c2248fc501b605c406881168893002429a817087db00cc197824702f218cc22d806b012a025c1f6815f041a083c399812702950fb6019807f065e091c0ee81790c6610b400482c5049f1c3c3668fc5049e07e21b0cb97172a0484235417980660cbc317817907aa412c04a809721ee3ebc27e8433243613541f691dd01e603bc2a5802482f30cbc1238361054200240bc8033012e0cbc3178009048e0d8415084490866486c3668bef091204ea224c4fd0d9205e21b0c033012e002403e807f01e60d8490d8575125e121c16283ed88e63ebc279889286c300cc197862f001210cc27e86c905890a861978fc10c5e00240198d11000611ac10382090e1e341c651902f0da210e45a78b710dde2db20ffc6151e8635dc0ff8f26851b28f4477425780ba452a127c5a7016a093c2d783d71a1d093e4c28449196507e612b8f34806700cc004828d0c3a185c0fc85f90542091412742678cf20fb2127cfb504b600fc57b80991f8e021429d855b030a0d841338f39049e3cec7288e971aea3cc40f7898486c301e403e84db1ff60fca133c3f706c23a5472785651ae607bc13343618cf20d8431e841d1d3635e472a89a71a1d0fb679983d91a1107ce0f983ec8cf30f441e98d0c8c7b3d0420e8f3281a33ed4135825f01a117e60048033051a07e4150824515ee473c1228617068a096c05a85a7075606441bb8dc51bee07b414342a1801200cc150828c8b971484498455d8aba158c6ff45a78bf23d02150c2c503f32fbc366918d054107ce0f98d5103da35620f9c1f903e6389a150c6c909e613e4150824515ee473c30b8af70b2a00d450380788b2b14d41e3446b9966343c224c1d119ad0fb66b88e4d03de3a4a1d5c63d09710a8636485cb0d9a091c61391890c0e26e2146c1ab0d9a3f140d586c909fa2f2c0198009051a09148728af70cf218cc2f885a70b2a06040c285a1089211ac88f84f309f20ddc15083ab07da136c30291988b2b09143648bcb21ca17c434f86cd17de16522f8caf7010a285c04c8597807a44da2cac59515ee09142c985a70b2e194c18f8535006a01e409d81130705165e05a8af7048a0ddc1a78697027600f4134859700fa0f142f88921033617e22cbc597185e46ea33cc6c9179609148728af717de18bc64c85950696088e1118f3a8b2b09fc04285948c0b18146fe8cb3036237a2302c605034a069c686463f952a2a843748a9a8c0b3c140d48cf886873d0c74c81f71aed0a36019800903562f2c46f86c90d3e2fbc6138247231218fc87b862f20be18144ef8599051a08dc33c868721660d0c34b86998f961f644bd46979bd21d1c78346798cf242cc82d46798e660b3c1a4428da312091c57b8c27010a084c14680ae8c7f18cc31f8247041a083c36484fd0d9a1a5c859814921c212d4224846b0cf244f234bcbef0d0f197c09d467988321d9a329ce931bee0744794464197de405a31fcaf71796237c36489df016a091c0ee853512ae00d403e8079046e164c1e283e307da42cc2f883490bf20a5431ec19b032237a20c1c183030214ec0058fc684cf2a7454d86eb153d03462b280d10c7a06747a08f451b4a099c77c463d9caa39646c882671c7d18562b481a91a22328c0ff8d068ad338046a681ff1bed05e60bc83448a6b15a429a45fd8302060c00a8ad8816b02d472a45f99bfa074474c45f19e8237fc4a28e548ad315a40c8819d196516be7a48f411bfe3a6c6878e550ac616a22d3d001030243fc13f83cc8b2f12e42b4819b033a33e22cacb190131164e6bc85919a9a07446ac417982f201b459f898683cb07948fd8b050dd22c322b4cdfd1a1a063c72945659e6634240ce8e4e88ef159423b8e5703da3a722b2ce931e5607c472644b99ca636cc0d38e4088ef07ec0fa8e26869714844a34289831e2b8213fc27f1cae389c0fb8d5084ff09fc33c81f11af509fe74e81fd1ab1095e6fc81d11d29088e74b81d11bf502d66d981d11c4d01a68738245058900ce111832f00d2002405a8032843b0f5c4a240b58972)) (q (ReplayFast.packedGroup 6 0x9fe22e883e84b70c5c4df4257939a240212ac905029a247a127c4670f3e183c22042438646258211fc4c10caa1434241423d994a0792117cf79094e149a0f2c50d0cd505c612a8526826324040a6891a81ff34cc22340b1931201b4480405196f623aa019c50d0caa130440640098012001e02880ff000e083c1238007006603fc028820f00ba05c430886291fb62bbc29d85450b4217b44f480b3016203f419c813082e3001c01980ff00a2083c0f240ff845e0144003803302e200d404280fe845f014400382a100ba326414a4171870e08941c240ffa2460b12003c243058a05c402880ff047a2e7c00380330932090c02b8287068a08fc0e085eb045e01e211fc0571932153c11f834314a6069c56f424380a205c402b80ff006608f48f58b9f193216842f48629048e4384031911d09b60b2a11ec05102e203fc01991eb0b3a08f45298386847b08f4121417182e20e020d5c53b049d05c607f8051006617a40b886230c2248a457b8181078e06ac5cd4171806617a407f805109ba48a457b8c99030a04f42ce808d02e103fe05a824501fd08be168838281ff03fc1628257006648a4028815f01fe277c09e805720ea00d4148825b224617940aa802101121a8434e905f2166228c0bd822e81ff095c02880330542015c914803520ea46441e5827f09b618ec21783e30f1a08cc19b81870b3e17fc07f834504b60a4450540ffa246022c0438aeb01fe140a14cc29905350a8612b8295806648a409e83c685230e5c61c427f844e2d6c5c7425b98d230ec0d18bdc84af02d41c0803300a2188c2f48af717aa472a0dbc1b71685093e2a285ec847f38046a681f71b8906de0db8453089e2ce211ec4dd011908be1a4823282ab17a424e41379d2a365423e8e9e80a300cc0aa849900660144308860d026e0d140aa803500a200cc3068611026e17942f491230f1a4624042808b010e2bac07f80d30a061a74451817082ab00cc028860d0c2205541e34229918e22f437088c2842f050c3994211824e40720ffc38d071e2aa2068c5c90422105a02ac0d113321b9c3748b6680a300cc9148051006607fc02a842f0c7501a600a90fa80ab015401981ff0bd2172403441ff806607fc02a80510f1a14d44ef4051806648a402840b5816a07e60fc86e70de226c20e0c331066e0702028c03300a207fe0ff805480a3014401982c50bd21e3402a42118d42399a0ffcca9174a1372028c0330c4601445e7805480a300cc311805113bd07e64da86e9135905560aa8e3302aa0cb4663405580aa48a401941b7967611345a440ff97b230e40e4800080ab06dc02a80ff00662484069834503cb17a42f840ff81fe06dc02a822f03ba0f34084838680ab03fc0db80330c520154122892080ab172c02a416d812a05b20dbc0ff00660e042f485df0bca06dc8f98051026e46246138af7006a3e2c03e91230b66198c045905f1a5106de3118629048a093c52b837708ee0d2a07fc1b703fe03fc31f8211047a249a07fc1b703fe07e40f28211047e03fa108ce331ce207c476b41f9806606dc0ff81f901a6090a0ffc1ff13bd04de1b78e3322d63b4a028c13700a238ca0ffc033036e08c416281f98bd2021480d813711d236ca0dbc247036e277c019862312ae14d20dbc2470066188c0db8d511a9a35dc0c889de836f277c01986230c5214d401a8a5703f210e42908857036e26720fcce571e86064470041b7960640bc00e8098811b0234545413d827a375c67481a91da506ae302829303fd05e60f485370009034e0698c8482e32a7454d86e5154105562fa8197032a343209bc051087e375a068cb4716861b945a240b592f625fc3728978815b2bbc80084ea80c700d48c840599d023c1c0e88de880ab394474b81f11e79012e0258c9d1c81012e025818f036e37a2025ccb3031a33e2022c05d07f900ce02a815f00660114232904b065e012c122800900b218cc2ce813707010166019804508ca002402a815f209616d42d9837280ab00cc0228465065e012c122809700aa3f047da8fc703c618ca02ac00900aa1c3c1c04055865e00240198097012a012c122804508ca01640318633070211948258faf0d3e1a7427c84f309fa41841e183e700aa04dc3058019211202b403c900101e22f8202ac54b0b3617fc02a868b00f1018e05a80590b4e16342ae8045078a14d42d887d50e5a1f24019809500120cbc025824506c20d1420a86a9180e034202cc033008a0cbc30b8fb90b661194004904b0096091402c875904fe20c2022c009008a3f1402fc6cd07010116019832f00960114122805f00c648742fe833116820a441c14063812a002404b9191048a0d842d381550c3a1674648822904460614800859307b2018c49f8983013a2442031c40900c505562d3855d048a1054319845b085a095c0fc87ed07ae1dd43be87b70fc624a430281a906ee37fc70085691bee03442ec87ce81a337fc6e285bd0bb9017e0198009065e01140af862f0b32412c02cc2c90701011619780450c3a002401980d1070101161978033009601140d5404f87ae0b1a022c245012a1c3c3668bef1f8a0114319842d00b201fc887813b0226093c0274059882a14d402c8360808b1b347d784fd17de18bc022404b865e012c02f8211048d017e00482c50d9a3f14019805f065e012c30e8faf09fa) (ReplayFast.packedGroup 6 0x1b32381c1d31ced1c068f480988dff04ec91487530b0241721e7c331059a3fb41e787ee8de30f2c7a646059e7637ec0eb8ed08027004c3024575802615d22e5c0130b951bbe00990868537004c14d416d802605b20f5c01303d5055e00981568297004c0a546eb80262922370c0130ec51b7e00987448db7004c3d346ab80264162354c01320791a96009875c8967004c259469f802640da2f1c0130bc51a760098f928d2f004c7db425180260942346c0131fbd04d600981348ccf004c85c46578026417a06ac01301a918fe0098f8a8c7b004c7ca455980261562012c013004918ee1338d0a8c2b099417945b3839647ba1c6ceeb071a3b222cfccad1b5a06646e141a583b60694680818d199906960d2818f1c8d16766588cf9039e076c66a84dd0fbd154e7298e6503a6439c71445418a82385c0e78eb08a83076c0e98dca8a47148c0d38a388a4736cc0cd8de88a370b9c13a44cf8b3a133c0d381a91a09133e8238df488e3072c656445f9c0638740ec8de288b714ac162444185ce0dfa0ffc1ff0e3d101e04a809705910e3e75f8d9908fa3aaa164c01305910e2e2d9838b0332167a1c5cd05031e37d21b6c4cf14210c565f28be70a05093e1e5870883ff0dec2fc41e18026058487c416ba2da3d1a035c3cb1e5d008e05f816b08e23f1a010d0691f8e14fc333861480370b4c697900501b6140401a83fd1f8e48a481d40138036004c605885a8037006c009838b1762147c31f401ba372004e6138013049e4412009c36d00d60e3c0ff88e510b6116c00988c5118222ec45c8655103222dc6018b9310661bec2f781e08027004c419885b080e3bf2009c36d10c6116c423885b10be131c31e836d03fe2394035838f08be11045c9844b0a461ef47f0831510b60db40ff88e50026008c010801b11ae221c40c88cc862b0c547d5445f90be07fc1b685ef0df60a440f0c45b10b60db40ff88e50aa61504336806b07163d940f08f6b0fe2117c5cc41e187160db40ff88e50aa615043368f6503ba216c31e841d1ee2137428d8ebf03c2195c433445b80d6116c220904b0c2218ec1c5838f091207fc1b686fb11ca150400986639f8e238a31ec36d0a0a142446a451b86da07fc47285530a8219b437d86631de90e363428eee83ff0db40098021013201ac28d845b0c7607fc220904b10d20e34307863c8d170b3412e46798bf209c4366436d8e06309a1b4c67906d20db478346799daa0d9476444c5898a453a335c1db1bc9198e314861108810e36035838b071a3dfc30890248c7f2fcc415463d824e4524440463b80d6116c30484408bfb17f48428e7f03a63bc230ac25d04ed11fe1c8848108fe031c326813b0e1a4172302c3a70c09125607384d517620b4c64a90cf0716046c24a8fd481cb049c896806b01c9180e3c3836515f514be2978602886f1a6c339861482831ca40768125028210dc3c0461581da04943d686da8c1719bc3ce8f851fc21ff430582af12c9182e9068faa8c0b025c0b64603866a26a489b45ff83b2073474c8e9f0d0a3a022fed0850396076475d45f9a46a17e470f81d31ba117e60e781db1d7507de732818f1a6107c60f88dad03ee351a0f8c1fd03e2352222ec7dd1a4e3f2c65c41b788ba06da2fac1d31a9117c676c8e03243a239a250d21d0e3d126e7da849a864b128419245eb9ff202fa2e5c7fb0b95176609682f88b9707ac7f545b585ba27b22bac5751a5916ce7258cd1034a36fa2d7cfb92129166e64f8c8b08fa2f12250c59b12120c9c250432592be247c192894c8b43443c11a459f831a33022cece1b1e3a069469b459b865212822cac9931231164e2d58a6e8aeb037439b85748973240c25c89ae8aeb0e9c7c5456986522bea2b2c3cb1e8d157647b88fb01f223e229bc6b11a75138e29b84e3236a1dea21ec4c10879155e13082f28a9f3fa401b454b8cde1b7c883453789c633040c58cd089c733cc8da8de4897f250451942bd857a0bca25cc14f1239128649c832b1215126633786950dbe19548bb8964891313742194483859a293a23bc5ab14ed117683b89708893256c372895e887f038408b843f002e41a48f8853f04ba324a14dc33b053510fe08d84db00fa003c01c9068883f058c2a1815d0aaa19b413a441391be238a101c23b040510361458f0c823b128408e424384b6090a205c40d08150fb61f68fae81bf113406f40338dbe00ca11fc6df047d0e660d78398881309045a84045843601120b9c43102e5101e2ab8a9287fb404c43e43ed8e0623621f3c19d13b90f8e45488aa87ab02ac03590bc800f001c76d43cb8dba001a03bc4db00ed0f0e2298970865b090419643ab8cde226a1cec59d0c750e5e109822b0c6d08062fb820122fd0dd6481815312f90d164a580ab1341047624f812121ca3e9a06fc3930a160d1203bc2cf01ea037c03b811c86e710041d7844d0f521e2c20f436f897e28d21b0c44d154a1e2c7c1434ba08623d21a2c3af0fc10a9632a850d12ca0a948a64295929e0a521a1c0e7006d0b2e1658a24865f053450940698132127404284ad1f31002e005801b09c5002e2718069001600640298156865b0ac41ba42cb93960b7450a42c9a07a3de2163c70512f50a5614a91d516290a864bf82438486243a14ac68d05290a6e89c88a0852b31dc52542918caa00da143cdbd006d))) (q (q (ReplayFast.packedGroup 6 0x84c0f1417b8daa135c03f84d1021e119c59384d3012e05ec0bf846b09be3ea4038806d04ad05fe5c58fb30a7a2c4a0bdc095164e043c36a84d709a601fc233880702f632cc66b81c902e633a20bdc0950092201c36a84d7164e043c269807f09be0c2c0bf8071048204f46eb916909ce23a40bd834882ff119c0b9c6270a5502362cc839c80931b5426b807f0946043c233852b048e025404b843d011a1c7c215860f204a078c30f8049025a3324328813b00e21a8c3e3817302be05fc1de41e385aa0acc4564175817a1e220b9c5e10bce043c1238467164e1bac64187590f8e05c4445889910fe481444b408d9f6a1d4c91481e30ed10126593810f048e119c36a84d7087a025c295807f0946127c28c871f22e222242f081730c1e4094046913702e208bc39780bd22961d643c4834710b201241f187c704fa16340ba87410f7214cc29b83d107b2336c0e78cb68a6f2ab456582ff156514ce13385f10abe16c2046c24700fe02cc269808d027a099c54b45319a02074c66a44df96ae23d202cc05909be370c0ed8e8a89bf073c0e98df085e30bc453144d389a625f417e896c89a70c0c1808960895f0b5423ac33d1fd9115622a8bcd17da07645ec445588aa07540ed8c4488ab31b40eb8c3883a321cc0008c6d03a22f62159c699056510f628c80890242127c36a44358e5610d429b8d3e886b1abc3598d3c88371f0c3bb911487a71a2434182b9058627ac7af408f87a6023c00284610a321f0c09084a9119d0f4e1e984a308c2149a1e9c4610a4e118422391090dba136426885ef1f36106c1e98434819303244da44358a3e04c4028814d058200dc48f843d1239106e23086f30a5a16fc25188ca87a711840b89137014e1e2a1e4cafb09a627ea07fc97b093225fa002c4610c12001407f40a181423b9a1dec0e301ae00921c8c0c505a905de6f7852302ee06940ce81b11b610d7612982d482ef06946f78cb1033632aa055c0ab02ee14c4657417783ae076465940ab99e232f40ea8d0e8143076c6ed40058c1211840b0808f0152087c10d8209083648e400280a10b5e05dc8ec80ab19d641c416a81c50f16094c0968a6b04f215cc34b40ab8c1202842d781770156023c230816120e20714096835d13d20ef434f435d8a3e24ac4938907126612bc49b41778a322e4c1e484f709fa13fc4cd40a1800a118491c8209083602ac10d90ed09be1be4038400588c248e43048209083602ac10d80a9011e001431b90ed100e1be43c987c700e3249c476814d120d00161c88609086a147c2d7817706ba07540eb818b0b4a343c7a4804d000a00ac39f87130f3601c422a83c507a61054050435d82ee0e44230878f0c1208242d7843508ea0d74678853183b633a223aced703b63bb21aec18f005607748eb835d0e7214c465f41778c12082420d85af0722118491c81dd086a14cc6578de1009a163c88486f90c3e377c2dd85fb06ba1fa40cc86fd1baa11d40bb45338c12082420d85af0722087c0ee84350f2232cc6fb8e01032a00141ae87410b761dac6ff85330c3e1b4470245af88c248e401a85af0f191e460ec84610b4a18e48b38cbd0df20d540ca89268b4b11843c743918836082410d8461072216943c88db31b5e07643c78dba8f2311843c88e3303b61e3c71d479188c207540eb8e550f1f187c29545a59c7236e40ea8e52872311843048209083602ac10d80a9011e147c0b085a50c6e43b440386dd025a1e4c3e38d1707221e443c783d1164628c23c9c6f30b92118491c8793212e15ec7dc85ec8f2704b40b0869f0f190e462d287c71a2e1e443c7839107a21a7c56147918b4a1f1c06c8caa8f1f1e3c0b98e348f1f07540b98e4e8f17035c07181e0877b0ef48ee441b8c12106c8e645bf888e128c29640838b7e020c6044789810a01740124135826a0bea3c0c4a521611dfe16286fb1b1d1dee78782071d0d1d5632486a68a13114c2278a6c898725844bf8321127908ce28e8bae837f06fc11943e787aa055a1e1c3c312f10f767038cb51c120f9c6da43d78412081c87f429387ae22d40da89e2809f33947178eb7009e3aaa0dfc2930461037e51080df0f2a1ab40df43ad8986142c1ee839315a6041c50c848081db19cc076881b075a20721d9c3b3006d0d6e284866f0eaa0d6c83347798b9e071238cc7790e323b7c0e58ea48e33076438c47799e523a4c0e68ecc8eef173c0e1477382660d04898476d9f6a3f1c8a191468ed345947e385770c6d15861e58c7a8223158408843e78ac20f5c1f34767885e14aa3b2c0d707a910de19a8406875b1eac1d6843686df19bc081c44d0726142c237836f1f061e2c3c7900f19ba040c3f94763961e00da33cd13716e6237c2178678884b2fbc2128ff48ebf0f2c786475d84a244da3a7c26913a105b604b816c8e9b00043a681cb03922f623a6cc39039e2f323a3cb7901121c7a3a2d13705291cf67268d071e4a3c9c4c28f28826f368c09b81cd0f323cd239dcb7706022cba345c12d02521a2a397c03d02723f3424e4729816224ca393cf070d0a3d0238cc1d31ce51c0e38c87031dd51c660e581d91d611bfe13586fe871b0e3438c81d321262d2c76047199cfa39bc3428e768e2b074c669471184e216048f881168e130a8c3a882650f991c1e7aa8ea303a63c9a382c6ff04e2038c7e3857d0dea) (ReplayFast.packedGroup 6 0x24449d91d91d8a2d4c1b58c5f0a56112c01b80af01f21b34157898b025708bc4c640f98d9a03e44c585db130103e6366851f01f223e44cb806d086903e62d5846f0bb6240c4d0891d00da03e407482dd0cf60f7a057c46f0a3e23b4494892d1256241c1c9850b01d20b7405785d70bb61b3449a40af875e10043c2867d038d02465a980bb0df2012428c826d23b2413c295849f089602bc46e80910c82175c31486c10c4245c4397813b024600dc06885ab084a24aa068c46f12c626344c189810d36142c3d740af8df22d4c1b591d9127602ec024881504da2244414854701a2405c166826f202604ac0e28af70e3e02bc0c3824506ee0c9418c81f30e79034633b89bc812314a455386f900920344049870f070a192c36080910ca1047e268849a81a3091437c851911622f2c08f80d0851710341458f050d023c2a007c01d001e026218dc1a71b76074c6d643198632074c0e78e0a8633371c0ed8ea485f300d45a642f1882e1282165d0130c161d82156c8df0e3d050618d85110ce6200c5288141104105362a2814c852f228c31a427f8dd2125a0a6c54d029909f609d803d1011095e3428f2684832bdc83a4103899a040a11fc26d0e2108be28684988433192417841eb82be1e220f1c1630c8e15620e3c51306e502b610780ac8377057c0f5408f8afa15dc319405b80a21b9c02d9043011d05c601b88f9072623da0a6c6ab0cae1b22098c5b513e5014602d87832086012428f805100b6053404090430a4a01fc3c18049123a244c488890700da41cc20c83a3204600da047c7830261020602d8783208604c4371805b0a4a1e0c82180490a3e19bc02882c1029a244c488884515b9016e02486dd00b60204022808f0d2a280418188110f760864337851f202a014442982872251023e0b8808f0de60204022805b0dba012483d812d0a3e04ec01e8e1903762a3c5228a81075629d20ddc2dd136505c604090150a3e1b7402d81e305ba1bcc022891d008a06ec0f1817100b6147c36e82dd038e020402283111fd211d4526417183c60204096900b02e1086680a8130838f02040229015038e01140dd41e3810240540f14211933e246c04e894883c7011409841c7860a3fb451b4081808a02041a8824303771bcc28f86dd00b604c416e891d20f606ec13f82c106ca1e1c4e241bb80b61bcc36e851f026241ec16e827f123a2bec01b4081809248e483d86250c62011404090c706a240b414a83491d86036c0dd8d9d006d06ee136916682eb0c141e440a785fa2c7a02dc049014e00dc37983510a3205d426c923920f6186423086250c62431c02280db205a405409d834909f604ac7618d9d10522244321826d00c2016c0e3871e832713ec10880f50232046c01a807d052e1a3a0bac0450092029c01b86f302ea29e453d89c30606214a0bac049014e00dc37986dd02ea0c5c28f8193029a0b2a0c9c9d715f505d6024832e814f397c13f4045808a41ec4c480a7008a46e43c186dd1276043c83d8037226e031c32a840309823e1466e87fd1022288c22c81711656332458b417193f608fc1a9854a814f01143c186f320f6262a022d1b90f061bcc36e9137007a031c83d8049008a00dc4308b85132e26cc4db82510a161fcc33783050842112c22680d7037605c2022c4c90f0624ec0879137018e0124022801f010a02241288171060a1184312863102ea1c7c13589950bb60da2022c4c9009244dc0638045247205c4117809b060a064c05383bd10ba27ec432419382ea265448083ad133d05d64fd89990b9a268a022c4c90f0644dc01e80490c561184312863102ea1c7c0b081570d4a01148e987c703c505d689b803d02ba055c3b2803d02ba055c0ba91d304d6064c0f1c92b063224ca087d07b009225cc4bd89710996043c4be86f3199e2a9c8ad88f512ea25fc1b78036821f44dc41e8251060a25ec0638127021e06f67ea8036821f27ec4bf4049821e040402441bb8dde2682087cc19164e043c0dd8467120a240c480830304ae44dc3a180c7047e00da0ddcc1911e905ee4ed8cae80cb0194012404988ce043c36a84d700fe01240bd84d10cb202540dd81dd094a2c9c04b92291f8210cc8a184ff037a08bc2e581e3043229a4809421989a60a5439e41e388ce08bc02486d509a2135c0bd8659245210cc27f9143012e043c03f809503762c9c0f18f7705f2134c14a82b31dfd078e3b490f105f20a5438c41bd88ce48a47e08097012a057425384a3072e06f40328227041a1da20dec3bd0ccd06ee0ae84a709460e4416a825f012e48a47e0802503d601941cb878082f7012436a84a7094a043c233824102f6078c0b081bb037a0b541ae833d055a025c0f541bd8092119c087824102f6078c0dd81610daa128c26b807f094e06f413e84df20260ef4032820504323b0a13ec4a70946404c0dd8161025a038c06b83bd00ca081410c817d01561bac35184ec837b119c08786d50092128c120817b025a078c0de816109ae01fc252851916d617cc104827d09be02ac2f3842b0a56168c34e427d8092078c10f82091d85078e04a810f0092119c120817b095e04b436a84d1164e14ac09d81e30c4e0164159841f20ae0ef20f1c10f0092119c120817b095e04b436a84a70a321c7c0f185e70bc210ac19e87fb0c021a72120cca1226e05c4117803d0d4a)) (q (ReplayFast.packedGroup 6 0xbe401a8293233209cc267829d0a422eac0cc80e685274664139829d08b90a363918271007a0a9c0f886c307062b9c3608623048a18a457b849d00d2213424f84a908e6158400083f3039e01f406d826917c62f4c5f48b83148e0a4c8cc82c3222107c62bc8677210215e42f685c50b9220a423991b903e202b401f813b09ea12720f8c5790bda20a42e285c7245212548dc84b110d604b48ad81e383f600220ccd173034e06a42ce40e783e2251a056c0ad02121b0c0f180e7035610c45d881e3015a028c08486c30c3e1be47f4819883c702b430f86f9021215e436180a30e9a2bac33686450c8e1cbc35c837905a60bcc0cc40e7814602b430f81090d861d34575828d0af2039c32d85ec81cf039c0f1428d814602b430f86f902121b0c14641e38af217840f1871d0cca09cc375887710590a360968495033306648cc41098dea028c3a68aeb015a04241bf825384f609d409c872f0cb60ba43aa4109814602b430f86f50df20de408482bd05a606668b881fb027a45ac0cc907482131be4084419980ae0f8a056c71f0147028c31882a3051a094c37c8105048a0dec1be86270c3601640f9831f015a111482082db01160be404c40ad810a0ed4275819881470a8c1468253020a09141bd837d21fe41f480080a3049a02b431381f3033221ea16ec5550d4d0a8e1468253048a0dec62e85d9202613f412882a30c62186c22242a3810a186c3189114851b0dec0b0875d0112091412986310835094e1be837b14be1be4082824506f60df436e86270c620a3487f82a302c21f0c044921d21ce04b4885853d04a60be416e87a305d60ea42444253a43a12e4888832521ce14f490e82531fd2310488c8762864b4664888825324150a8e02c82a305b50a36146872085b707cc87f81a506ca4662151c1f320fa145c192428d81661d642034283976e2e840ed8bac84af32540b641fb940a12e20fac82f12390416122837b06fa1be4313861b0c5a18c437a81051662019c0fa8fb507ee057401f8fc5065e019c80290b7051a02c490f815922c212e40da865506023a7a0fac15d007e07b6802919902b343fc203909e820b2cc41ca91f10a76156c2c091eb020a0cbc0ac8e8b1d0238947468e8f09ca0e720accfb502b207b47828f071dfe39047818f011e1616f42c68389083a0f440fa87f71b3e099415185c11ded07d63ba877d0a721f8c3ed85dd0c9e16b20f6c1d31e3e3c440fa8ac6820b47c429d91eb0b0214f40fd832f050607b47138e9f033604120f6c1ed1c9a395c72c81f50d0a25220f6c19b126624840f6825685073ed43838f391e66154c7a28f411d320a0c0f6841d124225247da8f3305860eac8b18ef904ca25dc6d241fba3e214ec8f585810a7a07ec1cb87070aa60b6c14181ed12420e8c161832f07572b9438489e087472bcc1e78ae8872f074c1cb81d31cba39ac73482db0d0a07d41978af2872f066c49989210d0a07b47ad41fba3e214ec8f5858103f63ac47159121033624ca0fdd1f10a7647ac2c0853d072e1c1c2a98eb31d6a07ec1cec6b312950e5e1cb8e2d1d4e3af40cd81fb12410e5e34286b313650e567da816507ee0dcc65c8391072a0e5c6708cdb07a23f1467186850d662d8a1cbcfb503a6346469c8d2103ea0f447e28b010d0a34ea1cac3731f6a0fdc6838cd71a2218ec0fa8b010d0a3f1468943918a6233e21b9cd311a1a074c66f40318062044212bcf2d04ae3bfa1b7caf70ccd0036533800d0d510d96888813f058623aa1aec05906ba082c0ed8f0886bb01641058df281530efc054844286a7036c35c433d98a2041463a432f8c2a404a011c1c50a7a153401140c184ee030421f431ba25e140a032c4ad095211e403243199e063c5c0ed8dec85d73e240b642dd85f2202216cc059033201fc1f780f90a46066c18d41f38632194a0d2cd4f0b22076c0f9419980b2012c0d282a90b3e06640e98dba8447088c16c81d303b6372216ccead039e384a154ccad03a632f20f9c5f51a9d05c6507849c826315f44fe412b825a09f208ec51909fa13fc397813a81771f0c16c40afa2ae074c0ed8dce8123012437c809107060e1c122904f0a5618bc31480af017601640ff868901f315042d340bb84fa0bac08e40af8df202441c38049048a14ac317862915ee24ec8ec80b306d63b1405d8fc50ea64734145853b030a02bc41c853103a60a346b681ef1c8d02be37c904f094e02441c38049048a14ac3178af70ea614ec0c284a5231200fc31f813b04ca0aa47e28b530176431c762893b0a3e162c05782c307a60ae409889ba815f2d4c76286f901220e1c82784a7009209142958af70ea614ec0c284a5231200fc31f813b04ca0aa42c58fc5089602ec62f91d9127602ba068c6f9109a18a436640918df214ac2258b5301763b1462f836b23b224ec0488049006e02bc07c85d70c5218840b889110256262c46e8963024a0342095c04916a602ec04891d91d8a1be41b5852b089624ec62f8037015e03e42eb86290c4205c4157812a82e300dc62f85ab02e234d432a81f282e300dc036839511f205c420083af0a161e120f9d0c71a3e34346778b8503aa1bfc65d40f980921be405d8b53012224ec8ec8ec518be14ac2258037015e0dac86386cd01f207cc16e8903170a01b469042dd8b56195421a806d0ab907ce02486f90176) (ReplayFast.packedGroup 6 0xddc47788b1166d007637a8131030a0e1c1228705116207fc2f4801c822f01a44758151022d01a60a688f30a5e23d40348116829b027416b814d11fe045c47a90030dee21342538678829b01a447a814d0bd202c20a6c09d00d223d4412875d05ae0cec90e870503fd045e04e80eb80a223fa034c127037a03a448181270276031c48080eb0c9a045c478806910363e140a640699202049c09d803d0a3a02746278fad11e61a4c33a8068829b14140748903024e04ec06384c7090211ec23f811711e203ac32680d7104a00f404e881d10421eec3e28671170e0f4422588f7215e23e42c388fb0dc20edc3778410822f03a448181270276031c075864d0a0a035c23d84c7104a0944182803d01fa33246508f9911e623bc04d86ef189e23ec40d827f08a23e1447c88f708fe42ba075cc7319021e7415a8fe111e2313c66488f281d3054407488eb024e24047ea80370c0619541ab835a81d303ac074907d216623f418280370c06217406d80c5020b0b3c04282f9022e040e029802481d303ac0a8891b01d24194301803681d705441a8851f013a471c48586730d7a20743dd8a03098e0ad45118965076503a612d8317165a1934181835b1235027600d809d0169037e7e88ff3025a404c13e874e813b006c36e805b0696006c15586dd00b6012481f897b12e625c43378419006e0274230810312e9027636e852a8037006c36e809d070214948278049008a442404884bb09a2265448d899f120226244d980370a1e176c1c980e901be11bc36781c6813b1b74098809d0a4a012461a8045221202444c48995006e246c4cf896b0726142c23781250d360d8204ec6dd0262006c08288ff135a215c4b4818112b20aec04e8919061e1d7489b83cd02f6025c458809501ae06d41e387050bd2055c0f5888306ee016204ec105003623fc0c089590dba04c44b4831d03362674075907310ae053436f89ad0cde02744a382450c0e06ac2f486351f820ab20d5c105003623fc0c0817b12b1066e36e885707da05ea0c0c6dd026204144b48857135a19bc00d88ff2002120c16689191162251c3e080e9013a26741f680b1078e1c141618058813b0494407809d05e9041600d86e5020a11248009110820b1b743728131003624040bd8faf0bd2140436688df020905ee36e80b117de1b3413e8105a02e0f1c38282b700b1006e36e90430702041400d41319796430405841058dba410c1c082d10e0a041469784b105f2140489d849c821b049434d87b123b5041627d8d2e80870434098804280c7149c3994043808609940864043808613ec27c82fb05ee081c5984043830200040d58271020a074c021817b18a23f04633806304e20cf2031c1b103362e540318c00820b05ec7e084f90d9606040008473189a0fec6368c9705be2cd418186af1642041464d41ab82f6429a0c0c03f02ba3ddc0448b8b1bb214f48f8806482f713ec56240439f6a010a0a2c0db0565010e0868043028a12a424f8fc107f2036c380414588ca12a424f83f524260fca09fc4fb09f213dc2b081cf17e2039c18a8ba1087207e44f240e797ee2fe428140d187963d42058c0e701620ddc1be922902f6034424f84f709f213ec827814504fa04ec00485d9000200f413081cf213e2f445ef8ba105c204fc486417b854e02c2068d18901ce02c41bb837d02f600f4128880901a218a429585570012042616981fa81a302c40bd872f0d820344073817b0e5e1a8413080b106ee00f431188092312094457b810906fa48a41228629059a0b4c8d2818122c244440f6845d035614843e08b2909dd05ee57b918901ce02c409d863f0082009c1be901319520ddc89b81092452091431186290a5600241fb82cd05a606048cc911108ba05ec29081ab9a3605ac189865d08ed05ee1b687f507ba073c6cb810719b1042607382d3048102c608480e70162044c12040b1821204e4058827d01ce0de40849229015a462412840b1821204e4073901704c20b34914838515ce2bac3a6865b11c602c4004803d15ee427c1e3817b035615c430691cb0bda0f8c11888e9148e0654202834e835705ec8b887c7035e06a40c08dc11ba6378c19982df0d0225aa058d22901221be41c28525208614ac5738621126604f4058817b82f607540f84109821206668098ca8823b2fdc0ea8c488213039c1698241001e039c914874d05a612c40848579023a19dc4de85ed2372196c056812d16a6078a08ec10901ce48a43a682d303321b0c36091370cd20474471911111fe1b94482411d81221494295811d113a28345098a1b08961092084c0e7059a48a413c81ab226e042446e89cf0d8d06ae13c82cd0cee404c12e4199a45207240d58199020e07c62388cae839307c40e4810713b107264ed81c919ad07c66c68107196506ae0ea81cf1b2506666c581cb1b1106161bf80a30705039e00e80a315da007437a80a301ce0dfc9148aeb0e9a094a00ecbff24520a3433b81ab15ee039c13d83870c4609140c2838315ee00f409c8099003a09d4697842320ea066409c8d2f20ea07c2146caf701ce3fcc914827b0bd609d401e80db224e0e1c1c180790c460a740cc81f1a33244446f786810d1228220ccc38b2331039e0f886c3070e18440f886c10d860e0c57382a7051a44dc09d84fb0c4609143148af7093a1c1450b884d18a6)))) (q (q (q (ReplayFast.packedGroup 6 0x91437d8027a09207740bd80db202a34bc14a8349010e04a40f98161041208145c585b9004e00d43c6801302fd009e0f98161208a3b84012802700821cf41ee81db1eb239746c08d1905123d4a035c04b000a091403590430367221416241ab858a2f2c1a4406b80961d4c2fc8207000a0914821817b00d6405414a419d8bf627e42ee4165822205940ed8d3d1b0e39b47b7821d1ec505f621686d682cb3d342b28f371cb6261468a41119c36383c6df8cc1130a387a035ce0d00d6076c7ae40dfa02a2e2a025c0df000a012c3a982450c4e05ec80a8164809f057c0be869c806305ac0188dab009e3cfc7a78f3713ce0442018c77f1c42383c70a81810061013e0e7804e82cb32a41a482951c1a01ac0e78ea8829338547b38f691e7e158c0e78dab1d5e0824102878d1b06398c22e8f9c81bf00140258245016901563af82c501bd012e3148627241d001612282b305aa004402586270c520014295875e800b091415982d500221d4c002804b00aa18a4313845b01bf3a440e78df480ab1d4c3148627048a077410482050b9217b40248431058a3c5478c8d6f1c963c742078df48097059410482070416001412287530292012c3188055058a1d7c06f8f2280ab18c40248809007a456c620404b82ca05843a9804b0c6601541fb86fb0092202401e883b188101560f2804900a9012e03f82410092119402a4005848a18b431186170c5e05941038209040a1d4c18c81490096037c7918f1f1ada0b141ac86d1087200145a740df86ba076c06f8df480971d7c7838e411e1235ac02485bb0482012c57041658ea601620aac15301d1051675b81a919c904fe0ed813f040a07dc0d48191199904fe0ed81cf02ca03e40d48ce08107081c102808280db01b401940df8d620d647de408381063822064c93102a2241a041cdb5033a32d2010c9ff0e92020a00fc011048a48a415382b306a611cc26a848b176210c42f685c5001e196c397812d20d100461228021003e00440ae8161091e0514891805880472f2c46940218042189c06f80210c52184431381b300460914007922920d2177c5c5800f007a0dc4295909f160617ac3608155027e0002010c1b3004606ac0e38fb503922bdc007803f1f8247343a980210a76156c83980db030e186c318824107ee0e4406482fd1d023c247828e411e06099c2d441c99f8a3e020e3c059040e05241eb81c7129d06ce01181ab048a01242f481c90c6206cc02c8207041201540bd8149202a253a0a4ceff1e22076c6f5405580b2022439981490d520104219913f1f65008e0d582450046015402485e9039218c40d98059040e082404487330292025c35441c98bd23f440f886cc80ab008c0d581c9008a07b42f286290c46189c28e82450482049c00183f706ce1524386899b09460ee433086c10d89000e00184df0786015468241ed848207940f686cd179607c67e288df00b107b6122861b0c6218b41fb800309be06dc1c8820722a907967da8041101201620e4c023035609140e382950692072481f8732839301fc26f8cfa838f07240968f811f8a09f402c4023835609147ab817b0046071c0e48bcb1f0218b47e28059040a1e340bb89268393189c06f41c7852a0d2477f81c71e22189c05a8f12838f076c0e98deb239a3a0a011c17b035609142f481c7052a0d2477f8f1103b6074c6f58e8301123f1401141c78bd206ac09686a11fa23e0431881b300b2081c17b8269027506ce01f876c835706cc0d58245124d06ae12282b3038e0ae47ab82450355071e0d9824512a106ce0d982b1057e256a0d9c923056a24ca0d5c17b1405000e03f84df0005066e33785050dca0f6a0c0ce1b1b7e0674660417ba0fa084c859414d92ae08da092c813035206446634123a0861494394411791920e12075c28b0196074c41c8eb50d063ada072c7670161032e06590391e421a0478d40cb81963dc43428f6e81971a243418f6c8193249447940818b9e170c38f406981922662019c90500660204475403380d203ac47a801d120600cc18088f30666209421b80e511f2061401b85db055e08bc480408180d203ac47a801d120600cc18088f3066606141838fe9055e23c401b8569120100ce07588f500d2007448180810666061415789010066153a040c01d120603ac47a80810bb623e403481dd104a032c47583cd080d032e00e890301d623d404085db11f2012447f88f3022e206c67b86d30c9a408403482450bae1a5404e8323024a0b9417181b304921c642fe83791202032c09c8276822f03ac47a809d100623c4800890123b623aa040c0eb11ea0274034801d12062094040880b1fc2045c479880311e20cdc0c282af1202476c01988eb01ca00da08bc06901d623d404e801d120624041228fe9059600da040c01d12061a5404e909d0d761adc04088fe81d7027400e890301d203aa040c50d050d01a603488f5003a240c48280e9010223fa034c06911fe0244480406980d2240448288ef003a240c0968fd5006e045c475832b138e27ea08bc069025a00744818fd5006e240448288ef20020cd44788185064e0abc57d40cb803a240c34a809d03ca06f2034c905120219bc00e89030d2a027447788f306420c0484580cb1036048c7ea8cf703ca00da00ec905022e23d403488eb013a1bd409888f3064600743828413048a) (ReplayFast.packedGroup 6 0x22c04d8587098a25d48448970813725e441e87bd1fc2026c4b086a1026a09a47c0409b803e25fc41e91db2116243c182875c80d3004401e8979098e007c41e85d70bd225cc007909f0a0e026c3078625160601a204dc5e904fa00f484f800f0bca007c4bc866312e6007c4bf883d00061844314893d160646ac4ba4083813625d44a8897f003e24f419385f70ce61b6440f874b0406249a03bc07712c2049c41e8ca101fa25fc00f84c3127a050c34d809b0b2e1bbc4ba81b5040208ec4934077824e035c09d406992ea113c200884280230d0c06382c512fa19542018f850ffa036c0198733143e25446648ca112fe130c4fd4003800648a40084003800600443a9853d01be01a2001c0690022000c02491cc80e31bcc366400380d209140018b590e6501a6008807106c601dc0218245054e020c001806901a20124070c753007e05c2068c3631f6a0f2c3788f371f8a3f0485b80d10e66040406d82cf1b520a2c23e89770bb62dd203bc071002209141b1808309a501c631886dd048a01c491c805080e3091403b80db00e101de008803f0c6205741228003018a01dc0708fb500a9038601f8099010e1a1a06ccd7d1ae611f46a2408388ea000a03bc1270db5015684884328097090c90082a080230044001804b012e02540dd404b8106000c03b82cf0022012c31686270c36001402a8245046e025c37d809501b60314247827b04e6009435f829f0baa0f042f14077859e083c10989570ea2428a008c2450096015437d808301b60a9c002804b0c4e18b407c81d10c62088c00882cf00b209ec35f849d006a01dc03681b101b1012e04180e30c461844070800301ea044416781252312036c7df848501ee012c2ef86de824b020c00180e30bd210c45d880f68223000c07180830bca15e480680f7859e0d4a070c0030106036c07b827b04e6191c0718579091e020c07a811101c219b2088c0350c52184431185e90bbe448c36f83b10e1647e40258b6481ef020c167800281c7015400285f9010609140d94005800a020c1038205059e1d4481540058106001429e80de811f1a848974083848a0154038c73300d332840014055848a00c402a80618dba014602280490a3e00cc010805100d2247a02ac04900622bdc83a82450a4a14ac314805500da137c02d8061131901b623582a903b6073c670406180da24da02ac52b0c5e18a4024852522b6431c0188af720ea09140ee820500aa044403084df00b624dc09f853480c334540ed8d3c80ab091400f852b0c5e18a4024803115ee41d402d8937040a14d409f83590105012e25284a3235100c691c863120850086163801f813a25fa001c003008a007a001c011048a1bec001804b003d000e0188021003e00441228003058a12b428e80050a76129c25b806101f6150c12281dd0bf241d404482090d52010401e81650ae60b5413d4003896a129c02a80310042004400282450c4618a42bd85e70d6a01fc16282d50566133c6828003216a299202ac0310042007c28e8011000a156c2a1853b048a0f2c0388561011e414c25384b701ee03ec0308e5b024a18442bc857b00aa42dc16a80e30d71049670285f920ea082c1048d151e9e35fc0158280811f0f2c002853d011e2e2c2fc408f800a14fc122857905aa02fa038c24500221bea02ac13306820f54611814a8043091400280110042007a025cf7904263e62018c17b003d00862be817b058a1bec16a82b307ae40e200fc011000a14f4122801f004200c42be86fb058a012c399402783a63afc75b8685004d012e80a829517163cbc7ae81d31d5100c60258629000a15ec311801f0c22179c29d8af7030e01541fb8627004200442a18245058a01c4104808500d60ef425f81490062114c4944071848a008400882c5000a012c2bd85e70af218a4311801f0c2214ec57b818700aa0fdc3138543046e02241de827b02920b548228447036e280c2ca91bd02a2142202ac78d0299012e010801f000a14f4122805500962e2a02ac1f3052a012e80a87328043001429d82450092012c038802124722bdc1208187056605cc02c8809007a09ec2b980548043012c00f808f0c36001402485430a76003c8e6803f213e2c0c010408f809614aa038c04b048a48e416a404b848a18c45c686310c5e18a40248005048a012c2c08125040a1e34821805582ee01c2025c4610c5e18743148049003e001429d802102fa47342c2402195ee46b4837401f802209141828207041a084c10a83490096007c02a80210c62023c1559038824b160402c808fa0860aca010c005048a04940108581011d04962bb808f811e0162010c0050ab60914010808fa4720aca010c04905ae077402c80211f6a405404782411e0a39047808985072100867458f1f1e3635b40108f16811f07740e98e891d1e1dec6ab8e8d1d0a1acc2c485bb087210740ce4055848a00440028207042a012c00f86fb00aa0b142fc8581058a40e415985f91f6a124431780db140600dc14580cb03a60e3a02ac08f035617e200fc011000a091431386290afa007c29580548097091402582d480d705ac0928181039e0512025c245202a0d22013c1d30d660e3c5ba4011800a0044122907305aa14ec29f85430d56012c31686310c36009a025c6ff00210016002806b0c6248e4035862d0c62186c3a9804b000a)) (q (ReplayFast.packedGroup 6 0x23c28080831faa1be406f40bf814601541bc8c2a815b29ac7d940a180aa0de40518c2b0df24664050800d008e028c02a86f906f211542788077002e1bd47e48953021209e409e882920e221ac38e873715ee18fa050c00b008e01541bc808900ee3f240e2405581460034023800b06fe23242e885d3014611542788077009f254c1394047808e09ac063800a808f028c1bf800b24462322005c0a3001a1c7c02a837f009e0cec19c83cd001602848598183008d0286051800d014206e438f40a18016028c02a837f009e003438f803f002e025489b81570fa202fc1e6805d008f028c02380a1006602b40e581df1ca9028606e8032808f011c0508032808f07640e680ed12aa00ca005c04f024e0034051871f002e002c39281b900a605b2005c04f0146003438f843b00160034051871f242601541bf804f079a049c01f801701a2055c0a180d3012a129c25a80d703b2074c6aa8e2303fa39ec30c83f31faa011a06bc0a300aa0dfc02783cd01a6003406b81cb1aba079c71540d7809e028c006801700aa0dfc1e6871f1cf238ec0f78d6501a306e402980bf226d02b6745810b19c1028605180a102161c5467440a1814603b40e98e6e809f028c006804f00aa1be480a80d6813702b4050404f8dea028c02a86f9001a013c068809b01af0364888409b86fe0cdc38f8017206605b47c4823f0cb2035c7bf80b30422036c04d40d18df2038c88880db0146003438f8055009e1be40719111002e034411f804701ea00fc04c808b03720dfc19b811b0946274c108809b813600da071c0a3001a015406c40d78e3e035c909900503f6037c849404f8dea028c37c800d0e3e00fc36e804f0132021c078911122c207ec25c8fd501c503c6051800d0e3e015437a80c18ea6036c11f853f0181013e05180550dea003400b804f02da03cc06d843e809f028c006805506fe1bd437c911103f6013c076cf07028e1a42071c0372232013c15240df89720a4488840d98e3e1d4c7e0858101ad015637c80a3001a1c7c01f801706f21d4c7e087190b02160c13580df20ba049c096863f01b2124c16682d32222458457b919903f612e402a90930cfe119418986550b25037e051800d158a1c7a06eccf102163b2206cc7530a7e1a2a06bc38d015a17fc2d987268143424c0508eee815b424c0ec81cb1d7102860e98e7c809f00cc15d91c912b1003602781270a3a02c404b8095001a028405186f50bc248a43a68fcd01520de417982dd059102a68dc841f04ea10dc42c404f801a48a4056400d833232a457380a11f9213cc05880a30272058401e800d2452172426e8089085e10ac61583bd01ae02a437c842b2332187c30785e7009e08d48cd87c6818f1d4c29e9013171502fe04a83bc814348a403b409b813602840e580d88143359c6b1847d1a85026e6ad8d5f08fa350203bc0a300ee026c05f80a104c60dfa050c0a3011201dc32382e70fae12ac3f582f1182a0282061c0c305de1a2c090920704b902fe0518077013602fc22a84f10112191c04b812104d204ec345920707f902fe32386c30af2031c840813a813701dc0568269226d01de0b180a300ee02c404d8aeb015a1d340938fcd080e19241bc80be813701dc2e480a31952096404d80dc817f0cd419c80be81bb0dfc17381c1017d031e28084f509f60bbc3ad4083810627ba03bc0770146026c38f40a1801e097204dc261202604ec5c5854d0d15020e22f81db03ae3b6203bc0a30e3e1104051871f05e22e2c2a69207017d01ce085803280d30a3c8e140518a3201ca018c003052d00860298057045a1de411a401f8006091a00ad043247200c43128015002f05740b0871e802b005483d84d90a32036c0c98d2e802b005406d9015205a1d1200ac04909b2146406d8d2f09f6140400a89f5023100566978501208648e43128031096600fc8b340118c0a02840ec81d51c2500160028083008a001600280770029001641e8733002200dc0348d2d01a215d406e8bb109aa0a8427a83a10862064c3a9916703e6001412340118e6625e44bd8011004217a480a897f0cde12f4282847b08de243c28a801f12c20a843fc8a51021a206c22583ff1f0a11fc219401192f6007c4bf897d00221a54809896105421fe4180823c802b005c47e803712f6005404d4017802e049c0de8051018e0052028c01712f6007c028809b802244da010c0210a3e25cc4bf897b0cde007c41e80d1006e142c04d897d0022195440c897109b6037c48780e312a203d408d82af033603fc20e856a81c70ca457d82b9124d037e078817520f9026e41e80d1006e026c00a402192f2043c01040d1a01a2ec42ba8942813725ec0638f5712f2131c4b985070136243c4bf866f003e40544b08a5123460f0a063c01700ef332403b409b867e01da041c51f00920082034c7a30e65005e00f80510e650056063883d01a2243c093813b007a01a407d8015002e050c37083e7010501a6068890f024e04ec01e897b107a037c3468095010a01a404d40df803e0142068c033003e053c0288978818f25ec2608951003e11ec237883d202a03444b091c7121e05b41638879018d03464bd8951003e25fc80a8961100620743dd80db074e25c43b78926818f25fc34d801f063a19cc40b844b100614440a080ed12e9026e4b98979098e007c13e809915ee) (ReplayFast.packedGroup 6 0x5c0508d0e802f003476a8017087639540cb8024802f00340158f0704da3d2c08081131b4e005c8e68fb5082a25dc79a401780563c1c08a800d007e259c76a80170bde31b4638802f1e82065c72a8057111e06fc505402f9f820032015c00d1daa06b40124017801a005c6878067007e06bc0ca8f411caa01748e580c503d5005e00680c31daa02140ae808f002e00967e08f40802f00e442a80ef00a601f426d8c6d18e206b40cb8f071caa0894505913905320edc8cd400d9bfe003401280170056343c0298c6d18e2056c7a08191034e02e472a402b835206840c7803a802f0034015871f1daa005c012802f0436087c72a8f2906be00d40bc8d0e806b014c047878d006a44e40b691ad08ae4252017c71f18da31c4270402b8056009400686310de201242308720805737fc0618d0f0056009400681dd041e39548eb87390e5a01442168041213d00960128d0f018617bc00680251a1e00bc0378ed50e3e18dc1f892211caa07a40578f4d1242002c10f8083124d01be6ff80c31daa1c7c0d1818b1e82488472a402f801a37fc783802f033e069c0c6803b9daa3d047eb8e54805f00340128d0f1e0e014c6ff806f1b4e123c017807500f602642b681691e9615bc79a83e922f600ec84b848703c203bc08d4099804a343c0068dff1b4e00bc398871b0f42023c0668da680f701d46ff806f1b4e00bc00680251a1e014c79d8f410ac616248f087310e6a09ec38d87b90b620f141e88f35007615fc1d4909703c211ec08080b7019d01d60128d0f01861c7a037c00d004a343c06d824c804b0094033c0671da9009600682390e3e00942f98e54804b003411c80850e3e37fc0d08c6d18e205e4090821f010500366ff80d31daa1c7c0068d0f0342009479d8d79087217bc4968445209a13fc13e405196163cd2012cd7901a63b540068d0f1bfe0684015871f02fa3cd42b7806f01a63b546bc800d1a1e1c7c0be8f3507323d042cc800f0c5615cc02886f0801b034c01280350e3e022404c8049001a1bc2012cdff01a63b5401280571caa062c06f8d7900ea0e9406e402581be00d4069871f02b63d0406a802500f50356232878c804b005c01a8ed51bfe068c38f8089004a02dc08080d51b4e00bc8f0802f14ba1cc205cc0b91e0d037e069871f002e1e3406f816d20e9037e6bc80d31daa3cec2f78dff0e3e1e34826843900ae39540c5892c81bb22bc79a40d380ce343c061c0c3003d019e03380c7803e343c05180110de1030e051836b0de102be36e852d079501be7ce8e54809b065402681e900dd02ae1358da6814306bc0d08f411f8237fa049c26d04d61e647a5408386be3ca2038c00b070d01a6575874d0e5d01865fb81cf18f5017e70a8f3f039e3aba027c0eb01961a240e9883880230244091400f808e007c008800f008e1d1c37d401180c2013c02f871f011211542788047043e088431c8011025a0bb41738a83031209e2008c089225e3ecc008895304f601a409780a080c3017c38f808908aa13c404186cd001e011c049821900e22e2c7d987790a9a254c31a8639077642dc030923122720972049c05f002e003c023827904a2197a038c12d00be005c0078047202609443434061940600dc32a8d9d12f9013e02f871f0112013a02fc047003d004613c84b112a5003e02f87170092017c292915b218e2bdc02280710a32011c00780030126285c01b801104461184030401181122024090803d050a166c358846c801f011c00a804900be149484680110156118400740938a32000c04982230a5a022424f8120812701140248af70006285c28c846103ea06940448283024101860d285f913821bb4108400f80be1494024800f008a011c00a80710a321c7c22a80891012024c01e827904f602848b382190a0604b4185405f808e0054030404780be022400580af09e2115409080c302722e9402340c380be02bc22a84f1011209e48098b8b008e153406140af80be0224069405f8e3e028c2fc80d7079602bc35786cd00be18bc1118521135d017e06380d700bd036634086af1365035e38f80a300c5017e063871f0146017c2fc40c78112002c06380d3800648747cb80d106ee034c13c82ef0275034e1308fc881a3146c0c240c7811218d48b78ba50ef102fe039806c815b0dd44d740a1851e0b9c12e854d0389023e01a8085020501de0e288591f663f72031c09102460dac036405188d216da010c00b01c900363c68021001644dc00640218016007c01040479f660c6a010c03501121e340b0800b0042011c0288063009e087c0ab80490e65018e909800b0042011c09c878d00c6118c03f40638f1a05840058063095a0e7c10b4063811204841108055084e18da02ac3e10635011e09c878d085610bc65484dd05ce0bb49178046809f13c422a8120808f19440314021806a02243c681610592002c006c07f08c61cca005c0a3001a005c0058055011200d43c6804700ee13c422a840b02420a6c027837f011e01e403f802108c604b45dd839b202e037c041408f86fe044c12b90130041013e051800d00aa002c02384550f1a13c403b840b06f223242e8804e80ab028c02a800b008e01dc0068089011e005c19d875c811f0bc47cb914080ab002c023807700aa0de405680a10a02405c05f800b001a028c023808900ee01541bc80ad0142))) (q (q (ReplayFast.packedGroup 6 0x1c7c0068087085a007c28084ff09f60124119800f025a04e400587790a8a1ccc31b801315e9007e218800102ba05840208049004a1bec2fc400d9f6a007c218802100921c7c044800d225d009600081f90451007e0008431004a3ed400f8454804b10a428180011451000e00184dc8047000405640218002007a00ec0010d0d006e0a980328033054c8e38032802f031485980db0209003600086a1058a1bec003400b97161c7a002c001000900260008732800f00bc00340018016000400488df0262002600b8009000200345d284dd001e022409681c31faa20a200bc00122b6413c24f8519001a0124058827d001e04b4414807680030034000801700320ddc058802d0092002421788890a420cc45d2801b02be2254453889f02de0f8a00dc001002e006405880490012404c006837700d20ba4016812d085e22242908331174a179c31e808d07c6006c54840198162012415e8008802f0034000871f06ee0af403180088003005c00c80091796005c006800100320e042fc4001830a006400482ed025a0074000827c803b005c00c8bcb0011006600b800d01ae00640c28519049602ea00cc04d00e1005e01080090162003400b8039030a04b47ea801905d2000200cc2fb04ea1a8c4de401795ce0612003c0070032005c702401980a221d2003c00700a23bc2000c009001a002c0c283332026000425880188003002400684730002232441480d080030e040004019825a29c47e682fb04d2003a008c001006a140a006c7530a7a00345c588c9030a09ac809400d80160034821800d202a0022006c00d0ea616047e0800b24521c1400e81850022002419a911123da0a2c06580310032013a008c00b001a00740c282a700861d4c2c08fc124523ed43828011181e0124120852506e610d40708fa316d20ccc19a91d916ea08442b38b62803b00fc0ae837704d6097c179800900920dba006c7530b02002c9148fb50e0a0e1c2fe809b04d600741e5800d026e047c356809116e9007691487530b02026c2fe8fc10e0a036438140198d0a03aa00bc1d7001900260049229001202c400b8019007200ec005888911c60f2c29091ed0e7500666548008802f002465480090162028c00e8097012a10bc2188001008e12c400b80030c46008c0938fcd00320fdc015802502be01ac44640258162178404b81590eaa0ddc0544019a0ea093400c81568047028c0f1401d801202c40238380802f0b4c24a83528013009401180a3003a015c0ae803f00120b4c1bb825f02b207ec12791608013008c02b8fc1007e0094051801d00063ed47e290b7001240143e880db01820ed481584db00fa2bdc7bf801700aa08441c09039004e361a004c0a31f8a3f0401f815d001247a4126815700a500260518381207201cc0048ce503a634f202bc0250046028c2fc801d0701009601180032439008e005838700160074011826d244a17f404d83cb0d5e00944d940238016008c38f401d801623840518bef00ae011c09d80a30d9a09bc13880db00b22bdc83a806d0216007202bc0a311bd013e0e98ebe8063013c81c402584da1d4c7e0853d022e17f404d83cb0d021c0a011c161243a000c5c580890a7a15142a68081004600c42db863907d60f94012800e80ab013c06580272071005e1e5828b002d014e88881fb051501460ec866a809b081c0c240478e0a00e62f480410016011c20c8049007217e45f7805909fa34bc05f8059012e025403c885521c200640ab911123321a2416c8a7f01f1011e02680410bd2405c023404d8082140489d404582a225a2020c5e9003e1c7a000c061000100ee217871e80731c7c05186c8806b13d44b780e6805f238c654812b005b00bc4718ca9085e10ac52185e70bc2238c0b08bc7009200e41f0802d0c0e234404685a0805f238c654842b085e10c452185e70bc200bc04b84b1025a077447181610112105434e8607011a00d4020803b1e7e381468a8f371e9e059c72d40419dc633cc6f28ee91c7a059c779403b83aa33047068e211b7e0d540bc4039823a158201ac16100aa087c032402f91c632a40b0842f0856179c2f084b109c60234016c12d0d3900ae7f28a4300be188c0b583d907a23492014c04900521be404885251d8a2d4c8638995131226d401b872900fe006c81140258cda42042464017816608446bf400d801a005c02d83510049005e00680050df2005a014c00500b6009600a804504a9005e7a68091013a26d2006c6f100161bc40068f49000a005c7948025042a08ac11382211daa35e472a8e9b0c263d040cb858d013e054450e4025800a00942048ed4804b00347a4861b0de1005e1af801f1da900360128017001a17bc7e08636804b009400f4017805e00ac68780d31daa112c00b8035079600e4493893106be05440a98f29120e00cc85988fd044a00dc72a84bd0a0a2e1c02687bf005200b4400403986d2249a01ac02b1a1e00bc01a8f070216005401940358056343c017800d002a00cc08380aa805f005c0058f4d013a24da015c0d31daa0034015835124263d040178d79006a10ec1a68e54806b002c82186f0805f17bc006802b0072057404780850372443c7dc919b017a0cec164402b801a00e47e385811f6a034c79a8017001a249c1b480932011009600b80a31e9a006c49b4017802e030c06380179daa) (ReplayFast.packedGroup 4 0x24002812d0e9e04ea001c00d00520014096800102760024138803d0d422f2c00391230006022c008400d80520082004c005025a000409d803d0d423fcc7c085e90c4e2024034826513a100160068015001202740148005238e00cc0a982c112d224c418687570ff100360148005001a00940048015013a00a400287f910461dc406482bf014d0036022890c801300a400289b1003600248e3891e801300a44d88151000900060008101001e00a40044001806600340008014801b0014007800d01d20062000c00f0002246400292050019003e0028127001e054c6978032801f1544007800d002600a435e88230ee20c44181832d1261004e01489b0801f003400780050026054c0aa803310ca005a009c005003e0052007c013004600cc0a9800e8047004c006800112b205544af400f80522562006c023202a26dc430800f12da1a6c0138033000226bc87488fd20fa42cc01b8505097a00ac4ae800d10e20774052834502da113c4cb402b804e00cc000800f21d2218400b40278202008e0148022803f00a44d792051232049c66487a512d226c418482ff0f0e06f200cc151123d0056014801f135a00644e4400180020052012c0010095008600080b4803f00044bd401380022542007c00112f900360008346801710c400080211f6a)) (q (ReplayFast.packedGroup 1 0xc361800704fa002c00684330f86003c3b9801c801f00242748004801b000400480030d860014096813b04e200f4350863109e211547ba40078002) (ReplayFast.packedGroup 0 0xa04b400080090052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28095 : (runProg 6 (evenMask 217) (s28095,get4 s28095 0) p28095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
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
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h70 h72 h78 h84 h90 h94 h110 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s28095 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1172,Z5016,Z1172,Z1172⟩,⟨(R u45 Z1892 45),(R Z6366 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2816 120),(R Z7458 u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4224,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1362,Z5296,Z1362,Z1362⟩,⟨Z2177,Z6616,Z2177,Z2177⟩,⟨Z3063,(R Z7588 u94 94),Z3063,Z3063⟩⟩,⟨⟨Z565,(R (R (R Z4748 u8 8) u72 72) u124 124),Z565,Z565⟩,⟨(R u22 Z1528 22),(R Z5556 u124 124),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u109 Z2327 109),Z6844,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3320,(R Z7734 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4868 u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1673 u94 94),Z5960,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2557 113),Z7148,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1189,Z5049,Z1189,Z1189⟩,⟨(R Z1965 u6 6),Z6426,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u120 Z2878 120),Z7487,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z340,Z4416,Z340,Z340⟩,⟨Z1403,(R (R Z5339 u84 84) u127 127),Z1403,Z1403⟩,⟨(R u107 Z2227 107),Z6712,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3141 109),(R Z7604 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4785 u8 8) u72 72) u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1587,Z5711,Z1587,Z1587⟩,⟨(R u16 Z2455 16),Z6865,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3434,Z7764,Z3434,Z3434⟩⟩,⟨⟨Z1001,(R (R Z4887 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1774,Z6110,Z1774,Z1774⟩,⟨(R u113 Z2617 113),Z7256,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4012 u8 8) u72 72),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u22 Z1212 22),Z5230,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2043,Z6472,Z2043,Z2043⟩,⟨Z2916,(R Z7522 u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u65 Z446 65),(R Z4580 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1432,(R (R Z5381 u84 84) u127 127),Z1432,Z1432⟩,⟨(R u43 Z2245 43),Z6792,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3189,(R Z7643 u94 94),Z3189,Z3189⟩⟩,⟨⟨Z750,(R (R Z4818 u8 8) u72 72),Z750,Z750⟩,⟨Z1612,(R Z5760 u127 127),Z1612,Z1612⟩,⟨(R u113 Z2509 113),Z7040,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3506,(R Z7787 u94 94),Z3506,Z3506⟩⟩,⟨⟨(R Z1090 u86 86),Z4928,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R u107 Z1830 107),(R Z6198 u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2705,Z7411,Z2705,Z2705⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4042 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1336 90),Z5268,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u120 Z2083 120),(R Z6574 u94 94),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2978,Z7552,Z2978,Z2978⟩⟩,⟨⟨(R u90 Z501 90),Z4704,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1477,(R (R (R Z5416 u84 84) u124 124) u127 127),Z1477,Z1477⟩,⟨(R u45 Z2299 45),Z6814,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3267,Z7665,Z3267,Z3267⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4849 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1634,Z5794,Z1634,Z1634⟩,⟨(R u49 Z2525 49),(R Z7109 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3582,Z7826,Z3582,Z3582⟩⟩,⟨⟨Z1150,Z4968,Z1150,Z1150⟩,⟨Z1867,Z6320,Z1867,Z1867⟩,⟨(R u120 Z2763 120),Z7431,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1177,Z5023,Z1177,Z1177⟩,⟨(R u109 Z1918 109),Z6388,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2823 120),Z7463,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4252 u127 127),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1378,(R Z5304 u124 124),Z1378,Z1378⟩,⟨Z2201,Z6638,Z2201,Z2201⟩,⟨Z3070,Z7592,Z3070,Z3070⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4770 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1574,(R Z5584 u124 124),Z1574,Z1574⟩,⟨(R u45 Z2332 45),(R Z6849 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3327,(R Z7738 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z988,(R (R (R Z4873 u8 8) u72 72) u124 124),Z988,Z988⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5978,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2576 49),Z7189,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3982 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,(R Z5194 u84 84),Z1193,Z1193⟩,⟨(R u70 Z1976 70),Z6434,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u120 Z2882 120),Z7496,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z345,Z4496,Z345,Z345⟩,⟨Z1410,(R (R Z5360 u84 84) u124 124),Z1410,Z1410⟩,⟨(R u107 Z2232 107),Z6758,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3158,Z7611,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z4790 u8 8) u72 72) u84 84),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1591,Z5720,Z1591,Z1591⟩,⟨(R (R Z2484 u80 80) u110 110),Z6870,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3465,(R Z7772 u94 94),Z3465,Z3465⟩⟩,⟨⟨Z1005,(R (R Z4892 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1781,Z6120,Z1781,Z1781⟩,⟨Z2642,(R Z7264 u94 94),Z2642,Z2642⟩,Z3716⟩⟩,⟨⟨⟨Z88,(R (R Z4022 u8 8) u72 72),Z88,Z88⟩,⟨Z1254,Z5247,Z1254,Z1254⟩,⟨Z2048,Z6490,Z2048,Z2048⟩,⟨(R u113 Z2937 113),Z7529,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z463,(R Z4588 u127 127),Z463,Z463⟩,⟨(R Z1436 u26 26),(R (R Z5387 u84 84) u124 124),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u43 Z2249 43),Z6800,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3208 u94 94) u110 110),Z7648,(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R Z775 u80 80),(R (R (R Z4823 u8 8) u72 72) u124 124),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1621 u127 127),Z5769,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2513 113),Z7069,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3525,(R Z7791 u94 94),Z3525,Z3525⟩⟩,⟨⟨(R u22 Z1096 22),(R Z4934 u124 124),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1840,Z6298,Z1840,Z1840⟩,⟨(R u113 Z2714 113),Z7417,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3765⟩⟩,⟨⟨⟨Z150,Z4056,Z150,Z150⟩,⟨(R u90 Z1343 90),Z5275,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u120 Z2092 120),(R Z6584 u94 94),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u90 Z2991 90),Z7561,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4732 u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1505,(R Z5529 u124 124),Z1505,Z1505⟩,⟨(R u45 Z2308 45),(R Z6820 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3274,Z7677,Z3274,Z3274⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4854 u8 8) u72 72),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u16 Z1639 16),(R Z5835 u124 124),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2529 49),(R Z7119 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3610,Z7841,Z3610,Z3610⟩⟩,⟨⟨Z1155,Z4992,Z1155,Z1155⟩,⟨Z1879,Z6330,Z1879,Z1879⟩,⟨(R u120 Z2774 120),(R Z7444 u94 94),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1181,Z5031,Z1181,Z1181⟩,⟨(R u109 Z1931 109),Z6406,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2870 120),Z7474,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4284 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1388,(R Z5328 u84 84),Z1388,Z1388⟩,⟨Z2205,Z6680,Z2205,Z2205⟩,⟨Z3077,Z7596,Z3077,Z3077⟩⟩,⟨⟨Z599,(R (R Z4775 u8 8) u72 72),Z599,Z599⟩,⟨Z1579,Z5658,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6853 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3353,Z7744,Z3353,Z3353⟩⟩,⟨⟨Z993,(R (R Z4877 u8 8) u72 72),Z993,Z993⟩,⟨Z1731,Z5992,Z1731,Z1731⟩,⟨(R u49 Z2591 49),(R Z7206 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3994 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1197,(R Z5199 u84 84),Z1197,Z1197⟩,⟨(R u70 Z1988 70),Z6442,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u120 Z2886 120),Z7502,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R Z349 u72 72),Z4536,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1418,(R (R Z5372 u84 84) u127 127),Z1418,Z1418⟩,⟨(R u107 Z2236 107),Z6783,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3173,Z7623,Z3173,Z3173⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4794 u8 8) u72 72) u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1599,Z5745,Z1599,Z1599⟩,⟨(R u49 Z2491 49),Z6874,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3493,(R Z7776 u94 94),Z3493,Z3493⟩⟩,⟨⟨Z1009,(R (R (R Z4897 u8 8) u72 72) u127 127),Z1009,Z1009⟩,⟨(R u43 Z1792 43),Z6140,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2651 u56 56),Z7401,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4027 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1279 u26 26),(R Z5257 u127 127),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2054,(R Z6534 u94 94),Z2054,Z2054⟩,⟨Z2949,(R Z7533 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4648 u127 127),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1445,(R (R Z5396 u84 84) u127 127),Z1445,Z1445⟩,⟨(R u107 Z2269 107),Z6805,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3220,(R Z7654 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4839 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1625,(R Z5780 u124 124),Z1625,Z1625⟩,⟨(R u113 Z2517 113),(R Z7086 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3553,(R Z7796 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u22 Z1102 22),(R Z4940 u84 84),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1849,Z6306,Z1849,Z1849⟩,⟨(R u113 Z2725 113),Z7422,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3774⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4084,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u90 Z1353 90),Z5280,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6588 u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u43 Z3009 43),(R Z7569 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4739 u8 8) u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1510,Z5537,Z1510,Z1510⟩,⟨(R u109 Z2319 109),Z6825,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3283,Z7684,Z3283,Z3283⟩⟩,⟨⟨Z958,(R (R Z4859 u8 8) u72 72),Z958,Z958⟩,⟨(R u16 Z1644 16),(R Z5852 u127 127),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2549 113),(R Z7137 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3619,Z7851,Z3619,Z3619⟩⟩,⟨⟨Z1161,Z4997,Z1161,Z1161⟩,⟨Z1883,Z6338,Z1883,Z1883⟩,⟨Z2801,Z7449,Z2801,Z2801⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1185,Z5042,Z1185,Z1185⟩,⟨Z1946,(R Z6416 u94 94),Z1946,Z1946⟩,⟨(R u120 Z2874 120),Z7480,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(R Z4306 u84 84),(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1394,(R Z5332 u84 84),Z1394,Z1394⟩,⟨(R u43 Z2213 43),Z6696,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3115 45),(R Z7600 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4779 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1583,Z5693,Z1583,Z1583⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6859,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3412,Z7758,Z3412,Z3412⟩⟩,⟨⟨Z997,(R (R (R Z4882 u8 8) u72 72) u127 127),Z997,Z997⟩,⟨Z1756,Z6012,Z1756,Z1756⟩,⟨(R u113 Z2605 113),Z7226,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4008 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1201,Z5224,Z1201,Z1201⟩,⟨Z2006,(R Z6458 u94 94),Z2006,Z2006⟩,⟨(R u120 Z2890 120),Z7507,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4560,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1422,(R Z5376 u84 84),Z1422,Z1422⟩,⟨(R u107 Z2241 107),Z6787,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3181,Z7628,Z3181,Z3181⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4814 u8 8) u72 72),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1604,Z5754,Z1604,Z1604⟩,⟨(R u49 Z2505 49),Z6878,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,(R Z7782 u94 94),Z3500,Z3500⟩⟩,⟨⟨Z1068,(R Z4921 u84 84),Z1068,Z1068⟩,⟨(R u107 Z1818 107),Z6156,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2681,Z7406,Z2681,Z2681⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4031 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1287 90),Z5262,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2077,Z6556,Z2077,Z2077⟩,⟨(R Z2968 u26 26),(R Z7537 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4692 u127 127),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1467,(R (R Z5409 u84 84) u124 124),Z1467,Z1467⟩,⟨(R u107 Z2275 107),Z6810,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3236,(R Z7658 u94 94),Z3236,Z3236⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4844 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1629,(R (R Z5787 u124 124) u127 127),Z1629,Z1629⟩,⟨(R u113 Z2521 113),(R Z7098 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3560,Z7812,Z3560,Z3560⟩⟩,⟨⟨(R u22 Z1110 22),(R Z4945 u84 84),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1856,(R Z6314 u94 94),Z1856,Z1856⟩,⟨(R u22 Z2743 22),Z7426,(R u22 Z2743 22),(R u22 Z2743 22)⟩,Z3797⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z4112 u124 124),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5289 u124 124),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6597 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7574,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4743 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1516 u94 94),Z5546,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2323 109),(R Z6839 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u120 Z3310 120),(R Z7700 u94 94),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z979,(R (R Z4863 u8 8) u72 72),Z979,Z979⟩,⟨Z1658,(R (R Z5867 u124 124) u127 127),Z1658,Z1658⟩,⟨(R u113 Z2553 113),(R Z7141 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3635⟩,⟨⟨Z1165,Z5004,Z1165,Z1165⟩,⟨Z1887,Z6348,Z1887,Z1887⟩,⟨(R Z2809 u56 56),(R Z7454 u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3863,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1173,(R Z5018 u124 124),Z1173,Z1173⟩,⟨(R u45 Z1898 45),(R Z6368 u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u120 Z2817 120),(R Z7459 u94 94),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u1 Z206 1),Z4232,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1365,Z5298,Z1365,Z1365⟩,⟨Z2178,Z6620,Z2178,Z2178⟩,⟨Z3065,Z7589,Z3065,Z3065⟩⟩,⟨⟨Z567,(R (R Z4749 u8 8) u72 72),Z567,Z567⟩,⟨(R u22 Z1534 22),(R Z5578 u124 124),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6846,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3322,(R Z7735 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4869 u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1674 u80 80) u94 94),Z5970,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2558 113),Z7162,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1190,(R Z5050 u127 127),Z1190,Z1190⟩,⟨(R Z1967 u6 6),Z6428,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u120 Z2879 120),Z7489,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z341,Z4476,Z341,Z341⟩,⟨Z1407,(R Z5352 u84 84),Z1407,Z1407⟩,⟨(R u107 Z2228 107),(R Z6739 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3150 109),Z7607,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z618,(R (R (R Z4787 u8 8) u72 72) u84 84),Z618,Z618⟩,⟨Z1588,(R Z5714 u124 124),Z1588,Z1588⟩,⟨Z2456,Z6867,Z2456,Z2456⟩,⟨Z3439,Z7765,Z3439,Z3439⟩⟩,⟨⟨Z1002,(R (R (R Z4888 u8 8) u72 72) u127 127),Z1002,Z1002⟩,⟨Z1778,Z6112,Z1778,Z1778⟩,⟨Z2626,(R Z7257 u94 94),Z2626,Z2626⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4016 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5232 u124 124),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2044,Z6476,Z2044,Z2044⟩,⟨(R u113 Z2921 113),Z7525,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4582,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1433,(R Z5382 u84 84),Z1433,Z1433⟩,⟨(R u43 Z2246 43),Z6794,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3195,Z7644,Z3195,Z3195⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4819 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1615,Z5763,Z1615,Z1615⟩,⟨(R u113 Z2510 113),Z7041,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3519,(R Z7788 u94 94),Z3519,Z3519⟩⟩,⟨⟨(R Z1091 u86 86),Z4929,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1833,Z6218,Z1833,Z1833⟩,⟨(R u113 Z2708 113),Z7413,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4044 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1337 90),Z5269,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2086,(R Z6576 u94 94),Z2086,Z2086⟩,⟨(R u90 Z2979 90),Z7556,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4708 u127 127),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1489,(R (R Z5417 u84 84) u127 127),Z1489,Z1489⟩,⟨(R u45 Z2300 45),Z6816,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3268,Z7672,Z3268,Z3268⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4850 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1635 16),(R Z5814 u124 124),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u49 Z2526 49),Z7111,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3585,Z7829,Z3585,Z3585⟩⟩,⟨⟨Z1151,Z4970,Z1151,Z1151⟩,⟨Z1870,Z6322,Z1870,Z1870⟩,⟨Z2768,Z7432,Z2768,Z2768⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1178,Z5024,Z1178,Z1178⟩,⟨(R u109 Z1924 109),Z6392,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2839 u127 127),Z7464,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4274 u84 84),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1383,Z5305,Z1383,Z1383⟩,⟨(R Z2202 u110 110),Z6650,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3073,Z7593,Z3073,Z3073⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4772 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1575,(R (R Z5585 u124 124) u127 127),Z1575,Z1575⟩,⟨(R u45 Z2334 45),(R Z6850 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3328,(R Z7739 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z990,(R (R Z4874 u8 8) u72 72),Z990,Z990⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5980,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2578 49),Z7190,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3984 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1194,(R Z5196 u84 84),Z1194,Z1194⟩,⟨(R u70 Z1979 70),Z6436,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u120 Z2883 120),Z7497,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z346,Z4508,Z346,Z346⟩,⟨Z1411,(R (R Z5362 u84 84) u127 127),Z1411,Z1411⟩,⟨(R u107 Z2233 107),Z6779,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3160,Z7617,Z3160,Z3160⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z4791 u8 8) u72 72) u84 84),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1592,(R Z5724 u127 127),Z1592,Z1592⟩,⟨(R (R Z2485 u80 80) u110 110),Z6871,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3488,(R Z7773 u94 94),Z3488,Z3488⟩⟩,⟨⟨Z1006,(R (R (R Z4893 u8 8) u72 72) u127 127),Z1006,Z1006⟩,⟨Z1782,Z6132,Z1782,Z1782⟩,⟨Z2648,Z7277,Z2648,Z2648⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4024 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1275 u26 26),Z5248,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2049,Z6492,Z2049,Z2049⟩,⟨Z2942,Z7530,Z2942,Z2942⟩⟩,⟨⟨Z474,Z4616,Z474,Z474⟩,⟨(R Z1439 u26 26),(R Z5388 u84 84),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u43 Z2250 43),Z6801,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7651,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z776,(R (R Z4824 u8 8) u72 72),Z776,Z776⟩,⟨(R Z1622 u127 127),(R Z5771 u124 124),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u113 Z2514 113),Z7070,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3540,(R Z7792 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u22 Z1097 22),Z4935,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1841,Z6300,Z1841,Z1841⟩,⟨(R u113 Z2718 113),Z7418,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3767⟩⟩,⟨⟨⟨Z156,Z4068,Z156,Z156⟩,⟨(R u90 Z1347 90),(R Z5276 u127 127),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2097 u72 72),(R Z6585 u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u90 Z2992 90),Z7562,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4734 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1506,Z5530,Z1506,Z1506⟩,⟨(R u45 Z2309 45),Z6821,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3276,Z7678,Z3276,Z3276⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R (R Z4856 u8 8) u72 72) u124 124),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u16 Z1641 16),(R Z5844 u124 124),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2530 49),(R Z7128 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3613,Z7842,Z3613,Z3613⟩⟩,⟨⟨Z1158,Z4993,Z1158,Z1158⟩,⟨Z1880,Z6332,Z1880,Z1880⟩,⟨Z2777,Z7445,Z2777,Z2777⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1182,(R Z5033 u124 124),Z1182,Z1182⟩,⟨Z1939,Z6410,Z1939,Z1939⟩,⟨(R u120 Z2871 120),Z7475,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4292 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1391,(R Z5329 u84 84),Z1391,Z1391⟩,⟨(R Z2206 u110 110),Z6688,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3105,(R Z7597 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z605,(R (R Z4776 u8 8) u72 72),Z605,Z605⟩,⟨Z1580,(R Z5662 u127 127),Z1580,Z1580⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6854 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3357,Z7747,Z3357,Z3357⟩⟩,⟨⟨Z994,(R (R Z4878 u8 8) u72 72),Z994,Z994⟩,⟨Z1742,(R Z5993 u94 94),Z1742,Z1742⟩,⟨(R u113 Z2602 113),Z7215,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3996 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1198,(R Z5203 u84 84),Z1198,Z1198⟩,⟨(R Z1990 u110 110),Z6446,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u120 Z2887 120),(R Z7503 u94 94),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z350 u72 72),(R Z4550 u127 127),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1419,(R Z5373 u84 84),Z1419,Z1419⟩,⟨(R u107 Z2237 107),(R Z6784 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3176,Z7624,Z3176,Z3176⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R (R Z4796 u8 8) u72 72) u84 84) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1600,(R Z5746 u127 127),Z1600,Z1600⟩,⟨(R u49 Z2495 49),Z6875,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3495,(R Z7777 u94 94),Z3495,Z3495⟩⟩,⟨⟨Z1042,(R (R (R Z4901 u8 8) u72 72) u124 124),Z1042,Z1042⟩,⟨(R u43 Z1793 43),Z6148,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u120 Z2660 120),(R Z7402 u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4028 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1281 90),Z5258,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2060,(R Z6536 u94 94),Z2060,Z2060⟩,⟨Z2952,(R Z7534 u94 94),Z2952,Z2952⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4676,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1451 90),(R (R Z5402 u84 84) u127 127),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2270 107),Z6806,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3232,(R Z7655 u94 94),Z3232,Z3232⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4840 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1626,Z5781,Z1626,Z1626⟩,⟨(R u113 Z2518 113),Z7091,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3555,Z7804,Z3555,Z3555⟩⟩,⟨⟨(R u22 Z1104 22),(R Z4941 u84 84),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1850,Z6310,Z1850,Z1850⟩,⟨(R u113 Z2726 113),Z7423,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3793⟩⟩,⟨⟨⟨Z165,Z4100,Z165,Z165⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5282 u124 124),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6592 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3018 43),Z7570,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4740 u8 8) u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1513 u94 94),(R Z5539 u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2320 109),Z6828,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u120 Z3304 120),Z7686,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z959,(R (R Z4860 u8 8) u72 72),Z959,Z959⟩,⟨(R u16 Z1645 16),(R Z5854 u124 124),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2550 113),(R Z7138 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3620,Z7852,Z3620,Z3620⟩⟩,⟨⟨Z1162,(R Z4999 u124 124),Z1162,Z1162⟩,⟨Z1884,Z6340,Z1884,Z1884⟩,⟨Z2802,Z7450,Z2802,Z2802⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1186,(R Z5044 u124 124),Z1186,Z1186⟩,⟨Z1949,Z6418,Z1949,Z1949⟩,⟨(R u120 Z2875 120),Z7482,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z300,(R Z4308 u84 84),Z300,Z300⟩,⟨Z1395,(R Z5335 u84 84),Z1395,Z1395⟩,⟨(R u43 Z2222 43),Z6698,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3121 45),(R Z7601 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R Z4781 u8 8) u72 72) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1584,(R Z5697 u127 127),Z1584,Z1584⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6862,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3417,Z7759,Z3417,Z3417⟩⟩,⟨⟨Z998,(R (R Z4883 u8 8) u72 72),Z998,Z998⟩,⟨Z1768,Z6016,Z1768,Z1768⟩,⟨(R u113 Z2612 113),(R Z7229 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4009 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1202 22),Z5225,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2017,(R Z6460 u94 94),Z2017,Z2017⟩,⟨(R u120 Z2891 120),Z7508,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4568,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1423,(R Z5377 u84 84),Z1423,Z1423⟩,⟨Z2242,Z6788,Z2242,Z2242⟩,⟨Z3182,Z7629,Z3182,Z3182⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R Z4815 u8 8) u72 72),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1606,Z5756,Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z6879,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3501,(R Z7783 u94 94),Z3501,Z3501⟩⟩,⟨⟨Z1082,Z4925,Z1082,Z1082⟩,⟨(R u107 Z1819 107),Z6160,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2682 49),Z7407,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4032 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1293,Z5263,Z1293,Z1293⟩,⟨(R u120 Z2078 120),Z6560,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R Z2970 u26 26),(R Z7538 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4700 u124 124),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1468,(R Z5410 u84 84),Z1468,Z1468⟩,⟨(R u107 Z2277 107),Z6811,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3237,(R Z7659 u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4846 u8 8) u72 72) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u16 Z1631 16),(R Z5788 u127 127),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2522,Z7100,Z2522,Z2522⟩,⟨Z3561,Z7813,Z3561,Z3561⟩⟩,⟨⟨(R u22 Z1113 22),(R Z4946 u84 84),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1858,(R Z6315 u94 94),Z1858,Z1858⟩,⟨(R u22 Z2754 22),Z7428,(R u22 Z2754 22),(R u22 Z2754 22)⟩,Z3799⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4116,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5290,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2155,(R Z6598 u94 94),Z2155,Z2155⟩,⟨Z3053,Z7575,Z3053,Z3053⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4744 u8 8) u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1517 u94 94),(R Z5548 u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2324 109),Z6840,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7704 u94 94),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z980,(R (R (R Z4865 u8 8) u72 72) u124 124),Z980,Z980⟩,⟨Z1660,(R Z5868 u127 127),Z1660,Z1660⟩,⟨(R u113 Z2554 113),(R Z7142 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3637⟩,⟨⟨Z1166,Z5006,Z1166,Z1166⟩,⟨Z1888,Z6350,Z1888,Z1888⟩,⟨(R Z2810 u56 56),(R Z7455 u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3864,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1175,Z5019,Z1175,Z1175⟩,⟨(R u45 Z1899 45),Z6372,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u120 Z2819 120),(R Z7460 u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4246,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1371,(R Z5300 u124 124),Z1371,Z1371⟩,⟨Z2179,Z6626,Z2179,Z2179⟩,⟨Z3067,Z7590,Z3067,Z3067⟩⟩,⟨⟨(R u16 Z571 16),(R (R (R Z4750 u8 8) u72 72) u127 127),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1572,Z5579,Z1572,Z1572⟩,⟨(R u45 Z2330 45),Z6847,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3325,(R Z7736 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4870 u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1675 u80 80) u94 94),Z5972,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2574,Z7167,Z2574,Z2574⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3974 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1191,(R Z5054 u124 124),Z1191,Z1191⟩,⟨(R Z1969 u6 6),Z6430,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u120 Z2880 120),Z7491,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z343,Z4484,Z343,Z343⟩,⟨Z1408,(R Z5353 u84 84),Z1408,Z1408⟩,⟨(R u107 Z2229 107),Z6742,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3151 109),Z7608,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4788 u8 8) u72 72) u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1589,Z5715,Z1589,Z1589⟩,⟨(R Z2482 u110 110),Z6868,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3460,(R Z7769 u94 94),Z3460,Z3460⟩⟩,⟨⟨Z1003,(R (R Z4889 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1779,Z6116,Z1779,Z1779⟩,⟨Z2628,(R Z7260 u94 94),Z2628,Z2628⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4018 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u120 Z1236 120),Z5233,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2046,Z6478,Z2046,Z2046⟩,⟨(R u113 Z2924 113),Z7526,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z455,Z4584,Z455,Z455⟩,⟨(R Z1434 u26 26),(R Z5383 u84 84),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2247 43),Z6796,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3205 u110 110),Z7646,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4820 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1619,(R Z5765 u124 124),Z1619,Z1619⟩,⟨(R u113 Z2511 113),(R Z7044 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3521,(R Z7789 u94 94),Z3521,Z3521⟩⟩,⟨⟨(R Z1093 u86 86),Z4931,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1837,Z6230,Z1837,Z1837⟩,⟨(R u113 Z2712 113),(R Z7414 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3762⟩⟩,⟨⟨⟨Z139,(R (R (R Z4046 u8 8) u72 72) u127 127),Z139,Z139⟩,⟨(R u90 Z1341 90),Z5271,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u120 Z2087 120),(R Z6580 u94 94),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u90 Z2982 90),Z7557,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4724 u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1490,Z5521,Z1490,Z1490⟩,⟨(R u45 Z2306 45),Z6817,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3270,Z7673,Z3270,Z3270⟩⟩,⟨⟨Z883,(R (R Z4851 u8 8) u72 72),Z883,Z883⟩,⟨(R u16 Z1637 16),(R Z5816 u127 127),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2527 49),Z7114,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3591,Z7832,Z3591,Z3591⟩⟩,⟨⟨Z1152,Z4977,Z1152,Z1152⟩,⟨Z1875,Z6326,Z1875,Z1875⟩,⟨(R u120 Z2771 120),Z7433,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1179,(R Z5026 u124 124),Z1179,Z1179⟩,⟨(R u109 Z1925 109),Z6402,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2867 120),Z7467,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4278 u84 84),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1385,(R Z5306 u127 127),Z1385,Z1385⟩,⟨(R Z2203 u110 110),Z6660,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3075,Z7594,Z3075,Z3075⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4773 u8 8) u72 72),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1576,(R Z5586 u127 127),Z1576,Z1576⟩,⟨(R u45 Z2335 45),(R Z6851 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3339,(R Z7740 u94 94),Z3339,Z3339⟩⟩,⟨⟨Z991,(R (R (R Z4875 u8 8) u72 72) u127 127),Z991,Z991⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5981,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7193 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1195,(R Z5197 u84 84),Z1195,Z1195⟩,⟨(R u70 Z1982 70),Z6438,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u120 Z2884 120),Z7499,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4516,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1412,(R Z5364 u84 84),Z1412,Z1412⟩,⟨(R u107 Z2234 107),Z6780,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3169,Z7619,Z3169,Z3169⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R Z4792 u8 8) u72 72) u84 84),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1594,Z5738,Z1594,Z1594⟩,⟨(R Z2486 u80 80),Z6872,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3489,(R Z7774 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z1007,(R (R (R Z4895 u8 8) u72 72) u124 124),Z1007,Z1007⟩,⟨Z1784,(R Z6134 u94 94),Z1784,Z1784⟩,⟨(R Z2649 u56 56),Z7398,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4025 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1276 u26 26),Z5252,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2050,Z6518,Z2050,Z2050⟩,⟨Z2946,(R Z7531 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4620 u127 127),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1440 90),(R Z5392 u84 84),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2251 43),Z6802,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3210 u94 94) u110 110),(R Z7652 u94 94),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨(R u16 Z783 16),(R (R (R Z4825 u8 8) u72 72) u127 127),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1623 u127 127),Z5772,(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u113 Z2515 113),(R Z7073 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3545,(R Z7793 u94 94),Z3545,Z3545⟩⟩,⟨⟨(R u22 Z1099 22),(R Z4936 u127 127),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1843,Z6302,Z1843,Z1843⟩,⟨(R u113 Z2719 113),Z7419,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3769⟩⟩,⟨⟨⟨Z161,Z4076,Z161,Z161⟩,⟨(R u90 Z1348 90),Z5278,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2102,(R Z6586 u94 94),Z2102,Z2102⟩,⟨(R Z2993 u124 124),Z7563,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4735 u8 8) u72 72) u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1507,(R Z5531 u127 127),Z1507,Z1507⟩,⟨(R u45 Z2311 45),Z6823,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3277,Z7682,Z3277,Z3277⟩⟩,⟨⟨Z936,(R (R Z4857 u8 8) u72 72),Z936,Z936⟩,⟨(R u16 Z1642 16),(R Z5846 u127 127),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2531 49),Z7133,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3614,Z7844,Z3614,Z3614⟩⟩,⟨⟨Z1159,Z4994,Z1159,Z1159⟩,⟨Z1881,Z6334,Z1881,Z1881⟩,⟨(R Z2785 u86 86),Z7447,(R Z2785 u86 86),(R Z2785 u86 86)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1183,Z5034,Z1183,Z1183⟩,⟨Z1943,Z6412,Z1943,Z1943⟩,⟨(R u120 Z2872 120),Z7478,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z4294 u84 84),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1392,(R Z5330 u84 84),Z1392,Z1392⟩,⟨(R u43 Z2211 43),Z6692,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u45 Z3108 45),(R Z7598 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z611,(R (R Z4777 u8 8) u72 72),Z611,Z611⟩,⟨Z1581,(R Z5671 u127 127),Z1581,Z1581⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6855 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3359,Z7753,Z3359,Z3359⟩⟩,⟨⟨Z995,(R (R (R Z4880 u8 8) u72 72) u124 124),Z995,Z995⟩,⟨Z1754,(R Z5994 u94 94),Z1754,Z1754⟩,⟨(R u113 Z2603 113),(R Z7218 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4004 u8 8) u72 72),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1199,(R (R Z5207 u84 84) u127 127),Z1199,Z1199⟩,⟨Z1996,Z6448,Z1996,Z1996⟩,⟨(R u120 Z2888 120),Z7505,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R Z351 u72 72),(R Z4552 u127 127),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1420,(R Z5374 u84 84),Z1420,Z1420⟩,⟨(R u107 Z2239 107),Z6785,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3179,Z7625,Z3179,Z3179⟩⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4797 u8 8) u72 72) u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1601,(R Z5750 u124 124),Z1601,Z1601⟩,⟨(R u49 Z2496 49),Z6876,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3496,(R Z7778 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u22 Z1044 22),(R (R (R (R Z4902 u8 8) u72 72) u124 124) u127 127),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1807,Z6152,Z1807,Z1807⟩,⟨(R u120 Z2666 120),Z7403,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4029 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1283 90),Z5259,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R (R Z2073 u8 8) u56 56),Z6552,(R (R Z2073 u8 8) u56 56),(R (R Z2073 u8 8) u56 56)⟩,⟨Z2958,(R Z7535 u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u78 Z486 78),Z4688,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5403 u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u107 Z2272 107),Z6808,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3234,(R Z7656 u94 94),Z3234,Z3234⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4841 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1627,(R Z5782 u127 127),Z1627,Z1627⟩,⟨(R u113 Z2519 113),Z7095,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3557,Z7808,Z3557,Z3557⟩⟩,⟨⟨(R u22 Z1106 22),(R Z4942 u84 84),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1852,Z6312,Z1852,Z1852⟩,⟨Z2731,Z7424,Z2731,Z2731⟩,Z3794⟩⟩,⟨⟨⟨Z176,Z4102,Z176,Z176⟩,⟨(R (R u90 Z1355 90) u94 94),Z5283,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6594 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3041 107),Z7572,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4741 u8 8) u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1514 u94 94),Z5540,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2321 109),(R Z6830 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u120 Z3305 120),Z7687,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z960,(R (R Z4861 u8 8) u72 72),Z960,Z960⟩,⟨Z1647,(R Z5860 u124 124),Z1647,Z1647⟩,⟨(R u113 Z2551 113),(R Z7139 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3632⟩,⟨⟨Z1163,Z5002,Z1163,Z1163⟩,⟨Z1885,Z6344,Z1885,Z1885⟩,⟨Z2806,Z7452,Z2806,Z2806⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1187,(R Z5046 u127 127),Z1187,Z1187⟩,⟨Z1955,Z6420,Z1955,Z1955⟩,⟨(R u120 Z2876 120),Z7484,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z320,Z4384,Z320,Z320⟩,⟨Z1397,(R (R Z5337 u84 84) u124 124),Z1397,Z1397⟩,⟨(R u43 Z2225 43),Z6700,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3137 109),(R Z7602 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z615,(R (R Z4782 u8 8) u72 72),Z615,Z615⟩,⟨Z1585,(R Z5701 u127 127),Z1585,Z1585⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6863,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3418,Z7762,Z3418,Z3418⟩⟩,⟨⟨Z999,(R (R Z4884 u8 8) u72 72),Z999,Z999⟩,⟨Z1769,Z6020,Z1769,Z1769⟩,⟨(R u113 Z2614 113),Z7230,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4010 u8 8) u72 72),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u22 Z1203 22),Z5226,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2018,Z6464,Z2018,Z2018⟩,⟨(R u120 Z2892 120),Z7511,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4570,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1430,(R (R Z5379 u84 84) u124 124),Z1430,Z1430⟩,⟨(R u43 Z2243 43),Z6789,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3184,Z7630,Z3184,Z3184⟩⟩,⟨⟨Z724,(R (R Z4816 u8 8) u72 72),Z724,Z724⟩,⟨Z1609,(R Z5758 u124 124),Z1609,Z1609⟩,⟨(R u113 Z2507 113),Z6880,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3503,(R Z7784 u94 94),Z3503,Z3503⟩⟩,⟨⟨Z1083,Z4926,Z1083,Z1083⟩,⟨(R u107 Z1827 107),Z6168,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2688 49),Z7408,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4038 u8 8) u72 72) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1306,Z5266,Z1306,Z1306⟩,⟨Z2080,Z6568,Z2080,Z2080⟩,⟨(R Z2971 u26 26),Z7542,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u78 Z498 78),Z4701,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1469,(R (R Z5411 u84 84) u127 127),Z1469,Z1469⟩,⟨(R u45 Z2297 45),Z6812,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3264,Z7660,Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4847 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1632,Z5791,Z1632,Z1632⟩,⟨(R u49 Z2523 49),Z7103,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3572,Z7814,Z3572,Z3572⟩⟩,⟨⟨Z1148,(R (R Z4949 u84 84) u124 124),Z1148,Z1148⟩,⟨Z1859,(R Z6316 u94 94),Z1859,Z1859⟩,⟨(R Z2755 u56 56),Z7429,(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4120 u127 127),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1360,(R Z5291 u127 127),Z1360,Z1360⟩,⟨Z2175,(R Z6599 u94 94),Z2175,Z2175⟩,⟨Z3057,Z7576,Z3057,Z3057⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4745 u8 8) u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u22 Z1521 22),Z5549,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 Z2325 109),Z6842,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3317,Z7707,Z3317,Z3317⟩⟩,⟨⟨Z981,(R (R Z4866 u8 8) u72 72),Z981,Z981⟩,⟨Z1669,(R (R Z5872 u124 124) u127 127),Z1669,Z1669⟩,⟨(R u113 Z2555 113),(R Z7143 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3639⟩,⟨⟨Z1167,Z5007,Z1167,Z1167⟩,⟨Z1889,Z6356,Z1889,Z1889⟩,⟨(R Z2811 u56 56),(R Z7456 u94 94),(R Z2811 u56 56),(R Z2811 u56 56)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1176,(R Z5020 u127 127),Z1176,Z1176⟩,⟨(R u45 Z1904 45),Z6384,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u120 Z2820 120),Z7461,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4248,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1377,(R Z5302 u127 127),Z1377,Z1377⟩,⟨Z2195,Z6628,Z2195,Z2195⟩,⟨Z3069,Z7591,Z3069,Z3069⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R Z4768 u8 8) u72 72) u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1573,(R Z5580 u127 127),Z1573,Z1573⟩,⟨(R u45 Z2331 45),(R Z6848 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3326,(R Z7737 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4871 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1677 u80 80) u94 94),Z5976,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨Z2575,Z7169,Z2575,Z2575⟩,Z3654⟩⟩,⟨⟨⟨Z35,(R (R Z3976 u8 8) u72 72),Z35,Z35⟩,⟨Z1192,(R Z5056 u127 127),Z1192,Z1192⟩,⟨(R u70 Z1973 70),Z6432,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u120 Z2881 120),(R Z7492 u94 94),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z344,Z4494,Z344,Z344⟩,⟨Z1409,(R Z5357 u84 84),Z1409,Z1409⟩,⟨(R u107 Z2230 107),(R Z6755 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3153 u127 127),Z7610,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R Z4789 u8 8) u72 72) u84 84),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1590,(R Z5716 u127 127),Z1590,Z1590⟩,⟨(R (R Z2483 u80 80) u110 110),Z6869,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3463,(R Z7771 u94 94),Z3463,Z3463⟩⟩,⟨⟨Z1004,(R (R (R Z4891 u8 8) u72 72) u124 124),Z1004,Z1004⟩,⟨Z1780,Z6118,Z1780,Z1780⟩,⟨Z2636,(R Z7261 u94 94),Z2636,Z2636⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4020 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u86 86),(R Z5234 u127 127),(R (R (R Z1248 u72 72) u84 84) u86 86),(R (R (R Z1248 u72 72) u84 84) u86 86)⟩,⟨Z2047,Z6480,Z2047,Z2047⟩,⟨(R u113 Z2928 113),Z7527,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,(R Z4586 u127 127),Z459,Z459⟩,⟨(R Z1435 u26 26),(R Z5385 u84 84),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2248 43),(R Z6797 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3207 u94 94) u110 110),Z7647,(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4821 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1620 u127 127),(R Z5767 u127 127),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u113 Z2512 113),Z7068,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3522,(R Z7790 u94 94),Z3522,Z3522⟩⟩,⟨⟨Z1094,Z4932,Z1094,Z1094⟩,⟨Z1838,Z6296,Z1838,Z1838⟩,⟨(R u113 Z2713 113),Z7415,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3763⟩⟩,⟨⟨⟨Z141,(R (R (R Z4048 u8 8) u72 72) u127 127),Z141,Z141⟩,⟨(R u90 Z1342 90),(R Z5274 u124 124),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u120 Z2089 120),(R Z6582 u94 94),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u90 Z2990 90),Z7558,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4728 u124 124) u127 127),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1503,Z5522,Z1503,Z1503⟩,⟨(R u45 Z2307 45),Z6819,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3271,Z7674,Z3271,Z3271⟩⟩,⟨⟨(R u22 Z895 22),(R (R Z4853 u8 8) u72 72),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1638,(R Z5829 u124 124),Z1638,Z1638⟩,⟨(R u49 Z2528 49),Z7116,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3596,Z7836,Z3596,Z3596⟩⟩,⟨⟨Z1154,(R Z4978 u127 127),Z1154,Z1154⟩,⟨Z1878,Z6328,Z1878,Z1878⟩,⟨(R u120 Z2772 120),(R Z7435 u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1180,(R Z5028 u127 127),Z1180,Z1180⟩,⟨(R u109 Z1930 109),Z6404,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2868 120),Z7473,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4280 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1387,(R Z5310 u124 124),Z1387,Z1387⟩,⟨(R Z2204 u110 110),Z6674,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3076,Z7595,Z3076,Z3076⟩⟩,⟨⟨Z589,(R (R Z4774 u8 8) u72 72),Z589,Z589⟩,⟨Z1578,Z5653,Z1578,Z1578⟩,⟨(R u45 Z2337 45),(R Z6852 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3351,Z7742,Z3351,Z3351⟩⟩,⟨⟨Z992,(R (R Z4876 u8 8) u72 72),Z992,Z992⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5984,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2588 49),Z7201,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z3988 u8 8) u72 72) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1196,(R Z5198 u84 84),Z1196,Z1196⟩,⟨(R u70 Z1985 70),Z6440,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u120 Z2885 120),Z7500,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z348 u72 72),Z4520,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1413,(R Z5368 u84 84),Z1413,Z1413⟩,⟨(R u107 Z2235 107),Z6781,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3171,Z7622,Z3171,Z3171⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4793 u8 8) u72 72) u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1596,(R Z5744 u124 124),Z1596,Z1596⟩,⟨(R u49 Z2490 49),Z6873,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3491,(R Z7775 u94 94),Z3491,Z3491⟩⟩,⟨⟨Z1008,(R (R Z4896 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u43 Z1789 43),(R Z6136 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2650 u56 56),Z7399,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4026 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1278 u26 26),Z5253,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2051,Z6532,Z2051,Z2051⟩,⟨Z2947,(R Z7532 u94 94),Z2947,Z2947⟩⟩,⟨⟨(R Z483 u26 26),Z4644,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1442 90),(R (R Z5394 u84 84) u124 124),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2252 43),Z6803,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3216,(R Z7653 u94 94),Z3216,Z3216⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4838 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1624 u127 127),(R Z5773 u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u113 Z2516 113),Z7078,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3547,(R Z7795 u94 94),Z3547,Z3547⟩⟩,⟨⟨(R u22 Z1100 22),(R Z4938 u84 84),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1847,Z6304,Z1847,Z1847⟩,⟨(R u113 Z2720 113),Z7421,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3773⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4080,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u90 Z1349 90),Z5279,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6587 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3005 43),Z7568,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4737 u8 8) u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1509,Z5532,Z1509,Z1509⟩,⟨(R u45 Z2312 45),Z6824,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3280,Z7683,Z3280,Z3280⟩⟩,⟨⟨Z941,(R (R (R Z4858 u8 8) u72 72) u127 127),Z941,Z941⟩,⟨Z1643,(R Z5850 u124 124),Z1643,Z1643⟩,⟨(R u49 Z2532 49),Z7136,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3616,Z7845,Z3616,Z3616⟩⟩,⟨⟨Z1160,Z4996,Z1160,Z1160⟩,⟨Z1882,Z6336,Z1882,Z1882⟩,⟨Z2787,Z7448,Z2787,Z2787⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1184,Z5037,Z1184,Z1184⟩,⟨Z1944,(R Z6414 u94 94),Z1944,Z1944⟩,⟨(R u120 Z2873 120),Z7479,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z4302 u84 84) u124 124),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1393,(R Z5331 u84 84),Z1393,Z1393⟩,⟨(R u43 Z2212 43),Z6694,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3111 45),(R Z7599 u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4778 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1582,(R Z5679 u127 127),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6857,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3388,Z7755,Z3388,Z3388⟩⟩,⟨⟨Z996,(R (R Z4881 u8 8) u72 72),Z996,Z996⟩,⟨Z1755,(R Z5996 u94 94),Z1755,Z1755⟩,⟨(R u113 Z2604 113),Z7219,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4006 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1200,Z5223,Z1200,Z1200⟩,⟨Z2003,Z6456,Z2003,Z2003⟩,⟨(R u120 Z2889 120),Z7506,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z406,Z4556,Z406,Z406⟩,⟨Z1421,(R Z5375 u84 84),Z1421,Z1421⟩,⟨(R u107 Z2240 107),Z6786,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3180,Z7626,Z3180,Z3180⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R (R Z4798 u8 8) u72 72) u84 84) u127 127),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1603,(R Z5752 u127 127),Z1603,Z1603⟩,⟨(R u49 Z2499 49),Z6877,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3498,(R Z7781 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u22 Z1052 22),(R (R (R Z4903 u8 8) u72 72) u127 127),(R u22 Z1052 22),(R u22 Z1052 22)⟩,⟨(R u107 Z1815 107),Z6154,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7405,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4030 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1284 90),Z5260,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2076,Z6554,Z2076,Z2076⟩,⟨Z2960,(R Z7536 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4690 u127 127),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1466,(R (R Z5405 u84 84) u124 124),Z1466,Z1466⟩,⟨(R u107 Z2273 107),(R Z6809 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3235,(R Z7657 u94 94),Z3235,Z3235⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4843 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1628 16),(R Z5786 u124 124),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2520 113),Z7097,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3559,Z7811,Z3559,Z3559⟩⟩,⟨⟨(R u22 Z1108 22),(R Z4944 u84 84),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1853,(R Z6313 u94 94),Z1853,Z1853⟩,⟨Z2734,(R Z7425 u94 94),Z2734,Z2734⟩,Z3795⟩⟩,⟨⟨⟨Z182,Z4104,Z182,Z182⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5284 u127 127),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6596 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3045 107),Z7573,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4742 u8 8) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1515 u94 94),(R Z5541 u127 127),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2322 109),Z6833,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3306,(R Z7688 u94 94),Z3306,Z3306⟩⟩,⟨⟨Z962,(R (R Z4862 u8 8) u72 72),Z962,Z962⟩,⟨Z1656,(R Z5866 u124 124),Z1656,Z1656⟩,⟨(R u113 Z2552 113),(R Z7140 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3633⟩,⟨⟨Z1164,Z5003,Z1164,Z1164⟩,⟨Z1886,Z6346,Z1886,Z1886⟩,⟨Z2807,(R Z7453 u94 94),Z2807,Z2807⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1188,(R Z5048 u124 124),Z1188,Z1188⟩,⟨Z1964,Z6422,Z1964,Z1964⟩,⟨(R u120 Z2877 120),Z7485,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z321 u8 8),Z4402,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1399,(R Z5338 u84 84),Z1399,Z1399⟩,⟨(R u107 Z2226 107),Z6710,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3139 109),(R Z7603 u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R Z4783 u8 8) u72 72) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1586,(R Z5707 u127 127),Z1586,Z1586⟩,⟨Z2435,Z6864,Z2435,Z2435⟩,⟨Z3432,Z7763,Z3432,Z3432⟩⟩,⟨⟨Z1000,(R (R (R Z4886 u8 8) u72 72) u124 124),Z1000,Z1000⟩,⟨Z1772,Z6028,Z1772,Z1772⟩,⟨(R u113 Z2616 113),(R Z7248 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4011 u8 8) u72 72),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1206,Z5229,Z1206,Z1206⟩,⟨Z2032,Z6468,Z2032,Z2032⟩,⟨(R u49 Z2902 49),(R Z7513 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4572,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1431,(R Z5380 u84 84),Z1431,Z1431⟩,⟨(R u43 Z2244 43),Z6790,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3185,Z7632,Z3185,Z3185⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4817 u8 8) u72 72),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1610,Z5759,Z1610,Z1610⟩,⟨(R u113 Z2508 113),Z6883,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3505,(R Z7786 u94 94),Z3505,Z3505⟩⟩,⟨⟨(R Z1089 u86 86),Z4927,(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨(R u107 Z1828 107),Z6182,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2694 49),Z7410,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4040 u8 8) u72 72) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1335 90),(R Z5267 u127 127),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u120 Z2081 120),(R Z6572 u94 94),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R Z2972 u26 26),Z7545,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u90 Z499 90),Z4703,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1471,(R (R Z5415 u84 84) u124 124),Z1471,Z1471⟩,⟨(R u45 Z2298 45),Z6813,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3265,Z7663,Z3265,Z3265⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4848 u8 8) u72 72) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1633 16),(R Z5793 u124 124),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2524 49),Z7105,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3575,Z7825,Z3575,Z3575⟩⟩,⟨⟨Z1149,(R (R Z4951 u84 84) u127 127),Z1149,Z1149⟩,⟨Z1862,Z6318,Z1862,Z1862⟩,⟨(R u120 Z2762 120),Z7430,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3803⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R Z4190 u84 84),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1361,Z5293,Z1361,Z1361⟩,⟨Z2176,(R Z6600 u94 94),Z2176,Z2176⟩,⟨Z3061,Z7577,Z3061,Z3061⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4746 u8 8) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1523,(R Z5550 u127 127),Z1523,Z1523⟩,⟨(R u109 Z2326 109),Z6843,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3318,(R Z7733 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z982,(R (R (R Z4867 u8 8) u72 72) u127 127),Z982,Z982⟩,⟨(R (R Z1672 u80 80) u94 94),Z5903,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2556 113),(R Z7144 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3641⟩,⟨⟨Z1168,(R Z5011 u127 127),Z1168,Z1168⟩,⟨Z1890,Z6364,Z1890,Z1890⟩,⟨(R Z2812 u56 56),(R Z7457 u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28095 ok28095)
