import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s34861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473749) (lf 6789194542823244169252) (lf 57349)) (node (lf 1035920284480454790) (lf 7600815242275805528080) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729796874311) (lf 954855485617045544) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 15973736558) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 110512261111943) (lf 878288798419763216) (lf 936842186350624810) (lf 110512261111943)) (node (lf 59927477723179) (lf 1008885489422041104) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092566125265038) (lf 16107044910) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131957436268750) (lf 140753059438696) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 10035389090457605750792) (lf 900814494413422636) (lf 140749836877880) (lf 10035389090457605750792)) (node (lf 63225878470707) (lf 8264979098121896673304) (lf 63225878470707) (lf 63225878470707)) (node (lf 12618104419557378146326) (lf 13422755912) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 974903) (lf 1153049057083326472) (lf 974903) (lf 974903))) (node (node (lf 7969822186296669536392) (lf 102262634995770) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 855786745484361882) (lf 123155906297886) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 193520556769360) (lf 954873077803089992) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178789) (lf 11811651632) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3514795) (lf 1044925280483246116) (lf 1335443)) (node (lf 57727649128485) (lf 819734300642885648) (lf 57727649128485) (lf 57727649128485)) (node (lf 119311039013061) (lf 1008900880973807660) (lf 119311039013061) (lf 119311039013061)) (node (lf 1049465172316979368) (lf 950356289538883622) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1171595) (lf 79172890550288) (lf 8707908131370195288106) (lf 1171595)) (node (lf 61026184060971) (lf 756688305382555672) (lf 61026184060971) (lf 61026184060971)) (node (lf 62128917192781) (lf 105558217064494) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 114358336749576) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403111059) (lf 116559171977262) (lf 1153052358839484472) (lf 10403111059)) (node (lf 135802102669491) (lf 1008889885857775640) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 7379535399074901999670) (lf 1777753) (lf 1777753)) (node (lf 2056379) (lf 8781415869095107444750) (lf 2056379) (lf 2056379))) (node (node (lf 12550627467) (lf 113262784528460) (lf 12550627467) (lf 12550627467)) (node (lf 864796144299327646) (lf 7822320294045380313118) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1892547) (lf 131949449314380) (lf 1892547) (lf 1892547)) (node (lf 3178801) (lf 127555697705016) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 8781713118765142343716) (lf 13221666949)) (node (lf 128105521160359) (lf 123154966773776) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663051) (lf 8264961094718503436332) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 122608298623024) (lf 15772246187) (lf 15772246187))) (node (node (lf 17043571204107) (lf 1008895936929988632) (lf 882802288551755824) (lf 17043571204107)) (node (lf 26941189333009) (lf 774702706844860440) (lf 26941189333009) (lf 26941189333009)) (node (lf 132505178546321) (lf 116556286296110) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347121) (lf 6789149491433807593480) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2080579607) (lf 13422362659) (lf 140753326932028) (lf 2080579607)) (node (lf 9076653869361651826838) (lf 7379454321087469649950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564270233) (lf 8855301948771138011194) (lf 14564270233) (lf 14564270233)) (node (lf 210014909153390) (lf 96768029491236) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 303139) (lf 131952335061104) (lf 303139) (lf 303139)) (node (lf 140750441922744) (lf 927833887449923624) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564517) (lf 1044957718224109576) (lf 7852564517) (lf 7852564517)) (node (lf 3440961) (lf 15973466222) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 1153052357631524902) (lf 13356032135)) (node (lf 8560118009301034107016) (lf 900799095412162576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1695823) (lf 94566053675052) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152620) (lf 14966833212) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 113810124955783) (lf 954870333990141982) (lf 8707908134668730171440) (lf 113810124955783)) (node (lf 91882494582086001678942224) (lf 10201169944) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 102762974726248130400632852) (lf 116560715481146) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 882780298319200264) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759301653) (lf 1335416) (lf 1153049061109858372) (lf 31337759301653)) (node (lf 105565532897448) (lf 819741997224280094) (lf 105565532897448) (lf 105565532897448)) (node (lf 1728667) (lf 7600959383852160712768) (lf 1728667) (lf 1728667)) (node (lf 3457297) (lf 129753513033766) (lf 3457297) (lf 3457297))) (node (node (lf 8412490009117514285188) (lf 6346391609265000529936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276696404162) (lf 7379535391378320605224) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449927719) (lf 14966669354) (lf 7449927719) (lf 7449927719)) (node (lf 3457353) (lf 17181818990) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 8707655926492527198244) (lf 1106053)) (node (lf 26940786663461) (lf 756683910288834576) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 8265069178910537269288) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820840) (lf 1004393987374891044) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 110512261111941) (lf 107212047761424) (lf 140748897353770) (lf 110512261111941)) (node (lf 59927477723173) (lf 711652307095502872) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750412365) (lf 100060658843694) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946281) (lf 78074452492296) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14026940559) (lf 927836092177694764) (lf 1098982775032021048) (lf 14026940559)) (node (lf 837769598262853778) (lf 864774696439644184) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2023641) (lf 16107044940) (lf 2023641) (lf 2023641)) (node (lf 66528306077753) (lf 9529950222) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2080595987) (lf 927847087293972544) (lf 2080595987) (lf 2080595987)) (node (lf 1126002723126591642) (lf 819742001653530654) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140752589668568) (lf 8265069196502723313736) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309861) (lf 127555160834096) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 1062953976670814244) (lf 4630585349)) (node (lf 31339370061833) (lf 79169937850384) (lf 31339370061833) (lf 31339370061833)) (node (lf 119310502109321) (lf 105564659515436) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 1004417077253636134) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 878288798956634136) (lf 1153051258388316202) (lf 11476787339)) (node (lf 25841409253391) (lf 8855193843688383250456) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750363153) (lf 105561169854510) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363565) (lf 17180983304) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1220629) (lf 131952334995502) (lf 17181425724) (lf 1220629)) (node (lf 101717107859607) (lf 8265069170114444247064) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 837769594302578742) (lf 5973385241) (lf 5973385241)) (node (lf 17249034477) (lf 8781451897892126474254) (lf 17249034477) (lf 17249034477))) (node (node (lf 1288046537603203086) (lf 131954482479180) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1581121) (lf 1008893184392658974) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 1008919574282502222) (lf 1925283) (lf 1925283)) (node (lf 3326259) (lf 1556540) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4764803079) (lf 3408241) (lf 6494019617145101828134) (lf 4764803079)) (node (lf 128104984289445) (lf 819734302119346192) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893197963) (lf 7600896322462261133356) (lf 13893197963) (lf 13893197963)) (node (lf 62129722662989) (lf 1044951123838697520) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 43432789811215) (lf 89620399194136) (lf 1098975073886765104) (lf 43432789811215)) (node (lf 62125695688721) (lf 864774695634190360) (lf 62125695688721) (lf 62125695688721)) (node (lf 1080987069898670224) (lf 105565330604086) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132506789224625) (lf 765686707470549000) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10268893331) (lf 1335372) (lf 1071964476205285444) (lf 10268893331)) (node (lf 31339772715033) (lf 756691606870229022) (lf 31339772715033) (lf 31339772715033)) (node (lf 761883) (lf 900822188109135930) (lf 761883) (lf 761883)) (node (lf 141303419248833) (lf 114360215797796) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1351843) (lf 6346364587667236257808) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 102265856147496) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 1004393985898496014) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 17181474884) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13745036271621) (lf 3539321) (lf 7231916403891613597738) (lf 13745036271621)) (node (lf 129205167038635) (lf 8855337954478412857360) (lf 129205167038635) (lf 129205167038635)) (node (lf 12322785372643846045710) (lf 8855392013067104190508) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 62129856700463) (lf 17181696060) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 927828394321764490) (lf 89620801847326) (lf 9003074054247129382960) (lf 927828394321764490)) (node (lf 106114751766673) (lf 131951596797976) (lf 106114751766673) (lf 106114751766673)) (node (lf 134704470204565) (lf 109964048269376) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306045013) (lf 1071931485487333384) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10330573028832560988180) (lf 954870335600754742) (lf 1153049061915164752) (lf 10330573028832560988180)) (node (lf 1531963) (lf 86866519244830) (lf 1531963) (lf 1531963)) (node (lf 1126021966727823514) (lf 927847081589702720) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3375385) (lf 101166478721066) (lf 3375385) (lf 3375385))) (node (node (lf 30239724216359) (lf 7379409277394614468624) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 8855274917277769089064) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 14161477688) (lf 15638257863) (lf 15638257863)) (node (lf 3457357) (lf 747687702123823140) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 855785095276462116) (lf 1597573)) (node (lf 31339370061863) (lf 6862963493724590800912) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754527523827993837576) (lf 8855392010868080934952) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789404841) (lf 116009483075620) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 110512261243017) (lf 13087408144) (lf 140750240432170) (lf 110512261243017)) (node (lf 130303739125925) (lf 711652309108768792) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434569) (lf 100063611633710) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913457) (lf 91268592222216) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879456905) (lf 1080958479508570156) (lf 8707800052675719594040) (lf 11879456905)) (node (lf 8929061901273685835922) (lf 8855301930079440338968) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728663) (lf 131955220676686) (lf 1728663) (lf 1728663)) (node (lf 13872496543862660726840) (lf 129751902421006) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1302683) (lf 107215269593152) (lf 1302683) (lf 1302683)) (node (lf 173726931304492) (lf 7600896314765679738910) (lf 173726931304492) (lf 173726931304492)) (node (lf 106994141370981130044981282) (lf 8855392028460266979400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227943) (lf 17181311024) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122437) (lf 3309929) (lf 7674728330355460833316) (lf 1122437)) (node (lf 97318121824421) (lf 79172890640400) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035209) (lf 116559775957036) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 1004399485335765034) (lf 16040960235) (lf 16040960235))) (node (node (lf 11611021451) (lf 878296495538143256) (lf 7231952435987167510576) (lf 11611021451)) (node (lf 11142328842871013457934) (lf 6715389545532692463640) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 123709085573321) (lf 109959216431150) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192074417) (lf 6789140484234552836104) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117108257235091) (lf 12215148598) (lf 1044949469739221052) (lf 117108257235091)) (node (lf 135802505322675) (lf 8855392002071987912728) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901705) (lf 1008906378532192310) (lf 8120901705) (lf 8120901705)) (node (lf 17181917428) (lf 140747018305550) (lf 17181917428) (lf 17181917428))) (node (node (lf 1288046537603203086) (lf 1008922875703066708) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 175926223011888) (lf 954849990474891294) (lf 175926223011888) (lf 175926223011888)) (node (lf 7315726437) (lf 1080987063925211232) (lf 7315726437) (lf 7315726437)) (node (lf 3391803) (lf 15838576700) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 3506545) (lf 8560081975002093977638) (lf 9597689991)) (node (lf 101716705222793) (lf 7379535378184181071888) (lf 101716705222793) (lf 101716705222793)) (node (lf 59928551710789) (lf 900814488574951468) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429734148749316948012) (lf 1098994319367241776) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 43433863667727) (lf 10940039198) (lf 1044939578966605872) (lf 43433863667727)) (node (lf 35737416605713) (lf 954846689523777560) (lf 35737416605713) (lf 35737416605713)) (node (lf 1745107) (lf 116560447045686) (lf 1745107) (lf 1745107)) (node (lf 9445818464107209818288) (lf 8707628889501600137224) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10671546515) (lf 14228414548) (lf 1071984267414585448) (lf 10671546515)) (node (lf 66524816023593) (lf 6862963501421172195358) (lf 66524816023593) (lf 66524816023593)) (node (lf 614427) (lf 102262635069498) (lf 614427) (lf 614427)) (node (lf 3350935) (lf 17181212708) (lf 3350935) (lf 3350935))) (node (node (lf 10773096719422698307588) (lf 6862873421732043227152) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1613893) (lf 113260972589096) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 122608298344462) (lf 15906676901) (lf 15906676901)) (node (lf 3342661) (lf 134154378182736) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40134926082057) (lf 3359103) (lf 9002803834970951778346) (lf 40134926082057)) (node (lf 8633913990596238000266) (lf 1080943082922934288) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405666967755) (lf 12214255662) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449927727) (lf 140750642372676) (lf 7449927727) (lf 7449927727))) (node (node (lf 26939175854089) (lf 94568939110444) (lf 1062953977610338354) (lf 26939175854089)) (node (lf 132504104607913) (lf 819738700165857304) (lf 132504104607913) (lf 132504104607913)) (node (lf 1098995421161226388) (lf 123158187999296) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662549) (lf 1062953974791766024) (lf 16443662549) (lf 16443662549))) (node (node (lf 101715094462613) (lf 107214598504502) (lf 1153052362060709992) (lf 101715094462613)) (node (lf 67624059232299) (lf 86869472034846) (lf 67624059232299) (lf 67624059232299)) (node (lf 1843423) (lf 105561169952832) (lf 1843423) (lf 1843423)) (node (lf 3490073) (lf 114360618450986) (lf 3490073) (lf 3490073))) (node (node (lf 88859811120682653817520134) (lf 8855148803294062952464) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 8855301938875533361192) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 1556563) (lf 16040911015) (lf 16040911015)) (node (lf 3440975) (lf 6789167521225479897124) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 9002839860469435924516) (lf 1597575)) (node (lf 57728185999399) (lf 8264916043329066860560) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147973) (lf 11543101484) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 1044957720103157796) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7379454317793297612932) (lf 900827137522073616) (lf 1153029268155433002) (lf 7379454317793297612932)) (node (lf 15906218149) (lf 756688303369289752) (lf 15906218149) (lf 15906218149)) (node (lf 62127843434513) (lf 954865381221548078) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722499121) (lf 101164197019656) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1204243) (lf 1335342) (lf 9003056044246666379320) (lf 1204243)) (node (lf 11437512781245968597014) (lf 7822320290746845429784) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 2023623) (lf 14228062292) (lf 2023623) (lf 2023623)) (node (lf 1007723) (lf 8781397854696597929998) (lf 1007723) (lf 1007723))) (node (node (lf 10671579283) (lf 1080973874818842696) (lf 10671579283) (lf 10671579283)) (node (lf 106115691372703) (lf 837756400163045406) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876163) (lf 1008919572671742028) (lf 1876163) (lf 1876163)) (node (lf 3195179) (lf 17181327410) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1220741) (lf 3195245) (lf 8707800041680603316260) (lf 1220741)) (node (lf 101716705222823) (lf 109960827043856) (lf 101716705222823) (lf 101716705222823)) (node (lf 8560226109437932765320) (lf 6863008545114027376684) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846282987) (lf 140752455024682) (lf 16846282987) (lf 16846282987))) (node (node (lf 1417361) (lf 13087473688) (lf 8781478938181588418608) (lf 1417361)) (node (lf 35737416622125) (lf 7600833261072361553944) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085573265) (lf 1008919572671741998) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419347177) (lf 8560027915313891016712) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 117108257235077) (lf 12885426211) (lf 1062977062656868412) (lf 117108257235077)) (node (lf 7010591510958326464662) (lf 1080947481506611224) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368585) (lf 1008906380142968886) (lf 14564368585) (lf 14564368585)) (node (lf 210014909153390) (lf 17181081620) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 999903581552459926) (lf 116561319755860) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197744817) (lf 94569274638376) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852630117) (lf 1004393985495842824) (lf 7852630117) (lf 7852630117)) (node (lf 3326269) (lf 13154893892) (lf 3326269) (lf 3326269)))) (node (node (node (lf 10134610055) (lf 3342709) (lf 882796790993616934) (lf 10134610055)) (node (lf 8560118009301034123428) (lf 8264979093723850162192) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12249052440094493458500) (lf 900814491527741484) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16175177957) (lf 1062972119954849848) (lf 16175177957) (lf 16175177957))) (node (node (lf 87420906365063) (lf 878304192522305566) (lf 7674728336952530599984) (lf 87420906365063)) (node (lf 62126769446953) (lf 100065759117336) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 105565599039546) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 8560081958509419560968) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282159239) (lf 15033983072) (lf 140753864474740) (lf 12282159239)) (node (lf 106115288719513) (lf 8264916051025648255006) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056415) (lf 954865383637680186) (lf 2056415) (lf 2056415)) (node (lf 3293449) (lf 11140562982) (lf 3293449) (lf 3293449))) (node (node (lf 10773348923200854310916) (lf 8264825971336519286800) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681079912863791333380) (lf 11275272232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 122608298393620) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 134155988795496) (lf 3342663) (lf 3342663)))) (node (node (node (lf 92918464454791) (lf 3473791) (lf 8707691958588081111082) (lf 92918464454791)) (node (lf 33538393350187) (lf 8855364976076177129488) (lf 33538393350187) (lf 33538393350187)) (node (lf 131405532717199) (lf 622638) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192058063) (lf 140752455336016) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1225005488064806920) (lf 878301994438541356) (lf 104465953161272) (lf 1225005488064806920)) (node (lf 1080969475564863656) (lf 7084387477402337886232) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 679959) (lf 113263120072776) (lf 679959) (lf 679959)) (node (lf 991351) (lf 8707745983091911983112) (lf 991351) (lf 991351))) (node (node (lf 119309428007049) (lf 1008908582051905594) (lf 119309428007049) (lf 119309428007049)) (node (lf 11585104749883086422042) (lf 109961766567966) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401323098192) (lf 954868682172563520) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3440927) (lf 134151828045866) (lf 3440927) (lf 3440927))) (node (node (lf 127004935774343) (lf 6862945479326081286160) (lf 127004935774343) (lf 127004935774343)) (node (lf 15503843527) (lf 8265042157312772997160) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 14161674320) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 7674611236765148987428) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 792723698397610020) (lf 90117)) (node (lf 8486322021408760414342) (lf 7822176171160722800656) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 1008898681950797864) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 2097235) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 84122371432581) (lf 774698303698001936) (lf 1044928579018129450) (lf 84122371432581)) (node (lf 33538393350181) (lf 1080943083460100112) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092016033906830) (lf 983086) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131957436235982) (lf 1071986467847127148) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1225023082331250696) (lf 900827139401121836) (lf 1044939579503476792) (lf 1225023082331250696)) (node (lf 11289920815357025861650) (lf 8855274908481676066840) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1777875) (lf 13825065036) (lf 1777875) (lf 1777875)) (node (lf 16577880247) (lf 90169483231246) (lf 16577880247) (lf 16577880247))) (node (node (lf 972878684850667656) (lf 900825483422728227) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1126004372998078634) (lf 131951999451166) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 141302345441489) (lf 1008916274136842312) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195173) (lf 12752126000) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3539297) (lf 1071946878650122276) (lf 1597587)) (node (lf 31338833158153) (lf 837748699420803088) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035269) (lf 94566053429292) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992019110232232) (lf 1004399485067329574) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1269899) (lf 89619862323216) (lf 1153049059365027882) (lf 1269899)) (node (lf 26941189316623) (lf 7600815246673852039192) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750395921) (lf 927847081589604398) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488242360368) (lf 127552476479496) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013723795) (lf 116561319460910) (lf 114361960628284) (lf 12013723795)) (node (lf 105015777091751) (lf 1080947480969445400) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 7600896327959819272246) (lf 6510288981) (lf 6510288981)) (node (lf 16846315707) (lf 6789194530728616263694) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269909) (lf 116561319460940) (lf 1269909) (lf 1269909)) (node (lf 105565935583390) (lf 8265042151815214858270) (lf 105565935583390) (lf 105565935583390)) (node (lf 1892515) (lf 8855392031758801862734) (lf 1892515) (lf 1892515)) (node (lf 3211569) (lf 129754720993336) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 9003074047650059616292) (lf 13221798021)) (node (lf 128104447402121) (lf 131951059927056) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302231115) (lf 819749698234925100) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 950367285326413872) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 17043571204103) (lf 1008913529116033048) (lf 936845484885508144) (lf 17043571204103)) (node (lf 62125695688745) (lf 10200924184) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353681) (lf 123153356161070) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057660081) (lf 747672308961034248) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3691192343) (lf 13423108168) (lf 936856487383924804) (lf 3691192343)) (node (lf 1515577) (lf 7600815249972386922526) (lf 1515577) (lf 1515577)) (node (lf 761939) (lf 900822185156345914) (lf 761939) (lf 761939)) (node (lf 17248952545) (lf 101166076067876) (lf 17248952545) (lf 17248952545))) (node (node (lf 319523) (lf 131954482544752) (lf 319523) (lf 319523)) (node (lf 140750441922736) (lf 1008898681950552104) (lf 140750441922736) (lf 140750441922736)) (node (lf 6778560549) (lf 140751649439752) (lf 6778560549) (lf 6778560549)) (node (lf 3473729) (lf 2097342) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 6789194546121779052586) (lf 7305658333200028598407)) (node (lf 32438747504683) (lf 7600959357463881646096) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523106831) (lf 8265069181109560524844) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 122609505796156) (lf 1957999) (lf 1957999))) (node (node (lf 711647915559436422) (lf 1008895937332641822) (lf 8781695110963702595632) (lf 711647915559436422)) (node (lf 106114751766697) (lf 113259898847256) (lf 106114751766697) (lf 106114751766697)) (node (lf 134704738771141) (lf 123157785346106) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315699) (lf 936823494652952584) (lf 16846315699) (lf 16846315699))) (node (node (lf 31337759285257) (lf 983107) (lf 8707908152260916215888) (lf 31337759285257)) (node (lf 105565532897432) (lf 837756396002197534) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056395) (lf 7822320312737077985344) (lf 2056395) (lf 2056395)) (node (lf 3522833) (lf 130853024677926) (lf 3522833) (lf 3522833))) (node (node (lf 1026913085091496068) (lf 711647909048991760) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 954873085387358340) (lf 837761894768394280) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6912794663) (lf 11811840048) (lf 6912794663) (lf 6912794663)) (node (lf 3375437) (lf 17181868148) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 9002803831672416895012) (lf 1138821)) (node (lf 31338833174565) (lf 774698303832293392) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 8855364989270316662824) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807456308923179341512744) (lf 950356289404665892) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 92919001391241) (lf 9663963152) (lf 1044939578563952682) (lf 92919001391241)) (node (lf 11879686315) (lf 86871619387416) (lf 11879686315) (lf 11879686315)) (node (lf 62127843434573) (lf 927841584031383598) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946257) (lf 639585917903945736) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 97316511015049) (lf 927848737165393964) (lf 140750240546872) (lf 97316511015049)) (node (lf 1089973376620322978) (lf 7600923333064909127704) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1777815) (lf 983116) (lf 1777815) (lf 1777815)) (node (lf 13872496543863466164312) (lf 12751847438) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3959676955) (lf 954868685058244672) (lf 3959676955) (lf 3959676955)) (node (lf 35738222026797) (lf 7084387480700872769566) (lf 35738222026797) (lf 35738222026797)) (node (lf 140752589668560) (lf 8855365006862502707272) (lf 140752589668560) (lf 140752589668560)) (node (lf 3326245) (lf 129754184122416) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3342691) (lf 1071961175925571620) (lf 2483200005)) (node (lf 57728186064937) (lf 927820693310390288) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595131529) (lf 109962706092076) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 1044957720237375526) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 774702701744513048) (lf 1153052357899960362) (lf 13624270987)) (node (lf 61026049810471) (lf 756688308335345688) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843385361) (lf 109956263641134) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107217) (lf 6125057697579801018376) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1243006692703223812) (lf 131954482479150) (lf 936856480001851452) (lf 1243006692703223812)) (node (lf 135802102669479) (lf 8855364980474223640600) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288969) (lf 7822284278442500816950) (lf 6510288969) (lf 6510288969)) (node (lf 16846332141) (lf 8781478919489890746382) (lf 16846332141) (lf 16846332141))) (node (node (lf 157232243359766) (lf 13087211596) (lf 157232243359766) (lf 157232243359766)) (node (lf 35738222010417) (lf 1080950779504328734) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990851) (lf 1080977168320561230) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 13153894460) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617368583) (lf 3441009) (lf 765703200144965670) (lf 2617368583)) (node (lf 101716168319113) (lf 8264961079325340647440) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772246155) (lf 8264979109117012951084) (lf 15772246155) (lf 15772246155)) (node (lf 62129722466349) (lf 1044957720908464176) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43433863553039) (lf 107212585238552) (lf 140749300006960) (lf 43433863553039)) (node (lf 35737416605737) (lf 900803493190025240) (lf 35737416605737) (lf 35737416605737)) (node (lf 8855446076609906933904) (lf 109963377180726) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419117745) (lf 7231889363602151653384) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671562903) (lf 1597516) (lf 1044949475510779984) (lf 10671562903)) (node (lf 66524279136297) (lf 774706000413687838) (lf 66524279136297) (lf 66524279136297)) (node (lf 680011) (lf 927843783054819386) (lf 680011) (lf 680011)) (node (lf 141303352131776) (lf 127554355527716) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1368227) (lf 684626311284719632) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 105564391079976) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 1004396184921784334) (lf 15638241445) (lf 15638241445)) (node (lf 3195205) (lf 127557308317776) (lf 3195205) (lf 3195205)))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 8560081977201117233194) (lf 22541666230281)) (node (lf 837764100167843978) (lf 900799098364952592) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12322920481182758551566) (lf 954857687056285740) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449960527) (lf 127558315655272) (lf 7449960527) (lf 7449960527))) (node (node (lf 927828394321764486) (lf 107212987891742) (lf 1153051258790969392) (lf 927828394321764486)) (node (lf 132504104607917) (lf 10201530392) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098997070630109380) (lf 12885524544) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1675405039932162148) (lf 140746615652360) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 84628054252196339615170568) (lf 1008913531129298998) (lf 8781713142954398154832) (lf 84628054252196339615170568)) (node (lf 33539064487979) (lf 927828389891784734) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321749) (lf 954868679756578880) (lf 6510321749) (lf 6510321749)) (node (lf 3408153) (lf 11408998442) (lf 3408153) (lf 3408153))) (node (node (lf 56628540203047) (lf 711647911062257680) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302198343) (lf 837761897721184296) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 14966784056) (lf 15638257831) (lf 15638257831)) (node (lf 3490125) (lf 8560036937906308562980) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 7674674287159932289060) (lf 1138823)) (node (lf 26940786663433) (lf 7379472327789397770256) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485877768) (lf 8855446054063609479208) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108608430249) (lf 122608298524708) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 6198790635083801870468) (lf 878301992559493136) (lf 7674728333653995716650) (lf 6198790635083801870468)) (node (lf 15906218155) (lf 7600770210677578252312) (lf 15906218155) (lf 15906218155)) (node (lf 44535523123217) (lf 900822184887795758) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856716849) (lf 93467615510536) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940553) (lf 1080971124496269356) (lf 9002947957855609290808) (lf 14026940553)) (node (lf 1499191) (lf 864774699392434200) (lf 1499191) (lf 1499191)) (node (lf 1827015) (lf 13825409102) (lf 1827015) (lf 1827015)) (node (lf 13872496542763149099064) (lf 130851414065166) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1269907) (lf 109964249628744) (lf 1269907) (lf 1269907)) (node (lf 173727132655660) (lf 7822257243650597011486) (lf 173727132655660) (lf 173727132655660)) (node (lf 1892581) (lf 954873080219074632) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 12752142386) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 8560172045895129923620) (lf 10000343173)) (node (lf 101716168335525) (lf 100065222246416) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906121) (lf 123156845821996) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846266603) (lf 1004403883382341674) (lf 16846266603) (lf 16846266603))) (node (node (lf 1417355) (lf 89620398587928) (lf 7674674293757002055728) (lf 1417355)) (node (lf 11142328842871013425166) (lf 6862963498122637312024) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 132505178595529) (lf 123151745384494) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363537) (lf 738665109706276872) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14295408787) (lf 13087719478) (lf 1062963868517138492) (lf 14295408787)) (node (lf 135801968418983) (lf 954846691940007960) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973286937) (lf 100063611813942) (lf 5973286937) (lf 5973286937)) (node (lf 17181917420) (lf 1071961174449176590) (lf 17181917420) (lf 17181917420))) (node (node (lf 105014032031887) (lf 1008922877850550356) (lf 105014032031887) (lf 105014032031887)) (node (lf 175926222979120) (lf 8855446048566051340318) (lf 175926222979120) (lf 175926222979120)) (node (lf 7852597349) (lf 14161084424) (lf 7852597349) (lf 7852597349)) (node (lf 3195197) (lf 15972810812) (lf 3195197) (lf 3195197)))) (node (node (node (lf 10134560903) (lf 3195253) (lf 1153018272770555942) (lf 10134560903)) (node (lf 128105521225897) (lf 837748700628860944) (lf 128105521225897) (lf 128105521225897)) (node (lf 59928820162629) (lf 7600959372857044434988) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175177963) (lf 140752455073840) (lf 16175177963) (lf 16175177963))) (node (node (lf 81604190059559036492267526) (lf 13087522846) (lf 1062953977476120624) (lf 81604190059559036492267526)) (node (lf 62126769446957) (lf 1008889885857529880) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728707) (lf 123157516910646) (lf 1728707) (lf 1728707)) (node (lf 9445818464106941382832) (lf 1153014972222357512) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282159251) (lf 14228676692) (lf 1099005865178857576) (lf 12282159251)) (node (lf 66524816023577) (lf 7379472335485979164702) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007643) (lf 7822347331036307374138) (lf 1007643) (lf 1007643)) (node (lf 3482023) (lf 93469628776486) (lf 3482023) (lf 3482023))) (node (node (lf 10773348923201055662114) (lf 7084234350616960499728) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 46734412161093) (lf 116559507521576) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 1004417075643023374) (lf 16443547845) (lf 16443547845)) (node (lf 3162439) (lf 17181573200) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 1153018273038991402) (lf 79791760605864921497911300)) (node (lf 1053944578863022218) (lf 79172890886160) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912858300559) (lf 12482723886) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 140752455237700) (lf 7449731119) (lf 7449731119))) (node (node (lf 44531361898505) (lf 11544059948) (lf 140750240497714) (lf 44531361898505)) (node (lf 132503030800529) (lf 8264961083723387158552) (lf 132503030800529) (lf 132503030800529)) (node (lf 729159) (lf 131954281152576) (lf 729159) (lf 729159)) (node (lf 16443547861) (lf 1071961174046523400) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715094462601) (lf 878307492936286266) (lf 1153055660595642472) (lf 101715094462601)) (node (lf 32439015923739) (lf 100066161770526) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827023) (lf 7822347334334842257472) (lf 1827023) (lf 1827023)) (node (lf 3522841) (lf 127554758180906) (lf 3522841) (lf 3522841))) (node (node (lf 88859811120685952352403462) (lf 711647914015047696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893181639) (lf 900812289551695912) (lf 13893181639) (lf 13893181639)) (node (lf 16577781927) (lf 1728702) (lf 16577781927) (lf 16577781927)) (node (lf 3457359) (lf 765702100633337892) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 1153022670682914852) (lf 1204363)) (node (lf 57727112241161) (lf 8855211853688846254096) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 819749693805674540) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789159081) (lf 1062965521542905892) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7379454317793767399558) (lf 107212048007184) (lf 8560226092389193351210) (lf 7379454317793767399558)) (node (lf 1062946280693907620) (lf 92369177608216) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750395977) (lf 1008908577555300398) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129454063665) (lf 9127297032) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3422724115) (lf 1597486) (lf 1153049060304551992) (lf 3422724115)) (node (lf 105015777091763) (lf 8855337958876459368472) (lf 105015777091763) (lf 105015777091763)) (node (lf 1630359) (lf 131956428636256) (lf 1630359) (lf 1630359)) (node (lf 1007675) (lf 6494019603950962294798) (lf 1007675) (lf 1007675))) (node (node (lf 10671579275) (lf 109959216431139) (lf 10671579275) (lf 10671579275)) (node (lf 105015911309471) (lf 7822284265248361283614) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876131) (lf 1080977167783411788) (lf 1876131) (lf 1876131)) (node (lf 3244331) (lf 12752191544) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1351813) (lf 3244397) (lf 8707908128071660404772) (lf 1351813)) (node (lf 97318121824393) (lf 9664299024) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262138234951729288) (lf 7379517379178834346028) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 1004403883784994864) (lf 16040943819) (lf 16040943819))) (node (node (lf 1417349) (lf 878301993096364056) (lf 9002839867066505691184) (lf 1417349)) (node (lf 26941189365777) (lf 7822194189957278826520) (lf 26941189365777) (lf 26941189365777)) (node (lf 132505178595473) (lf 1080977167783411758) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057856721) (lf 8707601867903835865096) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14295408773) (lf 12886237248) (lf 140753058463804) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 756691601904173086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368537) (lf 7379562422871689527354) (lf 14564368537) (lf 14564368537)) (node (lf 25636585590) (lf 792714902304587796) (lf 25636585590) (lf 25636585590))) (node (node (lf 999903581552459918) (lf 1080987068958376032) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 141300197695665) (lf 774711502937882664) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693637) (lf 950356287525617672) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 13960200272) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 1044939578295517222) (lf 11208351879)) (node (lf 8560081976655523119240) (lf 837748703581650960) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12249124497688531386436) (lf 927836086473424940) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507057823917) (lf 1071979319209607224) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113809185431687) (lf 900809546275553310) (lf 8560226095687728234544) (lf 113809185431687)) (node (lf 62125695639569) (lf 102264782405656) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327135043605) (lf 109963645616186) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 1153018270757289992) (lf 7852679219) (lf 7852679219))) (node (node (lf 6715326495144419672198) (lf 16107462768) (lf 8707800059272789360708) (lf 6715326495144419672198)) (node (lf 101717107875993) (lf 8855211861385427648542) (lf 101717107875993) (lf 101717107875993)) (node (lf 1826971) (lf 1008908579166224442) (lf 1826971) (lf 1826971)) (node (lf 3293455) (lf 12752044070) (lf 3293455) (lf 3293455))) (node (node (lf 125905692598437) (lf 8855121781696298680336) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115941660810297348) (lf 6863008542915004121128) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 14161313828) (lf 7449944167) (lf 7449944167)) (node (lf 3375433) (lf 17181769832) (lf 3375433) (lf 3375433)))) (node (node (node (lf 110510650499207) (lf 3506559) (lf 1153022671085568042) (lf 110510650499207)) (node (lf 59926672416811) (lf 927820696129224720) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092566125297862) (lf 13825065006) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080995317913796814) (lf 1062977069569114216) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1225023080250851336) (lf 837764092583575587) (lf 936849882932019256) (lf 1225023080250851336)) (node (lf 1080961228892078224) (lf 7379535382582227583000) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 974919) (lf 116561655005256) (lf 974919) (lf 974919)) (node (lf 8121147447) (lf 1153029265873731592) (lf 8121147447) (lf 8121147447))) (node (node (lf 828746454143238280) (lf 1008913531397734458) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015911276715) (lf 10603823134) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401323098192) (lf 1008911877701107776) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3473695) (lf 17181261866) (lf 3473695) (lf 3473695))) (node (node (lf 127005875298439) (lf 7084306408210998558736) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893165191) (lf 8855337967672552390696) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642343) (lf 14966980688) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375445) (lf 8560054952304818077732) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 90119) (lf 3408215) (lf 855780697229885476) (lf 90119)) (node (lf 1035927981061849222) (lf 8264898028930557345808) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 1080956277062467624) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129453998121) (lf 2097363) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 92918464454789) (lf 774698305241579536) (lf 1071950177185005610) (lf 92918464454789)) (node (lf 59926672416805) (lf 6198817661073102192664) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 837769590141796398) (lf 1712209) (lf 1712209)) (node (lf 131407344877774) (lf 140753461166163) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 9731956873) (lf 94568939356204) (lf 1062953978012991544) (lf 9731956873)) (node (lf 102816619585683) (lf 837753101628162072) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827033) (lf 14227767372) (lf 1827033) (lf 1827033)) (node (lf 16577781943) (lf 93468018163726) (lf 16577781943) (lf 16577781943))) (node (node (lf 972878684850651272) (lf 900825483422752832) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1126004372998078618) (lf 10604183582) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153045214564909264) (lf 1080973869248512072) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227941) (lf 107763951239216) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 140748494700580) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 864770297587679248) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455598217) (lf 100067101294636) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992018976014504) (lf 1004403883113906214) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1400971) (lf 79172890812432) (lf 8781713122063677227050) (lf 1400971)) (node (lf 61026184060967) (lf 7822176175558769311768) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843418129) (lf 954868679756480558) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312604388730732592) (lf 129751499767816) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013756563) (lf 123156241842222) (lf 129755123646524) (lf 12013756563)) (node (lf 105015777091735) (lf 83570937397272) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385289) (lf 8264979114614571089974) (lf 5973385289) (lf 5973385289)) (node (lf 16846250171) (lf 792711603769704462) (lf 16846250171) (lf 16846250171))) (node (node (lf 1261716) (lf 123156241842252) (lf 1261716) (lf 1261716)) (node (lf 105565935550622) (lf 8855337962174994251806) (lf 105565935550622) (lf 105565935550622)) (node (lf 1990891) (lf 954876378753957966) (lf 1990891) (lf 1990891)) (node (lf 3162419) (lf 130854232637496) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1105927) (lf 3342703) (lf 1153051257985663012) (lf 1105927)) (node (lf 101716705222821) (lf 9664659472) (lf 101716705222821) (lf 101716705222821)) (node (lf 7181279307) (lf 7379535393577343860780) (lf 7181279307) (lf 7181279307)) (node (lf 1941613) (lf 1004410480854859824) (lf 1941613) (lf 1941613))) (node (node (lf 43431850270727) (lf 1080953530968047640) (lf 1044931877553012784) (lf 43431850270727)) (node (lf 35737416622097) (lf 819738698689396760) (lf 35737416622097) (lf 35737416622097)) (node (lf 1080987069898670280) (lf 131949449314350) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419314385) (lf 8560036922513145774088) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2080563219) (lf 13422362691) (lf 1044942878441013316) (lf 2080563219)) (node (lf 35737953558553) (lf 8264898036627138740254) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 7822320309438543102010) (lf 761931) (lf 761931)) (node (lf 17248952513) (lf 11006345252) (lf 17248952513) (lf 17248952513))) (node (node (lf 352291) (lf 5829855753602429288464) (lf 352291) (lf 352291)) (node (lf 140750441873584) (lf 1080956277062221864) (lf 140750441873584) (lf 140750441873584)) (node (lf 15906709733) (lf 140752454746120) (lf 15906709733) (lf 15906709733)) (node (lf 3506497) (lf 114362363281476) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 3473785) (lf 792726996932493354) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 7822320286348798918672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028331806735) (lf 8855364991469339918380) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584211023) (lf 129756532932668) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600770206283894702214) (lf 1008913529518686238) (lf 1153049059767681072) (lf 7600770206283894702214)) (node (lf 97318390276241) (lf 116558433779736) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311307415701) (lf 131953878499386) (lf 119311307415701) (lf 119311307415701)) (node (lf 9224480056519836713138) (lf 1044909887320457224) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330428896601853558792) (lf 1597560) (lf 8781695128555888640080) (lf 10330428896601853558792)) (node (lf 101717040758936) (lf 864777994169073694) (lf 101717040758936) (lf 101717040758936)) (node (lf 1663131) (lf 8855337980866691924032) (lf 1663131) (lf 1663131)) (node (lf 3178773) (lf 17181229094) (lf 3178773) (lf 3178773))) (node (node (lf 1026915284114751620) (lf 86871082516496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026930679425286276) (lf 7822257249148155150376) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040927463) (lf 14161412144) (lf 16040927463) (lf 16040927463)) (node (lf 3391821) (lf 6494001601647080685604) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 1153018272636338212) (lf 1204357)) (node (lf 22542605918217) (lf 94567664025616) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 927833890268758056) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751456828358694338600) (lf 1004399484933111844) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 110511187435657) (lf 10939924496) (lf 1062953977073467434) (lf 110511187435657)) (node (lf 130304007577771) (lf 7084261376612771282968) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535523155985) (lf 954863182198259758) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856946225) (lf 8559928836122088685576) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114908697059465) (lf 1008900885470511148) (lf 1153029269094957112) (lf 114908697059465)) (node (lf 1089971177395601554) (lf 7822284261949826400280) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728711) (lf 116562057658446) (lf 1728711) (lf 1728711)) (node (lf 13872496543863466033208) (lf 114358739402766) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3959644179) (lf 1008913531800387648) (lf 3959644179) (lf 3959644179)) (node (lf 173727132655674) (lf 7379535385880762466334) (lf 173727132655674) (lf 173727132655674)) (node (lf 1153045214564909264) (lf 927851482454802504) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162407) (lf 130853695766576) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 1098982773689843748) (lf 4630683653)) (node (lf 57727649128457) (lf 954842291477266448) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668971721) (lf 11543347244) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960491) (lf 1071979318001647654) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624500363) (lf 774708756306296856) (lf 6789203556619568693296) (lf 13624500363)) (node (lf 61026049810447) (lf 774702701878804504) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192721) (lf 927851479636181038) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107185) (lf 6272631650169745866760) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1243039678052057092) (lf 10939727918) (lf 1044942872669356092) (lf 1243039678052057092)) (node (lf 105015642841255) (lf 927825094175735832) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120967257) (lf 8855337975369133785142) (lf 8120967257) (lf 8120967257)) (node (lf 17248985325) (lf 104463134588942) (lf 17248985325) (lf 17248985325))) (node (node (lf 157232243359758) (lf 1008919579315667022) (lf 157232243359758) (lf 157232243359758)) (node (lf 1441187618913452080) (lf 86869472280606) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990819) (lf 1008922872817385556) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 13959299132) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764852231) (lf 3457393) (lf 6789194543922755797030) (lf 4764852231)) (node (lf 128105521160357) (lf 8855256889685120040976) (lf 128105521160357) (lf 128105521160357)) (node (lf 1053955576127045770) (lf 8855274919476792344620) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429734148749317144620) (lf 1062965522348212272) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 43432789794827) (lf 878294296917508126) (lf 882809992380973104) (lf 43432789794827)) (node (lf 26941055115281) (lf 83567984361496) (lf 26941055115281) (lf 26941055115281)) (node (lf 1080987069898621072) (lf 12214435894) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9445818464107210014896) (lf 7674611221371986198536) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10268893319) (lf 13825761358) (lf 140751448555600) (lf 10268893319)) (node (lf 66524279136281) (lf 94568603549726) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007699) (lf 1008908577555447866) (lf 1007699) (lf 1007699)) (node (lf 3252619) (lf 129753378816036) (lf 3252619) (lf 3252619))) (node (node (lf 1400995) (lf 83572547584016) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 109962437656616) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 1004399483456716814) (lf 16443613413) (lf 16443613413)) (node (lf 3227973) (lf 129756331606096) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40133852274697) (lf 3219847) (lf 8707655929791062081578) (lf 40133852274697)) (node (lf 1053944578930204834) (lf 927820693310636048) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12322920481182758518798) (lf 1008900882584829996) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7449960495) (lf 129757338910828) (lf 7449960495) (lf 7449960495))) (node (node (lf 927828394254614662) (lf 11275624488) (lf 1153052358302613552) (lf 927828394254614662)) (node (lf 132503030833297) (lf 7084369463003828371480) (lf 132503030833297) (lf 132503030833297)) (node (lf 972894631594852500) (lf 113262583201856) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1675403390463279188) (lf 936853185225162760) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10330573028832560988168) (lf 1080963977066709046) (lf 1153052360450097232) (lf 10330573028832560988168)) (node (lf 33539064487963) (lf 954849988058660894) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510321741) (lf 1008911876090331200) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 12752076842) (lf 3424537) (lf 3424537))) (node (node (lf 88859811120685952419553314) (lf 7600770206279531741200) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6912860231) (lf 7379562412976084877352) (lf 6912860231) (lf 6912860231)) (node (lf 16577847527) (lf 1728572) (lf 16577847527) (lf 16577847527)) (node (lf 3359055) (lf 1153012775078117412) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 8560118002699601379364) (lf 1204359)) (node (lf 57727649128487) (lf 774698305845559312) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485861384) (lf 1008898683561574440) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388489) (lf 950373881590972452) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7379382255801213173892) (lf 878304191582781456) (lf 8560172049193664806954) (lf 7379382255801213173892)) (node (lf 11879686309) (lf 8264852997332330070040) (lf 11879686309) (lf 11879686309)) (node (lf 62128917192783) (lf 102259682132014) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 96766150443016) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14027202705) (lf 94568939716652) (lf 1153035866164822072) (lf 14027202705)) (node (lf 31339772796967) (lf 900803493458673688) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023647) (lf 123159530176596) (lf 2023647) (lf 2023647)) (node (lf 2056315) (lf 17181032462) (lf 2056315) (lf 2056315))) (node (node (lf 1269899) (lf 927851487487967304) (lf 1269899) (lf 1269899)) (node (lf 106115691405495) (lf 8264979101420431556638) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925349) (lf 8855446071655795523656) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 114361155321906) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3457387) (lf 8707745998485074772004) (lf 11074084997)) (node (lf 92919941079177) (lf 102264245534736) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 131952938975276) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726091) (lf 1004417077522071594) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187973) (lf 107212584632344) (lf 8560118009296671146032) (lf 1187973)) (node (lf 1450033) (lf 7379472332187444281368) (lf 1450033) (lf 1450033)) (node (lf 114912858284177) (lf 8053686318) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419363505) (lf 855774098280972296) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268876933) (lf 12483584058) (lf 1071971067906097212) (lf 10268876933)) (node (lf 105015642742935) (lf 8855446045267516456984) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901657) (lf 8265069186607118663734) (lf 8120901657) (lf 8120901657)) (node (lf 16779215084) (lf 93468420816916) (lf 16779215084) (lf 16779215084))) (node (node (lf 105014031999119) (lf 1080980469741125716) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691389105) (lf 1008893186003435550) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258181) (lf 14966390792) (lf 7047258181) (lf 7047258181)) (node (lf 3244349) (lf 16375513148) (lf 3244349) (lf 3244349)))) (node (node (node (lf 11208302727) (lf 3228021) (lf 8560118003799113007142) (lf 11208302727)) (node (lf 128105521160329) (lf 7600896307069098344464) (lf 128105521160329) (lf 128105521160329)) (node (lf 59929625468997) (lf 8265042159511796252716) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057873069) (lf 116011228921912) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87420906365067) (lf 819744752982736926) (lf 1098982774495150128) (lf 87420906365067)) (node (lf 62125695672337) (lf 1080947480969199640) (lf 62125695672337) (lf 62125695672337)) (node (lf 1990867) (lf 131953610063926) (lf 1990867) (lf 1990867)) (node (lf 9445818463007429755056) (lf 6789194527430081380360) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10671546503) (lf 15033720928) (lf 140753059168360) (lf 10671546503)) (node (lf 66524279021593) (lf 774706002426953758) (lf 66524279021593) (lf 66524279021593)) (node (lf 12765696388744587329562) (lf 927843785873408058) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3514795) (lf 96768163708966) (lf 3514795) (lf 3514795))) (node (node (lf 88255274378863047984037892) (lf 7379382255796850196496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 123156577386536) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547813) (lf 1071979316391034894) (lf 16443547813) (lf 16443547813)) (node (lf 3211591) (lf 129757942218856) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605869319544422404) (lf 3408255) (lf 828755793951522858) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 7822347307946563190800) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 12885426222) (lf 114912858267791) (lf 114912858267791)) (node (lf 110620845065368920025317422) (lf 1071972723750453328) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 44533509398543) (lf 13087637548) (lf 1153035865762168882) (lf 44533509398543)) (node (lf 132504104607889) (lf 8855256894083166552088) (lf 132504104607889) (lf 132504104607889)) (node (lf 974937) (lf 12885884992) (lf 974937) (lf 974937)) (node (lf 134706416615636) (lf 7674728314962298044424) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 101715094446217) (lf 107214866579514) (lf 101715094446217) (lf 101715094446217)) (node (lf 67623924949035) (lf 102265185058846) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826975) (lf 927847084408291392) (lf 1826975) (lf 1826975)) (node (lf 3359007) (lf 129753781469226) (lf 3359007) (lf 3359007))) (node (node (lf 100616656707719) (lf 756683905322778640) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503794375) (lf 7600959370658021179432) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 1827006) (lf 15503777959) (lf 15503777959)) (node (lf 3490127) (lf 855777398694952996) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335435) (lf 3473761) (lf 104464610983972) (lf 1335435)) (node (lf 31339370061861) (lf 774698308798349328) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107132035271) (lf 837764092583591980) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080992019110461640) (lf 140752454975524) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7379454317793767399556) (lf 1008913528579162128) (lf 8707800044979138199594) (lf 7379454317793767399556)) (node (lf 26941189349415) (lf 6862945483724127797272) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843418185) (lf 1080966172666970158) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992464) (lf 12751798280) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10134659219) (lf 105564055535662) (lf 8781713129760258621496) (lf 10134659219)) (node (lf 101717107957927) (lf 900803496411463704) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023575) (lf 15033368672) (lf 2023575) (lf 2023575)) (node (lf 2056435) (lf 765690006005432334) (lf 2056435) (lf 2056435))) (node (node (lf 12550660251) (lf 109959216431171) (lf 12550660251) (lf 12550660251)) (node (lf 864796144299327646) (lf 8265006123018195828766) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925351) (lf 1080987063388209228) (lf 1925351) (lf 1925351)) (node (lf 3457327) (lf 107764488110136) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1613957) (lf 3260781) (lf 8781695104366632828964) (lf 1613957)) (node (lf 128104984289447) (lf 113259361976336) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769480) (lf 819749695282135084) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 116010288382000) (lf 16040943787) (lf 16040943787))) (node (node (lf 94567664795780) (lf 900827138058944536) (lf 1153022671488221232) (lf 94567664795780)) (node (lf 62125695688749) (lf 8264916047727113371672) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353737) (lf 113257751363630) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856689) (lf 1153011673687425032) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 954846693886673028) (lf 12885450816) (lf 1071986461069115452) (lf 954846693886673028)) (node (lf 9076653869361651925142) (lf 92369580261406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272265) (lf 864793388137316410) (lf 15101272265) (lf 15101272265)) (node (lf 25636585582) (lf 91270471270436) (lf 25636585582) (lf 25636585582))) (node (node (lf 999903581552427150) (lf 123156242038880) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115624272048) (lf 11274666024) (lf 106115624272048) (lf 106115624272048)) (node (lf 7315693605) (lf 1004399483054063624) (lf 7315693605) (lf 7315693605)) (node (lf 3375425) (lf 15570813032) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 3375481) (lf 8560226090190170095654) (lf 13355835527)) (node (lf 8560118005452542083208) (lf 8855301925681393827856) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12249124504285802504266) (lf 1008900880974053420) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16175177901) (lf 140751649833016) (lf 16175177901) (lf 16175177901))) (node (node (lf 113810124972175) (lf 900827138461597726) (lf 8707800048277673082928) (lf 113810124972175)) (node (lf 62126769446929) (lf 105563317338136) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762974726248130400632900) (lf 12482871354) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 8560117987306438590472) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 16107724912) (lf 1153035866970128452) (lf 1253401)) (node (lf 106115288604825) (lf 774706005379743774) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728715) (lf 1080966173204283450) (lf 1728715) (lf 1728715)) (node (lf 3375377) (lf 114360350015526) (lf 3375377) (lf 3375377))) (node (node (lf 774711505958748292) (lf 684626316250775568) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 125908377215173) (lf 7379517376979811090472) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274567) (lf 14966620196) (lf 7047274567) (lf 7047274567)) (node (lf 3408201) (lf 130857722298476) (lf 3408201) (lf 3408201)))) (node (node (node (lf 92919001325703) (lf 3539327) (lf 104465013637162) (lf 92919001325703)) (node (lf 33538124898341) (lf 8855391997673941401616) (lf 33538124898341) (lf 33538124898341)) (node (lf 8191291231262545068174) (lf 14227767342) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131957436268774) (lf 1071984268823871592) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10035389090457605750792) (lf 837764099630121004) (lf 1062950674377441336) (lf 10035389090457605750792)) (node (lf 1080969475564863632) (lf 7600896311467144855576) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 581655) (lf 123158724870216) (lf 581655) (lf 581655)) (node (lf 974963) (lf 8707800026287440527368) (lf 974963) (lf 974963))) (node (node (lf 972861642219094152) (lf 102262634922019) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911211163) (lf 113260301500446) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556802136) (lf 1080969471739166784) (lf 193520556802136) (lf 193520556802136)) (node (lf 3490079) (lf 97868346441776) (lf 3490079) (lf 3490079))) (node (node (lf 819747502366670982) (lf 7379454313390888255504) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15503777927) (lf 900812292504485928) (lf 15503777927) (lf 15503777927)) (node (lf 66527500754985) (lf 15839420524) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391829) (lf 9002776810074652622884) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 8560081973902582349860) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 8855193839290336739344) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 92367030419496) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500509225) (lf 2097375) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110511187370117) (lf 89619861717008) (lf 1098971775351881770) (lf 110511187370117)) (node (lf 59927477755949) (lf 6346391613663047041048) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535523156041) (lf 900819985864507438) (lf 44535523156041) (lf 44535523156041)) (node (lf 1974385) (lf 140753462091886) (lf 1974385) (lf 1974385))) (node (node (lf 11879456911) (lf 107213927055404) (lf 1071961177267748920) (lf 11879456911)) (node (lf 133603213631667) (lf 7379562404179991855128) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777863) (lf 15033172044) (lf 1777863) (lf 1777863)) (node (lf 135805928259766) (lf 96766553096206) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1269787) (lf 107215269232704) (lf 1269787) (lf 1269787)) (node (lf 1126004372998013082) (lf 8264961087021922041886) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709958062288) (lf 109959216463944) (lf 123709958062288) (lf 123709958062288)) (node (lf 3260709) (lf 114361021104176) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483101701) (lf 3195235) (lf 1044939578161299492) (lf 2483101701)) (node (lf 57727112224777) (lf 900799095143514128) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 102266124582956) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 122608298541094) (lf 1925227) (lf 1925227))) (node (node (lf 1663115) (lf 107212048367632) (lf 9003074050948594499626) (lf 1663115)) (node (lf 61026184060943) (lf 8264898033328603856920) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192777) (lf 1080969471201902638) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 134149546344456) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 123158389325870) (lf 134153170223164) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 7822347312344609701912) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901717) (lf 8855274924974350483510) (lf 8120901717) (lf 8120901717)) (node (lf 17249034485) (lf 8781442890692871716878) (lf 17249034485) (lf 17249034485))) (node (node (lf 1302559) (lf 123158389325900) (lf 1302559) (lf 1302559)) (node (lf 105015844192414) (lf 900806794946347038) (lf 105015844192414) (lf 105015844192414)) (node (lf 1925315) (lf 8855446074954330406990) (lf 1925315) (lf 1925315)) (node (lf 3195187) (lf 17181376568) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 1153052357497307172) (lf 2617319431)) (node (lf 97318121808009) (lf 6863008529720864587792) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772278987) (lf 837764093791649836) (lf 15772278987) (lf 15772278987)) (node (lf 62129722712141) (lf 950373882396278832) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 25840603766799) (lf 1080971123154092056) (lf 1062946276330930224) (lf 25840603766799)) (node (lf 62126769446959) (lf 837753097467314200) (lf 62126769446959) (lf 62126769446959)) (node (lf 1080978823360086160) (lf 102266795671606) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419314353) (lf 6494019600652427411464) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3691241495) (lf 13423370312) (lf 1062957276950528068) (lf 3691241495)) (node (lf 66524816023607) (lf 8855193846986918133790) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007709) (lf 8855337977568157040698) (lf 1007709) (lf 1007709)) (node (lf 17248821441) (lf 12752027684) (lf 17248821441) (lf 17248821441))) (node (node (lf 417827) (lf 6198790635077291409424) (lf 417827) (lf 417827)) (node (lf 565315) (lf 100066832859176) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 14966439950) (lf 16443580645) (lf 16443580645)) (node (lf 3522881) (lf 130855037943876) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13745036271623) (lf 3506553) (lf 855780697632538666) (lf 13745036271623)) (node (lf 102815948431499) (lf 8265042144118633463824) (lf 102815948431499) (lf 102815948431499)) (node (lf 12322920481182758551622) (lf 927836089292013612) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584210991) (lf 17181597756) (lf 7584210991) (lf 7584210991))) (node (node (lf 927820697673220230) (lf 1080971123556745246) (lf 8781713125362212110384) (lf 927820697673220230)) (node (lf 132503030833321) (lf 123155503644696) (lf 132503030833321) (lf 132503030833321)) (node (lf 134704738771093) (lf 12483231802) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 1062924286098374664) (lf 2007157) (lf 2007157))) (node (node (lf 10330573011789929414664) (lf 107214598144054) (lf 9003056057440805912656) (lf 10330573011789929414664)) (node (lf 105565532782744) (lf 900806791724908574) (lf 105565532782744) (lf 105565532782744)) (node (lf 2056347) (lf 900825486644019264) (lf 2056347) (lf 2056347)) (node (lf 3195157) (lf 96768432144426) (lf 3195157) (lf 3195157))) (node (node (lf 1368103) (lf 6715326490739862650896) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 8264979106917989695528) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577798375) (lf 14966718512) (lf 16577798375) (lf 16577798375)) (node (lf 3440973) (lf 6789149506826970382372) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 828752495416639524) (lf 1335429)) (node (lf 57727112241189) (lf 6715389541134645952528) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 8265096200508301541416) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789404873) (lf 1004403882979688484) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 110512261177481) (lf 9664225296) (lf 1071961176328224810) (lf 110512261177481)) (node (lf 11611234469) (lf 7379409281792660979736) (lf 11611234469) (lf 11611234469)) (node (lf 53331750412361) (lf 1008906378532012078) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913489) (lf 90169080578056) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114910844559503) (lf 1008913530458210348) (lf 8560226100085774745656) (lf 114910844559503)) (node (lf 1089973376418857106) (lf 8265006119719660945432) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2023635) (lf 123159127523406) (lf 2023635) (lf 2023635)) (node (lf 113643491687329514818043960) (lf 127552879132686) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3959644171) (lf 1080971125838446656) (lf 3959644171) (lf 3959644171)) (node (lf 1423172670715281452) (lf 837756397210255390) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 876647) (lf 8265096218100487585864) (lf 876647) (lf 876647)) (node (lf 3211559) (lf 134152230699056) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 140750240383012) (lf 4630814725)) (node (lf 57728185999369) (lf 1080943082922688528) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311039013001) (lf 113261241024556) (lf 119311039013001) (lf 119311039013001)) (node (lf 109412288176133265261412394) (lf 140752454991910) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1187979) (lf 774702703288090648) (lf 828759092486406192) (lf 1187979)) (node (lf 61026049777679) (lf 94568200896536) (lf 61026049777679) (lf 61026049777679)) (node (lf 101553901283135817486237712) (lf 1080973869248479278) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419363561) (lf 6493992579054663139336) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10268876947) (lf 13087211566) (lf 140750642249788) (lf 10268876947)) (node (lf 105015642841239) (lf 8265096191712208519192) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288921) (lf 900819989085880374) (lf 6510288921) (lf 6510288921)) (node (lf 140754267570412) (lf 882783596854083598) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 157232243326990) (lf 1080977171206242382) (lf 157232243326990) (lf 157232243326990)) (node (lf 175926223011896) (lf 927828392710619166) (lf 175926223011896) (lf 175926223011896)) (node (lf 8929278100447367282850) (lf 1080980466855444564) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506487) (lf 15570108476) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 792724797909237798) (lf 4765048839)) (node (lf 128104447385737) (lf 819734305072136208) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388921925) (lf 837764096744439852) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016382146554406048989228) (lf 1071979318672736304) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 43432789794823) (lf 107212987285534) (lf 936853187909517360) (lf 43432789794823)) (node (lf 62125695672361) (lf 927825091356901400) (lf 62125695672361) (lf 62125695672361)) (node (lf 696403) (lf 113261912113206) (lf 696403) (lf 696403)) (node (lf 8892402629997261095088) (lf 8560054936911655288840) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12282175639) (lf 13826023502) (lf 1062977068159828072) (lf 12282175639)) (node (lf 35737953443865) (lf 6715389548831227346974) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007691) (lf 1080966172667117626) (lf 1007691) (lf 1007691)) (node (lf 3293443) (lf 130852890460196) (lf 3293443) (lf 3293443))) (node (node (lf 1466531) (lf 6715299469142098378768) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 11274911784) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 1004403881503293454) (lf 15906676933) (lf 15906676933)) (node (lf 3293509) (lf 130855843250256) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 8781442906086034505770) (lf 40134926016521)) (node (lf 1053936882281627786) (lf 1008885487811264528) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12322920480632667160590) (lf 1080958476622889004) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449927759) (lf 130856850538606) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 1008913530189774888) (lf 8707691962986127622194) (lf 1187857)) (node (lf 106114751733905) (lf 7379517368183718068248) (lf 106114751733905) (lf 106114751733905)) (node (lf 1098997070630109332) (lf 116561118134336) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1675405039932047444) (lf 1044939576282251272) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 10330573028832560971784) (lf 1080971125167358006) (lf 8781713156148537688168) (lf 10330573028832560971784)) (node (lf 67624059232307) (lf 1008893184392413214) (lf 67624059232307) (lf 67624059232307)) (node (lf 6241820749) (lf 1080969471202000960) (lf 6241820749) (lf 6241820749)) (node (lf 3473689) (lf 107763548586026) (lf 3473689) (lf 3473689))) (node (node (lf 88859811084653856798556166) (lf 8264852992934283558928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302181895) (lf 7600923341861002149928) (lf 5302181895) (lf 5302181895)) (node (lf 16040911047) (lf 1826876) (lf 16040911047) (lf 16040911047)) (node (lf 3408207) (lf 6494019616045590200356) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 8707691955289546227748) (lf 1335431)) (node (lf 31338833174537) (lf 7600833256674315042832) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614661) (lf 1080956277599633448) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789388457) (lf 1004417077119418404) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7379454313395251101828) (lf 878307490117713936) (lf 8707746001783609655338) (lf 7379454313395251101828)) (node (lf 15906250925) (lf 711652312061558808) (lf 15906250925) (lf 15906250925)) (node (lf 53331750412305) (lf 927843783054671918) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695729) (lf 97865662087176) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 936845489248256136) (lf 107213927415852) (lf 8707908139066776682552) (lf 936845489248256136)) (node (lf 11437512781245968695318) (lf 7600959361861928157208) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1826967) (lf 131955623329876) (lf 1826967) (lf 1826967)) (node (lf 1007731) (lf 8560027918612425900046) (lf 1007731) (lf 1007731))) (node (node (lf 1532059) (lf 1008916280780783688) (lf 1532059) (lf 1532059)) (node (lf 106115691405471) (lf 8855274911780210950174) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990885) (lf 1080973869785677896) (lf 1990885) (lf 1990885)) (node (lf 3162411) (lf 127555295051826) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3178861) (lf 8560226089090658467876) (lf 13221568645)) (node (lf 128104447402149) (lf 105562780467216) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 11543707692) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726059) (lf 1071979318270083114) (lf 15906726059) (lf 15906726059))) (node (node (lf 11611021445) (lf 10939990040) (lf 8707691961886615994416) (lf 11611021445)) (node (lf 26941189365801) (lf 774702703892070424) (lf 26941189365801) (lf 26941189365801)) (node (lf 132506252353743) (lf 954876376337989678) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507191877809) (lf 7231862342004387381256) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295441557) (lf 13087752250) (lf 140751447654460) (lf 14295441557)) (node (lf 135802505322663) (lf 1008889887468552216) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 8855446061760190873654) (lf 15101272277) (lf 15101272277)) (node (lf 17181868268) (lf 9932603412) (lf 17181868268) (lf 17181868268))) (node (node (lf 999886538786652302) (lf 1080980471888609364) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 141300197744825) (lf 1080950780041494558) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258149) (lf 1004392885984198664) (lf 7047258149) (lf 7047258149)) (node (lf 3277117) (lf 2097212) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13355786375) (lf 3277173) (lf 104464745201702) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 7822257235954015617040) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100344827939109294114947140) (lf 8855337969871575646252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726061) (lf 1044957721445335096) (lf 15906726061) (lf 15906726061))) (node (node (lf 113809185431691) (lf 878301993499017246) (lf 140750240481328) (lf 113809185431691)) (node (lf 35737416572945) (lf 83570937151512) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728659) (lf 12214796342) (lf 1728659) (lf 1728659)) (node (lf 1990771) (lf 792708305234821128) (lf 1990771) (lf 1990771))) (node (node (lf 12282224791) (lf 15033172035) (lf 140753461821550) (lf 12282224791)) (node (lf 106115288719529) (lf 7600833264370896437278) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827019) (lf 8855392020763685584954) (lf 1827019) (lf 1827019)) (node (lf 3547567) (lf 101166210285606) (lf 3547567) (lf 3547567))) (node (node (lf 10773348921001831055364) (lf 684626313297985552) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 46734412128261) (lf 131952670539816) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369543845) (lf 140752454795278) (lf 15369543845) (lf 15369543845)) (node (lf 3293511) (lf 130857453863016) (lf 3293511) (lf 3293511)))) (node (node (node (lf 84122371432583) (lf 3441023) (lf 855785095679115306) (lf 84122371432583)) (node (lf 26941055131685) (lf 8265069165716397735952) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405666967695) (lf 13422362670) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192090831) (lf 1071979320820219984) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 44533509398537) (lf 819749701120606252) (lf 1153049059901898802) (lf 44533509398537)) (node (lf 864788446778294416) (lf 819738703118647320) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 729111) (lf 13422395464) (lf 729111) (lf 729111)) (node (lf 2023543) (lf 8560172030501967134728) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007061) (lf 954870335869190202) (lf 119309428007061) (lf 119309428007061)) (node (lf 11585104750433446215706) (lf 105563719991326) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1843297) (lf 8265096213702441074752) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 130853293113386) (lf 3408159) (lf 3408159))) (node (node (lf 127005875314855) (lf 92368640737296) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490512007) (lf 7822320299542938452008) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 14966882372) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539279) (lf 7231889378995314442276) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597579) (lf 3490145) (lf 936838887815741476) (lf 1597579)) (node (lf 26940786647049) (lf 9664053264) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 927836086473179180) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110461608) (lf 1004396186532397094) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 2885804043) (lf 1080971122617221136) (lf 1153035865225297962) (lf 2885804043)) (node (lf 26941189349391) (lf 7379454317788934766616) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388905489) (lf 102262634922030) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577312605488510992432) (lf 107761266884616) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013707411) (lf 107215269134382) (lf 1153051259327840312) (lf 12013707411)) (node (lf 101717107957911) (lf 927825091357147160) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002143725928598) (lf 16107110512) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2056427) (lf 855777397218557966) (lf 2056427) (lf 2056427))) (node (node (lf 12550627475) (lf 109964249989192) (lf 12550627475) (lf 12550627475)) (node (lf 105565935583414) (lf 864777997927317534) (lf 105565935583414) (lf 105565935583414)) (node (lf 1990887) (lf 123153356161100) (lf 1990887) (lf 1990887)) (node (lf 3522863) (lf 114361557975096) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11074183301) (lf 3309933) (lf 1153049058962374692) (lf 11074183301)) (node (lf 101716168335497) (lf 116557896908816) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443753096) (lf 7600878308063751618604) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846250155) (lf 116011228856368) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 107212584878104) (lf 104465416290352) (lf 1171471)) (node (lf 35737416622121) (lf 8855211858086892765208) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085524113) (lf 1080980466318344238) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419347153) (lf 6494001586253917896712) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1237015) (lf 13087801408) (lf 1099008059235991612) (lf 1237015)) (node (lf 9076626847213796245654) (lf 6862945487022662680606) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272217) (lf 7600923351756606799930) (lf 15101272217) (lf 15101272217)) (node (lf 25636552814) (lf 93469494558756) (lf 25636552814) (lf 25636552814))) (node (node (lf 8191210140077751713934) (lf 123158389522528) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231119024) (lf 900812289283047464) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852564549) (lf 1004403881100640264) (lf 7852564549) (lf 7852564549)) (node (lf 3408193) (lf 15839248492) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 3408249) (lf 1153049059096592422) (lf 11208417415)) (node (lf 8560118009301034123400) (lf 864770301345923088) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12249124504285802504260) (lf 1080958476085723180) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 15906676909) (lf 140752455139384) (lf 15906676909) (lf 15906676909))) (node (node (lf 113810124955787) (lf 107212987531294) (lf 8781587024572645507120) (lf 113810124955787)) (node (lf 91880723694654925561987088) (lf 109961363914776) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762089264516544363790356) (lf 113262180548666) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 1153022668803866632) (lf 16443662515) (lf 16443662515))) (node (node (lf 13745439023113) (lf 983075) (lf 8707908145663846449220) (lf 13745439023113)) (node (lf 864792845495894168) (lf 10603577374) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2056403) (lf 900825483691229248) (lf 2056403) (lf 2056403)) (node (lf 3440913) (lf 127554489745446) (lf 3440913) (lf 3440913))) (node (node (lf 1026915284316102818) (lf 6198817656675055681552) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 117111478853765) (lf 8264961092519480180776) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 14161362986) (lf 7047274535) (lf 7047274535)) (node (lf 3424585) (lf 17181802604) (lf 3424585) (lf 3424585)))) (node (node (node (lf 110511187370119) (lf 878285499884830736) (lf 882798990016872490) (lf 110511187370119)) (node (lf 59926403964965) (lf 8855446040869469945872) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297806) (lf 15033172014) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080995317913796814) (lf 140753058463827) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1225023082331250702) (lf 878304193461829676) (lf 1098979471933276216) (lf 1225023082331250702)) (node (lf 1080969475564830864) (lf 7822257240352062128152) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 974871) (lf 131954818023496) (lf 974871) (lf 974871)) (node (lf 974951) (lf 8707908112678497615880) (lf 974951) (lf 974951))) (node (node (lf 972878684850667668) (lf 102265521111098) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 138001528610987) (lf 116558836432926) (lf 138001528610987) (lf 138001528610987)) (node (lf 193520556802128) (lf 927851479636213832) (lf 193520556802128) (lf 193520556802128)) (node (lf 3522847) (lf 101166881374256) (lf 3522847) (lf 3522847))) (node (node (lf 1035927981128999074) (lf 756683907336044560) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1646665) (lf 927833887450169384) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 15839518828) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424597) (lf 1153014974101405732) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p34861 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x465e1cb9196a5c321cc4389292a55b1ef43e2887310421dd440f92ad03554b7e951928ea5bb208c0d5877f8f921dfa96dc5670e611eb643187aca5b305a496bc81b25ab218c3b652d38e421cc2945c7bd0f8a21cc4108775103e06ac937c5490af9216e945929290ab49bc43846eb8dd61ed442d8854a5a30b147c852cf82864b2a966c18b0af64a8e40b887302824a8a965c52f03164b2695a81aa8cff11dc33f52c7893615ea962c0dd08f94b0e26884eea583051c94052bf9f360eac7c152bd825205a295dc4d109d54ae6410881ea56f047c18452b5a35605a2959c141250102761fb851e8137026c004809ca5630d141d952af8cc61a8a956c4f70af94aae417860ca5530b1c1d952a78cce1cf2952c1830142014494352a38eea06aa950c5750732055c0dc529f8afa205c439877510e249da8f2c15523c9066e0cd80d5036d49e640f88210f891ff693c87fca53b205c94dc87310e14a6609481a4a52f205c8c75295826e0692949c7010e754a461cd8157232d4a3e297857ca51b1cec945c87110e61ef41d7528985ba3e0a943c135025e0092942c5710b114a0e1f9843ca503062c0d5527f882a49f63fe87dd90de1f723ffc8630ffd49ee267852309c247148c7527990de21d23b5c7fd10de1daa93bd1b9035549d60a5817e8efb20843be5273903e208443352718eea49be43987bca4db112c2b452078ae2481a0eac02f03a949ae29c84eca4d30d4c29a816ca4cf029490452658bea17cc28f52638c7a19f28e8c1cb0bea4742929c1cb06c20cac28f85f524a504962d285a9024a0c3a930c86724bf20843b847a58f4a1e0292ec5c50c3d034e04f80d2a4b7171433052378c6e02941498270a46717ac91b4785a4661e1292cc63704d9489e0e79226a4af18b4156809f04c9210e2f5823d24591ede42187b6a4ab027c1548264a4a701841005251839e1b7c186524f839e1b8c18647cf902a1f3a926c78d0f0107660e081d8a4970fd421e5249851602941355247851609c291ec689247920963448824a48b0fdc0125243878e136c1ed5241839e0054186523f838217040e9523d8c52193291dc5390a3d4746030820290b301048e847518ea2216291cc1a1033e009291bc05b04091e6e3cd874d240948d62d2867ca467216c3da51798c7e15a2429c85310da20ba41bc1c922f11e9643587a48ee705b43abc7570ee5209631485db1049078e0e481e2904b19342c8883710d620920f1c5cb03c548c62e8922f8392078a1f3c3cb07cd215e4218856a45b016c100522b8baa077e0e481dea45316443c7886d104d489e08f92108f1b21ac3c647918392010c2eb81e28e9b1d343c8482b8b221d4441552258c66488e31a8568a44318c433e47a18f1a21ac3d047998b5e00940fd85af004a1c140ac83408ecb21b43cc412d8eca04b290fc63704dd07960e4800b03c948760cb8384a43707240f252198796010c2eb83e4a42f07242e581de8f2f21ac3cb47a78f1e21b43d35215802a0fdc09e85410879484e29c84ee8f9b216c3e652118dbe0c3a907c24503bb07240ee520d8392010c2eb81e0907720ec42d8784a41716f401581d8a41318f413752078a6e161a902c1c500960aa40f752038eba4806439877481d714043bc8863100d03a6074801301d547fe18d8362a3f748048ff91fb093a121c53c5201a40247ec534848b14c548069008d85091a362a900c4a5093235fa8ffc4ab093e124c6cd51fd948a2bac0368d00a3f729b4538849114c147e602385df03dd2eee5dd860518b147de12f82570b9618728fac0ad0ad147ce2d786790cc147c6054863704e547be37c871123db0ecc5d2c86110c61f025a4c27906d630723aacb4916822e9c3018ba48ea7219443387530eaa1f843b8841309fa05aa8f5c86523d3213c3f051e78ae214f425f8586a3cb03648da4b49a3ca2d243008b46a3cb18143038bb68c4b1b14311c6250b26188a8f1c6cb05fd478616e82c515a9477e2b884d10a6e147a8eec21504123ae28dac191036d39162b991b4884f109c20c851e9c873914721851ea3b718fc13751d9a3b21a6c34c9116a3b342d434a90b6a3af18e433d51d58712474e39287230b5d46868d081bf087f066c0124439887e141c21c51d1879613a42e983e6a39f07242eb81e49527031c54946398c7618e42b451cd888e15a431c8482a39715040c04a939512032c54951c98326065401251c78a82060a8e2c819238721bc3fe51c1888611628dfc449090546f60e481cb04b91fd63aa87f4a37714f425883f3236646dc21e84470bca186c33e51b989fe1cea8dbc571096246d61f98480a3670fcc2b884b108f946c63908734a35f3afc76a82191db11a0e31e82728d031a0c2ce8680a35b14d40a08353035e05b48d5c77510e61da28d4c18b0e3606b48d3c73b234b1df4410887a870709ac1378185832e18fc320856882f70614285817a87030e0c2b38380a347176c3168674a34305440cc81bea33f171c30e519d8b3a164c8cdc0b90cc1466632b865f0b5d465e0ce81b8a32b024421d519392ca25842d751918a6a0d34386518f8a4615ac2be518d832206e28c5caeb19ea0d1466b5189828e06aa8c3c56d094611628c2c4ad230714bc2c051818ada128c8bfc52f0af145f605180a70ad145ee2d4859522f300fc0f25177823e0c328bac1c103a9) (ReplayFast.packedGroup 6 0x20d60e192549067084c8ee4829843647e2410c1c124150c0e0e3830283df070c0f741f3838607ca0f6c1c303d909960e2826487b30f1c1ec43db878e0f6a0e9c1c103a5138626784e089bb133c26e41d78382075a0e8c1c103a115564108554900b2084402480f90da203a3e5c86d0f951ece43687b28ecf21b43b3478390da1e0a413c86d107118be427862e8fd3213c3f44761909e1d82403c863100d20364318860901321bc40447e590de1f923ecc87310191eee3dd87d8902b1eec42248138f7620ca3e8c7bb0fa11f5e40a87d68eb720543ad4759902a1d621f8c86b07e1204643588408c5f20d4317459190521642407c8270b2115564098554901b203c2aa480990221552280c8090a01202e4068500900f201c2804805901614023e9c8050a010fc63e983f08faf1f5c1f847d58faa0fc23ecc7d907e14f0e37c93c18e36062c99453bf8bbe07c60e181f0a77b006c18741238dbe048c18f830ca77706440a581b8a3231bec8c853b98e864bda9c1c54127054ade0e792b6a4d7134493552f58ae24bd2919c1cb2465495e0e29256a45b072c9165267839a499a8f2c57523c946d62ba91b4a3e307348f85211839e48428edc1cd23b546fe2b991be8d07073434143e187960f82372c4d50dc9049e26b812683c307240f042038396080a102c1cb040909ae0e6826a8b1715c42c545878ae2161a100c1cb040107fe0e581fe83fb072c0fe44f189a213c2276c4d109d911361e7844c87c70f2c1f143e587960f9223ec57308f916362b8858c84e70734139426d839a09b2138c1cd04e109be0e6826e88ff15cc23f447b8ae611ea240c5730901120e2b98482861f073c1874311839e0c42186c1cf06190c260e783088617073c1855177839e45da0dec575037906de2ba81b6837315d40dc41bb8aea06ea0dfc39b037d48de0e692369087072c42153b7816a02bc9dac025250e4ece0a4817ca6e3127c9b8518d8aea46329d8c3f50a3d4ebe2ba91e5015e0414012815123694eb60d493ab8aa211a29d4c3f3096a10f29d3c14322ff14bc0b692d722fd1dce3b98822a597050496553a5a6161c329d1c03101254e662cf861ea68313443799340a6d3069409d8133103d10463038410903f02bc01247eb8ae60fcc28f419b8aea066a3f0c39b02ae0cf23eec2db0d451dc641087ea8edb0fac8e0840f0fba1f92389d27d081913ae947881f1036208443188670eda4da2208c4d100e214d41aa939909fe13ec0b6876f0ee2213c41087e110ce104438983d10dce13aa9d0c84f09f61f8420940d581aa036401253698a6a0d54038860726d14e7e21c84370b8e17a430f539d898202340be851b08794e6e1a586fb0e194e66268853506aa181c9cb871109fa2194433884f10421f843b8841102ca0f4409484eca72f14d41aa80710c0e4e560b692610e214e4e0a081aaa72321541d9538f82524b0a3bac4f70ee94e363de83b0a7171c7c38e85aea713159c39a47df90c61f7a9c3d2d702c94e1632c9384a6d34da40b653858ca616ba9c1c14b011a05f22c4c5710e8616229c0c71110ba21c643988710e754dfe9398710a6fb1c6c949529fa53e4dee27b84f526514bde2b892f6a6f314b438d929ea58b15d41f984b525894dde1a593758df61c429b9c6450e654dc6303806f07a610529b7c7ed0fb5137e26784dea6db15d429f8588a6d713ac1ee86608eeb0ecc3de87c110e6218c3ba886103564da627f8710a6cf198c722536586a20eca9b1c6030c0e315a9b0c3d322c14d7e1f58412a6771fb43ae484b8d4a2184431884aa65b1dd4439885d0e211d3e37c8351028214d499d932c800f001c40a874ea4130734904535d828205a2277c4d109dd4d6e035816ca6b305ec9abc17d029e0d829aac51b02f94d4e8f4876ea6871c44332934310c91f263118fda8ec71f243b1535182ca4b543af47ed90e61fb29a6c2d905ae286a90fc6f9269905be0e6921e82cb05bc27b8164a69f1d0c2c2534d8cce1a8c39f934ba536211a9a4c7ab0f794d1e96a87c0a68b13dc27a8318a6871a8c426c84f10994d061ee84eaa67f0afc1d9533d8f7a0eca8d7d051045e46ba3cfc7c90f3d4cee43987bd10ba1da41d98711045a05b299cc1e906314cde2598e44a66b21e43cec84f0f390cee29a833aa6674c6438653318ed205a2997c5470e7506fe2ba8157033a06fa996c77510e206ac995c5530e750cee0b492610e190ce619c851d06754ca68d381aaa64f04dc992c14f0a7605fa991c6010d454a462ba9290a64306ac938d27107654c7e23b80e8a63b02348e3531b8ae21d2497b5319a386217a98bc08300ee009298ac74505ea0f12989c575032206dc8f280d5021a4a1c0be521389a2484a3d8c86f0f614c4601880bc8f5721cc3d552a5832215d40a5853f231a46d42c483b7254a0692987c155261b0284012530ba5362172984c3eb100721cc4018500a60f49e41d953058aa64a4a277c53b09dd4c0e373870c8b0b15c425e853d0b091f1e3e487c6a6031da494cd29902d14bfe43c87f3909e1fca97ec06d02d94bee37d871b0e764be694e857ca5ef130c2c552f58e8e1622979c5310c021c42978c39507794bbe0c892a08af314ac2538578a5db45f401252eb80ee4ba60579286a5cf12ec24052e580da059a397c6530e3e1cba8cbc575232d4b8e29584a90af5)) (q (ReplayFast.packedGroup 6 0x1cfc94e857aaa57051c0a18a96965f149c29a8b2eaa5315bc270441d885a107428f45e98bd2179c28f52cb99ce2bac9658b84aa4f15ac2705525966614bc6d65523aa361ccc39b871d2a3b175437a53eb8ade11749f584e0aa2f545c66354c18b8e5302a8ccb8119c6347457381410df24f6208cc03902314ade13e87848f4b09f414190728f0b074c1c9c785072504661ae813d00360d5c1db83b5002a008401195190e3a544438f8273074e5474a8d872b02324adc10387a4aa4315ac25694d0aa1715ac25094d09fc7197405e47a5876a0edca858f7b1f223e647f18f5104f20dac36d83030b821e940e9551f8e025346a68857aaa371744a8d551d8e6e1bd42c985d50b8e081414d825b275e02f2a8cc35d027a0d5ca8892b72a31546e14c921aaa330edc39987310b9a1bd400a859f040a544aa8bcad925962dcaa8ac56b286d544e91b83b5076e542c7bd8f911f323d941b5829d18e554461ae950f832e1c8401c813d0036047c1c28389076e53c439952d9a5b24602a86c14302d1542e7d483b71f6d54262b79436aa0f0f4c26f55058c024dd2a81c2e323b554069d2873aa9ff1c34939d2730af51b863709176a9fb1b7c8bb54fb870a476c1c054f9801609baa7bc7210e6653c41c454f582822e22a79c4b70b1553c6149816ea9df1c040a181690ed248043d5929b035e0c641578740a9db15242a39328a9d709a42d754e983720544a73c039027953960a1833aa9c714f494247a38eca1e8aa70c6fb274a4df2a6fc3f3096610f2a6ec4ad0afd536e0a3928b075d5366048835b029e471aa6bc3df027649aaa59d4b3086947ce39887370ac61c748f954d58e82534e33186cca9a321c440b54cfa3f22aca8f9d1f308f5533696a881b231d532e9fb91ab258153260058094a7db14949f654c78592199c35154c581520092a61c395077d53062e28736a97f0b2408054bd8e361ceaa5dc06503ce097a9adc35526b552e6052826ea96f463ca5ad40d102d52ce01b83e6a9630f3c2b454af90461d8c08054ad8ad615eaa55c50708f552a637392d2a94f0b240638100a94b031c0d754a3a31e52860c5881724024622a4fc569070e527632080ad04dd526e43b9304a53f062c38d929ea9331744a4bc03b2435525637c870ca927203c02687d4a923180c5dc46198c2618642d7548f80d60d548bf525980d649623e8c7d10f1552362e783e4a917180429886f908860fac33284670fe21fcca3988790a9a1ce2a44c1472781521e33486a0a90b03249fa548389ba4fac22f54818ade47049f584dca633137498c870aa8271fc443b9412a8e720343ef88070e22104c09f834328e551fe4028866a8fb1c044038876a8f7219ca3cd2b90af951de406870ca8eb146421e547380ca060aa38c3f308f551be03e814d02f951b62a7845ca8d74ae42bf5469811a05eaa33c4430fb15196284851d02f9518e01e83e2a8c314740bf545f87d64daaa2ec56b0a46126c1e993e4a8b7036c012545980b60812a2bc60726ed51568e481a4a8a7022c0bd54518296066c8f29286a89f11b407886a28dcb0c1c37252af817e03c49578482a89b175c1f3544b9f963d741078f48a89314740c154478fe62072a22c14b0305510e0a693b4a8831994236846b09fa15440d4531382964c4aa1fc6310cc150f602a8258a8771fcc43c873ea4ff0f4c2b7927f09bd50e606491a8a86f4ccc2705435a5b215eaa19c03d07c950c63719176a7bb050c38093dca80f501c43c542f88ce50b697f8738a75b4b549d6542b81c246d2a14c0a10179509e2208456a84b14f42c3542382ae46d2a10c7df081d507e0fb87050bed50760cb8721282d506e0288094a8331fcc3bd409d80b20272a0bc7330e6215a42e686350cc150563f6929b2827119ca08c54f0e71503e8be80bca81b480494d9305a60a4622a05c5370b1950262d784470cee11ea413c827105d501e3f9846aa80b1be439c51a7818e469c0d75261a7ee49849ba54038066025293ec41524fa1372a00c0a924114eb63bc87f127594ffe01880bd002602529fec71b27f71be439d538f8dce4e3a23cc63908f211329bac34d26e94fe61f9847ca7ef050c1a6816ca7eb0fac23446098c12203c41753f38a9e11a29f8c03707c5054e0ac8152a7df1cfc43d877d035d47168e284dca7db0f4c26f845727d71fa440053e983ce096a9f0d1e5021202bc05a93e0a7cf11b497f873ca7cb137c8e188190af51c4e2b783d30e26137a2aac55510f54f8e233869d0fea21429f0d1b527bf054401253dd900e21dc3a053db8ba60f929ecc71b26514f5e2218468a7ab16dc8ba53d3832e06929e8c57b238a13829e7c151024d4f362f882048b23001c2c853cb8fae16429e4c5c907c94f1e9d3870aa78b180420a53a789f610329cec81b0b014de690088170b014dc63908384a6d7110c233534d8fda119a99cc04107c94bee333873ea5cf199423352cd8b920f8293dc3f3086949661a493a6a4ab00cc01b84eca48f015c28f415382a6009291ec4d126d547ce31891f28ea714cc3a95215801248528d0c57523410e0e0e68382a41715049ce51f983164de28eec52526e14736380933890e714bc966486f8ad649ea436c52d25f521ae2b991cc90c700ec8e7486185964d32427c57325cd07562e181d4908b16c491e4841839a496241cc1cd248d) (q (ReplayFast.packedGroup 6 0x186c1ba876902da01941f894df1a1d0dd690087ab2536529418c831717020a941ba43f181961c3c683844307e221ec3d78319062e0a943dd87f70efe52945c08375872e0dd43a043f181961fd4339846a825b01a41da957a811301a41da83b7009a29041ae8ae706ae334c0a18d1d0df614d41a1806d27ee1da43b792010f564a6c3b094a506320c5c5c0839706ea1d0415282af1bc63a54080880304aa10047c44069809a29041ae8ae706ae334c0a18d1d0df614d46f8806919fa01b49fb8e9d0ed2094411f825510063e0c7ad8fbd07d60a9415184011a1e3f0478584771f7501a60268a4106ba2b9c1ab8cd31a3a1bec29a895912aa04641a180692aa602248c694d7261d022621f8f0b037a0f7c044955d1d3a094c0788f8280d30ffc6f88a410286255c26c8b81018e5294785877901d24b543d6880708c205a40b68319062e013c08d806903d60fc40965561a4ca08129f4c51b02aa11f48f8c44900491eee23584431a0d1c3e2468d06809b1c3c9f480b505de0d74573835719a6050c68e86fb0a6a255c4ac89550686081c06a8f831be22e048f883191eb61ebc1198241047e1df44028f471f7a3a740d7804d004e16dc0eb85dd080603443dd878aa3e30a941518fc11e1606bc23b877b1a1e1fcc68384432ae11c3e9f4835d15ce0d5c68e8343076e55bc387437599c61c541b783751f023dac39982a323e23c22387cb8119a6050c37d8535074e55f42a9854d23121de43bf92d3101a4b54403887d0dce05b4ab0870f0982100c67e557d8a6a560ca77556fa7d225644aa93e0a7d302d4177835d15ce0d5c6698d1d023256041db957d17020e5c671871b27d203644ac950592aa55b29f4c6fb0a6a0d0c08b824b04aa023c9f48cfd10ee54143a086632add55f6abe80b505de34741ab835d15ce25644aa81192b0a045c03c956cab0b334c0a186fb068602fc0d787790efe1eb443e8319054a5612ac3c6350899561666986fb0e7d560605a895912aa03545c0957d06ba2b9c1ab8cd30286347437d8535068656040b4876924021eac0d782a3063156061a1835d15ce0d5c6698d1d0a6a1bec177957d2b02560e09493d2ab03050c67192c10ef24b543d6816d06320194152829d022e3f047b680a10d0555fe29c843caafb0bbc7c1957b876e3e42abcc5f90e2155de2ce861caaeb00e401e84ecaa0b558498585352a0a346aab9c67307d6110ca175571890a11ac234866907d6346c2608cfc81ab554c06a556f822e0954369450188d21fcc2805431870e50c41c0556da3924da206ac0d5087f554c0de81bb02aa10fa042c08500f20092a8dc03b2a3555ae05080e6aad3165c185556781ba045c9d7c0b5275d528e047811690db182c409878a8ed71284570411986ba1dac436835715b22b9c08c93d315b6550c54594a315c9546638d94d090db1dac08c835d10da4f4caa19518aacb3df47c0836b1ecd558e08b84c128c5558668d86fb25f55576285851b087521b608c835710da335c68c93d32a86339ca518b8490db0464aa1886d16fe21b41ab8cd10232050c9e993c319c121b608c83570ad6557408c886ca60b0fec06d847c90db15ac436918f102e480494d930527a6550c5ba555f96f612245be53e982864b543d6816d063201949f4555da7a6550c66391f916e5556e17783c2aa031c6ca8055598b4a1bd2a9ec08f2a79545637c9514aa4700eca91481f816a207aa1ac56b0a4650d2aabc0bb00494f3e0cc93ceaaab05448cb555382a24632039c60b00e61d644185435894650d2aa8c4892a9f110c235554d8cba1ccaaa5c14302822dcaa7ac14329e94f7e0aa93dea5cf127422183eb25cd54fe25c858aaa57149c2988b18a8ff51fc38854cb8a7a12fc21e53d98a7a12fc2c653cb8a6a01b49fb476b82320d741a195432a7e4f6437d952b0a4e1dac9e594caaa930f4c7e453cb8ade133c3a381a50b16538c2b384850e661cc432285cd0dce520c37a8b79128a250436b814725821ddc3bc87e50f5a201c22f845d0632013c2f183d5088611149e554cb8ed6149caa187472a92538c67b8ae11476532c5bd533387a64ccc26e476ba7a61d1caa481a529c6159c39886e70a4e28d456d8cdb19ba01b42b783d327ee1dac26e552b82325524a954d5387d6354aaa4d31b0e8e06942b380b90e661cc42e686f52a8f1694330552b8232550c5bf874729c633ec942852127b254fc08c93d306ba28fc6708ae5299701b4a6553d982324f4c1ae953f19ce550c5c2818b2a561c049ec554581a2320aa9fc35719ae0d5ca9f8cd0a34f1c6c8d3554383220692a9fc11906ae55040d285672a7d55063a394e2aa7f332c3a3953f0dce1cc2a9fc58b090a149c3998645199a520e2b783d329054ad60a392b5231154f630d84c1087154ee39987370e3a1bd2863c27d04fe431a0adc11d02b5545e2cf86f4a99b00fc965c5d5243504661ae8119299a4b2c3a383c305c60bbca74c03929d15446300921ea9d34b3c05e54cd832253a2967c00b003604f2965c35d2a2204a41a192cf25963472967c35d2a2254641ab951102520d741a192cf2a2e14b4a9d8adb028653340b4553b8ad621b2967cae519a22dfc9678ce0aa33338c5c0818b2a312cbe2968b2eaa73197414d52c982824b22a9bc04107cd54d63808af6aa671cfca98d30b0e2154be2a3857caa5b) (ReplayFast.packedGroup 6 0x148c9e854a98ec6208aa2cc56d2579500e01d81dca08704641b2500b809a0d927f7c2631fdd3ff67fe904304f6402a9d4c2631ef549ce9398710a73b31fc1318ce2a71f18f413652c784363f9295ec52d0c064dfc2be4fef856e3fba94cc24703b947ce638834d15853c2e2e888369ce317440ef476b8be25162397c53725090dd62f3870682b71be4a9a405980b2128c2568b2280b3276c25089d6809b056c3a2815b076e3c2c026835d00b22bac29694e515160d5c56c88b9116e0464574872f15b64df443d92b906e91cbeaa9819d0e420e141c3919703764944054850b02aa4b0c95d804100491396296857c82b70d7402c8aeb1e1601340ad8ae906ae2b641a1852d29520dd61ba856d15c10dd63b5857a82b70464785804d06ba016457594e515160d5c56c82f107861bec29688b9116e0d0c1cb8ac315b64df443b880d0e1a1b9c39787370cba2abc136826320e60aecac989cc81ab11ac2a2857a80b33c2c026852f29ca04641ab834300b20f2c06a8cd712622dccac98191146656342c0881710364a6c96a8375027e4a6206ad4e501aa2e14785804d0a5e01641a183570232056c4f284e5103620349ba85f910321f941e88b7b0ada39c45bc9595011e4ea45be955f238139c6785804d01aa53945bd856d170a14bc02c814306860d5c08c815b13ca139440d880d26ea4b5440c87e5102e4a6cab883d1093639c4094816b0806200c2a584589ce353949e9937d16e91396a728f0b009a04645bd84e50ada4b1caca44e596f615b42bd849b0942557c5bc954b17050fc630d94de81ab050c08c805907963c2c026852f0686064406a89612b2629149c7858110364b5494c40d582320164272814307963c2c026852f06860fc440d857d01aa15b4aa1813b14762524acd44e5832213940d240d59e160134ac5852f0b0246148c08485092e33dc08c805907960f7468489491a06550c178861b0e8a0fcc27486d50cba47ca02ccf0b009a539408c83570686016406a815b970a56245b940d582323c2c026805906ae0d0c0c88e7101aa056c2858015231a465c8da83b70612016c0d2951309ce1cda738c1191e16013402c852f06ae0d0c66b958d0b02205c40d929b25aa0dd4285813f257a13b21bad19727fa331a0adc19102323c2c026805901de14bc1ae8343028603542858539231a0edc1da81a51f2204a4a0181691d524b5407b939c81ab050c29784ed257604a4373816906ea4b549c7939c80b3539408c84d106ae39c427692bb027604cc3738059146629144f2888d1122464437d885d2536056c0aa80d50049056e8cb937d146903562ba917d0e2a1cea02cc1191ce24aec37384ed027604a4785804d0a5e5394268835d06ae0d0c17795972b4203545b9815b232201e402c8867022e4ae42428b7b265f15b42bd40d58a2e04fc373852f032202bc37c870d10ba219c94d92b924be05ac03280d5036a045c242932f0af503561e181bb01ba567406a85a9089a5662acec3cf2b331c9c2b4559786ae0464a729597028639c495d86e709da04ec0948f0b009a14bc1a195a10df6464442e886725364ae492f816b00ca5664ace8b792a7a2dec5c195a38ada12842bd559989da04ec8f29197236a566408495a32ada4df449a55a3879a10dc4a355a192ca25845c2959ba3ca55b2738d4e5023239c44b28961170a564c5224e7186ae0464a72850b2b2e14e4785804d0a5e0d0cacd89e5147246340c89197076e069451a812926fa39c443b559b8df604642858f0b009a14bca7283432b2a5664acd819716ea5674acfc81725364df2acecb7b0ada4b1a738c6fb0286203496a937502d610242018e71100d566e37d81430a5e06940948b7b0ada126c2bd881910361f9440692d526ea05ac204840308b2152c4035599a3ca465c8da80b501ba566cab68919126a2524acc894cab37246c49b894b129e566638d849b2ae5565e499893116e6564c51955958a722de44a189472b2706448f29368ab23038406f8024ab1f02fc09f81b6ab1b128c6665589ab1656245bc558b8a5e12a4036858125ae4fdaac4c1430a720fc45bd881b230156161e485dd0fae20c6418860aab031b5423b86ccaafb072c0e4825aaaf700fc2785571970a1bec5b954f5807e010c27654e59e160134a7294f529db051c37d852d29da52d2ab7c52d0ada52d2a54c6fb102e206c94d880d26fa1c34a548adaa96b52d42be554b8c36023ca6f54f586ae3334785804d06ba0d5c56c81a72a96539429683430ada15f440b881b24024b5498681292726061c0d254ef8dce52521f8c80d25aa0fc2a72d4e529de1d1468f54ef9e1601341ae8aeb0a5e0d5c0d394f519ae0d0ca778581102e206c90092d5258205a4ac18ce6a9df128468554e59f863c2c026835d15d60d0c1ab81a729ca335ca77812927a60e9aa77c52f25695396785804d06ba2bac297835719ae0d0c2a9818b19ce4f4c09494ef19054e3e2518d0aa6a7073c0e6838112694c3e29a860100da05b49a98414a61b14d40b44f0b823237c629b92f49bc7554c8c681910276055498681ba87e314d41f891908feb153c23343f1a71e05a21bac6fb29c901360268c7e825b0b5461940898982186c21e40698e1a4c2c39c404d86ba2b9c1ab8cd30286347437d853502320d0c0268a4100d20edc1da808919fa14e409682c91a36)))) (q (q (ReplayFast.packedGroup 6 0x4592a85c52d12a6252c37c950aac9f16642d585a70b42464ab26c6f92a31592e33e847aab9f19f4241553b87964b7c2d585a10b321bd4a9d87310ab20dccb24931502ee573ab24c5a70b32466ab23c5670e65591633286731255590e15e921eaa6b54d44dd56418ad65342719c4c11c9d20ce7558e3310663fac10f8ec4ac7f0f2c1e68541087558f6aae91c6ac7713fc0d54ff385d20f123ecc06b22fd0dce2b381a486db1eac3ec8319062e0db41b9820d1fe558e617883c486fb0df42b455cf89a60f341ac81710e0e147aae3d5ab053556763908732a32b15041e583cd0c364652a00c3cf09a64de60cb89a18e4215a24cac9a10912126c4ca49a19342123c4c952df8a76567293dc3cf09a606442b44e4f87960f340468541086d38ce7558ed9200e08348284e318492485a712cdb90711378615e906c935b249c47283cf079a007c00c889d01c6031c2418f130cd226b241cc0a51071373e1a9930c98ab035c224847c983f12cc93d4b5996b2307c0638a1696b303446f0476b8ae615c42ba8b5918c60344610429f853e396c15282a1054e389471995c71b9d0a7e3b58dcf053e0a8c71995cf1c491dae3b58e25053a50047194c538ae615c47188c5318c6124c62a4c53892e12a46294e318ae615c450c8a17091e284a6f0c0c914153736296937885bf151c2a992de813f379c6e38de11c02027c16f4dcb8ae215d45a58c21184653b460d42ad9b9638c472782ad1b9958de6dc961aac6b002400980bcac6700f4b18c5cf07cd39a670e8e690506394ab17ce131cc20a0c720562d9c2e38d413e8e62ac5715cc2b884c8a9e3002400580ec9c5719cc6334e199b720e1a704c26f071137060e781cd071136e605294f09053379c6f782831bb9070e0e188289b6f36dc3638e2f1c3a08346e24db79b72382470c821b1b6d36e67158db9041e3702715c20d044e38aab0bc55b0ab215d4b0b8384ac530ecc42a873eac4f0e2405294f6ac4b073413885a70049588e2b6929eac4316540f0561f84760d02b0dd61b1bb95876052826aac37379c13b8de0ac33088c1058db89bff37746ff82851bcd585e19183a4ac2b17ac0ff56138db60c0ab08c3a507091d463a8878aac0b17ac19181fe9caf198c3674e0f848658126dfd5f91c1e36fc1138e56ac1f1d643c4560d8b3a1982b05c5eb2c131ae492e56078192371a706d6071c7638341058e22ac0f581c704821d1c49581e10882091c1d58162f5960380aa080ab00c56b23f14e560a09394abff17c40ff55fd80b607f2afdd5fb1c4636f41068e0cabf757ec10482131b6d57ee6dc821f1c1157e6afc822f04463862afccdc1044a36daafbc033012d570eae195fb2bf238ec10582232bed57eeae182071c1a383c10882291c1257cc6db55f9840e082410e821f1c4a57cc6df55f7840e570c71195f31b7957d602a82009bab01540fe4dcb9b963752af9c0550bd60802af8d5f12be638241108e2aabe708541048e18abe33834725820f1c4557be2ac954c9817302c7008bc18ae62f02605c5730d022f147004bc18cce19945e04bc58ae62f143398c0aa9131c04a4455ed8aea0dec1d14dd19cde374472055eb8b560092af4cdef1bce0eac6f555e783f60cfaaebc56b253d389e02395d69ba30a9c1528dd12b8e389aaf2c23b00aa578e2f882009c6f15d41d141f1808e07c26eace37053e3752aedc5730aea576aaf0c0ef01d1577e2b986809c3f1a442ed860a9b9715cc2ba82a1054a0a9c70f8dcb00b6028407655dd80960abcaeb55db820a03a2aecc48929a11d363a681eeabaf17840f742df8c5a0b7aaeac0a101c9573e2b9863d2b9d574e3598680a95b148ca5655d1892e1602ae7c5f10d09573630587a190261e5216fc7a105bd572e3438680ab9317c491655c78ae615d4054805b01d9570eae18e571c76088470755c58a7e4a12ae1d5c31c96089470655c3843a08ac70c5119a032446411090ba9d6b3ad411282231ddd3ad6813822f1d691aae01391748cff18c42f886ab0cfd1e8e21292188f431e8c13242e18096177c15182e10f4207ba9bcc0c9092e4de40d655c18ce61cf2adfc3eb091e11a26c5cd8b1b0a123c6cd4d7f894235faadec48b0922360a6bfc495094e35fa6c5c4890936362aaddc67907f211eaa41c525290556e6295848f0af556de2958580904b16c441254158a560fac24786730b02505440b55b58e364a9a96ec4f309fa4b742bd55b3892a1994ad8873909ea13ec2bd944708cd56c643c887b0fe64ae423384f30af556be33292e70e0250ea041c53b010604e40be55ad826e14ec27692c30ba602d405783e5011a510c0be55ab814a09caad4c0370b9210ac1f25111a22242cc34b910eab4f180c3008bf8ab4b3f747c686971fad568637c8068ab3b04dc27652c785ea0f0a75fc5cf0ba61cda757cbd70c022f32755ceaf044208541168eaa9d5f3abc113820f1d7d3abe9638eaeab334d8c841902104ee43129b1d36304f20a0c7fd5363a00e09f48354bbb97724d8c5dd8c6eab2f047c1885595841e074aac6c0e900c55626083811508f955c689d90a304fa40faaa5c6a724b954d64df8601132d4016833900504fa42faa89d5132a6a40a4143901caa6b0a0c1429124aa2740148698289217d5396a729513133212844c95513894e126c4d454e59376265c24889aca7a3) (ReplayFast.packedGroup 6 0x302c57a429f853e38eab72d17724a2165c2d286610e692bd6afc8af51a3614d42b6928f10364b54ac1935c95eb2cd4a768af4abf32ba41a68cd498175ba41ca93d3032e1c841c38385025200e40528305027a134460595f901725b92b77c35705de4bc2b72d6e51b2a2c6c297856d26ba5bb696b928eadcb13440e696e50936121c6d3857307055b9629884d12dca05049ae92d50eae206c43495b7137655b437c93970e22304c2fc835705de01e40fa825eadcb14c459a96e50ada56dc37c881910361f94406845d0e1a5b9e32286e70e6957e605280bd051e0a2c1de8357063a188c04d88331552281c5fd8c13028212a403696e6981702949e9803906864bc414580bd24120bbc088862303ba0e0cafc8c0aadd35ba4b75c14127863392b74cb35160615b48fc56e78ada45fab72c441088615a42b98b2aadc7031ca6896e18aa606b2b6fc13728865b7692a817cadb70d0c1a38183029e24c485356d986a62b7ab6bd6d7058e0b4c55656d78df2487c556864b2dab212435256d385a60ecab68cafb153e0e2c1728ab4ad9f2b2c64996cd82824f02b65c60128e55b26300860313f95b1e3b080fead8b0b1c37c86672c5119a6334954ea37714f48dd84b107e65a6cb61c0090016038a941c53d09624a0a938c0c724e206ba990d6bb09ee47ba3bac18b0eea4c82b60c86105a22ee2b5fc443019206a4b5cd41908d1212e4258710a8db0b641698bb8a6930ecc9a48316a5c3480494d96b8a56b050c0b492b50ed2154c970532183164c82424c84710924a6c3f2873b0a8e51b28efc70507f2477ab5ec13302760092b5dc6f907664c843de855310e15ae69fd8553272519263248647101d59ee9c893fca9cf03fc3ae9395a4024a6c0d6855327f543be29a83530e21214629a93948ee31294325845f0d4a1dc442850c788860facb3d5079a9ce0692804d009218e41b2741d0fd20f20dac8774e7b9c9a39ec3488e82a1e34234878836b22495ade1e684d30a3d5ad632586a0ad67166c2d1861d2af94ece29d813127655ac692e85c52c19510e96f853b27b659f2853c50b28853ff67fe96b1050a09dc85356b1a1d209fc83856af8292049ab56c5030a2205faa30c50928c15aae0a68062ad4f166c2d195372d4d4d5e2a0808d26ae51a2b54d53b0a82023405a93b70b36168c1f396a78c3e5572b52c6b92a360982b51c3d30c0e4582b50ccff0cca33e2b4fc1cf03960cfab30c14f2cc2060a9aac50726a95a761fb8062aa770234a9d963ead3710f421b85c907cd5a6629d967ead2f01440188096936304dc4d889b3250d5a564ac8955250d286644e8a1901764722b49c54102fa05fc0488360a1eb2f7c16b8a4aa13f427c87a836b226d5a462a092df026e10940be4a77894a12842458a76ad1f16242638586ad1b133c2b78808a69b19949a186a309e64d3442353438df24d0ab45c49d0c022f12b44d29b27f95a1e37c96858cca5a0e39f92ff2a9d020e96f967d01064f6a46bc14f01160d6c0c148d591aa235c0125681829a01fc0be567fa5be59f43799432acfb04dc96155598b2a55629fcc4b527f159ee37c871b0cca50bab3cc38b05a60eb2b3bc53d0962161ab3ac66509161a82a51c4c12945119e22186650e7e21dc43c880d0f5a1fcc42684670d461a8427e84f307da0fbc30185ff0c8e0c5c18c870d24531b6c91481eeace74a6c401854d27f559c625c85870a0e142c23e966f8aca06daa8ac56f2a0d05560aa811d004947663018601153d36de6db95fa85c308541705111a3b244429adc52d2a2949fe29a935aa4c314d49304bc58a4a49fa389c5250e252f065e08bc49b1735fc6c555bd892a56f2b36c70125f54f462b593d0ab2b16dcaca50c784ee431aa92cb2f2a494fde0a394a4a6eb14d49ba47d58a6a4fda1e4c3c90fa91f5e1e487d6aa971794aa55299806a4a62a95c5352a550756054826a838307040ea5249839a4922b35c28d10814f96291856b27c9599e0a59196acab14dc27656538a7e4bd29a0c5392681592e33287f50e7947c6240847f07f647c291dc579094e207442686a488f3134491d40ab815611e24d0c19d0aea2682ad9c19d036d52fe03694bea9cb110cadf42ad8e3656ca04fc09f262a5924a85966b055a38261e583cd0b42166429c9654855b4c5404f964b0172599c70485a7003e09c4b2494e52ca5027e2cc80110172599c90d8e090b4e007c13893152c92542c07783cf079a1684089811502120f14b3595cf07520f2c1e785a709a60f342d085990cf6131429c926b08764aec0d1861f0e4e15a41038dff055a027ab35c0110b56008c2cc813d0dea59a61b98734accf1d1c2c581150789592e1e785a7079a1684b2556538b42169c33d8f711f9e3eb47e682812ca559964bd948912d5382698a81970e4202e4b2487331c12169c00f83b904de0e1a704c1970b4e16ac011801f25e20c34704550b879616ac2cc92df262a542c39096490dea1cd2b31c95312962564a2e8946acc3142419f553b8b4216643108e330c3d542ea9d89370b4216ac2d3859923261d144ae874712b20f2c96f871b2a15597e06e8482acbb110cad9565b8a6e4aeab2cc3cf0b4e0f342d084b92c95595e1e583cd0b42166429e84bf2cab10d421b808f0c3d594e48586651225417688790db04224172b28c573280145968b190db0d1a)) (q (ReplayFast.packedGroup 6 0x2904252927f0d4a21343b7437799c6062c1bb8c7ea4d749ac4335747823e0e12ba2d67708995d0e06382c901fd5d062398568ae7f18dc139573d8df205049cb573b804a095c12c80810c395ce617583c4ae6f09cc14d44278a16142419f969f084d5cd60a0833aae6715c40d1917d0ad202f425c844cae630324234572f80a2024ab96c6031d5d5cae3019598ae53097c0fa83a6ae4f290416d8bd4a7074e0c573511dae062b9a88bd0b7222e1a4488e570784b25c1c1305725851657e2b8dc49d2e355c8e2e98331807a0f9a197c331065e147ab90c2c9191d5c7e4ec82c915a55c762828568ae371294533571998960b5452c57158b9a173c278412d825a2902b82c4cd148212947e65703869a334a6c7c5270a62363ab7bc28318655b8eafc8388ac9b110c24486732b621cfaacdc3f70879273e38185ae83cf273ca7681e6a61b122499752d7a5ae4c320f3cae7139e0d3429a81e702524ad2a2dc5d1243529362fc94ba939f273cb758ad9118a273cb75852d28b61be4acd856d0afa205c90089cd09462932afcc0a50179516eb75962315b5035e06b945a9c13099c1c349cf95ce23140f38e0919a604a44e7834306aa2f54a61c74505e2530a4e7c6f90282273c19d559b872a20c2ab7c593245d4fe622093f8a58f175491748318e8a4b1a0b5c535025204ec0ee86f90e364fec43b880d25aa1c440b585f900ca20c29c1c35517a949ae92f935c83cf49ac0f39383118953be90996f6a9371de4a4d5073a11241cc1418ffea91f1de4a1ed2d524fd4e9690983e509e14e0e573834d0626402c3a28fa6a4d7079c9358b80a6070a6c38f95aaa4d7079c9358ae6a5471be48d480c715a549ae0f388c519a64c0c704c1412786338a419c6f92d9920c64198bd48faf15cc1f98478884f07d401241e7918a109c4188a8b06261f5c0a1834d0df615b44f284a32302523c40b881b167a1eac40692d505e20134b7981e7063120c6ab784268faf402c98a47678fae20c22f1c56d0af90f261d383bc8257133ca9484dd1006046c1eb804f0bc604ac3b383c8884f382446284270a5a15b45bc849b27a659345ba4e09918a109c296856d2dd62b647048adf093615ec40d880d0e8a4c541b9834329de1cc2704d3031c1147e69c18260949b5b8c56143bf8e8a0efa4d7c49b094628e2213c42716e629344d782f524d60f2ca6b88d10e8a4c540d2956d0786156c0ac83f7064e11e24d7d303135d293629691f90e8a0dcc52693150df21cc45ba83430dce54028fcca4d135f14b42b689e516ea128cb264427935e0bd426092a323f24e94268853924d61d141b99315078606943998327064a156c32984790fd6109c1fa86850da54e962968a4d15b61d141b993150df21c6c398834327f61b9c9d252a395b247e60d28187254526be4d793032dd6382637c852d0ada15f48fc929f102e128c9008e08a607065c1ca87450e424c0a8fcd1f913a129361ca81970e8a29343908733070a196418386f4939f1b9c52649af8ada5bac4e784a30a5a15f440b92010df226ba951d2a3181550d632a85aea70750f404a53039c321cca704d6e3158d368e06382bb01fd34b61d383c295eb0d0c9814a4d8e8a4b4a4d7d6e3158925b60a094a4918b2bd44628cf32cce25b4aa18d1b0df6052c8da856d149a128c2448a4312ba03744d79450949b14b4a68871b19c925be25194d092db599c9778d3712da25bc693856d0a5a1be438d94d10936128c6968a4d136b51449c148c595ea33cc4da8d1b12ba368cb8995431a2e4bbcafc81290a5a3824462935b2b3538266d197132a86345c09d92ef2bf21bec296856d136e0e5c7048b1b2e062c0a704c1290a5a4d6ca1a4da389b2550c0949704936b346c4da86e71c12550cb8992ef2bf214b46d18d170a724aec1e5959b92b650d601c959b1485368e094856d094615ec40b929b26b623144638b3129ae368c1cb89b6a6b7050c96c4e098a5a15b4977819109b23354aa186fb20f200e4704955502a2290c67291b50e360374a6884891a213826094852d0ada128c2bd8817253638244628da3072e231c4db4e09869a050ca1a4da3a6fa2c0a4dbc1912e2a46324dac52d25de4d6cafc95432e261bec386886725724cbc24284a30912290c8f28039015e26d4704956d0b4616a44d780dd0cfa39124dac9b5136e368c0aa971781ba46d2b8ac1bb01420552b89d2ef19a94d6e9779543025257e49ad4af595ea33cab88c5cf2a6d5c3e1f98c54ae1b0f4c8ae51c589360f4c8e2857aae1711fc24183f309995c26503806d17f55c1e02a8204adef48642784af5adee2bd2b82cd1728ba33fab81c71b2e03126ca6856ff89464cbab54c0af0a824c74046851b029a429cb4d96a90396072408a8256adfb1cd4aac826eadf7126c53456f7adee2e0cb7c8d1b0ada4a7c67256f986b24c9c0cb8721072a4bc41c38385014a0a2c1838db904de1cd42ca86f4adef5bdc5c1567d8a7659f2b7bcd1b29da335257acaf517055bd61fb969aade714d40b6871100ca17e412f437784c60ddab78c07b08792bd657a8d1b2dd7302c40b929b16571be4b744af595ea2cd42b686f90a5a15f440b920125362cac56a523d8a7248f2595c73b0e7e154c3318673035a2cac05f80c71c8a12d44ed4af595ea2e0ab74c2df0e752bd657a96eb15d1302e2b6928e95eb) (q (ReplayFast.packedGroup 6 0x1be439a8db91652546c1c485350ed6073c18680b30b565af493587110bf2180c1e492b517bd0f268fc808104c1049614f83bd00d21b9c1d481a703ce049409d81331d0625e41e491730e6a1c741879157074e1c7c059813b135a5af40a991cea2af4e0c917934122ad473e0ed81f527161c1419f5173aa360f2603486e70752069c0f3829f024a04ec74180b307921cd438f9736a2b3338ca448cd28793069c1de83c9074d4026ba48ae6879301a437383a9034e079c1e2829f024a04ec74186570cbe1ca43228979016604cc1de868709a2068c4d696bd07924e0cba48b2887930f2421381f52576095c12c842b286526b634385a10cfa26b24bcc8c1106625e2092c1252cd13a0e1d481a703ce0a7c8cf864b0d0e3a0c90d945b26825c12741c3c50752069c0f3829f233e192c26895f90ed61ca40969008853f0f141d481a703ce1a1c03486e7016a456414f80b9016a027c1de81a71d0607240ee921b2ada01e42e597289d070ef40d38e83074d405e34387292d62405a741c0690dce0f1405a91590266027c1d481a703ce45cc9c191cf0e6a338c38a871d0e3e0c3c1368e830c962af655e8bb9184214d437c92a70c0654c28e7c6870e525ac480b8c32a2e702d48849504a2b34e94b3440699be201a28a9c6012ea1449ea6692192cb5447e29b92c327b6595288cc42524aa0f92886c1a30ad143f6b928386a1ab1c840cb83352dca4944791d2d30e6a0edc1498386866b1c841c483851b720edc399406980d20d0c19a812921aa2b9a034c069032e0cd4099813b0752069c0f386870e4240b4791972507120e1c1ca83b924a24b4a791c0691e464bc488e4f238752069c0f38687066a01a48168721032e04a426886f92e6a2ca64ec971f15a6129471d80c7216615a47918473165143ce94d966ca1ab1be4b9a502d8e42065c26880b9015e0a7c1779383205a0ee472f9416a05b065c2688dcb870e37ac1c1429f832e02bc05c872102661344978911d2dca0e2413783831b7245ec6ff829f1b95374e1da8fc288330ad49c182e3233e106432589d915a6129437c866710932124b5a476b8d0e02f4afc940f014215ccb0d876b099229dc6e95019815a09ca5a4c3f708f101a603492a28793073c187832d0b3e16acb9d436f8b2e551a034c3350752069c0f383c906862d241dd83b52252456491390f319c62b9c63f836f0df201a25a4c3c920160f2419a813b0752069c0f38357169202e40ee8c330c96544c1db90eb22823ff61419044969302e41ab813b24621a1cb588ffd12b22d2433093410de6569c8b94b4987860c6c192832306ae1a1c2d486310c6e55b45a495f117823a1a7fec13b24620edc3968ffca02f04ec918868709a2068c91b961b2b3215a4ad3863524793ff681690d5224e454c141949087930cd41d481a703ce406480b8ffd223a0f2417483b929c244121e4c3350752069c0f39019202e3ff41e450178e6e0f1442c82ef2706045488f910d08a644527fec3350752069c0f3901902763ff49c180b9202e0ee4882864b2232312a80bd38303ba338c88c864b21fa42dc1419016a2332af461086f90e3601a629a866700d13ff619a83a9034e079c80c809f05de02e47fe4b29ad0e2ca27fec1330276446439a871d0e3e0c3c13680af084e4aec8e791091ffa2434ab65119a99a442405789552d79442603c81f504ad4066099813b0d0e069c85d872d203244741d39108a1ff09f461950bb8d0e0f147f982ef2d6239c4b3593832236406c83d91010c0609f45dc50198e5a59249c1923121fe442480c83b921760a0c05c96b122322ee2b24c09f05de0ef405c9648adef14e495d5649815e546caad84272576173c1f28661011e16a412b81f52ad9556e0e7832d2ada01e412b4335a7a60cd28abc6872ded1e660e783050f31116e22d854508bd0cd619a91570752069c0f3955b009a59241b98732ac930edc1dd97271f05556e19a9157017202d41b987330e6a0edc1dd86f3243645a6a898c32a2af0ea40d381e7066a45548ab916901760a5c9d297271f2145a60268334a2af0ea40d381e722aa013434396b12e2a198431a8631034a065405e803d2aea535c2788507099a569c396847b14ee45a28aad7150d0e069c05c80b506e606948cd93a50e6202bc91b96490ab6064c2d4863124220094aad96b106ca054c5a483b5022a45348aa868f22ad2d261e1832706465d4cad390f722764394851905f22e20a945a4575389a214e403d809d2d39556e1ab83a72ab55bde266862322210cd619a92a3883227649518b00a34f0dac671519f989620cc55e4125824a02ec14b93a5078910660a08ce3148231fc37c91a6866f098412b85eb233d0496b8a9237034a06542b28687017a198401e957529ae18c409284f10a0e133423d872d14ee427c67143358752069c0f380b9016a0cd420c938303ba0cdc7cd83b91f4d0cde9c1833729c3192c6194419816a02e434396b12e2a4e9433083c50c6204549c19121222a1a3c88d4335834a064c2b3855b015e02d405c82ef078a0ef404f93a50e6a1bcc908921b066a447419b864b18962af4620853529c10cde85b90fd2dee405a19ac42709da0f94047826104ae106419b833508f14e96396971527495d46164921eae9f180c5fb574da6164bcaba5c6872e594f2621193c8ae932f5430181412e4e) (ReplayFast.packedGroup 6 0x4abc0d849f98fa627e497a87470a7a0f8453283430232302404d814114a23964754806d27862f82528c6870c4614d4b64916114ae2ca41e98a5094cb1a1c97a853d0e8e162c24285030ae2079c53286232e5a3f6a532c2b507c21a1c171941d0282299437c93c317ee5524b6780c729cd2fde6a295111931299651695491426289c52886672b6a4d2cb5a4a2d94ca54445164a5794ca295c5f2c60116512c0694d873e94c7180c9a149fd808651324fccbe523ce14d43e986870e8e079ca31953f06860464604862313f2133c2b789d513fa180c5948cda93fb2f844fe8bf493f31a1c311853513f235145fb8a598c062ca24fcc6011cfe050429a86f91652354ca3f49d58c024d823e9c57113aa1f4c4fc92f50e8e140c29e83e114c62cc458d83d316020b8c55f941d15aa492452c8b0294c71d1c2c582eb0d861ccc2b394e9034927e617a91e705de2cc458d8aa90c461d1c1f096a28fa727542b892f50e8e140c29e83e114c62f9404d87d313f23964b848ea893f329f45348e19140d1f4e2c5853529e61b0c39b87330dce159c39081a502521be43e983551cb254244fc4be58e8e04542c54a6387c20bc4171941d2492298c6a38c57275232ba531cfc91ef60f4c6ab8cbf04c631a252cc263213127565318be525ea1d1c0f385210a7a0d0c08c8c0907c227545988b01163527561f094f301362a944ea8a5915f62c646078b1694b3181c0378b291df60f4c57f49d593a229644ea4aa5954a2a745518c0f899e15bc4fe4be5a636479c5988b1b0e8e079c1f0811916032aa431196a294c7079c08c8c0f25ea1d1c604853d01360f8408c834314c653cc5804a638df214d43e98e5913f2133c2b78e1914a2298c4fec18b0e36110c2aa93fa93f3295c52c8a648fa705045f287d327823aa40368be08fa7133c4fe8a0113f2110c1f5818b0e365a343e94be582824f045f24e5980d63aa272ac06d1d5138661e980711df536460388f00991f026c7544c0f83ce04641a1931b23ce1d1c60483e11603188c29a8bd716025a8c67f4b019aae364452cc60716510f8675f83e083cf1d1c1e241c780d20ea40d381e7165e071c1a1811914b22a9c604860316022ca637c871b2701296603481c718122ca41d481a714b2079a594c069038e2ca4604d50f27a52ca60a08069038e04641a18b2f0752069c0f386f91652326c5f386670c0654ca594c6f903161c6c9fd887510ee21ec406877d0e2206c430195a7017e2f0c60780d12d1a4fe460443798b2a167430f41c795ce323c0e38b290752069c0f383791b960e5488e4dcb8e42065c1c393d300725c921bcc35510660de41718be6991f071c59483a9034e079c3438a59032e1c8464783b91cbe39743998297282d323e3908197070e02941458dca94b31be40a0883314b2323c64d41c796520bbc9c18b2905de0ba41d481a703ce1a1c0e38721015e372c1dc8e5f1cba50726e5c1971caa372a0e3c6f916520ad403483a9034e079c5978e190772492483d8e591936312c5f386670c96180c0e34e199c32396464d8c4b17ce199c3258603220e4414aa591029cb31be438d93fb10ee203438886031772098c5e14e3b8e42065c1ca974720f13866b0e90769bc3019407e4b2996522b9a647c0c70cce4fba610c70d10ba480494d932b27252ca60928b2900d20ea40d381e725e24f4c0948c21069a292c64784a5018e0b24a734c21965e308495a97211efd308695a8a4a8d3f10c4311437990665c6464d8a59018e1294a7341c78e7e4d2c34f41c5838a071c1bc47fd8ffa54a2594c0b900d20ea40d381e7077a027c59483a718fe30cc671866704c60af4610864b21ce4e3c8364c218d0e3084967826b20de46749104c218d0e0a7c0d280b5246e546c8e491092d6230ccb958bd49653065c39093d325e241e4967911d09ae047c1c48db924ce0e0c71d8e590d1a396a4d6cc7f1866338c131864b1bc1106605080e280d337c4034416b823e0c3a092cce310662b9a034c3a9034e079c34380690dce04940b5819727a61c84969813b07760ee481690fc82d7049403486e70752069c0f3816b0e6e0eec1dc89ad05d20bbc9c194e11f4505ae09280690752069c0f3864502d645645948125052e049403486e712f20ea40d381e702d6106409d919f28b630841dc966b203641ec13e9100984301a41d481a703ce04940b589ad88323e6a0b5c6e712f204ec34382e928b60a7c4ac956d002609ac0b583bb076a0f26817909121fe44a20b5c2ef27061a1c17496b1075242ec1dc910320ee43e480886030bfe4ada092c0690dce04941e481252016308403486e70e6a1c7439b837302660c3c09d871f024a0edc0b583a9034e079c34383571c323a0c91785932682172c33e89ac9d074c0c39a4e19a33e57e432590f119c53086092900b0c8a05ac09283a9034e079c594c35720112af63828703233126b634384cd2b4e452c8a8869321a125e627892132e2a50ca0b5c12500d21b9c0b583c9832e1c849698735076e38620b5c125201602d4092834300d21b9c1d481a703ce0d5c0b580b90e6e1cd40ee83b70e2a544c55e416b817245541ab834307920c8c6718ae7028205aa1e4c6872d620f0c80b8bb91842180c16190d0853f166c2d48660824b01a437383a9034e079c268829f024a065c9e992f10e4204a409d8133223a))))) (q (q (q (ReplayFast.packedGroup 6 0xd4c0a08535032e4b8498049f9858a49c24eac6f30cbe1cd24bcc6f9028214d4970885d0ed21c340b486e7025225e439a49b18de6196439a45558e3615549fe46698916034433449578e661cc437891988ee3023c21e45fd80764b1a096c153169101a60349653025911169328202884f16842d587072d6d0f262cc85a10c390c0612b923304c107162d083cd0b4e0f3cae7412d80d204b43b883c9025e07140cb92d30e424944b1341c580d20f2409b8771025a069c37c842706860d746718bd503161c6c9fd887510ee21ec3d8880d0f5a1df40e289b107fe34544ab8cd3099e149cb468147062e4e6c3888443088a20140d883010dd217f4a4949b18df2363c38889ad8c0e33f2213c3a707810f263b8812d00d20ea41e488c527a606942b38733246e064c184842706ba0654b328bd512aa180c4d686232d621504b409556935b44ec87b91a721450f260968069034a159c399865d27a648dca8d84270ee2069c1e483b51a591dc6096806907520d640a79327078a109c3b889ad118a275450c89b1238d27561f086231a2a275467e49ad80d204b43b88359084e04a41e282b52df24c9c0a793151a2a2f546718a4118fe15bc37c818b0e36031ca5e89970a4e21d443c8cfd23865a343b091c709be113c6f0499780de127c3038bc48ee30d641e2932707520bc417794d9118a13341f0971b135a4572213c3c502f60694b5680310222156c2b3940f052e1cca096c0690e8a04b41ac842727a604bc86a442780d204b41ae834307521d144628bd50c06109c09b8ce31652149c68a442787521d144628069025a0d741ac8bd50c060edc1dd81a51f7a188c2a096812cca0cdc8e480bb00765ac48b443378b36168c30f412d80d227e43b88997025a0ee43a28bd5084e286419b89b180fe26c219bd1c7066e02cc17d4a19826a542cb5444278752231430181350c46286488182e9084e077475a4997932e04b41dc80690ee204d44fc83a90e8a231417182ef1b96599450c85410122471c28885170a360cdcb4d801d09921124a0780a10e3a1c7c24186190cfa55742c995369433518c266971b228626b668a83d319f9265e03496f90ee204bc09683b9029e071c3a283a9118a27e44cb89ac9363302417d49adadf204bc0a781c7135a0cf428485f32bea060a4d6d6f9025e489c187871d0e6a0dbc17489ac932f0bbc11d94d9047a518c266971b2286452c776840919f9109ea85807725d60074b4a412d884e04b403483a90e8a23144cb808d135b2f54b938a4118fe180c252921e932f01a421380650ee204a44fc83a90e8a28644624427935a04b40348771026a27e43a289970a82471c2888517029a5a9c2138721280245f49da4997935a04b40348771025e27e41d48745118a569c31189b1132e1c840d180b9015e5b941c48db92df926c61de8aad135b1d140968069029e471c31183a9118a569c9788771026a265c05c80af03ba09acacc8c32932f1334b8d972721b50cde0a69694825b04b40348771026a04bc1d48745118a068c19b8065012201f44d68721132e0e240e796e522ee02ccaf54997826a04bc09481cd014a00944d8968b132d286668a968b19f90cde09680690ee21d1419b89ad0e421cd4a8d826104ae17ac2e282050c3a05348e349ad877a04b45564337834604bc3a2872724a2109c1c4876b04c2095c19b8613238e0534102476b851e5332213caad077904b6034877129b24bc409a83a90e8a2314213807d01161334b4a80b3135a1ca4a8d80bd0ed60284053850d08fa29dc0968e46884f0ef4a6c92f1029e04d4097874503062a9450c9661084e07d44d68c0981665a524d6d5f91359109e28285030e5225648be8426954b0c3c196859f23ed2866a8580af084e235a3b8c06907521d1446281a727a60dcc0bd81a52d5a00c42ad8193154a1b9c39a89590ee2503c14b83bd14320e9c0ca856502f600c4a30814f02fe5a7c19c85070a82472426695a70c46015423e8a7720ba2f52552c069034a06540c985650ab605ec01896ad06e64f4c4fc83a90e8a231460483b90222503c1718297154a1cd4b32972318d21504b4080250b3616b437a4c69899a569c311914f228a114c8a54c0980d206940c9856506e64f4c1d48745118a28645528c088ee305ec05c829f0ee130261de93d3155b069c1d34aa582f600c4a30814f02fe5a7c28385410ee21334ad386232d2e025c23e805514ee0cfc90891669433156c0bd80312d5a514c048807d281e09d450c859b0b46072c0e4861d04b1286626681950326009450c85990b4254d4252861d1f9527e696f853b026e4a54b3f83cb29ae5a044aa91c89093120c359847c8fa7153c22c4771aa1602bc98b433980a2038a0e3c34106721c0c187406980d2071c3e989f90e8e4bd429e8687154a1dc48ec87c88ee31d1c2c5848525ea14f408c8a6503ce0ad43b88acb156a199c37c864b10911dc63008c09181e15bc1e98771243e2ab2607d21f15a1302690f89ca954b1d1c97a853d07c214843438bf723b2188c552834318122ca457f89d515f52a963a392f50a7a0f845fb86870c4647642c584b9090a140c2b881e71fe60ad4a0e921f154a2b44b518aca97ef046417781e694cb046417183c494a30f4c24e86010a4e062c38d93fb10ea21dc43c887b2d1a1f7c426877d0882103420a83e909fa) (ReplayFast.packedGroup 6 0x115422786a50e421be43ba856f07a644a456a82dd0c022c5c37387350c8a5b523bacb3105ba180460746a5893e2c0c16e8601243e2b1a2aac2dd0c024c82227c455093e1fac80b813b0e86113c25b85550e424b4c3ed87330dce1914a418b271576032416894e6889f1d0c1ff83e1089e45722aacaff1cb22bf222ac49f0a621fac80b813b03162c643ba93fd278621d443b887909f213f48e187df109a397459882dd0c021a94206845108aa155272ec5310ade0f4c26e870908191dd624f85310eea2cc437c93fd278659ec1e991a910ee13f407894208eeb0b7430087749633127c09d90bb0e860da40d384b7074645324e9c0c9159d1fae3f5905d02762b7c571934f0df2450c57447eb9cba417429b84d1202e04ec2b889d315d22b7c45b88b915b60b74a6b93411632065c39087bd0ad20ecc224834715b2054c3f549d38a6e134456f88b711724d0437c91a92786522405f813f13a62b6282ec13b202e03bc1ff853720ba5a3a85dcae320db1be4a1c505d9cba127c57482dd0c0240be90f8ac29cbb1d0c25b940a9cb315bc246844307a641b43f787e508b1372e1f984b10a7a417421a85d3205e1cd26a0c6f903161c6c8d493fb017e21d48d988098882202258bc5272631117e39083d30ade149c9e981292a0e20048e187e910be117cb73870a93a746cc3f5c7eb0e063502172c069024a274c09d82e5162e27325f2c18b0aa92c5e8f3813b22aa2f9458b86f90cca1cfc43e87c701725b64b698ab497cb04ec8aa8601093a02e4b6b4b198df24a6c9ca8e5d0e7d212e094950685cb434409d91e71b9612e48aa82e510965b64300849d1cb2113e1e98ae485cb04ec8aa84b91b96479c0d38b1905ca113c1d18fba96332bec57f8601093a42ea425d3d3025202e409d915523ce372ca958b190c02127430e8abb0df2192c169884a963304ec8f38ade889f1274b6c42e58276455425c91e71b9654ac0d3844f16324ff4594887d23b21f1cb3c8ab515960e8c17282c7219d2c668f38dcb2a562f92227c18b2a56069c24e8b19099e15bc9fe8b290aaa21f4301869b089e1f1c1d696d128c60e8c8665155a7722ba24e9c069024a04ec4e991e727722c1c5888601093a45545858dcb097242ec5865155a7722c448f38b0707d6110c24e86010cca4f8c05c864b1851451629e84b10b19450e25280c92d0944a616280c7093e539a893c64508b9447e8d293faa23b1be49fe93c110ee13dca3b445ba432116c1f25117858a031c1d99107a72a1ef2882c1af2832428a881c4dd1002470c8f4885f278d43fe8f6870ca1fb190422650f7858a03fa868c13b139942ee1e98e58a1471234234506d893e110ca42501782762b72776c353028241b273fc60126e90c7e18f851e9c3314dc9614a1989f64daa09dce7f143204ea6a0c44723be16ba4e7c3cd248925e696a8eec90d3127c081485185720eca3edc7432a991dbe201880688b7173c14d41a9869a332209dc13b23ce1dbc22d83550fb605045e58a370352129451b81a718ea46ec06382c900ca4b843ae81008fb7116c1a6876f027614f48f38e7f032e05042b884d129ae1c84a0093411b8215a466481a90892111c1f981530a3e477c4e741a9946e06a4676445b8fb61dbc09d853d23ce39fc0a08721146e129437c81a919da0fcc25890170fce21a437387350c8a40bc82e85f910a2019421b83d108b521a60a085350e1a219c92f816d00ca5a6c01e8436835312940d447db9cfe1c844bc41a9819206a23b7c13b269e33ca30ec56f0c02541c38991c309f6217c97941678eba03fa09dce7f028214d430e834306aa2f2c67486f9027633cc300849d1a8228dc036816719de0f4c20a92e10fb5059e29a90a30252059c3b7875723d221a420a8e190e15350605c8c292c8631d209dcce90e421d0c9dc92d30e6628dc37386450cba127ca418cef214604eca0591270d861aec8fc461d9cfe0504868861d217628dc6778d4119d142ee73f87212175187639081970ae202e49e98c290c96187483c84d7023e435664c83888c3b02d49e9819701721a1c390857109a2481c2b481152e6616542ce86350c8218ec30e8389070e47fc88b50d19cfe1c846798ce90e864ee49698733146e1b9c32290bb093e520c67750bb8df2428c094813b2e6a1b9cb2d948d0e69428e29b9575223d39fe6a288331cfe428c8f390ba92af4e2c4ab50bb86a6050451a82dd2d75428e73f83530df24b8466d909990ba4bca73fd09906a6050473f5099a7723392848cc2b1862180424e92f307a64e9a836c9f9190106a6332954f0fee1fcc3bf88790352154ca02505d89620fcc29e94b3250540be2e785c50869405e29a880d25aa1c440b685f900ca4a0a6a0c4a5202d34fe37c91e7277234ec2c38d4109724bcc69f885d0fda4b9a816c0c70ec252fa80bc3d3261d40265568eed8f820eca610c3530a6a1be46104e838166054a73fca3513f231ca72ec0bf0cc646da72dd20301fd39667e292cd1f95391e42893a10edd38661e886e72cb5372e25c92069aa709dc8124d45828232be9e18cd8993347d41c14c698df60d1c3864c098b8a1872556c353101a4b543d693752322373c934831706321b6c08d83030f4e070a092c12515cd2a9637c885d10d2480494d87c70e7e4fec1d982a72dc1036e06d91f0824b04940348cf11433)) (q (ReplayFast.packedGroup 6 0x53cb48812b08be1be488b8cb7228632fa22fc35117a504ae095812501b614fc2c3848500d2217c37c8e59109633cc6648ce90c02117cad78cd919da12e45288a369097036cb3b91e71095217e095812501b614fc2c38069029e25041a1817f030604a4032885f097e130c4a2485f824a036c0a7853f12820d0c0c1806502fe04a409580691cb2217c4a2cce92d1633ca4a0c12b0a4e049406d853f0b0e12140348a63097e235c261894102524f4c69f894519e5298e092814f0256149c06d853f0b0e1214ae280690e86217c4a0812927a605fc1ad8cf319b2251659486030c022fb24a0c52719e61874674485f81b659dc425c069024a036cae2812b0df21d0c6798a37228633b23e9c3d319d1119e22182d90c064d32095c12501b614fc2c3848502560d441a384670fa6332c42584b90986333ca458cd4909704ac1a3835108ce1f4c665812501b614fc2c386f9090a57143a18a33098e3354528860108be331a3e9c12501b614fc2c3812b06a20d1c23384850fa612e446b84c317a22f5ca458bcc8fa7049406d812b068614fc0a7818300ca05fc094858706a20d1c23384852b8a1d0c3e9968b14720b74425875d0205212e51c8d4127291f4e2938cff14862f1438487d288cf036c09291e7269e59dc37c846729b228cc66a9143199d119e5e889f722862f5a095c527024a036c29f8587090a298c09584bf0972130c42584672916180430e8b2902524f4c66f4467824a036c531853f0b0e04ac25f84b90986212c37c852709b212144a28941199633e4b5096850e7e034443b8467101a1f7c05c82d32121212e37c856f0a4e133c67f8cd51a22051c22183eb17ca59cc67287fb10964f4a095ca630a4e049406d853f0b0e1214ae2812b0e86217c80b855505ba32e4665412b82561b9c531856f099e049406d853f0b0e12149a796770df2217c57e8a3d088619945f2873f146a21d439087e51a43449c39a4afd8df20b748a196bb028e333a42fca43222e3202095ca630ade149c09280db0a7e161c242812b0b12217c57e86f9286e1c34094885d27a6480494d873b27fa154c8c48d2090bf149c37c870d10be470c67f83d3100104ae531856f0a4e036cb3b812b0df250dc386812910ba4f4c900929b0e7e1cec9fe86650aa64624691412b80d2049406d934f14c615bc293815d0df250dc386812910ba4f4cb499201148604fc09592811a4d298e293812501b614fc2c3848514c612fc25c88d7098634d4ba586f916521c4442e929b0e7e1994b50845f19bd34d62938cff1a222f5c1e986f907d6181c20691eb0e21298e293812501b614fc2c384851a6a397453190179472180430e8b2902524f4c51a4a638a7e161c24294d92cee27dc51e82d914c5397669a8e5d0aaa5b1463b4e5d85ba036c09294d92cee1be48a193210c062f4269ace591486049406d8e59029e136429f8e5d19fe0f4c69a8bd706b605fc7ce813507c53976a6c967717ae344416b80c9220e4d9272cc12501b61d0cae24afd8ade0f4c3008afc9b97110c8514d41818e31da4fccbe10c06351a095c3470df6149c2b7933302552006293856f09b904ae0a386fb0a4e15bc386885d10be48043d591c3035e0c6418b80c902551fa61ad8bd48fa7127c37c856f07a61374172c7fb10024a6c3f487d30e75036e4fc82e501b633f48948c7e9a6b0b5c303932093f31be44fc80db19c646a40638c7e978702441f849f9824a036c17280690e4227e437392d30e6a2f0c3a54cb9828e5aea5e1c6c118fe445c1a1835117aa0244b524b198e0a4ec24fcc0db05ca04945e184f709e634d469b8e5d163202442a089f92d7632e416e83f11a352c6672c8b192d7534de0648443220934d629384f71a2a04dc3ba8bd505ae0d44b5d4bc385ca036c69a8bc31cba1be438690ff101a0b74a4d8d36978701a469a874b25a61c8439985cd024a150417280db029e2f0c68d86f90eea450c09b8d0f0dea15cc1f984d50e06147a69ac1250a82036c1728d410df2372c048861b29be34d472e870c9a6b203442e949b272a032469a4e5d868e334a6e5cdcb1cb30d441a38bde9b971be4077870d21fe2034a4d90f49a8304946a081371a2a04946a081290a82036c17295290ff62f0c048861b272a537c0648d0e9a83036c17281250eea2f0a607c28f2bf12f0e5ea86f905ae0d4487f4b19858a0b5c5e14b1784ea503a57ec53122052aee0a7835b0301274e09b93568fd74b7c1e595ac88b302bc07640db85ca290409280690fd6036c2a0808d08b204a4097813512aa256468a86f9099e149c2b784f91a1e110c5f28ce3015e5b6c4e794372d361b9c26087b18e964b4a27cc3f3096a5a6a22cc0b927a651a41a184f91866338c68d8377a7fa2154b3c40db824a1fac6c786f906ee04a409781352cc6255468a8cfd0ade0f4ca8387fb10024a6c3f493fb0e7e153c33180af08b25a54242848701b6343a1bbd3d3017230cc671871b27fa0e2c43a87b106ed1fae96f83cb12aa56b23bac14f01220d6c8e544f9a6ae186c905444f86b6514a172c06919e104960348125089e0b9222ac0c713a5113e3f590170276113c22a84f90df2478457484a522862b6c56f872115c6372c2fc902e8d4b4cd415844f98276113c9a78ade88ab1be49e191a909f2031c0648ae50ade2b2c6a08ace889f1fac80b813b093e) (q (ReplayFast.packedGroup 6 0x19440a793b9128a02745ea8be3180356dc40b929b27fa2f225f1c3ff09362f8c041929f0ad6300282ec53119962ca45f34c5d80d2300a4a2c09d07fe317431186070ca23f6c3a5853f0b0e15dc05c806920ba251262ecc5d0139445e9dc919e98bb4ee4303911706a202e40348c5d05964c8288bc3510c0e14c46654d81a8f21f12665c6f918261c442a3947a98271be49c0476f807e0772328c6510ede304c2bb80691541304e04e83ff0ca24ee4311835118251dbe1a98141013a061e29892e10ede061c9804c138c0e0d9c7d0476f86a6050429886f925c24ca442e87692726153438892690ede1de2328c09d07fe19443a586231fb618043038c1317ca2aa2328ca99013a332c1b38d811536445c1b48fa70d0e181c7d086c50d8e1abc35c8f9f1efe3e947d1849b059618a4328883d0f6e45a41c883ae9b030d9c691c1a707463e6a665c74f17ca2f5254cc35106a62a6a04ed1cb013915569dc855494fb1d2c7d344599d523d441068f64813b467c54c809d14ea1c840cb8dc1015e4f4c0978135026e02e422c8541139e5a6c26089d38e96381c8b044599532027453a89d308b129d639081971b824f4c0ba92eb022257a4a0049d39532053c04e93d3026e14b453a88170e42065c6e080af13a60d0c1a88183128e2f342839287272a07d405f806294eb463c6c0857c93a702742968721102e206c411880d0f8e1be49ca870d076602fc37382b525a61cd408b86bf0e95116667b84590ee30d1c66544598a5a03bc2b6857d102e206441192010fca1f1c665814729b6462469183b314ea1544242828708b902768cf8a9914fa116404e8343263a04fc9e1409d8a8202340d389d307423f0c7cd8df51be61d2c1b08e3309822a8c30d82f30ee20274abe93b693a711644e994d92bae2f4c63e82bf2cf5116622c8343068e4c740a78cc6954b0e847e14459a23a150404681a709822a941d08f9b1bea37cc1b08aa307e21dc422c4aa58a5a150404681a7029e536498e83a31bea37cc74e92531eb631cc5e486f9154a086c38849d38a5a274c3f5967d29b21b9c52b8930a23b44746398ce119ca463c93c92a8a23b24d43f54a7d81de44741a3835119fa336c6658a7d23c1447688e8a989b0315b46c0511d99b633f48f0967d0dce44728f0d5d719f5020e29d8082a3bf01a458a4a999532472e8f391caa39f1be4a8051cb8aee01a467b51bb8c361d2a54cca99233d46ce3498f9ea33f01a468351738de21b9288bc0691641389e1098e269533445c5f2852d017245a4428835115862b8437c856d0afa205c94d93950e7e2a643338ae8a2d314b43de87c5202f4a6c95c9016a2cf151c9fd4851958621445574a99817e13045518a990df24d9c39f51619c0a50728aed6bd2425116604e8458a2b35a2440b4aa385e6528a54cca9901a22a8a8abc1f52d39455630182d90d45453695f8fa8a287073c0e68380a2533afc1f35127807e4b1a88bccfd17ca2b7a884c065025205ea883c3430e2144161f58487081d40be6748bcb205e3322334c66918e9440e0348d6e8ee31464284861b0ee143d625d8f86a1a3130421e50cf896a2c2c3348ac8a19b44240fa921b0c2e097a85dc9cf2de1428e1fb80eca12305049e18d3c8c3b127430e505d85960b6462f502f8a62515a80bd52f27f53976aca924d277d396e01d80a5051e588413748538dda214c30547a79cb606b2181c3030f4e07ba72cc2c5020137a62cc80249a8312a40814d3f8ed249a2430c8612d8251b45034d3585a20ec2693c0e91e29348e0d783b3017e0ad408b4cb98b86076265bd17d08992fb6243945e97cb14b437c814125c20b7c40b926f26512f460cb929495fb2bf46c2860718092bf6301860117e529f65e68a392db214ec46b4a75947202e46154a63858e0b14521412da9ae04b4b5e4a518df6051c18b87af25721df45284a5798d221744339201257229469379188945b14b4a7f42e18df60d1c0a383190e220ecc17081ae94073e44754821f1ea125061a3835315b1212e1a8812b85ae0eca092c48927ad036e296834729b501a6034812501b614fc2c3846702564b7c09b92c30796174c88c817d034a59fc0ca94d71276429a095c467025601a467744678256049406d853f0b0e121472c89412cfe119c25c8d1719f6522c6864555832e4f4c05c8721025e5b94b0844678256119c09280db0a7e161c42589412cfe39645018cfb0aaa28fa501ca7d222e32fa4a0c12501b614fc2c3812b08ce212c72c91e72cee250496f813729ae0f2c0d296812392256c57e888c9283049406d967723ce14fc2c3812b08ce212c72c8d1715fa28fa425c343068e334496f81371096217e96f9443026e00dc0bd484b884a05ea233ce590256049406d853f0b0e12140a784672dbe212c22f8d1719f6235c3008a3f05ba487c63e484b824a036c29f814f08ce5b7c72c812b0ae2212c1ad88d702fe060c03e8d1710be33ec29886011282295a42fc1970e4250046e092871bd245f2425c12501b614fc0a784672dbe39640958587090a571403486251a2e212c42f853f0b0e02e4a368945822a3e224a0c2dd2641217e42582ff10be280c16c8a2c90bf0b747c4484b8c025d3a233c125029e396409580db0a7e161c24291e72cee5364b48845f1096280c53a846714f9212e72c80db024a59dca6c853f0b0e) (ReplayFast.packedGroup 6 0x134ca584807895a5d0a3dac2b907611d3616880fe8d3b12b42c045438c021a72200d13f210e09ec86443038b3216ac37a42e1860a5aba165d19115b9036e1a3852d028e4a2c1d980db0df64aa416c82d3059615f42c085490d364cb48c442cb8df6051c40b881b24021eac40692c1035e0c6438883910096177c3a687b4831314b452b834714a21b6c0a3928b07661bec0c4857d231e16042a4854323121de440687ad100e1c4418c84010b66177410a885283130d1c1d986fb028e205c40d92010f5620349609189035e0b8418c87110312012c15182cb0bbe0c0a69ac1411b9d348e2b584dc995f0e2c69a4b098c3610d2583c0c928812bd63d9878e954b0d5495e455580da0402206c0c703590fc639987310cb21bd2041c60f087101e603c8083081a2c1c1f885310aaa35b46b5853f2772161c2678d6f090a12e437c8d6907d61994b65941287e3103404183f123ce01a46af49b18a2205349764555881a01a2227c2c3243d10561fc851e881b10342aa857707e20ffc2968079010633ac6778cc9093615b4267945d07a6051c37d857b0252205c40d8803101a0fac8178ced0116514c1a192f30e2233cc20184bb28c63bd2206c5550aee0fc403c80830a5a33ac677849b0ada51741e9857b0252206c227880d0fbe2f2c303840d136210522aac08319d601e42bb83f107fe14b424d856d0af6206c40686f910be2bd4b3e43f181060fc42aa4669a34a06c21f8c083154a33ac2b681a700f22c1c33483f1010614b465784a10af6205c94d8cc92cda31d21f8c541011a13045848aa30c360fc4050920b242a03b2584c54106c24d640c1851b2d36010421b4669810633ac03c94d9160e023433484c100f202342a0814f02fa5364a9d81352d360fdc03c808312764eda583c08300f224ec3f54af98ada5932552c08319d119a60418caf0a5a15b4250857b102e1fb403c854126b2020c09a84f90cd1274e28494489363019427d910702f525163019376907b0f4c3338fc681131274973866508860fac3f8942f0a9a201a03cc94500f21a1c041808916121be4034856d094215dc2969519265e1d2c57c881710364b4c9e987ed101a1b9c42c870b0bf218046b28b068113020c044813b19d50226343874b1c0a381c4e980b9283901e64a28083154a32bc56e8083034e01e4a9e80891a8a5c8cb1991b08113023c0578aa30a7202241f890a280f3020c2aa80791a8a4f4c0948ce919d65174677407981060bcc2688f9d0e424f4c0cb80b9016a26c409980af1b8230a490d8829280215a49b48079107a045c25d844d0b3a194c320873523aa0e1c8ff955b24a120f603c80b9032e1c84179805b193220f469191ff070d3e7604185552dd64242552c083154919a63348cec9acb023c8678438995f23146b74a7d832e37024a2c945010629f42bb8b1180d233aa53ec08311ae0d9c3438a7c954b15dc9dc9102928b020c4a293b923ce2c445f8973d1ac9251604188d715ba020c2aa852d13a64f4c094894493a705040418cae91af2b741aa8bca90a309fc7b5455580d235b2233cf5104123d9222fc8511f4d061e163921e8107117c0c38467068e020c0348d07199a027629f88d68107020c2bb89d3030e117c233834328a604dc0948083013a14c42aa8a75102e206494d91c3154a4ff466e4aa58ada541c94f8ce08aab3394aeb8d1688cf117c0c381a7154a3e74233853f11ae15527cecaa500d2020c04e8be30c0214c45948cdc97c701a46844aa588be061c041809d034e15dc3a58fa706b62f8c5524ccb83ea018a0c3c083013a061c1a98ae9017218045578ae105a6192c034856d2475061e041809d0a6202e40c38ae90c024c8466582d300d22ada600c38b05a60ec25efc11f2dc929d625385808107117c04183431802514c094834705e64ee404e81a7026e119c8a683a314ea2f7a691c25f04ae185c90d4c01a772117c179808306a6027457386f901722abc5708ac30936505415c90f515c521467c883ab1f6d020e88b808310a2117c04e8a7517c52f9e42e901710cd2f8e9e98129026e53b45efccd117b751746664a7586b6053c46b85092d3e1414227808b05e602e4a008135025e02bc866802481074ee4233845f10a2022c179809d0a620ffc0d38a7507423a7437c8ccb080610242058fb92b6e205c9ca9673017e04fc041956294eb214422f835b1a45061e0a0818690a34ee4233916917ca02e44284945a5924d742a496ec907b1c840cb80b921a920561c887b710791e5640a879488cf119c683465189da4f6c961445f813a117c4a2865114ea2f6c1ff8c5d0a7e161c31180b900d204545dc8c0515fa0b4c7c44bdb8aee274e05c89d294eb25145ed8945013a117c53a8c0097b701a45e74a75894e2f5a22fc09d0ca225149dc845f17b631745f1853107fe29d49e9813728c60d847ce8e990812332a5edc94508be2f8c5ed8bde97c70d1c5e34bdfa7722f9ca448bde97b7117c04e894517c656dc40b929b29da4ff45ed4be388be027432889452772069c1d0905d17c63e6c20581731d39117e04e8651128a4ee40a7911d18ba45841ff93d3010604a422f945d179d45869dc8c5d22d21be40a7853122c20eccadb82b5102e206c9ca880d017e1c34373872114ea4b4c39a86bf022d458629883ff1996102c2028a7501063a7ea318e9ea23b)))) (q (q (ReplayFast.packedGroup 6 0x1fec3f68beca97f1d1c2c554b3a54615fa911c197244656726a0c06d1a8152c60a083532d7518ee31d844ca89f06441cb944ea763429c0c152218ce61c6c3a0447788ee1a0241ac5b524410aae2f0862d05564ec22c7c78d0f2e48142c788349a6f050469b50938df21cfa766d09308123b32a54c6f924e540c62049030a9473d9c7c0949f84fa3d02075c66701d64aa2a4dd0cf22ee1b8c2b454938122471aa48c2c1256950ae0a6942aa9174e1c2be47dd8c061f72a42d6c51831520e00b801d01cd51fe5bc83d316fd51ee26a830e9afb052c8da4bf180aa57da52fc2db1795297652f8d7d059232a24fdc2c705ba28c2430ccc5058a2a0a167c86118520b3c5f882d513f50b3e16682cf14b90426084956aa8f318145355477829a491aa39c6051a0132de65b85689363053c0a5839c829305244d8546d8d960bf2a35c6670ce63192a34c1b32e81517e0cb837f1931515e08381b69c13009491c8e08a3d70f4c8f5524d8cee51c20f8c02703e249348ba54078ce6032ca038738a3c31fb494d91e126d5513e0d2944d807226da71dce3b27a551261ac92f0a88312842bf5439869a4bcaa1bd02f10f656d2a16c77d25650ec66c083b081d7445c3de40d187d6034407591f6a8430b1ca88541980c20802a0bc53f0b0d4cae95f8816a55b14b497c93fca20f1ef488392ad253613d4995541587364eeaa09c39f277550460a6807f238d05a60a1834d02d1216e1a2885aa51b1be41a9928ca2834504812827f2111484690893f9a39a205a9f7d67b0d364b3292ad2550ca149ae244932f24d6205a3cdc79b10694fa62f5922ca7c7114c20383d8a7af09d433046c9863a07fa257c68b08ca12ba20ec6c9083a188a6f9cdf51be6147a410c28910414f1e1b58f6ca78b1af492e53bf90760762515c0f508ca28aa216c42d0c45075e2e0802b03ad4ec60f7800504c94eae3a2959d25a61c8441893d3072a53f471253a9868a543297ec53325f94e9e077806d191d4e963a494f2a743205c94d95b4a7370144ab54199833206da74fc4d907a63a7a9cac74329e54b7643e9252835b03440d692dd2d714e4e88182c526790ce60a781370a76064493a93bb036e0c6c0be813900a20ce29c7c48b2d094e0e7758409225d4e061fa843aa6f7007c00880bca6ef007400780bc944b174ca1942d985b20b5c16d8ca685b328bc16c8a24a6eb005400d80e6a6cf122cb4353618cca4afa9abc29b0e6a46c438f8272a69b0f44abc843aa4e714b4939534b894649bc951d4a901fd3d0e9518f42a687149c2968d1481b3036448d8919004937a60e48de9245d3abeba58eaf0c0e33fa9a0cc7d18e61c6cb205329935e4ca451d41398a7604e4b6e5333832215d405c826b24e2066c2888c98a65b062c0a381b09bc74eec0c895432aa6378a994c4a3095233da990c5b503860f643e5878ea6333d1413b8f6aa61f014404a800b01cd4c0e27b84fd08254c0616e91ee867304140508093004a0ce40cc96ae8c7f18fc13852eb9bf237ec2b44e25832e389293dc57524f54b368ac92c98a5a160295fc7ed2536494a386c53506a61c3295ec359264d4ade0c89429036d4ad60f482b294334a6c3f6867314321ce2151c03503c5012e02582a303dd40568009015042a3f9a7a1cf411e8608ac7a552af832206ea951d2a3044208747d052a39f1208947bf5281875225048c5527d8e020c62938c63f04d949be2b684a30afd49ae2b69466a4d312aca5f455589521552805c3a900f10d8e8058362a4cf06441cb955527a6378e6f19078a4a711b423584fb2821491606e9670a47b146c0db523b86b24c72075c5530a9a03ac0d8446f8e7e4bfc23752338ce60b14b144551902e4a6c9fe88230f8e1eac40d83530df2050c18c873f07660a9455641af835e06b427e84ff0aa2154ca16846ea44310241ec4fb99f7259b290ac721293d48460c5871b26f616028b0d29b2402458288ec4971ade205c88e502da05a1dea821d04306c502ae2b280aa85c3148ca93419f833e0b82691c5231a451b9638186e49b1f14b46c7520b8a4a5452901c1052d2d40662a096808c83190480c51ff8a6251ca8fcc499289d47de2439572a3eb02d4ab651ed82a24fa28f5c52524f91db6243876ca3c313ec3a051cd83164a6c900871b24ed472e1a183b2a32303240638cbc9f8f051c7e35103a4024644881511d8192125c88e85810a92151427981ad28325cc28c8c0c72dc14626a0690f6a2c306b40d78553237144fe25495b6a23b125c2bf8d6f102d445e900929b0e7a1cfc2a9963aa20f1ef43e2928b25364ae4a9791b8a2074a6c90091b9294943de40b857e906f172c41b50f5a99a3c2c39a4799860e1e6286aca0900da2ff2867c4d709aa0c32866c73f09f6592a851ccc50cca32f2848d5451a25421e3b4816ca0bb0d248e64f9d80d63e72817d2b90efa4a3c2a49392a02f14bc0a08701296a0b7c2a493289f8f1c049944fb9a8d621ea7cec34902d93bd600c801f079a038c23e4d6f8fda48040648d6b835e06b427e93aa97cf05040d74a19891228620d4c1a915b920062b58d048cdf14b45f340cd819a19bc2c8445790025b9c22b4d45818e43da25ac4b52e1d185630a8d44981f0f4c9e241898076303a06dc0db031135961a8933e9a8b183c2d74a57868e0eca528c5f9220d1ed61c587b490a7) (ReplayFast.packedGroup 6 0x3640c3954312b22554a288a41029646d463f83391a1e02fc1f5849312860f424a6c67327cd250e9488cd30ce61c04a1d846c87a3061c19c80d91a1e550c4ac895528a2290424983eb029646d463f80bf19c60f443f988790ce60fa638d873c87a331fc339846c81b32534aa18137029646d405f83d101b2125c1f48cef18ea19cc99594ac87d3599c977894d01b2125caa1813707d234646738cd70a4615ac52843e9892e14b437c854f26820dd624b8673280e1cfc2a395b081b30f444d6814b27760fa429180d903960724446893b12864c740469667068601341da893512c223b47558b2881b326b4aa180d9128e514451c40d987a203642a09543029615d404694512c7e16ac49f96b725de0dd206cc3d101b20fa42b58523129a28dc9779667146628d4380871b15f25344242895281b3550c0978135029646d406c9451143d036600f80d911210f464a689ad07a212142448497135e25244a9c9531c9e22424a9d54328a228ea1e8c94d135a052c8da80bf07a20fa4a568817257e19cc50f8919123626d463b43e9aa8604dc4a9895128a228fa1e8c94d135a550c09b814b236a02fc1e88cfb18fa19cc1628d0d0fee4b721e8c94d135a550c094814b236a02fc291856b295a4f9440b882307a21fb495f86650ce631dc1f482d71a190fa62a08c81177a536430d809118e210eca8f83e927e534363b187c70766471c080494d935a550c09b8339029646d405f894f129a33e4686945118f628f472c916719da0b1468a51c7868601948e351679cb20ce4aa181371a1a15ac29191669cb30ce4aa1894f129a514451e84a31a053456a5688230f8e1d8c72c80652396471a4d6c339135a550c4a7894d28a228f4254814b236a31ec09b8d0d0ad614ac05f8d1519da459e9779667199e337c528c7012a3126b62479543026e052c8da80bf135a56e4a5685470a8a56fc3f98c7d10f257024d6c14b236a02fc40b87ed07d6123c23689ad0ce6320a4d7c48919ed26b6296848f0a9e56fc3f687f3102e21e48b3857a8a9f14b437c854f0a8a5342237c67307d6110c2374339830e052c8da942b01be0ce44ac89552a0924ce3d6934486730ce40a591b501ba037ca1589ad08d629444d792871122246c4b287e9126526be19c93bb08d626bca6f4a51935a0ce40a591b501be50ac9dd89af073e24fc94393d2935f26b40a591b501be50ac4d789652a0926be4d689af27f621ec95c918f029646d406f942b12a654124d7d667029646d406f942b0e3624dca8249ad8672052c8da80dd111a246449889610fd224ecb33893526fa21ec95c918f08d625423f4c2c5068e16b68b483b28673061c0c892910672166c2d185a90b5a255449a9193255a15ac94a8950867326bc948814b236a037ca15818727760644528895919c64a1c38d927502fa34741a1835b06361fa419c96af268600946098087135929464d792912776052c8da80df285606442ba8a5124ea05f418d83272d5e5adc018802494a304dc943893712a647744b249afa522052c8da80dd01be50ac0c38541135e4a1c4ac8891128e24dc4b284a9259926be2a0853b269a052c8da80dd030e02fc4d78d1d190629146808d19095215ac52849af8a8214ec9488187135e33ec67e8cdb23bb15ac95649afa69a4a440a591b501ba061c05f89af0a8e1c6c6398a3519c634562548a50935f150429d814b236a03740c393fb10f64ae468a8a41147e52b44d78a3a9a2b21ec95c853b269a061c89f8c7f1a2a0b149ba8d07030e21e43b088770fbe052c8da80bf23ba1fa46f0817aa6eb127c683534da5224eec1cc814b236a03740c38cf1146e336438d8cf527f621ec95c934d0a7615046778ce9095252b29a6d3bb0732061c678814b236a037ca15893f12764a1c67a852d2522336438d819124ea05f41a1835b0636304c5e596af0c0e00940438ce894a30b14a5947dd8dce46c2235c1912529061e23581870a7e052cb6f895312a24c4a235c1872a0e505c0a591b5017e4d3cb3b96911a2e34149b38d0c830f541c37c9417090a052c8da80bf030e4d3c8f39677269a3424681894914761994a8692bf10f2211c3f987dd08d62f3c2a294d914a14d360c39677269e541c37c934d2a1a344497d8c7aa69b052c8da853f2a0e1be40c3856f269a479cb3b956aa69b21dc40688752386149c80c8051282201740948343269a137a528d67723ce052c8da96530a7e4dd443b880d10ea470c2939693025204d4050956b09be273c028941107a2294421d54e7a36a006400f80e6830f541ca0b818729d2550c43a812923865404989894b29ce251a0c3d507282e121429f96530b12542467c8d1119da18040c38c7aaa1314fc2c49507282e12140a591b5017e543443c87f32a124d9c332846d07d633daa84d5070a7e1624a8688790fe6505c242814b236a02fc67f83eb2a1211b2a86c6f90e7e1994a84c6731901541ea0b84850a7e052c8da80bf0b12347ca8396771a16344c2218665271e11ac38087f319ae21e4948873d0e36339aa83c96112ca4c4ea0b853f262616240a591b5098e50ac06f9505a50e550a73ec68d0d2e39f2a80c4b11292482c4a154e9829646d406f942b282e12dc2ba9543026a04bca74802512b62464a7fc6f925f553a6a0093fd126d539e90594e18252550aa6fd3d3073d536e03d881e97db)) (q (ReplayFast.packedGroup 6 0x426222cc45917711d6e3808af88c8f445c94b462f8a7e1d2494245ff8ed24bf22fdd40d068a4cf22eed1cd2719031624c80c4862f4a6c3f68665093243320c3c0bf037d012e025818723ce28349a78c35062e505cb3b91e7269e571416e83a90bf630ba27ec1970e424f4c5ef81352dc50fb650a806914390c5eb298c28830f012c18b818716a50c5e62c857700d23142062c665135e03240d7404f85fa3e42025d4931852012c55a80c518b2013c02580c518ae524c61493b914260b1460c404f86a614d437c967b296231145a992911876050c1d991ef21fe1ef43e085b30f564a6cb398aad0632424c2ee804f20ba19cc3b340c580962ad4a498c29290a3162025d4932946012c29e8c2923ce59dc55c89c905ba161c24288ab115e2adc2bb8ac100d21be43328a8701a621dc43c880d0f5a1fcc426954f26d61a8cb3a9155017e032c06284fd09e60fb42ff8647236a055c558834718d249f491483168097528c29e94930aee479ca7196770b0e30a4025948518cd012e614848500960b7434385fb9832574c17e946b1f19034e97d8c188097285450b8a1d00d21be43328b010df230a41a9844310ba1f8c42390ef0e1a1b9c02585470e2a3482025c6e70bfe17ec614866522aa278437c8443110a220ca02942f10ee21e427e83ef0f5a1fccaa780bf236a4abc0ab8a0f06320c5c36d804b0c8a46c41cf404b8cca110cb3a82c700961e3c3c9880f0eb6034c317548586a65212a51d34f1869524eaa08c2aa92315dc55b8069158151ae230946aa8774a6c3ae52e58a664b9269bc3eb1a6d4eb6064849307d605049d692fca7e730fc1a68ab8a7cf28741648c6ea7cb53d4965537596b62d743008b5287e30e2436f83f08487090caf94eb19daa3b041048eb0a69b167c382830f06794d161ca83c0a6874154110904ca683413c79282a920c91db61e9876ca6673cf41108f5ea643087c79e52b789ae13442b09078a4b30c8caff4033806604f2915c04107c5483e0ba885908753e760a18f9ca40b4f4caa183a6887f07fcafe81fd0b42002421f4f7983224adc01c81a49def0f4c77b42c189464962080ce7124561cda06ac52f00d60b0424b80cb02021d743b087ed103a0352405c3eb10153dbe397811890a318c4356866082c721440b18645254d08c62e4943282c708c40b1828104ea218c7d54f698a3e0cac22247a18bbe182c3d092049ea700f4a074f3584ea4d023cfc53b257509267838f8d08ee3e1a118c16304f60a04428864504ea4a9c7c0803b0f3e081c123824904623a6c7d78f591e6a0aa478480a1020e02f279ac5df081200a42dd93210386192cae648359026182a3cfc64510a21f2c953460d84ea07720b1c85104ea3cfc0b18f691ed600ec143920f1ecd058e999879f10a23cfc13a83430c1a07740ef803f006a172c79a8e932c7a3dcc117816315351f2e13a94028c1b214479f92dd10a23cfc7b582871ece09247b982311ea6177c9998f6f048e3a4c014879f0872081c2dd83ff0c8a3de4384860d0e6e20bc36587cb1a3e192c41a5243805a490a999c8511e7e4a6613a88628f3f214479f82750f3e218c7b7479f90a23cfc94c93330f3e09141248f731d2610247b492dd1ef21c24680479fa666214479f82750f3e38c47b9479f90a23cfc13a876f25323a4c4288f3f04ea48347b784091e6a07749158f7909b61e7c67d53418b96525a94cd29926673d9c1438f6aa65700d40ee529990a23cfc13a9298a633014c0b98092a607045417e411b8236584a96ec2750bab1754a4b52a79e7e3d341408f44a54315c43a55275807a0f9490983e6a4b7496c428c28910a1496e7ba827d1f61494e35e925aa39700dca464f6d9eda459e8b394a304f24c628e3cde504ee376a8b3cf6d1ece3cfc7bbc2831ed53db6a8d8eab9c8e3aac7ba82791f613aae143827b1ed53966371830e9c8f3d9c7c582811f0135aea2895429a2b050429a83530c0212ac0368e4725f9343632e959c97db4c0c97e4a51a3ca207a4dad44307c526be3bf887d0ef61fcc064866524a51fbe20691a5254d1dde3f787771ad50f6e2e183db0fa207020eac1d525de33c24a1c3eb129907564a1887d0f8e21e43b081d51a364a446718157180230cc63f82c7236a02e405f8a4101fe1294683494383aa346c9488ce32b6a31fa0ead2912846250c1cc92a10ace1c3c61981d5273a3db24a1cc7f128629049488ce319e20b141588ae71a3a26b61a9967a92a700c404a4943a52231fc0ab92ef236a33c406e8d0f0ce631fc99980b918664e7415c8f771ece1ac408582f31ee63a4c5ea95c904363d4a3ddcbed24151e7e021957a8e1f1d14aa6446d80da124c07d43d1a7be147a1d6d1030eba529a0c0c1370a760602158c14b236a02fc0c383392a8603644ac89551a1e514463f8a41056233c4977966719a6338c380871b0ce61d0443c87f30f3a52445ea804d292633f41b8c3eb092611b2158c0d9030e550c4ac895528a2290419c8d0f0e1e03640c3814b236a0ce415884fb18fe343c05f86730e7e21e43f987ba856303640c3954312b22554a288a41029646d463f82c50672343c05f894312a611b43fb87f30f8e1e7c43c82b101b2061c4ac814b236a550c4aa8ce307a233f4a288a4118fe0b1419c956b28220d0c1d683710e79254e0c380d90672343c3398c7e87a3) (q (ReplayFast.packedGroup 6 0x752280c701009646d4b8b80bf0a0205743d685e3271e241c6b545e3921a241457c88f08a03012c0ea8c2d271e318a279c04b188223dc47c8d6b27be5c5c0ea409d813a034a0eac04f03aa13cc61c41d58e3630b42b681d52cba2ae20eac4a10e3614bc280932f187e205c33291e0813b075402783a9073e4abc05f80dd013907560278157236a5c5c05f809d813a30b2069c04b1865022604480d303aa13cc0258c330a021eb42f18905120e35ac55b47ad9212242c6b58ab88bc715b49be887b257212242bf4501a6fa21ec95c852f185e4c3461644f3809e012c6258c4718921c0457c8c1c83ab034c02791e52e2e05440ea88ff11fa207a0eac04b186607542b68c6083ab4df443d92b92e2e052c9478aae81a7013c02580d3188223e447b8cd5187a30e46b58ab10a5e178c40b81d5187e12ec06e9567255e0bd41cf41d58e36286460d40d3809631b46308157236a02fcb8b804f013b30bc244809d0fda1fcc40b8879265e13d457c873b0e36307204ec443091215b4aa784690ce613cc27d951918390226044804f00961be404e8c4b1872311c0ab8c1d2e2e2be4624409d809602740ea8c40813b1c6c9fd887b257214b42f18c2c81131bec025804f013a034c04483cf121e49ec4818907258a14b438a856d2bb2242a069c6fb121a244448088fd120a14b49be871b0ada21dca6887ad09122424b8b80dd027e052c55188f1115a41745dc40899ad6022204ec531009e1bec02580d3013a35ac02586fb009e14c404e80d301110276487927b120e1c5404e40d3921a23f4482871b013b15b4b8040898626013c8f28191009606948fa8039136e410c1cf83a9262a231462f404fa3ca06442ba872128024f4c53e8039103e26dc26b811f28be0e22025c09d0112202c02793b9186a1c0402592452772203c3a38c290a020d1c979885d2536034a407c04b248a4ee4ae292850b16142c290850118321214a108c29232e203c3008b2927e60d348638ab6901f313462495af188d14066378c672b5e3182237c6011825013e044880b009e0ac43a38c2900961d0c2b8846f13922b0455f88ab183111be614846f143a286c4578667141511be1ff880f00da1c849e9803927fe36cca07404f813a0224405804f18524bd42858f78809f4db41d4804f1392287494281430df614d428591b5017e11bc942850b231a140c2b8941d073d11be3978a3f099e162c242804b272a285c50a83eb08861402027d36d0096306416284fd158211bc02744fd828613f2027cc19058a0ea4027480f922e1c04407814325fa21943b496891899245e4078ac118de050c16e85fe901f0d141a38ac09017027461245ff87664d1c97e44fd80da14cc1a2897902d90fb616e8317267909261a681430df6220cb3d9008811302740258249277213f45ae8b4f16b614c437d8b5507da012cae2858b150e12e40a1808916ad0fb63a383ed185113f627e804b07fe31842ff8c290e8e1cbc63583d30eaf518c7e445ff8bfe2b0462193b918de0d140758c188bff4ee46378c430bfe012a27ed3b9009615dc29880790e8e594ca9f872f09fa051c37d8757157e2ae40448ab68eaf1bec1a693971f4e04645dc45ff8a7e161c63084b92b5e319a1f6c6fb068e4bcc42e929b25f62d2a124c09d07da14fc2c496531852012c1248a1d13c2283c37c8a1b068e203a124c57704922d3c62184fd80d230f2124c53f0b12594c614804b07fe09245ae8b5b26ea14c41a39300849314fc2c496531852012c124948909fa313a124c57704921bec1a382dd25e62e9452b43ed813a26bc1f6804b07fe14cc03685ff16ba2d3c0a187d524c21bec3ab93750e864e54701880b16ad17fe1f6804b122e162c24289430bfe310c6378c19205a4fda4a1d39501d22d6478a45ff87da245c02583ff274e162c242872f009601b42ff8c2902323e9c1a68c19075a335248bc04b0e8e1d0c2ff8c2887db15dc1f689e08bff17fc66a8d15188517fe0a0940d068a17fa3fac3eb092219943fa940490cb01b430084ab25e6219443391e924be2fb2442c20b21690926637806918bd02764428c19128609249dc91e7158231bcb29809d2b8a505c3338c2905f218945dd84b9058e1a048714249928609243a195c5158109264a18c191582594ca0b82fd090a012c48b8915143a31bc9f383ff0cce09249898b5c8493031c1244943928630a4b2992ef135f5244543494392861d0c5578c19282e121402594211869250e60c95c512864ee4025858b157e1214a104943ab8a30641d489c9058a11bc55f82fd0cce43b434088ab228a2ad2455c4ab284111beae286f9269e2ad49ca8ab9156e032c2374885915630dc0258c19075222144a1807927722d6c33388ae92870d4c4428c191106250c5069393058a2d6c3a18f9092870d4c37c83a918320ad417e94b1272a27849198b569157221460c8c290e8e05743978e3b11562d74627871b128656d439e8c6f274a38aa4a1d42d10f522ae5a681412786309a442c88502ae4a448da8c35017e012c1ff815d18321d0c9dc93950b164c3c2428ea900da284450b871b12852216a118c190cce1a1c45588851852220c02584ab092228749228c66915f1be41a9974d212522ae60c86670d0e221461482c7017e092417e9245021e1a047e748858e8e162c23b8fe091070d4cb62480fa81a) (ReplayFast.packedGroup 6 0xf2c977857509e6109c2cc85a10bc6187c00c80110126557426580230b560c444a792af040a0ee446f909e8bc7022427985a70b4219ec4a783cb003e0fb495d927b0e4e178c1e283c12a060b8c0aa88f504c619cc85545e3809a02221bad27b0e2a027c59792ef129e4abc0aa820511be0dd2102c96b040a22721bac6f929a2153c2b58375147d13ce044801f0032142c8da80e709e6013404f44f3a5de0d9404f43ed8046004409e95428113593c4a7808920da022407783ed120a234a044c3ed0bc62264b278089129e169c2d089290f4e224c33d874b09e5224eb2b890511011e9e03489a72cae226a1f6c5e31132593c044893f129e0fb43d38069134e595ca4488928f4f2574064818b09320b743d343ed8bc62264b278089127e0044011801f00320fb466a88d512d6595c483889311760b744d643ed9132257449f80892c9e22642f1890f068e0fb44a7490f9252243cb4487bc9253227cb2b89ba921f0d1c60092a91112595c05c890e92470b741d94921a65e52b44d148ef8562234a46fc497092a227a2f1c94f0bc6593a44cc94f2c9e178c04488992c9e022449f934f232a38cc477889d06a20b5cb3d489992b2123e8f3848e8bc714b48ac930d1295123e1e58011079a006429e8923097a24a20d6d2850e4e49ea044c94f011206b42478899137e267c29585e314e9226604481ad11be2262481c8e511e301a44d348df929e123c296849522b21602247c999138626ec24792cc913306b404483c92a6a169c2d089bb129e19ec3a5866522e1178e40b929b120106b6044893f035a237c44c85e3129d226646f894f1206241c9fe866510ee21e43ef87f3109a226443f88f1117922663328353115e0fb444c49038172012c16993fd0cca21e442689031326122cb5a490389224c8a46fd27b0e2a253c4cc89c30df226a48fb892a835b15dc04481ad11ce270c03489a8835b253c0d685e3933e240443c87f325ce26aa0d6c94f035a237424890c711bd06b62d380890b4219ec1e481ad129e18043328fd6835b15dc0348992811324fc0d6894727721d0c4a785e32b8a0fac2bb887f117e232c249844327fa01a443c88a90fe64a14234850b0111178e4a785e312060d4c4b384871241259e44d93ad11bd24862bb892100d22202490c3eb1242234a481c3eb1356229c47584871241178e299894f120a4a142c5872f0a1612148da80bf120626ac45385e31371240e29983eb125e11a42a58443120524be3f9887927f906b64a389591296253c295930d102e1fb4a7280bf253615b4221848f12ce06b49be8970835b06b4a1188ea835b062c0d6892e92cf14ac8ac930c928714ec2764929812610da478c4990a6218041f588f092470f2c1e6853d097a2c22490c18b02825afa48bc5232389242e7d493c71f250816077894f0b4e007c2d0801902aa032c339868501ce0814485490d9e663c844858f19076a0a74793490b9e523cac18a8f1892133edc7bd836b1f31241e0a594e69207240c4b3490582ae539a481c14328fa4df2480c71b0cca1cf247cd48912d2463c4b545e380da178a429c571032e214a151c197074106762ba819d10a5042608491b4849f093c15148f7a4b64a9a40fc4851c9e26522afc55f0ab2147a407d2a30af5140632d943486db16cc20492428497092c96341558a02320447b836d101e05541cb83992a8611ac0948c7f23e6207c6428a21115a2b1240fc81f14462b1c0a192d72309207e29693fd10f64ae4ad18acd230a287a407c8f7103e0db40aa83970732327c6618a3119224df443d92b9230a203a47bc81f11ee05541cb839918e631c463e8a1f0e361c04291952091ef0db463f48ada7fa4a748c2436daa820db240fc50119010db663b88ad06da14040aa8399103e335451084ab0a4a594c6488ac527fa01b443b87df181e322240fc36d0a0205549be887725aa23dc5179653103e331247bc36d26fa21dc406870111ee50e464148f786da4df443b880d0e020e6447b92f32ca647ca47bd65315ad23c68fc935e915b37c41b68501073232fc6468923124222b49528ad0915b1c049be8877101a50e4660481fa7962b52407c46b15ad202e28592848f5b3a4c74b836b1d35178e1f583d3088644149b784688a030ac43a2839918e22b0c641834d06c63e9a1b6c39718e505560aa839706da326c92293b90e8e325c3408c9d09e719947f0436d82aa31fc98d92450e360db41cc86810a0213cc64045018d020e646488cbd21464bd43a38e850a4214f49ee83eb196113ce9fd887710f220343f9874727b214042798c891cfe32aa280cc8b1cfe32b2279c5350cca4b9c643834d128a44847b78bbe86db0ac4561415585622b0c1b683970a5e31cc9be84f302aa21ec0268c7925724c54280932e82ab0bbc17481548a031214ad18489125224acab38cba89e702e40aa436d873231c2186d569245d075675982131fd1055648d8919056202d41cb8c732a8606448f2936903ba1c6c380831303fa0e5c09492cf02aa09acb8b8bbd158631f463c8c7b0692050c267856f0a52110c9d7945703aa0db499841d586ca3ac204ed4fb04de16941864089817e46d2027c089013a30a4025804f25de550c05a80af09e61c04280851b029607540aa890d11fa2414456871b0ada128429794d083ab1a1c02585a10b4e0f3c487867d2cbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28765018bb894372ee47c88f6508ce085490b8fda88cf119c7c84a17897611f250ac667211d284e29d87509417058c5098a0b1f15284e0b18f74941709dc7a648638cea4bd23a8c8630ea107962ca81e48ea34f9495d46ef8ea21bba138d3bd04e11fd622187f4940f02641de49e1832e0e1a4ecc06d1681272625694af230926ee25692a32309269e4628c048617128494e932e81330c2c04c83b913250c2e18582e905d60b8c5eb89f7177a269c5e449958e5e571409e431581be46fa185c09902aa0e641cb83b9132a0bac1718bd70cce2f1c7d38fe12bfe3d9418a8f99061626de2cf9234813302644d9c19712431c841458386887f0e049278386837b06f450384a113fd06f625684a3180902664ca82e905d60b8c5eb89f7177a23b45e481bd178e26cc59e843f1f36248404c49b3818e4cb44d7c77f10fa59b20decbc9177a2f5c0de89a7967a268e0c5871b0fdd071e2a09411250e05fa0ded55302ae06f40e3934d24592686b848aa8932b0eec6e94993852e56724c7c0cb129919a623d847d0cc602fc334874092f3205c9374971858a4d224b5c68b0d263e2a4b4c26f293a09b40d0856892cf596c99c8e1881e703cc07a80f71d1103ce74a80f31e0d25762c9960c929f041cab54325864a147a495c4951fa524a6a558586924f549459785230a522cda490c3151eb5247e0fb8340922f053c91d490f94c6287c16e8c809213016cab0464f89ae51ea2dec5bd277e193a483c42527e1241673e8e7a8c4b10c431248f984b218245dc48f1846a57d2477c5110a06060a473c24d03c5237e01b96308c1716dc10785df0c1523761528e26806705d401948d78646375246ac4d509a216ea467c5110a0604440c147958d7e133233ac5032e3912be0798453095d17862f095dd0f2a19d2466c34f17b122fe2c985950cf922ee25484ad1b0922d626885689163006400f80e291530c94193855e913f458440b489d913a12942508a66913b29842568d828ff3127cb8647cd894a127451c45c7802a006c07145bb8b8e1bd20e8c02703a2583c03a437f804e07421bec37f06f912be2dd84070f9a1fe4257489b88123bf244bc15527752226b28808887270e4c4c7891f0592225a1c9c39312560b1444f4393858e0b7444441d987260762413c5b10bb62114413860a854f0a9c51541698a6a05a2160c56d05810f6e01783da8b7716ec9f148998ada245a3d3c4472499090612096048eef0f3c3d347238e461dda372c1590dc907160e280889127596404440ab8aba02aa125c0350495221614a8e3091030a6473840ad815a43f243fc2c5057630a222bc56f08ad033633580cc859731a4165486d89322c1a30ec5270c39214e29792d8907314bc9ad481f8d825a923fac56f27d91e9e77a80888eef1c0c8b947399532235a372c08122ad0dc697f83708d571c8c372402b8b6e00ac43681d08cf70e7c0aa83a68c5f00f4b19957f2919085e10b862f235e08ac1148ec48c5f085c760904d045a415210bc2170c5e084c10a8edc8c5f085c76a821b2169085e1088219042e3b62304c62f0c1240541088219200d18be3179343043a0894828462f9fce3f941158fea8c1308241078884837315d42b485110371178e2448a7880b301644ec8b35094a2c82247c5bd0d55109ead284270d1a1a447ea44279f161a247c441c782ae071a072c59727310266aa983091f2502260448099034e253c00f8019084e123c2f186091852500405c80e52c0e225a304c7451c0e50022f1c427011202644b285e304ea4dea2f1d3ab00f1123e044872110a6123a279c7210fb5123e04c896511e20ea421380890e4202640d38965129e0f2c008801f0032500403c80e51fc6581c39a830317ca4b7c43f44278b4e168433d8089129e5004b228e0087931fc443b87f48133026446943758ce61cfa102d2bf21ed06d62b684432b62478439c881709ea15ea084c5b50c1102661e784d31342022649b80892c9d025637c852d2a31022610281b502120264044874500d202541ba88c2812b004400c848f25ee02544c988bf1caa226a1bac099040a253c37c92b30efe21f49108926840b06d40848099011208144a7431184c63c12102c52d031620cc3a28e0306d2169c00f820504e222c47bd826311690816387871524d622fa0dac109013208144a781b5092a02649fc92c8836b06d44ac42059066231a0dac0890e8e0264084894f0b4e168433d8fe10df21994b6688c682130224b2980890212542c1e592df06b202649fe887b257223e2084c1b507964b7c04c81a70112253c2d3801f0b420064072867b2ca6042406496451e2506d6044862f07964b7c04c818b129e06d40848dcd0e3618bc1e592df031626cc4d380c908861234b468776836b022431783cb25be38cc6c78959103e4ff494e892082132274b008a3e8133234c04c80890e8a007c97785a706d209cc01185ab0622242204cc089003206d404c874725ea162c28581088133239c04481b51be2253c008801f0032594c3a388a929c623741e4860101322fdc44080e5012a01b474680cb119d02663a394e311ba1804b2988a90022006446680991b2106d646988ef01124bbc2f1836501124bbc2ba84f3084e0da401185ab06220f2c93d8205078a0ef439381b525760dd2102c089013e006400f80e706d202242d38839013e) (ReplayFast.packedGroup 6 0xffc74f47af87fe4e9a3b3c197242905de0bb920e8293145c0a445e18ae651a22a6c7211c4904ee0ae813a88071c94911437586a62a2a152c9cf08790126949854d0df21cfc1a983b3028614d46b283750ce20a9493e87af0f56497c402885d0faa0124877870d080616cc3b344658a321c0ca0442af88ca0abc2f04b41a3222dc40658bae88db2efc99d846c833f04c40cf46778cee09a45a044158ae61c1420a4bbb8ce62eea5dfc443177d1b4633186d094f30f341e78a7897af01ac74c4bc3811212ec23d4bbf890e4fd25ddc4891776554242ad66d10aa4aa2042cc5501092eeea23857e974b12546814199833202125c7c26904ce16bc01287052bcd2d762a08bc296af0ae47234b55856a534a2f7c34f267d16460a28590829b17bc8eb4077829a01dc0c14b53971a0f4c5c749fba8fe2dea42dc34510b525c628f926528312186acf918e906b0f4c5d347a993f6218230bc5930c2e5c1a389c3eb090e1c4a2fec5cf087113f679b8fab09b63ed210dcf551f12086c74a44f383c60a6a18cc5fd053507aea2e8b66809713cc025411b858a14d41a981430df613f41d9897121fe1ef43e087ab101a4b5418c90ef27523e740f585b3023620d43d44493892635ca07dd35101f52d3e1a392a89697122caa74b41888e190a27cc541011a13e2227c603089d2cbe1a58c12961305340c14b07817e4d2a580c6971f952b1637c80d0957f5c2c2644ab98ac61cc2334c18b0e3619a21b8d2210ce6032c1b84ab59f6e0ee47c04ab18956454a466c52d11992ab6a50869c9553473440b869d09ee13d49e04aa58df22a9254fc2eb07852a666dc87a494f3120c0444a6781363b7a50bc6fb069a5bca42dc52f075e285c42d4a1da742461250dc667222d285e2a38d80919b1a7493c89228a9715342a54739a5260d149c84621815a0df22a5c54b285d126e056856888b3499c1cb9142842f182410b80352461078e01d81e285db126cadb408581ba12ec39c86790c42002400788cd010a0bb435686b52412080401d803111ee1162310c0dd0b9612ec31097170a36055c50b85630aca06ec6e08047073d23360188116810b172c1798085022d20c6297948a8e73037425d847f109e159491e462181ba00948f6966f2609093639c8aeb119a33d2023c745008e0bd43108db9262a0d641ae824d0cba39c41a196530f4a2ee461b8c33185a30ac612849b0ada181c37d92728f4358dc5dc46f58a7605d492a46d58dba1c1a310c2f5008e1d141e1931506b2188436a84bb01121bd436687330e3e1a1237ac7450e6e164c2cf85a30dea14ecace8733074e052c50e46218e8a1cdc023931506ba0934a6086212d32545a369c35d28a5093602382f50e8a02e49d58e33098202dc05a807314c61e9447940b7816a02342a093b70fd65bd2023c0b90e8a011c01d8073a8b64b2c39b404780e6011c17a8f4080e701cc53380471e7d01ce3a2824d016e29e454c804704f23d12023c24d14ce1d1405b8a791532011c13b8f76808f093417a8a670e8a02dc53c8a992b3216dc50586590c8a1a1c0778aa90f422a8c0138073090a130c26084bb28660f141a188310812011c3694831a18209f483446d397f22fd454f8bf317ba110c2b6814308ba1f8c3d5927c80e70bd45338745016e093453c8a990f422a8c0139599155216dc50586590d0e03bc3698073008e57fc50d407387fe102c204943321b1011e02385df00e51e863a280b714ce0bd4acc8aa9141619643438113020a0f141e186d324b2286c7b385b704fa3c9441887a107fe1014a1990c095530bd4107822714363754551ced704fa3b1a54cc2f517722a8c55490e5041e089c8298a991db52aa617a8221043e08247808a9920bd2a8e17a903f201a08b410a8ebd1fda2a660898055279a1b4a50ec72b27161b342f785ed0abd1a9e39083888b970f3c2e5424d8e8a0bd4353824d07891a9e35393149063420413b90c28d4f0bd453387450d4e1e9683987a51aa6432a3d2c7a504f24032353ca1d10621a9c3298745016e0bd454c8bb908ce383c5014a9988f61d14a6081190c2228ac47985ae88f70f341e7847b011120c653380b705ea1d14505959d1062013c1d34a1d94ce0bd43a286bb02260f141268a791416287253cc2f50e8a01341e2424d849a485a53ac72124e1299e05c87452756298e42092710e6528be517900f20ea09dc8574a2f945e418c1418ff0945f09f413c900094571c7437887309437286c8258277209d286e141827d2091172e1e68a1701110406337949481db158cadd938a816f03b417a8745078a0d5c080865d016e1cda076ca1b05ea1d141e2835710620c8c0768395073209d4b0e810111ee0bd49dc82752c3a07942e58a2b16be2b0c5f28c8294570adc9a0949f1ecd172e63f939d19c60adc7f790491e36419410782af26c61a9c83740eda62a20c4515827501da0e649dc82f50e8a0d5c0828a0303cb2a6c5ea8b3d17ca2f62076c39905ea1d1408080ed292e172c2e8958081db53c490d945b0b9628bc36686d5021a097c0fa81f701da07943424a2f9ce2485c0ef86cd2b02164c2ca868494571d1450d8a2b0cba3fcc39b8357016f02dc9634a2b94361d1498a810186ae040250dc831072a0bd43a28a2b262a0c8c1ab8a1a94570bd43a2865d2bde591c39b829b2b8e5564320871f1169)) (q (ReplayFast.packedGroup 6 0x16bc2ec841507fa03a434084c90a3e374415381f30f1e1ecc1c78dee854f38a47118e2d054e3722791c1970e423c8a79bcc4b1d51126e2b89677093507fe0ff81fd0b3e490260acc1516893cce0a087d98ada1f624bcd10312f11f6625187d89e5b23145914f29803e3ca2795c2151d213ca6009800b00363822783c2270442087c7514e019e0e3f6a4f3c9e700d229226e3cdc71bce0a9c70048b191620712793c05f16913abe7578bd928e6347a792cfcb1eba08547c34e09a28638224fcc60713f12b06a678ac09a4719cca964c0198024402374c3d50dd2348a790c5a10b4e19f423d4f1b8cce54b2161c2c32cd9066606581989e331d14b9c4f15ad9251e2760ca2314423c545184e7b8d12437a4e4ca630f49081603582db1391066e25984388333125c3398204810b12ec0cc851b02a202120ccc0dd0336066204ec09d087d196e32d95c6901f128c40740d58ce6035250bc143142d39c652d937d149d1d362b791ea883f12343a64277847e107a000c2770001393e88c8906835325040d44ccba5023b0262fcc5f1cf52276077889c8e4b135c738415982b2332a33bc7250ced2fd62a08bf4971f2ee41788c28969f07345c74049969e01225ddc56d177502de72780b68f5f05743d74217840e085a78ac34b14b13c1e1dd8f8885d30ba402742c3a66a0b0a782cc392b6a306a77ed2f926f93bd63de910724024a6c2a4854724ed0f468da83d1255d3b9e0e694c52341203e2b6880e87630b441d84ee1869a41ea76ec22b04223d7a15bc263056e3fbc831820b20913b660b18fde9d9328ec4f28069148935be2c995168edb0f4c2438fc48a4b14943b6474d819235bc3ae874c90d301b44344ec78df221921b8c6f906e13b1605e940f014214448da4e47829e0d6c0bf49539c8e00644a94e4792a6391c004801700a23302760c1a923153ace29f944496232c4467a4eb180d2341227ac1412d9a01ac8e684f5210d2fe69ef918c8ea71654abb42279d2a3e241138f408a6312ac300806d0ea64bca237c53108dd12d625a8bf887a3055c1cf4315862a0f4274fcb8300f2347a192c327064911961ee84648edb15bc3b64e979d2a3e142048f889d1b4ff4985870c9d131b9c3864b1196222dda742d18d0a16161a625cc4b00d601bc58e4c4b94d601c44ee49c5989627126c7d0d5155535fe6c78d7e885f0ca42174e7f8bc629fa082c105273539f61498e269cf7362c6ca8d9d090e369a738c1930ad135fe8988ee3081244aa62fcd7f18bd0a8e0c882a29c8f004ca644309801a0c22719c4730159389e052931083870a740e14e25880e0f6a68ac00f004204f20eacd1503aa413a416c82d20063b5c11390c49c1f17ac30f4943a58e010c89389429c0709d41374dd382aa278a417c82f1f0113361ff84cc9b9b014c9234d1583aa345480141df83be07742ca94f89b670d14570489d895622726c8c2f901720bfa5f9c5d7008648bc173921a9543408c13f908493ff27fc5f9806d1541253e02d894e9b1f363c896840b1dc1363e20284071dc935ae6b591389b133acc773827f1d910aa67969057055241f26c2d6350142106405e80392a85354e6a991329b0341f480e827f224935ae810827f2105354e840827f203d348645483a09a2b083476b45e58bca498a136c27504d90f462ba83d099834f7c8da482f905e3c224a1d51d12860d9a65ec507090514a6294856f00da1db265dd5c529c6026a656c629055d32ae07b8fac85571e5c155482f81e23a6a20fc0550062044c20f482d905a3acc1169020905b088410f8ee483ab075410f82091d85118623087d187fe131a31ec3ff07c9182e07780e28bbf18f41b6c28b29710436028810c83df108c90c400184420a742db85df0c1620b4417878d0f0607bc000917483af075c3e8836c885f0cac28f441fa632025c20f842f1ed1322e64588bb894622ea2f1c5e314e1328e1039230848f091c3c8458f8b1e1e040e04c8d84ea516a086c10d012d322e64584a12df5322e53884a714c132262e7943298df081c9f442bf87520afa636c37517093176b6c8d00951f31745474c6b95ce0d146694c6784ea02f2631d3832275317eade8d89093a366262ed1df163927664ec8a8f00de2a124ecc06b13b1305662e8c1498b334c40348d3898ab130405b4b9380d229ba41acbad106a2ec25a9cb531725312e4ee806913ad1906320917896432c8454a8069166d31060b18fbe8c7f09d48d887350c7e282a619c1631f610bf613a82fc903f0984505881f181100fe99581dd007e05ea617d5c312e11f4e3e98cea969719945a54c0f8cce19946514489a3a612223f0c7e11902199463d47e18cce19cc68843078e060c1c3f042c385864ad2232c4b308ca1f5a2a5c673091a032cb4143c98df219941e483eb0a950f2637c860107920fac8ff4c01876e0ee4857491f8e0a247a5fcc1530fad185e0ed861697ef1bec1a38710928b1be497d930b12892fd604690d097db19748d845cb811203742e581c494bb09d413b94991e89233638490c48c330d1c46642d98cae466430c9380857f0afc16c4489a9d60e1a0dac4890369209e34488268f531ea452e41f1841a07c222cd66708b12f7623d91f0953f0ea412644af8e8a2a7a014c029095d1e9e6f88bf6821f12cc3d340ab8aae02aa067c10f263d033606780cc8fab) (q (ReplayFast.packedGroup 6 0xbac3e486f9038e1ecc4998c9d2d9a2b52499c7b30586048c78c82eb0f921be40348921018e46a46a747b38586048c78c81a711620bac3e481c70df2248449987b315a65b3464d49338586048c78c81a711620bac3e481c70df224841a58b212d9a2fea0e3c06902463c641d49653029e2314659965300d202cc0918ab11b0626940e347c985d601a40918f19145229c40d382eb069638b2175c2c31242048c78c82eb126625c44c987c91939264e37c80c723522f9458149718a5a2aa434e88172536440c5958ac692671be449081231e324af44998971193a575c65f4971818e440c8d48817231e355a499c52d12422aa434e8971102d0bae161892102463c644998be50aee0baa499c577058624840918f1907524af451f88bb0ad61be42968933144654642508a28926715ac37c852d0cce54b42508a3a9243048c1ca819712424bc2403ccc32ca61d1c6f894e315ae29943d78cb08f9320cc56a47b382463c643a38df129c624cc53287c8869752fc3a38485089e24ca161c1a702460b0c0f387470782264c1d342c38f660d2c4f38d3902463c646d881a71b3e330c25280c70592199cb3682c310f2026460a87610f3a213407e82b3149a531a3d9c34b13ce1ecc4f3834b281a1d7440b926f02463c6465a88071b410d2e0918f19135e15dc0f396530e8e538c03482e30132188c57e834b223526be0d389af18b2048c78c89af19aa279c256852d0b02205c50d8c70935f048c78c83a9135e53b446249af93ce53b403489af1965279e0d381231e32281c2bb96530e8e37c4a7189e6940f048c78c8a43148a069c5c994ed0df2292c510852d0cce1cfc43d92b92b4629224d7c9af27ed279e4e2834913ce293a45dcaad1505227645d889c93d30d545eb49df8a7e01f494341eb96d207ac5b6489d913a365424f8d9c93a302ec7414971a20631ca185c30b147523164628d9c8f93180c3e4492d82aa24b4a26485f95622b42207d1ab25c90d26499834914ca188c0918971223629acb648a688213104c084840e88fb4a5423e885e939715b4250952c938f12b478d49a788fa4a524d0c123140d25c6091893314ca0d240388a669267048c04c83c486970d541a58ad8836b29cc0da8a7a900334741588dd08f6734cc4bc8c908ee72dcc1a58b848c83190413947558102566a03ec07d16111c3e09881268dbb4b5450b45bba28a026a2a6c3550692293a27fcad3166a07a457944f59c8238fc4b84483a07e446c1118f00871f272c4ed844f13b907a61a581e92cda251449988768587199c1614385917e120a1b2d4111745086610c8f54824702e4026812285d701644eb89d11a9a2772091c12325de0d94158812284d31b7428f4123809a09a438787450cba1cdc38f82eb02460f0a153c56d100109a6026838f04d20a9c6f892f5297e1d1c29e842d19760f843aa838513b23c021c2c9df13e627ac51f96a313d10a9e134838f02460d0c1538b95176a2ecc54a8b450c0614d459442a7868609a4153838f02460e1459f8b47150a287459d438586860ea41c28b99175a2edc54b871b094215b43ec852f09fe53421c2c385095f23145d54385895a180c4d08a910ada52a2153c9ef13be27cc4f889eb0df25162134c38f02460d0c2a682a71be24bd4a5f87470a4214f42168cbb070a09a425784f50b762aaa257cc11095e301227ac83323b22ca2134c3e106863cdc52c826909cf2c8c5988b1b00de181c77b438586860e1454e8be917d63b1c5f043858ee6139c1c284f48ee72c0c6ab8d4f1a8e01ac3ea44f585b63802153c54d071e048c1538773182a0e3c2a68123054e1dcc1a187b309ea2cda3d9c38f0a9a048c1538e230ee70d0c1d487730f662aa460b47b386860ea43b98aa9134d1dce3b98aa916723ccc6d04773955220cc79642a786860ea45fd8bc9054e35743b98b04854f1ecc37c82a68a9b0e3c09183431e4615dc6f892f5297e1d1c290853d085a32ec1f08f5b138e1534504806914e128264e38f151651271e4e38833141115365418c4b0a993d6e52d806914a53c8e1c7812306860ea47168a351eb62ab47918833138d3d6eb118a729e4714b452c4e2d97262a02556c8c514e10e3e0918359071e594c1ac835d02460d0c1d48e2d155a3c1e5c08e29a33e3472556ce290df227e45568bc7054e28ca714cb851a3e2aa45224aad8df214b44fc8aad14b22cf2556caad148628ec2508e2898b331645c34b93972627ba716cbfb16ea339ca768cc69c5315b4a8c465b8b2a076c32d4e2384d22c826e8d19f170111f609b94d708f9139e6ac8c4b09cd2fee6ad8bfb17291dce0a087729b932cdc02c815b29a135362b680948ee714bc035877323092fee0348d4c93f3231468449a1a30a0a9c40d84ff28791ece4628d4e8b774354754454d947e29cc5358f151ded139e6a487d51aa112be4d087d517f511f680c91c8861b3eb434d8fae86130c2418643c3ab560c621c7c3a7095d0e1610389f8854f14b4301937f0d3909a69598141291d048e05c812281cb03942dd4227844e3c1c747822d1e9507ce23e847f07f2498a091c721032e3c8c0f983870516048a0f9c395076e4814ace94fd0a99048e1e188890e4229f47918197070a378c09186df070e09a4387836904ea0ea43a393d3023e45dc05d831306b238ec190831d1c124adc37984e7008a) (ReplayFast.packedGroup 6 0x168c2d08683033e0094257807f00c5116e1ad8319014a0164950855b0a2615d429d84d1029e105438285a30b42116c3878025095e183c5fa807f2b1912be2d185a1004a016495085130b2611f435786b32be2120c37a8062890709d426c95db090511f62d185a1004a0164950851304ea164c26c85f70d8a11f4aed95fb09070f946fd8df71bba38946da447d8a26018c98b8dc71bf5116e02c859d2c2e0f0a228c0050aea000c02c87050b42167c2c98139029e114419e833f03ee0e8c18c819f169d11460028559000616842ce8593027211440fb832d07863ca43cc4451800a016400185590e664a84382814f0682114430884f306f6489c99244518e0a053c1a0800500b2000c09c95ed0632097c0489442800b04e4268853b029e0012132c26521b6438434590e284cb099434a868f21cd099673d90dc83db4594349869922dd01d6348869b22d5000e14c865d00b204e40a7853b09a20a4c001879f08a2116a001c65d0272053c29d815d09a21cb400180059632510a001c29304ea17641898e1d1ca638e4aef8e87054218b423e85eb1c5e08240f6879b0f1e1e4c6eb87830eca1d64aed81c104ca37147398003000a116c1ff807488fb3a1c289941f1d0208845e04451963215649508730889f3bd45c24139829e04e220ec59d082a11321c7c2bd0cce098c35295b486cb2b0454343499c56308a185c30b05060a247c5430b9e820a1c7a642e3941a2d34161d10318310aceb0e8a0a840b5874acc41eb8e5a1e7a0f4c1a104ce1a9a02cc0b900b1079e680945d1a31071e44e8c8b148103b625b877701d906d6a5f94e3098d048e29d879129ea4b1c3cf40998a8e3f1a02cc1c7024606d40f5805903d234742b881e725ea52fc3a394e305c6026428185090a16107404d8c4b1dbe3c0411282951d7907a60599653017626fc5da89bd19824bbcaa188971a72367c09787010a9656446d4405983d606d40918f1900b207a42b881e725ea52fcb2987471be2538c17180990a061424285841d0136518c4f484e683d30ea4462405983d606d40e3812303d201642b881e725ea52fc3a394e305c6026428185090a16107404d8603052a120a02cc1c7036a07ac0f480b302463c645c092ef2a860d2c05d86f905860b2410289a10132199c97d88790ec21e7402c97030246300485c89b70d06565c83191a72159016633382c91186230402c8aa71982487c05f85f901fa52ec159420589fe14d41aa82048587249448d82c283d30ac4b2981e916de2ac45d48ba3094a53642278b4483d302cc09181e91342594c47188e516de48145588365250d07a6b298b8703d22dba102c60303d22ca469241eb816606d40918f1903d6550c1a580bb040a0e3c18597131382270c6d08d5d0e0233042b684a30eb654646d585232b2204cc6d7430b83d6550c0918f19036a0d2c102838f01764bbc059830b06910e3e48d892c86930e3c4658348871f461450e881721e634a21a4c577160a23245928af70e3633042b6875b1b922cb449381332b210c2e0da84ad03d6225c6be846b059202fc15394b2840b0814175c577075227e2102d2ef05d6246c44b867b255e2684a2680bf040a22ca175c6f90a5a0bac4e392fb0ada21ec95c918515c10bae37c852d08d60a9c4e342c38cf651320f5c1b5038e048c78c88b103d62dc45db82c3102e4a6cb3695b5171224845cc42c3895a23a48c294ad152e11f45d841eb8aee048c78c83a903d612bc49082c305d62d8c4568a8885d71be497d887b2572461418542c3895a248437c852d257a0a9c4e382c283d715dc0918f19075212bc29684ad03d60d241d382eb13410d2637c93d302520c2c8c2881710364a6c96a92fb02d22d82185c6f90a5a2a24548856d138d07ae25686f90a5a02cc091830b134248141d38129026e065c39082a71b82271c943941103d50c2e37c852d0c060bac5e88773054e49ca175c603089e2d8c5b0871b165d0b0ea8c8b62836b06d40e381231e320b0c18582eb2e2629fcb2987471be2538c1a489da86174bbc0da81231e32228c4538a4f15024a943a38df129c60d244ee42eb838e06d4161834b25de048c78c8a4103ce4bd4a5f965301321484242838f08a23b020dac5770166048c78c83a905d64bbcaa188bb01760d2c18588a3114e28c47388a5b14e63304333887b0e36128495c81b5295a0384b5e8a3e86170bac1a583a902463c642bb88bb25de071c296830b1ba63b044d0430b8df214b41d481231e3215dc45d830b25f5114630189450a9a2ca4523434b91121162175c1c713e614b437c81c713c6048c78c89f10cce272c4f542c382463c644f989ef13e20d2c4f141c782463c641618921038e0bac3d9880708a236c40f396530e8e538c1718b390f5e365a228c1231e320b0c49081c705d61ecc22884f703ce52fc3a394e305c6026426385bb1e6d13de4d18d5a88a3199c16480c71242048cb2992bd1ab636b40c595b50e36367c43a887910f612942b7968d23861d84426877d0d4206c422884f701fa442426f47b38f6633144bc8da08f672aa464f89791aa10bae0e382c31242048c78c8a311506296c33395b510f221ec42692b905d62a040f394bf0e8e538c15a82e30132121478a86a285d7248452d81231e322a0c518943713ba4af451f85232b4629ca0e3c2c31242048c78c81a71162)))) (q (q (ReplayFast.packedGroup 6 0x3e02016c0c1009e00b461880d3141a30dca768c2502da30a477a8be510962abc5dc853b026e391a0b6c0c1186e034ca768c25005a30c495e82e881871c847a9404f809e2d3406180d302da313cb118c6082db034c5f280c3009e034c0b683650ada2ada0b6c02d1862030c613948902da01e448a87ea82db00b461892bd1849030e9e9802d186204dc55780c101a62f9461b40c1969a013e02780c3034e0302061c19101864bbc0b693d3072e1164a18801f23b606720b6cc2701864bbc47a88f301a614bc38d816d141e306c0d88c3b068244fa0d8c02d1862134429c94d70362205c94d95c10e761cf461f86f70cc60fcc18a41b181a65bfc61e416d81a614bc77e856d1859030e6148c3706a630a406991690766283443f8c18818307ec557402d81822abc138802d252205b2060c2b1005b2d3406985230ad615f440c91c305861b9c170812927a6034c291856b036215f440c91c305861b9c26e83c705c200b440d880d102e458494d9201253e191c47d8c4f00f21be49fd870b1422154c38c87170b6a176c06080c30b2206aa161c0d30ad64a7c613833f0362034c291856b0afa205c8b080bf0c8e198c2bb93d30e4246c49698135025e29f43a586bf17ba06c461480d30a4615ac2be881722c2191c5ac900b069105b606981b118523094291856b0afa208c3e3881b25aa205c94d87ab0e0205b439f427181a6148c2b5857d102e4a6c61393fd186d06c61388c2b03620b0c48b92ef01a6148c2b5857d05c6205a161c2c3067f034c61b82e997ca2aba161c2c30363309406985230ad652d45a6834b06f60cfc61282e90e02034c291856b099e309c9be887b2a3206c40278b4c85d309c406985230ad60ba42bd881725364df46268c4505ea130421742e984e2034c2b584cf090a011c488891318ae3134632937d07e621d42288b5b05d2559a228c71b0e021142217c0d311fe23f46228c492ace2d4480b80b715650dee19f827101a60dec380842f189a3114508845b189212cc23184a3188d118e06985230ad654b43318d851c89116e38080d30a4615ac24b8d23183910be217837a83631df40a3818b0362118c4024451828e062c4048668885f2184069437b81a630e48c78341902e4a6ca5e86f918850cfe6128c270e0209c406985230ad64df443d9519257212b42508495141a316c069856b09b231449478ab7016a13e2138c341067e034c2b582710af2205c94d8f052cda4df460e4341867e034c2b582710af2207442688192386205c94d84a70a464f4c09484e10dce46c43228c192cda199c2a18c42867f0b0c069856b04e215e440b8a1b18310b0e9778b4c84e309c461b8c350752034c2b584d909d62ee45c781190e8a0f12138caaf186a011c0fd80d30ad6283497182c3102d07ee1588b4c83d74b843b48d3482db14bc0a1834510b649f49be83b302da0e4457a88dc835f46940d7419f892e06642a38545131e13eca034177a9ae273c23c4075856a01d40f64139a28204e482282811ffd04e613e8289215104c6193832107010186030842e800b0734a7540038272053c29d84d10b42168c3828003000a2c642b885590ab605dc0cf92bd02620d6c13882f9051a099cace80250e9607ec0f542f9870e0c6c353427187ea168c2d0859f0b3a09c2098d2bd000a0fd400185a30b42167c2ce8131142609c40fb80910c260972138c2f90c2a09c2098c1770272000c00284d10a76053c58c8559033e4af419f855b07ea1c142d0859f0b2604c419681eb2542577c72f85f70c26577c743812305fe3874046961917810cfe1fa87050b42053c48f834103f617ac704827185ee2fd417c4177a57a00141fa84d10a76053c58c87050b4616842cf859d067e1854b3e827102d605dc71b833c84e30dec19f800507ea167c2d0859d0b4618545fa84d10a76053c58c80030eea09c432e82f686f7167c001800509a214ec0a78b1907ea0cfc2d0859d0b461854b3e8bf50aea1b2c35a86c1086a507c5f984e905ee0e8c13a8e611cde39b47098dd91cd6211441d8820867f0cfc001829712b90cfe268853b029e001458c92a104e3156439941eb8a2657bc35a86c70bed04c65a786a6800b14ec09c81370ca1000e382859f0b3a04e40a7853b09a2000c509800503d60d0419f8451163217a428f88f907fa04c41bd82708263168c2d0853b09a2282c644879f09da1cac09892ec88a31c140a784d10a7607ac19f8341082a15c47068451177223e412b86110c26022c62984cb1cf24af43a544519bfe586c1bd923683d71c1493281f7185e20a45dc40058006284c382814f0a7613441ad800524ca17ac1918e1309ea58bc7358221177100161ad83590006284c29d800508a207ac22d95fb2be205d421584ec88b7000c509835906b600143d0845083d7284c22d8bb91cd232240f5445b8dea57ea228c55b0ab215c46ff873317721d2c6db83c382ea0692001c593029e14ec2688003078613bc3cf87350ab22c6499c43c38006016429d87050b3e164c09c80050a26156439992a108a20d6c4a1845b063a0f0caed95fb08fa17dc359843d090511f602c92a10b4616842cf859d0b2604e4362861509050f0e22d831d06b60c6405280592542144c29d84d1029e105438285a30b42167c2ce84af0bee18541e1819f08f912be05285130a7613440a784150e0a) (ReplayFast.packedGroup 6 0x25544b08a2f17ca0d3446883991261007e00b81a70172016401685a9039a07240e585a30f4a0ad417783b5123219f4476801f0cce411c1059060802f246400b80e3126a0e5c9a940e3802e069c0b24017834e0164016888d003a005c46880e3018e06b40e6935304c63c7a0d6c88d11a2031c00b801d01c6016401681cd035a0c4449a41ad817216a40e681cb0b46073c1ca867d1262199c48641a7808e016401681cd0392003c00e8fe311ed059648c8059005a098c2d481cd0b46064405c82bd0cfa0594333906f21560ee40dd4165817e0e3a05cc0b91a3606b43a380ca816702cc01640cb8022069c5748cf312b605945c181b12b26032a0d8c0b91a3605945c195430252345c0d891e7248a33fc6848d110fc21eea0d8c1a715d233cc065c0cb121e09ba0d6c011034e2ba40b28b830172346c4ad95430b16538c397803927c24b3c67f8cc12836395452141a782ca0ac45c141658172069a065c0cb0f7a550c5c181a5032e473467240cb8172346c0658cf302ca594c5744165819633cc68f81290f824b543de81692e264b845c140cb8172346c1d480cb15d20ac4a0b8b83090a059474f8a4282cb1f0c3b08d451901032e139826b002202e468d81290f824b543df91c312b6032c52191e719fe3424299920b26ba06b468b40cb82521f0496a816500da33fc05c8d1b0a7a1f0c3b096770b0e344424280ff0196320205cc1b119e602e448781fb15d209bc8b48d1e8173071400880b91a2e256cac941adab262e0a05cc1b119e632040d682b9005a02e44874273921e320415c82c2835b06c467981ad17060ac4574918f10461f1c137c3b304d70d4c68f41fb856207165c181ad835a339494f856d1a1106b62bb81ad13f2347a0d6c1ad1486402c68f41ad835a06c61758d1e835b06c40d68d16836333cc68f8197252a3bb457441ada31e205c8818c80834f2f8c68f403f80220734a62402380b20ac40118359016a0d740ee803f008e02bc135808b034e34b408a829f016e06c20d3c011008e008c02c802d016a0d740ee808b07761cb4b3e9633053e5ac4acc8eaf0a82023421d83f7276d022e02c88f7005900fe023805927a6065c3908bdf0669008e0088059005a02bc05a82b1034e1fac0e281fb035a00fc17786d301160ef494393b1004623bc28281f503f20e0c1d3881f0baa46c201fc059016a069c3f580af038a07ec0d6803f2c3a09bcaac91b0807f004402c802d007e046405a81a70fd602bc0e281fb035a011c3118eaf14160ee44678111022a041c0bd89d3214e4ec409792870a0a141c3b396ab02d60cf4aff8bdd1b16452a0b5d22702d61b8c39a41fb80b200b405783c505de07ecace8a6304e107ee02c816f036107160088541011a4ec20d8c05928b6011c01686231d5e55c20d6c1ad015e02d40d380470e5200444678111022a041c8ce817b2762068c28285070cea4894226867d090106b60088059005a02bc0b780b528b6069c02383c50e5246740a4931d18125664757808b103d069e023811912b624644b086f90a5a4bec43d92b92b4625220b6c2b11701046640093b90a7e594c2c384b923ce12141589699018204a408c8e9f01a619941e48d0b0f76346208cd1e716f201e468040d39a06344c0348b7c818300448f3853f0b0e4ee4b298373016a044c08a935902fa5acc0a440898986505a011c25f106e095a00fc059005a406c600827d20f500663a2963880230224008804702d900462cc80110112016490d80190046222400f9625005a169c33088f6811324fc06089650112234c034894a811303044ac8089079614dc0d6965a8183259406092ad0ada252a060c0c1075222244b2889500f2172c46c40c1911224dc4b280c10dce034c1a9852d239d034e04483cb25be22e2060c08907964b7c45c8089079613c409496f712ca0d4c4a3913f00da4e1a04fc70921d102260608089013e034c08c84b70eed046604f80c11161034e44480c101a623ac47088d923ba2392069c09f0182046406080d303610466242877681a70a9c444929f12ee034c32388170cc6069c8b0409f9112022400883cf0b4e008c1e6801f0b3200640e28059005a011c04f96250cc204640f095891415071644480c10112169c00f81c517864e5448d827305c207ec35486b516ae0b0e05c802c83f70e8c7e141c58b4e1664449874b233622240088023003e006405c802d2c4a3b62060c5cb11224dec02c927b0e2a02242d385a1058607ec9ca81c5056a24fc158891b0cfa3c8424282e31386231c4d489990df2030443442e387960b8c4dc89ab107a267a171d421110622f20e2d37b00b20b0c044939507263e441618089272a4dec7908485038a02fc02c839324f61c5444485730022169c2698023079a007c00c85830e52571c1f693bb029637a41cf851f06b61bdc4e980c11bc10b0e9bd88890b4e007c48d82730586016417482c5111202241e783cd25a20c0c3a5884912f62c1c4ba42c3a6f6016417182c30e950c0e16288892aca16ac011830e85d349ec38a8991131a261c37c852d054e25ba171d37b052e0c0c39b42e1932225cc4c682a725590b0e36586b508f509c6a91813883f702249a784b11e4106c648189be834f02fc53c419d851240320b6c05926f5058e87c901104fa41da069c2a70afd0306438875c809f058c7d88f6b14ba)) (q (ReplayFast.packedGroup 6 0x39941428e3c81e703cc7c38f0d01e23a82229cf871f16114c7c2475193b227fc0348d8e8e670fe4387c611283d1c2e7488e9504123a3a384c0a100b6009237bcdbd1b7615a231dce491c9615a2238c4710c75121e2ba84868deb0c740ff46e1826a0baca3b83b48da70aac3c046a58a0a145c0be4695929e0972093c12700491a3e68c95d719cd1a0e38d8a1918e9148e291852f15c919f616189f489071c844f0426584ca120c86982792119120e143848284cb449483e827b217d07b61cb81b680eb099403a869703d915e694881910aea0b0c39093d3070e4adc2bc85a70d4d01de03b827286df15448c7427584ea0dba060c2750181122613a848888fb09d423e467b84ea29d233bc275260507a613a8ec4818709d4061401b84ea006a016c1e9005919a64d9802c856709d4159466193aa00b222dc45b0059116622c802c800b0014016420584ea081232dc65b0059185e30b802c80b30164016465f84ea50a204ec2750139077e13a81de8cbb09d4b1a465784ea389a32ac2751b09194633b802c87930f2401642d985b200b2327cbed005918b6686802c82df09d40b744f389e600b218cc319005901ce13a80728c2b09d4531460f84ea25722f1c27512d1177613a87508bb709d4b0e42cf84ea0b3a1e3c3c70059175613a876e8b9709d492945bb84ea50fa2dac27510a116be13a8f788b5709d471845a784ea517a2d0c275292d167e13a946c8b374d5c016459984ea52722c8c2750ecd160e13a93768aff09d487a457b84ea4b2a2bcc27517bd15363ed802c8a8b09d464c454384ea3c2a280c27510810a7e13a829e89ff09d4afc435d86ba00b227cc2752d6113de13a921689eb09d490444f184ea5332277c27527fd13ae13a941c89d309d490644e784ea476a15ec2bd0059138632b802c89bb09d48bd4299853200b2269c27524350a3e147802c852b0a540164297852e00b2149c293005902ee05d802c85230a44016428d851a00b2145c28b0059078613a81e085ef09d417b42fb84ea0bea261c65500590b9e173802c8973197c01641db83b600b21c1c275070502c6058802c84cf099c016440da23e1032243c1571631117675f86f32cb51106220856326e6117206bc0d717b9057e24383d30ade133c29291c10fc61f9c98487ff02be482a25bc14902fd0dbe531959d25a625741b786370b9a0a6a1a8c3512cf511ae13a961d20c9118eb3e92df08c628921c3c19727a61c841c393711b7253f48d8414b9afa003c09a80a1025e009402d8451020a11ac0a581910aea505c29f8eb306c212dc9bc851f1c661b8435344b7a19e1a9c6dc91b10ed6556446a836d04b512d6246854b09f6263a257c38b0bb9129e8e38dde86e718fc05280e2818300b429f8571034a550c9e983730ac2129c0a7817d018200c4a0744a78742544c91b9004892b0c2c7c08f41246e09f47b344898072503a241c28120cd100602c9402813f027c2418281080223348574483a0e2418c384906a890301641e083bd0e8a0bea155c78d055511f6052838284d70164a01826a86170c2c7d88f45050a3e02008c01113bd11ee0088a5088cb0044ac944638022269a22dc01113a111660088956800b0044002445180225642217c0111dcd0fb60088c54879f004425a43cd802211921e5c01119810f26008848885b3004416c43c7802214021dbc01127090ed600893b081af004406b43af8022513a1ccc01129b50e5e00893de872700448ae438f80224c4a0a4c01102910dee0088de286cb004430a412d802204b21aec01115790d36008944c86930044853434180225af20a9c01102a50cfe0089238867b00448fa433580224f8218ac01128a10c460089454861f00449da430380224e2a175c011250d0ba600891c885c700448e942e18022475215ec01123310a6e00885ae804b004401241dda63601642b8874725ea140ca0e87a7297e00b405a811503ba2722139c01125d1027e870809f216d09be137903b04fa4282137c28905023fea135c059056600b20fdc01117f1071602c802d036b3edc0d8cf5104fa3dea05ec17b28c2053cb0f401b8c9e02f4a07801b1cb106b611e8e0e834f385470b85688197069c06581ad091a125c6ce41ad9cfe069e53b81a7092a126453741a794ee29b42568d988197369c2f184a31b3500869428cbd0369005e32e802c801f005c49d8021001e007c49a81a711a24a7ca448ef50ad624c44a880cb068606b499388b6835b007c49a81a711a220cc4b041a7834e0ac445b835312c1069e007801f126a0084065916912c1032e0e681c9075e0ecc1c582b52a7200b2010c01d0042003c05c88d1242212844a44021803a003c05c82b10e3622dc297896106a64fbc609401d803e24d2007c017127600744aa81ad002e550c1588d15240e008400789950d96032c45b89191106258200ec01d12a9059633a8586803b07240e680e30042069c00789950e52068c0b281ad003a0ac468a401d8ae216a400e859b116a5d144b341ad92c223440348948834f005caa193d31276258446889352016005c49d81c9039a038c007801d039e3f8c44680cb05ba55920b2c021001e0694396899481c70a6c505802c803f1c8453e401780b200b40d3801726a602e42d481cd0b46246433e82631429005e00b8023116e016401681cd0392007c3a383b9076e) (q (ReplayFast.packedGroup 6 0xd5e9588c74817b003c05e8b5f02aa0dea05ec35701790f862518c78817b320c1f08c73017214b402c94ed18e20e541f78a1f0d3a205c90087ed10da31ec2b983f106b22f44a248c7d05f602f4094848310de36e43ee43f1872a016495b859087df008cb778ac318f22ef42b68aa487c302e4554883307c10d5e64194ed06ae31c21f0ca1f00462b0a1abc357008e287a1abcc8306ae31cc94f88330ad62b0c95e8c7c86af0e541ab8359256e0f821abc357072a0fae077848086af0d5ca6143e180b21d14703859087ab0f5450f807919050f566418c7505a214b41ea8c71028e4a2c52b43d598ea4f4c09482d11dea2f949b28ac3177a04dca6c8c7d18ee517463c43cda7a631ca1b2c10f09a214e43eb84150e060f341b28c1e87a715b4a2043c98cba4e8a1b8c55d08390be639082f886a30b9c32d434f85ce185a17bc65500b10b960178cb885c7072c38442d789861942151ce0300b106be0e786df0535063631f859a8257450c1e440718cf21cca035c71d076d001e03587430b0a4bdc0038b7900d61d0c97b80072b8a2a2c03580710e86161497b80072b8a15c4036872f07c206bc2a687310dce04ac2778eeb1b8606349bc9395015904ae09584ef1df506be3a1858500e201b439783e100d64bdc00395c50e4206bc00b82a31dd63bec1c58b52854713bc00b41af8e420f8439b86e71f9204ae41a8b530df23a32035c06b035e4e5409580710e86161415182d129620b5cace86c31f210b5e6aa841f1aa10a8e31680170e6e1b9c6108d551aa234dc6a4406b825601c403587430e3620cc8e692b30f7a1dfc657887d0a9a005c173873d0e3a1c7c33186cd298218448c941afa72a04ac038806b0e8616142bb940b07c206bc151871b239a4acc3de877f195e21f400b82e70da21cf20d7c58d0a06502c2b89379015a06ba151c2a31a9201a46a142a380da0a8c6a887f91ab10a8e0a092e11a7d04ae3a1858525ee001cae2818f29e604aa0d7c721032e0fc4969418f8aee2a3a095c7430e5e1d0c2c295c50aee0f840958eb1166504ae3a195c500e255245928b1f0df203240d78acc80e31d0c2c292f714721d0c038858525ee001c0958a3f08ba259c3738a4518422792095c74325ee04ac1e98a3a82571d0c2c284d90ead01c697b80072b8a15dc4e2406b8e864bdcae2806b139a01ac3a195c5153601ac3a185852b8a01c40378ade80e31d0cae2858525ee323a035c74325ee001cae2858500d601c44ec8c8e80e34bdc00389e480d71d0cae2858525ee026c03589f70e864bdc2c2874f14d601c4754406ba72a01ac0648be724021ef40c7834f0255063e9ca806b0e86161497b80072b8a15dc0648751235a2ff469b8c06831b3b4c2b8827d162e00ec75e406b8e8657142c292f70136001c1d48577031a063c03582d7069e0bdc1518baf0c5a0d445c842a3828252c42ff8d8c831f2d0c606806917fd063653d89ed0e9e28020bfc3a32299057e171926d0535025e2b082a3029e391c0be817f0062025c193947680d70b5c0358eda81f71d0c003c18d01fa550c01c81290e5e4a142c594f32b8a142c24291b5017e197c003815f147e063c172806d06a603ea172cd05164e012c5df892f15fd063e397815f269e33ea0afd34f02be063407e954300724a1428591b50cbe001c1728a610a42063a172d2850a4257149a782e5162a005c025854d0e6e0d4c6a187150dce59ec6098fdf2b420b5c41342e5a50a1484aa1818f8252005c2a687370e2a1b9c3fe93fa82bf4a142859543007246d432f934f2b8a254c39783e302be5524942850b236a02fc2c584852b8a53cc72a8b1f07d6153438a894d1599057e003954300724a1428591b50cbe1484ae2818d01fa057c4eb8353002e012c39b8a530dce473a0afd2850a1646d405f954329e604a490587fb0fda2efc51e4007aa8600e4942850b236a197c05f934f2b8a254c2c584850a4253cc3978129031e001c1728a7313ba29ec45088a507a6057c38987f50f76520436c8824800f4d3ca79872f2b8a4a1428591b5017e063c26795430072197c2c584850a4204a43438d8714d6266c4ce8d8d0ade110c00b804b0a9a1cdc0038d4885cb0b9472a8b2485cb482c3fd87ed177e2cb403687d4831f28fc5998d931a0a11b46d2418d80b21d2440585ae81fb4d3c51b80fd1ace35c43a1936d272a1cbc5898d750a5235e207ec18d0df228dcaa18039269e1d0c2c4936d272a1cbc285852109262c346828d731ac646d403683eb088602fc32f8469002e15343f887f70fe61c543ef876310f2104c07e87410bf22d520c6c527099e28dcaa1803902524d3c34382e51abe26144c1856f0e8616249ca858b0a16358424291b5088602fc32f80170096153439b8d3b000f1c54373952929024fac3fd83d707aa1fb4a338dcb2a9e06340c783ef0cd6001c41f864c85cb1d0cae286f9146e550c01c8129269e4a142c594f30a1612148da865f05ca35a4339920b132e2f1400b854d0ff62fbc2fc871525360b9ca6a42e58b161214aa1812905ca012c69e837119410b9637c856f24160f4c17246739ac201b4585427b9bbe09ec13c82811c9909ee71e827b1cc906be33981af0e7d124e2498d6288ab2a4c22a8a888ed310142058ecb04fa3ada3b3c20f1cb91d963ac8e0b1c360a1c70847598eb20a0c1448e4c8eb3) (ReplayFast.packedGroup 6 0x15f42a381db06ca4fec68c41db824a160424b81db03cf0d4c57141db824a574468940db800e006c061c2c507661f148b492b924de342a024c0c319ae012406d82d10752001c8b483b326ca32bc6658bc7198e0ac40cb8b73223a333c0d2929516ba04a46688bdb0ee1030e02480db000e02240ed80c322d2113a061c2d107520ecc65783471996339c5c294b7223a346468984d125be15cc06141db8092036c16883a904b2001a06dc049000e02245198a45068e45a41d982b9003501260038089001e006c0f38a33148a076c33780db0a5a0d1c8b48c6917ee12144f2933f14ae1b9c2fc82b1002e27dc15a873506c62734367834f060601242f886dd10ed079e00d8007058a079c66b91690766250466682b112f22dca0f3c01b058a0ea400381e704b30ac4665812507661ef43e2929b257215f42a3929283cf001c3f48b8512f2342a0edca4501b64b242a889e5056227320afc19f003505567db8fdf05123d4208dc0a51c0504660c8812b03b60f1a003c089000e290468e86f902360ac45738353003648cc687800702360ac408c8ae68237001c7834119800e34740448a4106a6046467180fb2cf5046600380891c522e045208d1d0a6a0d4c37c868706d2006c162811b21fe334c37381bf073646c432780df02de120a080c0ad2b0e038a044c2a727a604040aa8b85000e34740448aeb1a16302c40b9161017e0b7c817887b0e7a198c0078129212212ec722884f08fe0fec224834103cd0406080900b02aa0cea080c089054e065c0aa83a9001e14b403c8a8b18da1be408c8b7f09a204045bc84c10a72535c5bd856d0afa206c2a8880d16e61c3438886e70bf2484cb7b86ab025204cc1ee883100ca10f4152851307ea057a080c155075201e40448c6d151609642a8810116e509661768b7a820305541d4807902322dfc37c8089151614b4153800f0e460404337870d0e221b9c2fc860725a646c459e86a9283e0eda080c155075201e408c8b7f054e13440448a8b0a5a065c283851308224de459e82f304b246c4373810084b3144c28d85070e4613440078017076e17742f483f90bea096405682f8823302240aa83a900f22a2c37c82a7001e13642b5918f06de206440d882316e61f9440687c70e1a1b9c96991b10d561aa432283b716f60464286851307ea0fe49bc89fb2abe509a08cc70f05962cf2044c2a702aa0ea400780890fd60464783807916fe2dec1ab83ed16f1046608c83af001e1fac1538d190c8e463c331881722c202fc848884f07f609cc9e943af82aa2e121abd58328b90a9e0aa800f06ae02243f582a7170a1a3c68e42a782aa0d5c00780890fd60a9c80593fd17022dfc43d856b2572025424280b716f60bb45bc435782aa001c153835715ce2e044198d1c86af0a9c0aa8357075e2a2a1d8cb7f0ad64ab45c243af82aa1c6c5c2928d07160b0a1abc2a7075201e494f856d1a150cee0038b80859717bc00d42a7875205545ba807919cd0556165808502aa003c23282a7067633749568d0a8677003c05782c3016a0f2c05f810700360cec5dd8cde86770ae41c5826308d50b2e0aa800719c6003c232819105620b0c83c838b02a2515c00d939d057211aa0aac2b1256e003c23281910aea0b0c9e9872120f2151408f86a6824b14bc2968aea81f70b1400d40bd868a4c1a00dc00f0036287c05e8ac305621fac5af8c7d01f631fc19d856b253e31ca07dc0bd1586006c50f80c98aee046205ec0bd18fe006c50f80c903ba31d2064c0bd18fe006c50f800f23ce31dc63c80c908ca550c922833518fa48ac3b68c7a8193006c50f8b5f2016320a05ecc79017a14bc00d8a1f07c215b41b4871b0afa4a7c40b8b5f0fda4a6c1e8873b017e037427d812518f5006e07d8c7f18f203248c088172536006c1e68c72803703ec63f801b00b231e4064918110364b542978c7501de4f4c1658129121e4ea49a58c71017e06fc5af8d35190503ee2bb8c7901f610545af40fb98f2006c02c8c7501de003c07d82b1017602cc05c890f15860f2c25280bf01fe1d843e183b306a6320a00dc3b116be0d5c63983af0ae20fc4077800f01f6550c05c834d00720b540aa801b05fa55921d8c3af0aee105463c427b894e546c13d43af98fe02f463a82d107622d7c1d784af18e50ec663f8c79017a0ac4561852f18ea0d5c639838b0ada0ec220ac0691905104e6dc80a51c060e0c2ca87590b42382a1f8c0ef07df176c0cb83d5834a00e427f43af817a0f521abc57501de003c158835718fe03ecaa183af05fa0d3495b85a71ed90d5e05e8c7505a20ac45618c7924de4d2c41180bf0f8e06fc1ab8c70878f0b9c1e380e3017610ba1f0c56d017a31cc19d852f0afa205c40d929b25aa0fbc5af83e12dd10fbe63a929118e2560c9d4433b817a2b0c1588b5f07aa31e419d80c995860ac45af926f0192227a165c64f19061b9c16543cda7fa320a064c0c918f602fc56180bd0aee15b493784a3102e20648e183ef079a04dc63e93d124164a7c88b86e718ee31cc33193370f610fbe09483cd8ada4a7c1e643e18df2320a19dc2c3143d0b2e05e833b16be0f54165433b87c202f463a835302861beca70833a859702f463a835305962d7c0a0807918f2287c9e9812910a50b2e16583e1a52231c2165c0bd0a5e0574165886705864ae450f83e12591))))) (q (q (q (ReplayFast.packedGroup 6 0x69200cc26f1ad5003631b82a2800f0064024800d000e0164755803f050609e4a8d8f3e807f3d9c13e951b1e81006601f800d009a0e0400c86e313c1006601f800d009a0e0400c806e809b001c17880590f96001c1dc800d0389012601f800d009a0064003804901de013c15a82f100362ad41c081ff0552171c0cb843e809f0034003804f00b100fe0038059001a012400d82bb007e546c033406b80d60a0413e902880d73fd4144908c80cf001c02c800d00ce099417887cb0092006c15d803e80cf013400c83a6801b001c02c806b05e2077c6dc8067001901c6018803902f5003600380a500b201ac2ed8019009203bcb92800d032e0272037d17727a501ae003805900d601bc2698595023501be01d806b800e0164024801b057636e46ff841300b1019e1dc8154809b001c1a580590092006c15d85db007e10041788eab0a86550a01fc8f7092a1b040da4019800e4bbc01f8019000e012400d80c70e9203bc9d28d26807f006c00387450032016401f92bd06b24d14a918615000e1d140e2403f8092031c0038059057600fc092880f021100fe02480c7000e016415d8d0715ce34740a094a50ef21dec96a876124fe368c43480f917aa123467e806505e201340338d0e8033001c01f8b810e92538c01f8b81000e1d245bc872f00322cf4024806f170a181c01f8b8116f6127c003874901de003c5bf874d0a4a1b9c5be87310e6e1964076403f800e01ac1a18359151600fc00d406b80322cf40358079000e01c41ca8b75257a0ec2035c00700d6006c02c8071072a0ee45ba8263249241ea03cca8b06aa2e12038c00700320fac024403f80322cf402480d5007e1f645bd406b800e012402c8019167a0b341df8b3d00b20e545ba826b0f96006c131850120c63fbc15b8223044a2a8c12182048033001c026801880cf186c0cd929904c100fe09f8b7d001e019c5bf8365007d019e035816100ce21ba01fc03f16f101ae0a0856b00d601240cc801a80d715ac00392ef170a14bc272881b101a5254033c6e7000e1d1455c8b7d001e00fc5bc84b32b7601aa01fc0070092016489f88230ec6006c15d8d40800f001c01f8cf1009203bc07e8007162200fe0038cf500ce332437c800700e22ddc0c885750a5a006c49e8939009233ac251856d24de2be404a854f29a254b440c8ced19b21c5438b87190ce21f948e1839b037e27849b880e1060a00fc03c8cef0dd2115c41587d30f7212cc1c6912280f313442c880ba80e3006c06d804880cf001c67a806729da2dda033c00719ea1bec189852d00921a1c1588add1996050cac58ce919d6128c2b6926f058220e49398a2d22fe205c40c81290b661b9c03387e5242633bc26784db10064704ac2404980e2012400393b919e2021403c8b76810b022400d80710092001c9488085199233b43ad8cea811301c4024800701124ee46784089800e01c466c808916ee012403cc07919e902260388049000e003c23282b1010a148c6758ced261a1a0c40b4071808e01260038a370092279402c834b0bb6001c51b80590092279400d834b146a098c3a28007146e01244f282b125de28cc4e68a4506c63b82024c007146e01c451981470e0201245209653269e28ec4e68a390a664e9400d80d1147901260388049146501c651d8007146e01c4520874500b215b404489cd257a0d64a918a4500364d141e286f9146a185457c809502720bdc51e93290d5a4cda044c071021e2902038c007146e594c9a78a3b139a28e40a08533274a006c5228ac514790126a768a44800f001c04480711116223c02482b113ca291429686f9147615b4272929f102e206451a92012536458488b91c3032e4f4c39d80bf0cc64a5409485530e2e28fc26f945d03561ba41eb8a39028a4cdc0668a3c809302240388a3b00e202244e68a450df2046400380490ada1394956881b146a20341cd81bf09061c3405486e7236205bc327415f901a3a24969411980e202244e6800713ca043e5f28a4480e301c4003801b12f2042668580dba206205c27285490a8e1032038c071170a036c168800700e22dec251926f10461d8c08180650f8e0ecc1a188190fca006c0cf8b7d009235942a78375167a461c0a7818116ba27ea06dc071000e005c00d82c5033e2df45bd926f102e208c94d87c707662e1463693fb1aca1c5459e873516ba1b9c5bc969911322dfa038c0fb00e2036c158800702be079c689407183b6036c1a182b10092001c0448687001e006c12c88171036208c94d87df0ec6043c1ff852b09522a7c1038071054e0ae439a82cb0232061c38d93fd297a1cf44b1895f23fa13ec37e86ff0cda04220c3c2b104e6061a08cc2d702310b2e06d82b1153e09644118763000e01241a18575001e32bc0c3835315b60e6c08c859109a255620c3caeb19ce061c2aa42b9801e1c54390830327f60d446578ce6854f036c1588a9f00920d0c00780170ca632bc08c8ce704e70d4c56d406b8e6201ac39b410f80920ac400d8343001e317454f861b0966043c139811919ce1c6c3da873d002e0b9c72b411980e2055c0c8839b037e4dc4241830701c2037c1828e03023109ce02482b106a64ff49488ada84b3036c02481570562001c007913f231e31741b28d1906a62b920edc0db0092055c1588007001e1ef43e2929b257244fc8c7812518ba) (ReplayFast.packedGroup 6 0x505c29f8589001e04d403580b3025e009400a95c50e5a59f4b88801102e200cc39480b90ae259dc21d95870ad2135415e82d90bb217ac1b08313012e04fc52f8a36812f143c37b8e431c16394471085bf03e101c603e80b30a7e15c40d280970176064c80c800f0049011603e806b0a7e15c40cc80bb008a069404b901905d10116038801100d602ec0cc807d016614fc2c480b92b8a505c1758015031a1c9c022806328260e82031c14b07490116a0b819905d60054022817108c614fc2b8831306b60c9c19180e50a3e018c2ae8477120a04e2038c01100d602ec0cc846300fa02cc29f8589282e239c03889fd025e00cc0b882eb002a027c21d91b10e6a0e3c690409f8ae25474070826880e3072429f81a52a3606240388319271101f69dd806b0a7e162405c857716224a2476440718176068ca3782e880d701ac038829680d75714a0b806b23c5018e0078135025e00cc175801500c501ae008853f0b120d6c128800f00d601dc03e82fd2d86027c059946f061d027ea0b806b00220d6c128800f00ee01f4067846304a6091411c82070a7e162405c815d01d20e9417e96770cd202cca3182eb008a05ac145809f1de2453c87891470812336a04fc09f1dde454482d902721161b4c247409f8d124524779902b0812074203ed5430296504a03bd41700ba11d4ab5406b8022003c122825106b614fc2c4941700ee4d5409a806b01660054175406ba6aa14346be81352b8a15c40358727162d01de008800f0472094429f96ab00e202cc05d830e80e314fc2c482fc8023003c03e8071025e04d401280110a7e162403b82fd016501f629f800f002201c403b95c5282e01f48f140118a7e162405c95c50ae2118c0388129026a01dc04f87270292060c03280a70166004406a80e5258e2fc430480fc814f13fc13d8b16813f01c409781352b8a15c408682e9004a02cc05080a7014a09ec6be85690e520dcc79a853f0b1202e42bb8b11030e0b4c325809f1a15043629f8589282201c403e94170172118c094813500ee004c1da869f17e20434032819b236235f40bf85771621066e10b80fd97b22f345e9968b179d01c629f8571034a5ab4a30817b00e203f20ccc1c9039a038a0c3cfb11f460eac7c54015802a0fec4e784c6830308d4b0141618e4a11420a3c1a52aea0ba20a2c03b0cbd01be6c4806f051209f4768406ba3621cd41d0871f04da01aa026caa10099050e25181030ec2207493741418046167a09fc2bf058e0b7433e41398ac218ec71087671c1504960a0840f17cd04663a58e051c0e13aa087c051004903f66e682e881c31354268951c81a313444fe40cb81660092027c72b116901262458d0680430164010951b009e0eec06580d105ea0bbc08a8107053e183c024827503ba038423f808918be4f1407cc4392c6618bc1fb833c81a30344010804f07763edc01c97252a3606c402c40ed9d7209f476740d18042013c1dd805927a648dca8d81b481970084027805902220944018865d0b060f2417483c2809f36e4027408b863a580a027c059008f546c8b34021aa3600846dc803f0f4a0162010c04f1b72011c02c80070c1e003c1dc80490e620c0c2e885c50b9e00840888115020e0774070843908fe032a010c059009e001c02383b925b6069401c865f001e183c39883030ba201246dc80e10041013e1de80230781011e39683c50b9a01640688047034a15942b0954301161cb46dc85cd00b216d43958653009e197458b8419007600860108abf019a0222027c653008e06940c981950aca003c6dc85cd00b216d41778111022a041c05a81dd080211fc06586530b3a013c29c963306f210e2027d3c50549011e045872d1b72173402c85b50e5600e40d184f110b2011c31a8653244a218c33a850d1cce377c13e804f02220454ac4843718be3852027c65f019a2afc70a404780b213c401c808b0e5a36e439585cd27ae011c58b804f1ccd022e39585cd00b2156c0d2857f10b2022c068c00727ad022e2b985130ae214146dc80590ca6022c0888115086e032e62f8088811715cc2ad85570ae2032cb158e63034e09f471a403f80463db402c4023807e0774177802305ea03441dc83bb00b2044408a81070116166433d85df0bb60db46dc81f306f246c41c393d3034638ec42c8675116a4e7c6df8c5f178239da045c03f07760ee406882f505de077408880ed0116008c02c816309f23ad40f240ed807e041c1dc92ae807f03b407c80fd01a2016408782f105ee15cc47b80e10e5200fc23f410f81f2034402c810f05f503b607e83b9023204940c880ed0371049608c805901f203f42b9874701a21b2c32e841911ee038455f803f8aba159401f411980b203e4068872911ed03e602c80fd0ae636e406880f908f9043e36088f681fb1d1c06880590e8a03f426481098196022207ec3ef00b103e66fe8ddb051237b2076c56508e606ea070c8bf0b750356a0882ea81a30ee406880d51882016206dceff1dca0a0476740d58076323402c40d180b20db42ca85a0819b12140658e45038d02760de80b91806129450240899ee23eb413e8f48810b3d247e682891f5901ae0358d8080f3354c03c828105123fe203cd09d04fa40e2037cead05023aea033c0cb25d5013e6ef827d1bb50136852913d04fa4102024c635157217349eb403f8912)) (q (ReplayFast.packedGroup 6 0x52126c00d049909e600682ce84eb003433b4273801a0f420d4c00d035109c60068cca84df0034607426d801a3642135c00d254109a600689b084cb00343d4413b801a04ea131c00d06c10966006898884a7003448e4243801a0bfa11cc00d19d5085e0068d6c840b00346b94203801a33b20ffc00d161507ce0068d2a83e300346bb41e7801a262a0f2c00d179507860068b1283bf003458741dd801a2bb20edc00d19b107460068366838f003451b41c5801a2b720dfc00d0e9506f600683a28373003465241b7801a329a0dac00d159106c60068b9e835f00345ce41ab801a2e6a0d3c00d171506760068b64831f0034546415f801a0e9208cc00d1af5043e07e830a811b0234008409181220042084cc630d7e35fa075c00d195102f605e9182802303ac66d800d1a02042467e8011021e4ee405c811905865b641bb410f80c600340848cfd01d604640878d490022069a087c11914720b74006810919fa046468080112db259ea084c1190aee0422075c1190212003408c801100c6043c075929115de34bc4418c8681d7003408c806300223174075800d02324f4c0948011031e07ac0318c5d0339043e006801127a604a408c810f031e057c0f58b7882bf0034008810f0232018c62e80eb974e03ac658410f801a018c00880070af2057c0878a6a82bf003400880070af2018c08c8adf02be09220c3c4850c8a061a0cfc00d073d057e08c806305ba28e20aac2971f21043e006811900222c740aa8d49252234bc0878cb082ab003408c8011163a064416e871b0e7234bc0ab81b7196202fcada88790ec2361c25280fe8233003467441099a0233f4084815f2016055446d87eb174215ac9568b8d000e04620afc00d02be018c343874b1f8604241d18119801a003c3a58e051c0e065cace92d30232100c94a85cd1ade0a4c0c1415f8212018c00686870e960ce43438cfd19f2132c4954109801a067c0848cfd00c61a1c3a5815f034f2bec4418c9282bf069c4418a270df246140af881a834f14b44e6869d102e4a6ca7f8aca833f0034084806305861a1c08c8cda833b5b145b3410995be33f49fe92cd10ee203437c89ad021243ba06fcd7d2856550c06f82ea83370b142d6419989e20c2a0cac0bb0195063600682fc8317003467a4187858e521a0bfc6b90d7605fa0c1c1af05c1060618e9241040505fe8978eeb080e44da093c2e9024d05c60068cf082ab550c0078314829700341af40138a72004a04fc039079501ce006839c80b32a640a5400d801a0164039809e829705c40a581552049052e0a58ffc82e3432c0a590ea82cb001c17d416391023aaa0aac2851f6101ce0068059007601ca0a5c287033904fe898909b04fa40da09ec13d212e09f481a413d85120a047fb413987fa147c02f85f682371ad4340410f868a2152054c0a903660df4320410d89ee0a3a084c69b00c503e601a8181046a164c0f040d7ac36129c24440c18e5a13c454c402189c2011c010865305fa18dc7b684e0808f18dc27080b7022a011a05bc6350c6602dc069951b0181034e0d181648183035c05b95430c6218d449485770ca603048f380b901a612442458cf68183035c05b95430c6218d4494857709c21974aea80d300c6126406040d7816e161c29e86312a8618d449485770236034c0318665226902de31a84e10c6218dc329859501ae51c42d0810909c216542d0863722ce138406b85950b4216a40868193073203e405a82e9032e064405b80210c6e041c08782530dca332c1ce8162821f194c0108d90821b194c270863501ae16542d085a9016e4adc05a8633015e043401086370cea0694912961b022203e421b88590e6246ec6c840d7aa3616a432986310c6618d42ca84e10c6e043c39280d70111046e01085950b5218cc329863109c218d431b810f0e4a022406b92070235035e06b80b5038d046e2bb9417125247ec05a847b017204f49e980d3162212441c58cda81af317c06b81c6821f15c42b984c518be1684b16410d8a261c944e740fd8076134c2ca811b1ed9004e19e8133002642ea074c4d128ca4d54352853b0692147a072c53b2aea0522070c3972b65028601880a1021d035667383a90022018c25282dd19961c6c06a8c6d03161fbc00d40d580c6055c00d91b52b6a02fc067d6c710f10336ace828d0905032628494748183018c0038a3b019a1f3424591b71479026604c8010814f02cc1a081468133016404c85a1001a027e0108154813300842ca8059001a1cbcace826d04e1025e8188ea0807f01d405c40238de21bcc14d400d807e02940118059001a0c2c01d82a30b2a134a03ec11f20f101de7878f130d123c42038d1890a920262035c4510795018e00380b8808b42c485a84091da900ce0ca844b116900561d294fd2439004606480150b06005403595c50ae200cc0d28135002201141ea80e2808b1ca40534011802200cc0d28171026a0054035853f0af613742a185d50afe134c8d8826d06b61c742c987070abe01dc6be83a104c900ce0d181910066064c0ca801500d6004429f8589017215dc1b0946f004a00ec06082d3162100ce00a806b002214fc2c4835b059e1f2c0d180c0802b505c29f858900e2003c09a80b3025e009400a8011008a01f414981a300660e3c04b80630741025e17c83a2806701c40d180450532) (q (ReplayFast.packedGroup 6 0x4026888501810136000804d0bbe02a43588c330b8a16ea054c001009a002c05481150d6e0632026c00100160134060c0a9016b0454070404d8002013406b818c809b00040838115009a02d4103823d1b723ec406080dd1dd21a2c77140c1809a000408a80b506da189c6dc8fb1047a081c083800b1f6603048958f2f20b21a2c15740b5816a3eda060cfb1020e04547d680291e11013602680c1000203d40c6800b01521714060810881eb01340608275000101367a280011f62013413f908901ea04540a040f59f6209fc000800b00de422405490810d8e0594083818c8183002c00086c30d7a02a2005c00b01810386003818c8017001c01e800b07c6479c0df8fb6801713440058fb7253202bc1358f450706496a060c007031a0002005c5cf000e05fa000c10f0016173c0bf8c892c6614e4268800f2a362a6435c80010d7e1ca4396862f0eaa144c8be839280b310ec008400b821e002c02c81090ba2020e6dc916680b3002c08780c10022130404181612a7a02a4b048058801703dc00a810f01fa051486080f5021e061c86290031dae20b401093d70b9a43240058c670072075c79d400b821e38f400580e12195061e2e286bb02ff00849eb40f58d7e03d207bc0151f5a3a6c07b8f8082c302a4a9e84f682931d4c701414585aa0aec1688007036d03d600a90cb1dd6016407881451e610386b158729162d03767618ee91dc632b474540d78d8e3eda069c063004f0b6c013409d9d363a4c3d68ea31d4e3a943158697050d009e16e81e4800302d406e8881002a3e047a28001105e058474d8cab004e1afc13c82931ed602747d785b727aa1e043c5878d1022204c0e18f590cfe3ecc34882a11c3e11848d1409d816a03747c0801500023a6c65586bf04f20a4c7b580bb02c222047a293c91f5607043c0954b2c163ecc1558f58800302d406e8f811bda005400086b9013a3c2407a869f1f59027635c803101c25cba000c09d016a0004008809b01a602643ca409d816a00047d588811e8a3ebc2db80dd1f02035c1ff814901660f6c0e0878b1026387c7d9809d0e5a13f204ec6a91bde37b405a809d08e21ca4886409d9f5a509404e414981ba195c0b140019f5e00c44408f4501ba3e0400a8c8911be39f41ff84251ed63eb4186800101ea3d6478481cb08c65cba05ac1490586058c05a8db9061502d616180b50c19058e0b1916682cb41fc0148f1c82c322040ea960b1059052605782c304da37bc6f686c1070630ca084c2c3008e4f5a070d2030a82576c0189609066e1ca40a485e881bb059414b40b78b9e0b0c05b93d681af3d141108fae81a73eb47d584051f5d03060bf8108815310e46bf801080fb02bc03e80b503f60f2c23d810701ba0cd416180a92a3605bc8b340a98152168479a85930b2a1a1403ac07500c502a626b8575020202a4071407d832207340e481cf05861a9c8b3810704e501ce90389fc8097038c080804a803f007c04c800f06c609c403e8072815b018c11c820326ce062a039c0731f3501f60cf837a80971ca42b4401f813215c40cb8721003e59dc02581eb01664f4c0cb94fd2362561ca4d404ba7a600e4390804a803f4f4c01c87210ae2007c025c1e90089007e00f804582be0e1a00fc04b01664f4c01c8721003e15c40708045098e11cc0b040458132254c05993d3009600443908197002a034c903946300fa099413880c1008a561c05691b129fa1a9a022c0b3003e4f4c01c80e1032e11441b1811f008a0a2c35340c18166007c9e9803901c2065c3a98623089a11441b1811f0d4e0a2c0c4830080fb4f4c0088129035202e403e861d0df214c442f407d95621be42988acc802b06ec0cb81a50252035c0038099139a29140e380b906a6061c37c819900224bcc42e929b002a481c51f861d149259b4514401581ae06ec04c8197034a061c0cc8571018200548d884b90526259c03e86a6802b02cc0cb81a500721c8400f94fd0d4e4dc400a80e11c664adc054419981ae06ec0c380990ae203040598197034a1c84b3b8199236253f40f5c6a7256e126a0ccc2932b0e526c353418781ae06ec00380b9038e291404c89cd032e069409492910df207ac4f194ff0cce21dc43c88af101a2134008870d0a7a59dc373858713da061c8d840d78376030415480c1016606ec0cb80d7056e53da06bc0c10376065c0d294fd01ae0c6c0e382b72b3a0a5c22f40d7837603042418293056e5672060c007031a06ec0cb80d7034a03040cc40d78376065c0d280390e424b4c8d882c10d8213fc2a180d6858306ec8d881bb0042065c0d280390e424f5c27f85d1031a035a15fc7210bc50ae6204801085534b4c32781be8377291451a82a903750ade00381be85534ab42b68a3a837729040dd8007017228d404c89cd25661dfc43e95b5003506ee04c89cd000e02e40e38a45110606ec15489e2837702644e681c7148a0d4c0dd807306c63e6a154ca4501322734a1180bf0552288c33388af002259dc52a936714a50aa6a1180bf148a02644e683530e3611bc0089677147a4d9c51d41bb8322291400380b9038e067c1bd8e850376221ca41848528420a9eb3b8010854b020400842a387e6004214fc1370a7651bc0a3428d8a7a0042143c5b9102a1932142c0352ade23c2141c11101c500360068e3684f700345884015801a) (ReplayFast.packedGroup 6 0xaf2064c0010165030600086608173000425c40b787fe0f8a05ac3ff0c45004621e8010815f10d400840a987be0042051c4230021026e2128010812f105c008408f8c260042043c3dd0021020e2198010810310ac008407f8862004203dc421002101e603d801080e701fc008406f810e0042033c539002101261fb801080870fd4008403f84aa1a7a01bc00f076900ce50186c5044d00b600884bf002900ae25e8010803f010c00f89fd0bae239c3c8802b243214e406881c900260d8c0168723006604c417c855b03420cfc0a98b48806707240008291000a099cace83f52496507c0a986b32bbe2c62016c0010532007c000802b06c627f4021879111ce486429c81c9006600dc0168755014d00de4fe92190a72175c06881c90002116422d8b18805b00b40df9219082e007c000802b06c627f42eb879103921acc38783030e6a2164011828f0c8615940d240338ab2156c39a8859034900b600989fd2432010c015801f11ce1e441198245005a000414c9283269e15c41b1853901a2072422d80b302ee147c0c98417029a00fa016c001051e4a0c9a783630a72072428e851901920c8419394cb090a00541bd80a72d3a02fc2bb890b006600b46ae80c51aa900ce0d38b9717220b749b08166805b01a46a780c51a95007e00f81ef0bae48644fe81c900021e4430d861308b201cc0df401f8bae27f40e48001003e1164016802b00261e4412f81f704e20a64ace819f2215007e0e489fd0086486429c802d01a2004c00f87910e5a00cc92580230a7210f4289875500ea0ba431c4033802600b400f879104be1c9c39689fd10b2072402192190a7200ac0688001082e00dc033804904e207dc01180330a3e155c14786428067145c019815280cf17c4359802304d618e423c80a30242017c0124049839214e40a38deb1e4d00de12f85f30046145428e872700661b540fa8333024d007e0e485d7008600b4009801f2a361cd418185f304be48ba00fc01313fa48642eb80d12a3653bc0e4853900021cd42ac830307ea492c23c811d003e06fc35981390329007ea7781c9000212fc059812d003d00b600082948057004c02189fd243200ac29c8123157653bc0e4800120324ecc0be9251004a00b4072872704d23f0a015c13713f9004e0098037000226d403f802b025e003c065402b802600dc4da807f001e0c42009c03700260f8c21489072252161c15b4013802656a401b802b0ba64f6c2718e4f009207441268007017209b488840498002003c04080a68057004c39b802b1c320ada015c0130e6e00ac024809b084a481c15b404980260004059800f0682015c01b8133014200ac04083e50e6e0adc39a85630e6e481c3a18385098d00ae00082c2802f0c8418f4013a396106c212803711be01e4ad480130e5a2164015801704e23e9a00bd40b001e14e4000801706ba019c04783cf049a012488a4067801e1344033806e80571cb400084e1001e008c2ec83ff03a2081c1288f511e7203dc0158fda8027020c04b85392586003c0094097801e00041b1835d002e019c23c80b302a5020e0418097002a018c000827101520b740578297216502be16e84a515c2342c1248ccc815300040c58239094a443c80990fb222616cc3018784812f01ec007833c8107000425c8539001e13441ae8083011e0f3c12691e7012e116488a848702fe3c1a04bc00123ce005c0df4083801e00041ae853909a2005c0338dcd010501e6000829900f1019e2b885570ab2156c2b98066810700040534079a43201e43c8808110b227f429c81c9028d01e612392190bae1e8c4fe80d1039256a400087370e6a1564181807300f217b436781be80f314e40e4806f9b9a029a000c06f0002020c03c806f00021d940718dff030a01bc00080e31bfe1d9415f807980de0004159806f000248dc8b3406f800203f2023c48301ba0cb48bb4019999a36cc11c400181c2045400080a509ce011c39a92dd00320212023c001014a05ba000c019016a03840038111008e00842e58109016e1744000404781c2044405a801900f2011c054806e8003000409f843900223b3413e8096815306c4008921901ae0002037d09b22c60a048984047910a01e2014c4ab00c50066003818d003200a431b80af1c0500a60148019008e004403785c50b9e044400080a90182101c819827d21290306076800081531da4000406f800e042400c4029aa36006602380110052006490c85ab022202a200cc01105060004037840708160064118813c8153000405480db0182101c1409094805300a405784e725ba1cd2014c0470022044408380a50bbe00042738735144a00a40038148808f12140cc8015000e04440db8047035106de2428199002a04440d88107015e479c0248e4509ea23da0d8c885253210e20d4d3d70b9617f2024c1a900c605fc02441a982fe343a0ccc0ef01c1062621c82b8830f12c4008417f80c612845d241659a0a07c40f982050eb606e2078cf411d1e03c478141619b72058a0a2c541002105060d8887303c1043e11f88d681ef3e447e9869b1fb503d67e68fcf0d1a3e1a06ec1970711035e76682811136456a014c0290816101475b82891df100a60608289206640f475c80291e2d030677f840722bd02a620584051df20a04765404d853a006a005cf811d3608b47d740018016)))) (q (q (ReplayFast.packedGroup 6 0xe447e8800b0b821bb40e786d701950086018803501123d247e585b7009a00247c380e3006658cc2e7803d0c7a074c3c38857002655f47e9806709b200d47a48fcb0b6e008439680af1fa2010c37686d7053501360038031006a022414b8fcd00c63f2c3448fcf1fa622fc01e804d07ce019c08d82a3015d013601a8f490b6e00c404486050c0200f431e80b70ba613647e886ef247d00d60008295006900fe7e58ea103123f1201acf87006a0a647e6803300623dc401f8237009900fe7c3803f00c501360268f5c8063018c0308f87006a0a4c7e686870062179401f40618bbe3f3c1458db91f9a021444281131f95015600380fc807f1a645804035806a36e47b640359d56029403184f5006100ce031802702390056146858680173dc41b58f9480130024103801502c613cc0058055040e2202018c0f512d63e3434c8fdc8017002400a800b01c6093c03a400b80c2002410380b5006201d4005800900c60b6c04680ed040e552c0e880808063081c440803500ea00c400485c500c200540b18de71bca3dfc01f8f870116020c30f85e70bd200cc6e68173012500ce04680790106168c2f480330295022e0318207002a058c25580f6810302041088f630d263d72040d1b31f4901d674a806305b60202030c2070016002403a81e300c101d6103801502c6002403a86b909e5020600a820702c603da03ac00b08ce093c0044015801600241038015021a0186385805580aa08341098f4080ab002c9908f54802b00540008009040e018431280551e8201d405a80811f0a00bc2e182e50f121f3c1ec829308a501d610380091e82189434386b90d5e3e2c7c6862900ea56a42294075801216f401795a91f090156103800900c2005402a862504123d2403186930d323d3caa58f4c80c30054005846680ab005400584670016002410380550c4a3d7202ac00900163d5410380552a96018c3498f6280ab002c7aa8f610d32018a01ac00b006a3d5410e8f3c806b08441058f40802b0024103810c8017081c00481e3001217ac103800b1e8200547bf82232bea3a52019c031029e054c04980b0802b002c6f28de7001217ac10393e92c2a57d4100801500c200cc216400b801217ac103800b006a57d400a403598de0022005c0090016038c10385eb0d76497200ac0f30029002e103800b02c20c2a005c00b040e00249f485eb01ee57d4078821f043a3a62005c207001217ac36480090482002c0cb93708017002c0048241040e4fa491b830b01ee03c410f8e9c8017081caf9800981c200240058227006a4ccc0878120807700c402a81cb01ee0654174809302ea5abc0bc8173063a111201ac21504123d2a005c207110200d404580e1040e01d4005842724b20a3c091400b80ea00d404580e100160a3c0878122801701d404580090016081c01d828f258e02741168fd51fb23e5c07c8f7280eb081c3e54035801200d4068820700e903e61b5862b050d00d606880351945022e00480e1040e1bd406880352462081c0708009007648bc2c9808b01f20346068822d1e5503e62cb8593030103467af82131d45022e00480e1040e022c03ac0d300c603b479286990d363f52004c0e11f12002410d8f55041e3d0401a82072462081c1078f411cb63d9c0b1824b1f1e16cc7c08f8b0c5601d47be95650db60a1c1c886030dd501d6103824b23620c2418d8f82801337946f380e1040e034400483230246396c11380552bc636e413b8074801303447c080e1040e37540fe95ff044e00247c680f91102396c9638f8b084e55947c78629050d03460708207063a03446ea822681f3474407c84e91d2e01640a2814a81c304b40938f891efe08bc0708e94824f3d0c1038881024d04b60968edd1f4208547ab412d9f1208647bf40e181c23d0a093c207024e04b4098c69700c504b67d0822904223a8c7af8055040217c42138062824f3e8c1158fd48247242c1c080d482433ef47a382211f05042e1958323065237ca072c4a100c503560ed812119c6018c08e82dd0002048c4bf80e50322032405d8d5103da129405f80ff0ec21f0c06a83b281cb25f44c080e5023a018c5cc8d51094a327c881896d018e1ef43ae88470efe49a443e810a8247039408e806305ba220ca58812316c502be05780130021048e0908ce301ca0d4c08e80630df2219414682dd0492220c64a8587030e3214a1180bf26ce325a090c0e5024201f46738be516e9048667380e506a6066c639410b858e199c39e85ef0e2e220c97d86a30d421bfc2d886492555040e146810a81cb2b6c072809919c5039656d80e50206003c2318ce08207003c090918f10461d8c03281db023a069401882e900e612a407d8102824304a40648cdd05d6517403940e595b63374072918f10461d8c0ed811d094604846a2801a82430ac45ba40e58192003c670853b2aea039208ec00101ed045e30c8062822b003c09b853b053e4a54aba82630ace12da089c68900c504463e187610205042e016858681df03bc3e8410981de1332049c0ef0125041e07784c881cf03bc07340fd81de090a00ac117002901e603c8014811b023400a40f785860052076c113002902c6058801481d3042c00a407d80fa0052072c13701d1038611a828481b7000415440cd8002033206bc00108b1034611986f4801b00346fa40cb8002) (ReplayFast.packedGroup 6 0x481c397965b2caa029c6e686f30e5a1c9c37881a300a6014402b803500fe021443580410e0a17a4138836300ed01fe0ae807f054a09340e88076809f006400780a1002601940518001056e02242b69181028620640048e07056a1f94043808f00fe019c22081a3009e025a050c0c9000206440d280bb026602840f640b5803205742b680950281006611c8001003203da04dc5f9016900a6036802901d1019e95d965b010e019a047c087000e023a04bcfdf1f2204c47ed408b810a0122040c00f023e45dc228808a80ef3e847d181131f4901c6151805e8073064400a80c9034a00e407f80bf03d9018e00c8063021e208c3e3831301f60ecc158827080c700640878817240215dc18980fb056e045c031815f00ed018e9608b84803302040318019002a01c45bd407780ee435a00cc0fb002a02f406c8313159a006406140819a0e020403180fb0e0202646d983b30f7a1f0494d92d501c6025c54880f31759025e04c9543025232d40b48acc81030264570806301f617ea031c09700c6020407d80150172036c5489423013602fc56680cf020d036e00a8acd01af440c3ae80da8173026468340819a6202645784063999a15dc04b8ae1001e018c001807b805615dc00082b70102012c6b7955901720a4c03d4063856203f45bd4003801e59f400186f3056e035a012c02500c5021e0438062810b0214031400b8016018a087c3d300c504365a580628217286c031410984de018a083d4ff00c50406558806281fb2aa403140f99376018a062c0c500c503d6480806281e7092403140f1862e018a077c8ab00c503b6441806281d30eb403140e3a5f6018a070d2a900c503767dc806281b75d0c03140d5a6ce018a068d38f00c50336b45806281970ab403140c7acda018a05bd5af00c502d6a638062816756d403140b1a9ba018a057d21f00c502aeae580628153199c03140a5893a018a051c4a500c502763008062812f025c685409b80c6005400b9423017e32d407f943b2b69025e031835305ba005404b9543032204a449187c10f864b543b08dcf2b1e03fa04bc06305ba52c4031888316d1024e004801580c6121425684ab094a0054683408f80ce13b2046c13300d5022e2d286e3196d02260d7821700d20462043c6870211021634380ee808f011c06a408381ba0352022c04501a9020606d80d480f7060c06a407986d21902006c369001901de06680d480eb0be406a4005800a0352037c12b01a9018631080d480b70da4134404da82a0352025d59d01a9010e9e980d4807f0da4913403d85c20352016c72101a900ae0cb80d4804f0da40de401f86d2067a003c007004e00f40158063030e012c01f868104de4adc7e08007016600f40c385710146025c04d807b003e00b4026804302be06f419781970c421a9a026c10104c24de4192819e805b00f4003802b030e1a04031802d014603f4213403f807a01ec00392850166061c2b8801f007d012e01e807b000e4a1405981870ae2007c026803fab0e012c14b803e809758cc2689378807f5cfc01f84d10096068c39692c2809b00f4003802b00c6061c051804d0d02109a026c03d000e00ac01680fd00f6009c03181870146025c04d801f00861a0402684550036220c5a0404dabc201da021d543006221648d88735033e22a434a9422804f02640034017a5220352003c043001e118c00b80f7000e018c07e802703a206fc12690bc802f016c00f803d00f6026c04b80a301ee010c02684d106c6042c003825b020e0a2c2b98017064a048a02fc007020d016e01e804301ee026c00f80a304c20b9c0838573237a0974054808709a2025c03d805b0326068c17482e324ea017c0ac81f90daa147a02dc03d008603dc04d801f0146098417381070ae646f412e80b30152134404b807b00c211cc02d82e30ad20d043058151279e157c199890880c300f4021809b003e028c13082e7237a01ec04b804d014e056413881bf1f4d013609b8abb0229010e0038331037e3afa020c0230e6900feb1980e2807b03dc003810901ee00fc2e9803d0c7900fe01f803d016d00fe29b92c30082001c0778063026604a400780b300d602642bb827b003622ac5c28aeb018e049201dc05101cd00d631c85ed053500ce9bc80d4806300c40e6834c80630dec0e78122805f31ac0b840258592006a010c06f00e60092005c587001212ac14640099fa600c401a80891bf237ec0058207005e00247cf80210076512a010c00b040e001c05a8015037d002601087810f2e00bc0058009006200d40448f491ee208941058fcb1eba57944218fcf24ae3c32010c0351e9200847e2803101120b92017c00b006a3d240108ea1007e08341118f5d1f3e09047dd400b805e3e1c00380211f8a00c401a80891e923dc46fc8fad1bf63eec0198fcf117e010c7ae858f1e1a02ac9bc81bd01aa06cc005829702d60692021c007004257940d6803e806700d47a480211f8a00c404481c10f021e5c0038f710556495c7ae8f0d108600fc11d80fd01d100be019803500623d240108fc50b8600bc04481d91f5900ce01a80310112018c16e80f6804300d4018803301c600842e4803d07ce481c7e986c7037d00ce018803501120a5c01095a91d421724018803501123d247d680091f0e0dfc019803d2c661e1c31e84d90f6e215c0478fd30e5a)) (q (ReplayFast.packedGroup 5 0x1d8c0128009003a00e400180090089000e0048003003a01ea001c09900050026026811d0162208c3e38025008602640648009001a021c0a280190a22147402d8f83008201541a18091001e1b840bd4019823a02640218009010e0514012802102fa019400c4021823a02640218009010e0514064804d0162208c3e38025025e04d40078021006e0d0c020401180360044011810b102d00460238053003600040198485023a0044043910301d2051442380650069014e08e804715a6005406b4047813215dc0238103054e018a023c0470aee014c04c8ad701ae0472031c053018a2cb2002c063000900660a1801880e326b4002406f896a0062034c8690031019e636800480c31ce4002405f81da001202cc0e10009015e09d801880a701a400c405181aa0062027c0d1003101362b6801880930d4c0024047814a0062021c0e5003101061d98004807f001400d80ef15d500f600c8ae70ada02c440b929b0166006a019c0930239008e0878018800f0a340034011810e01c2002c005038a0044007846280230064008811d014600cc01e94ad102e4a6c05980fd01320adc0ce811d001e026406f8022807b02640b84033813200440f881e701fa00cc0d580df040900ce00c856d0886032a008c0330022006c054803d0112006400080f70146007406f80ab00be39d4009403d803200cc00e801108c6010c06482eb000204a407b801b12f200f40d580df009a059201ec019014652b4a2e881d028a01cc024884d006b026c0034011803200cc00281b503be15b4072810f01ba205c0ee810b002100ce00c8001000a03dc04c81b503c21be42a58101054e07fa008c017031d001e008800700b100ae00c80b70519008e00c80a300be0424055916c800b008c002857704f5001600c800101ee008c0029543025200ac153806d0316040406681b88057064400080bb01ee032401581ed017e02b2015c019003a096438d84b504a5008e0b8801902ba001449382b70ada0394997881710324a6c3f284411c0e381401980b3012a03aa002c019001e13440648001017600140c881ed034a02fc046810900260fa443c87f3021a080a009c191034a000405d80c9001e07b41bd8575005a005c030808101050016009811d000200d4015802d0086001415b8a2b00960a4c14b829902aa011403a804704ae034a002c0c9001e010c1a0802d018200ac26880010ae214dc9038033000e019c378804508b60dc4011800500de00f4223808b065d00d600c811d014600d40009207000e595408e8067007e068c2b884d10192009c03c8122806b02d40444013801e004c08e84d10002057402785710a6e) (q (ReplayFast.packedGroup 4 0x4b9438d91b8800f001415380070006000403e8025001e4adc01c80130eba1d8494d87c30082012407a8d128003000407b80070012019c00280030012009400a80410f7a044403682a7001a00140018015004a0104088806d054e1ef4004800300be03c45b5400d81e22eba004c0050006015c0018005003600a406282a71a2500160018009023a0094006800500e21c6c0308d38800b000c08e800d004a01c408e80050012335a006c02500190026004801102ae46d4001807d004a02fc07c40118022005c0044011801201f4001802500e23472004c11d004a0024006c2b7000205540254009804e0adc7e1400782ba000e008800700062a2a003c00d2a8600c4064800900fa000c00f801d013e02fc010803b01ce017400c85f9000e021404e858715ee00ac59640078002001a00cc0030032056c0278b2c804300040649543003a027c01680bb006200cc03584d70bc100360048003001a2b4c0018af3018e21f43e3802f00b1003603e800f004a013405888230ec600e2004c00100fa002400b9423019202fc006810501ce017401085f900460274003402380062b5c596871b00dd0086001871b00322b5c0378b2c8033009400a8003015e0144567400d801201f4001803f054d002600b807d007a000e008809902da013408e80b11046) (ReplayFast.packedGroup 0 0x4001800500fa550c012800b0252001c042806900421d743af929b25aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34861 : (runProg 6 (evenMask 217) (s34861,get4 s34861 0) p34861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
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
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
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
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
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
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h31 h63 h64 h70 h78 h80 h87 h90 h94 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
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
  have good : Claims4 f s34861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3712,Z7424,(R u1 Z3 1)⟩,⟨(R Z985 u87 87),Z4792,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1843,(R Z5391 u102 102),Z1843,Z1843⟩,⟨Z2645,(R (R Z6284 u16 16) u80 80),Z2645,Z2645⟩⟩,⟨⟨Z177,Z3984,(R Z7599 u94 94),Z177⟩,⟨Z1104,(R Z4895 u124 124),Z1104,Z1104⟩,⟨Z2047,(R (R (R Z5517 u26 26) u87 87) u90 90),Z2047,Z2047⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z6688 u64 64),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R Z378 u16 16),Z4334,(R (R Z7740 u64 64) u94 94),(R Z378 u16 16)⟩,⟨Z1267,Z5007,Z1267,Z1267⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R (R Z5622 u26 26) u90 90) u124 124),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z6877 u64 64),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z615,(R Z4543 u124 124),Z615,Z615⟩,⟨(R Z1513 u94 94),(R (R Z5242 u26 26) u90 90),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z5790 u102 102),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3488,(R (R (R Z7334 u16 16) u80 80) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R Z7456 u94 94),(R u65 Z31 65)⟩,⟨Z1002,(R Z4814 u87 87),Z1002,Z1002⟩,⟨Z1874,(R Z5426 u87 87),Z1874,Z1874⟩,⟨(R Z2678 u124 124),Z6354,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4037 u124 124),Z7623,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1152,(R Z4944 u102 102),Z1152,Z1152⟩,⟨Z2063,(R (R Z5543 u87 87) u102 102),Z2063,Z2063⟩,⟨(R Z2864 u64 64),(R (R Z6773 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4398 u87 87),(R Z7767 u64 64),(R u65 Z443 65)⟩,⟨Z1390,(R Z5031 u102 102),Z1390,Z1390⟩,⟨Z2242,Z5654,Z2242,Z2242⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7104,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4624 u102 102),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1621 u127 127),Z5279,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2513 113),(R (R Z5832 u102 102) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3545,(R (R Z7357 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,Z7483,(R u65 Z70 65)⟩,⟨Z1024,(R (R Z4833 u26 26) u90 90),Z1024,Z1024⟩,⟨Z1890,Z5449,Z1890,Z1890⟩,⟨(R u113 Z2726 113),(R Z6464 u31 31),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z302,Z4102,(R Z7653 u94 94),Z302⟩,⟨Z1207,(R Z4963 u124 124),Z1207,Z1207⟩,⟨Z2094,(R (R Z5574 u87 87) u124 124),Z2094,Z2094⟩,⟨Z2881,Z6796,Z2881,Z2881⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4433 u26 26) u90 90),(R (R Z7793 u64 64) u94 94),(R u43 Z519 43)⟩,⟨Z1411,Z5199,Z1411,Z1411⟩,⟨(R u107 Z2277 107),Z5713,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u63 (R (R Z3237 u31 31) u47 47) 63),(R (R Z7295 u16 16) u80 80),(R u63 (R (R Z3237 u31 31) u47 47) 63),(R u63 (R (R Z3237 u31 31) u47 47) 63)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4710 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z5333 u87 87),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u49 Z2531 49),Z6012,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3616,(R (R (R Z7374 u16 16) u31 31) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R Z7565 u64 64),(R u65 Z130 65)⟩,⟨Z1041,(R Z4868 u102 102),Z1041,Z1041⟩,⟨Z1996,(R (R Z5485 u102 102) u124 124),Z1996,Z1996⟩,⟨(R Z2783 u102 102),(R (R Z6572 u31 31) u94 94),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z344,Z4232,Z7678,Z344⟩,⟨Z1224,(R (R (R Z4983 u26 26) u90 90) u102 102),Z1224,Z1224⟩,⟨Z2178,(R (R Z5602 u26 26) u90 90),Z2178,Z2178⟩,⟨(R u113 Z2934 113),(R Z6849 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z568,(R (R (R Z4458 u26 26) u90 90) u124 124),(R Z7826 u64 64),Z568⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5223 u87 87),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 Z2324 109),Z5754,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3395,(R (R Z7316 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z932,Z4769,Z932,Z932⟩,⟨(R Z1778 u102 102),Z5364,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2588 49),(R (R Z6244 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3656,(R (R (R Z7396 u16 16) u64 64) u80 80),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,Z7430,(R u65 Z19 65)⟩,⟨Z990,(R Z4796 u124 124),Z990,Z990⟩,⟨Z1853,Z5398,Z1853,Z1853⟩,⟨Z2650,Z6296,Z2650,Z2650⟩⟩,⟨⟨Z183,(R Z3996 u87 87),(R (R Z7604 u64 64) u94 94),Z183⟩,⟨Z1113,(R Z4923 u87 87),Z1113,Z1113⟩,⟨Z2051,(R (R Z5524 u87 87) u102 102),Z2051,Z2051⟩,⟨Z2841,(R (R Z6732 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u70 Z383 70),Z4342,(R Z7746 u31 31),(R u70 Z383 70)⟩,⟨(R Z1301 u90 90),(R Z5013 u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2229 107),(R (R (R Z5628 u26 26) u90 90) u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3067,(R (R (R Z7059 u16 16) u80 80) u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u45 Z631 45),Z4562,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1517 u94 94),(R Z5255 u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R Z2484 u80 80) u110 110),Z5797,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3495,(R (R Z7338 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R Z7464 u31 31),(R u1 Z39 1)⟩,⟨Z1006,(R (R Z4818 u87 87) u102 102),Z1006,Z1006⟩,⟨Z1878,(R (R Z5433 u26 26) u90 90),Z1878,Z1878⟩,⟨(R u49 Z2682 49),Z6380,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4056,(R Z7629 u64 64),(R u65 Z232 65)⟩,⟨Z1160,Z4948,Z1160,Z1160⟩,⟨Z2067,(R (R Z5548 u87 87) u124 124),Z2067,Z2067⟩,⟨Z2868,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z459,(R Z4406 u87 87),(R (R (R Z7775 u31 31) u64 64) u94 94),Z459⟩,⟨Z1394,Z5037,Z1394,Z1394⟩,⟨(R u43 Z2246 43),(R Z5660 u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 Z3186 126),Z7125,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4636 u102 102),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1625,(R Z5287 u102 102),Z1625,Z1625⟩,⟨(R u113 Z2517 113),(R Z5844 u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3561,(R (R (R (R Z7362 u16 16) u31 31) u80 80) u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,Z7489,(R u1 Z92 1)⟩,⟨Z1028,(R Z4841 u102 102),Z1028,Z1028⟩,⟨(R u109 Z1931 109),Z5457,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2746,Z6474,Z2746,Z2746⟩⟩,⟨⟨Z309,(R Z4110 u124 124),(R Z7658 u94 94),Z309⟩,⟨Z1211,(R Z4969 u87 87),Z1211,Z1211⟩,⟨(R Z2099 u102 102),(R (R Z5588 u26 26) u90 90),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2885,(R Z6809 u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4438 u26 26) u90 90) u102 102),(R Z7800 u31 31),(R u107 Z542 107)⟩,⟨Z1421,(R Z5205 u124 124),Z1421,Z1421⟩,⟨(R u45 Z2301 45),(R Z5722 u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3310,(R (R Z7301 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4736,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5341 u26 26) u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2551 113),Z6116,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3620,(R (R (R Z7382 u16 16) u64 64) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z152,Z3864,Z7571,Z152⟩,⟨Z1077,Z4872,Z1077,Z1077⟩,⟨(R Z2018 u47 47),Z5495,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2797,(R (R Z6600 u64 64) u94 94),Z2797,Z2797⟩⟩,⟨⟨(R Z350 u87 87),(R Z4242 u124 124),Z7683,(R Z350 u87 87)⟩,⟨Z1241,(R (R Z4987 u26 26) u90 90),Z1241,Z1241⟩,⟨Z2201,(R (R Z5608 u26 26) u90 90),Z2201,Z2201⟩,⟨Z2960,(R Z6853 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R Z588 u16 16),Z4492,(R Z7836 u64 64),(R Z588 u16 16)⟩,⟨Z1466,(R (R Z5227 u87 87) u102 102),Z1466,Z1466⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z5761 u102 102),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3432,(R (R Z7322 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨Z941,Z4775,Z941,Z941⟩,⟨Z1784,Z5369,Z1784,Z1784⟩,⟨(R u113 Z2604 113),(R (R Z6254 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3675,(R Z7402 u94 94),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R Z7445 u31 31),(R u65 Z23 65)⟩,⟨Z994,Z4802,Z994,Z994⟩,⟨Z1861,Z5404,Z1861,Z1861⟩,⟨Z2661,(R Z6314 u94 94),Z2661,Z2661⟩⟩,⟨⟨Z187,(R (R Z4000 u26 26) u90 90),(R (R Z7611 u31 31) u64 64),Z187⟩,⟨Z1128,(R Z4929 u102 102),Z1128,Z1128⟩,⟨Z2055,(R (R Z5529 u87 87) u124 124),Z2055,Z2055⟩,⟨Z2847,(R (R Z6765 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u70 Z391 70),Z4354,Z7755,(R u70 Z391 70)⟩,⟨Z1306,Z5017,Z1306,Z1306⟩,⟨(R u107 Z2234 107),(R (R Z5634 u26 26) u90 90),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3077 u64 64),(R (R Z7064 u16 16) u80 80),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4580 u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),Z5261,(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u49 Z2505 49),Z5803,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3501,(R (R (R Z7342 u16 16) u64 64) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3799,Z7468,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1016,(R (R Z4823 u87 87) u124 124),Z1016,Z1016⟩,⟨Z1882,(R (R Z5437 u26 26) u90 90),Z1882,Z1882⟩,⟨(R u113 Z2708 113),Z6404,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u70 Z276 70),Z4064,Z7645,(R u70 Z276 70)⟩,⟨(R Z1172 u31 31),Z4954,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2080,(R (R Z5556 u87 87) u124 124),Z2080,Z2080⟩,⟨Z2873,Z6783,Z2873,Z2873⟩⟩,⟨⟨Z489,(R (R Z4422 u26 26) u90 90),(R Z7782 u94 94),Z489⟩,⟨Z1399,Z5043,Z1399,Z1399⟩,⟨(R u43 Z2250 43),(R Z5682 u102 102),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (R Z7144 u64 64) u94 94),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4674,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),(R Z5300 u124 124),(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2523 49),(R Z5863 u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3591,(R (R (R Z7366 u16 16) u80 80) u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,Z7507,(R u65 Z115 65)⟩,⟨Z1032,Z4850,Z1032,Z1032⟩,⟨Z1949,(R Z5473 u102 102),Z1949,Z1949⟩,⟨(R Z2758 u62 62),Z6486,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z320,(R (R Z4202 u26 26) u90 90),(R Z7662 u31 31),Z320⟩,⟨Z1215,(R Z4973 u87 87),Z1215,Z1215⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5592 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2890,Z6814,Z2890,Z2890⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4446 u26 26) u90 90),(R Z7809 u31 31),(R u107 Z551 107)⟩,⟨Z1431,Z5211,Z1431,Z1431⟩,⟨(R u45 Z2310 45),(R (R Z5729 u102 102) u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3328,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z904 u26 26),Z4740,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1731,(R (R Z5345 u26 26) u90 90),Z1731,Z1731⟩,⟨(R u113 Z2555 113),(R Z6140 u31 31),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3641,(R (R Z7386 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z161,Z3880,Z7576,Z161⟩,⟨Z1093,(R Z4879 u102 102),Z1093,Z1093⟩,⟨Z2025,(R (R (R Z5509 u26 26) u87 87) u90 90),Z2025,Z2025⟩,⟨(R u63 Z2805 63),(R Z6649 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z359,(R Z4314 u87 87),(R Z7708 u31 31),Z359⟩,⟨Z1245,(R Z4994 u102 102),Z1245,Z1245⟩,⟨(R Z2206 u110 110),(R (R Z5612 u26 26) u90 90),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u126 Z2978 126),(R Z6859 u31 31),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z594,(R Z4504 u124 124),(R Z7847 u64 64),Z594⟩,⟨Z1475,(R (R Z5232 u87 87) u124 124),Z1475,Z1475⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5765 u102 102) u124 124),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3437,(R (R Z7326 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z960,Z4780,Z960,Z960⟩,⟨Z1807,Z5378,Z1807,Z1807⟩,⟨(R u113 Z2614 113),(R (R (R Z6261 u16 16) u31 31) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3683,Z7413,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,Z7451,(R u65 Z27 65)⟩,⟨Z998,Z4808,Z998,Z998⟩,⟨Z1866,(R (R (R Z5418 u26 26) u87 87) u90 90),Z1866,Z1866⟩,⟨Z2670,Z6332,Z2670,Z2670⟩⟩,⟨⟨Z191,Z4016,(R Z7617 u64 64),Z191⟩,⟨(R u70 Z1140 70),(R Z4938 u87 87),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2059,(R Z5536 u87 87),Z2059,Z2059⟩,⟨Z2856,(R (R Z6769 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z406,(R (R (R Z4370 u26 26) u87 87) u90 90),Z7761,Z406⟩,⟨(R Z1385 u31 31),Z5023,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2238 107),(R (R (R Z5640 u26 26) u90 90) u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u63 (R u45 Z3119 45) 63),Z7092,(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R u109 Z657 109),Z4608,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1604,(R Z5265 u124 124),Z1604,Z1604⟩,⟨(R u113 Z2509 113),(R Z5818 u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3519,(R (R (R Z7352 u16 16) u64 64) u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3811,Z7475,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1020,(R (R Z4829 u26 26) u90 90),Z1020,Z1020⟩,⟨Z1886,Z5443,Z1886,Z1886⟩,⟨(R u113 Z2718 113),(R Z6448 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R (R Z4072 u26 26) u90 90),Z7649,(R u78 (R u70 Z287 70) 78)⟩,⟨Z1203,Z4959,Z1203,Z1203⟩,⟨Z2084,(R Z5567 u87 87),Z2084,Z2084⟩,⟨Z2877,Z6788,Z2877,Z2877⟩⟩,⟨⟨Z500,(R (R Z4429 u26 26) u90 90),(R Z7787 u94 94),Z500⟩,⟨Z1407,(R Z5051 u124 124),Z1407,Z1407⟩,⟨(R u107 Z2270 107),(R Z5699 u124 124),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R (R Z7187 u16 16) u64 64) u80 80),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4684 u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1660,(R (R Z5314 u26 26) u90 90),Z1660,Z1660⟩,⟨(R u49 Z2527 49),Z5976,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3604,(R (R (R Z7370 u16 16) u31 31) u80 80),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3849,(R Z7532 u94 94),(R u65 Z125 65)⟩,⟨Z1037,Z4854,Z1037,Z1037⟩,⟨(R Z1965 u6 6),(R Z5478 u124 124),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u126 Z2771 126),Z6556,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z331,Z4212,Z7667,Z331⟩,⟨Z1219,(R (R Z4979 u26 26) u90 90),Z1219,Z1219⟩,⟨Z2155,(R (R Z5598 u26 26) u90 90),Z2155,Z2155⟩,⟨(R u49 Z2895 49),Z6824,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4452 u26 26) u90 90),(R (R Z7817 u31 31) u64 64),(R u107 Z558 107)⟩,⟨Z1445,Z5217,Z1445,Z1445⟩,⟨(R u109 Z2320 109),(R Z5740 u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3357,(R (R (R Z7311 u16 16) u80 80) u94 94),Z3357,Z3357⟩⟩,⟨⟨(R Z908 u26 26),Z4746,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1754,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1754,Z1754⟩,⟨Z2575,(R Z6204 u31 31),Z2575,Z2575⟩,⟨Z3651,(R (R Z7390 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z173,Z3884,Z7593,Z173⟩,⟨Z1097,Z4885,Z1097,Z1097⟩,⟨Z2038,(R (R (R (R Z5513 u26 26) u87 87) u90 90) u102 102),Z2038,Z2038⟩,⟨Z2819,(R Z6672 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),Z4324,(R (R Z7733 u31 31) u94 94),(R (R Z374 u6 6) u16 16)⟩,⟨(R Z1249 u87 87),Z5002,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u43 Z2218 43),(R (R Z5618 u26 26) u90 90),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z6865,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨Z611,Z4534,Z611,Z611⟩,⟨(R Z1492 u31 31),(R (R Z5238 u26 26) u90 90),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z5776 u124 124),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3463,(R (R Z7330 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z972,Z4788,Z972,Z972⟩,⟨(R u107 Z1827 107),Z5385,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,(R (R Z6270 u16 16) u80 80),Z2628,Z2628⟩,⟨Z3691,Z7417,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R Z7425 u94 94),(R u1 Z4 1)⟩,⟨Z986,Z4793,Z986,Z986⟩,⟨Z1847,(R Z5392 u102 102),Z1847,Z1847⟩,⟨Z2646,(R (R (R Z6289 u16 16) u64 64) u80 80),Z2646,Z2646⟩⟩,⟨⟨Z178,Z3989,(R Z7600 u94 94),Z178⟩,⟨Z1106,(R Z4898 u124 124),Z1106,Z1106⟩,⟨Z2048,(R (R (R (R Z5518 u26 26) u87 87) u90 90) u124 124),Z2048,Z2048⟩,⟨(R (R Z2838 u87 87) u127 127),Z6690,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z4336,(R Z7743 u31 31),(R (R Z379 u6 6) u16 16)⟩,⟨(R Z1279 u26 26),Z5008,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2226 107),(R (R (R Z5625 u26 26) u90 90) u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3041 107),(R (R Z7053 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z616 u80 80),Z4553,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1514 u94 94),(R (R Z5243 u26 26) u90 90),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2478,(R Z5791 u102 102),Z2478,Z2478⟩,⟨Z3489,(R (R (R Z7335 u16 16) u31 31) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,(R Z7458 u94 94),(R u65 Z32 65)⟩,⟨Z1003,(R Z4815 u87 87),Z1003,Z1003⟩,⟨Z1875,(R (R Z5428 u87 87) u124 124),Z1875,Z1875⟩,⟨(R Z2679 u124 124),Z6356,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4038 u124 124),(R Z7626 u64 64),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1154,Z4945,Z1154,Z1154⟩,⟨Z2064,(R Z5544 u87 87),Z2064,Z2064⟩,⟨(R Z2865 u64 64),(R (R Z6774 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4400 u87 87),(R (R Z7770 u31 31) u94 94),(R u65 Z446 65)⟩,⟨Z1391,(R Z5032 u102 102),Z1391,Z1391⟩,⟨(R u43 Z2243 43),Z5656,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3150 109),Z7108,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4628 u102 102),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5280,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2514 113),Z5839,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3546,(R (R Z7358 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,Z7484,(R u65 Z71 65)⟩,⟨Z1025,(R (R Z4834 u26 26) u90 90),Z1025,Z1025⟩,⟨(R u45 Z1892 45),(R Z5451 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2731,Z6466,Z2731,Z2731⟩⟩,⟨⟨Z305,Z4104,(R Z7654 u94 94),Z305⟩,⟨Z1208,(R (R (R Z4966 u26 26) u87 87) u90 90),Z1208,Z1208⟩,⟨Z2095,(R (R Z5578 u87 87) u124 124),Z2095,Z2095⟩,⟨Z2882,(R Z6797 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4434 u26 26) u90 90),(R Z7797 u31 31),(R u43 Z522 43)⟩,⟨Z1413,Z5201,Z1413,Z1413⟩,⟨(R u45 Z2298 45),(R Z5717 u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 Z3304 126),(R (R Z7297 u16 16) u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4712 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5335 u87 87),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2532 49),(R Z6026 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3617,(R (R (R (R Z7376 u16 16) u31 31) u64 64) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z139,Z3861,Z7568,Z139⟩,⟨Z1044,Z4869,Z1044,Z1044⟩,⟨Z2003,Z5489,Z2003,Z2003⟩,⟨Z2787,(R Z6580 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R Z347 u87 87),Z4234,Z7679,(R Z347 u87 87)⟩,⟨Z1238,(R (R Z4984 u26 26) u90 90),Z1238,Z1238⟩,⟨Z2195,(R (R Z5603 u26 26) u90 90),Z2195,Z2195⟩,⟨(R u113 Z2937 113),(R Z6850 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z579,(R (R (R Z4459 u26 26) u90 90) u124 124),Z7833,Z579⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5224 u87 87),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u109 Z2325 109),Z5755,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3399,(R (R Z7317 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨(R Z933 u90 90),(R Z4770 u87 87),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1779 u102 102),(R Z5365 u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2591 49),(R (R Z6245 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3671,(R (R (R Z7397 u16 16) u64 64) u80 80),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z7432,(R u65 Z20 65)⟩,⟨Z991,(R Z4799 u87 87),Z991,Z991⟩,⟨Z1856,Z5399,Z1856,Z1856⟩,⟨Z2651,Z6302,Z2651,Z2651⟩⟩,⟨⟨Z184,(R (R Z3997 u26 26) u90 90),(R Z7607 u31 31),Z184⟩,⟨(R u70 Z1124 70),(R (R Z4924 u26 26) u90 90),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2052,(R Z5525 u87 87),Z2052,Z2052⟩,⟨Z2843,(R Z6739 u94 94),Z2843,Z2843⟩⟩,⟨⟨Z385,Z4344,(R (R Z7747 u31 31) u64 64),Z385⟩,⟨(R Z1302 u90 90),Z5014,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2230 107),(R (R (R (R Z5629 u26 26) u90 90) u102 102) u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3073 u64 64),(R (R (R Z7060 u16 16) u31 31) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4566,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1521,Z5258,Z1521,Z1521⟩,⟨(R (R Z2485 u80 80) u110 110),Z5798,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3496,(R (R Z7339 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R Z7465 u31 31),(R u1 Z43 1)⟩,⟨Z1007,(R Z4819 u87 87),Z1007,Z1007⟩,⟨Z1879,(R (R Z5434 u26 26) u90 90),Z1879,Z1879⟩,⟨(R u49 Z2688 49),Z6384,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4061,(R Z7631 u64 64),(R u65 Z233 65)⟩,⟨Z1161,(R Z4949 u124 124),Z1161,Z1161⟩,⟨Z2068,(R (R Z5551 u87 87) u102 102),Z2068,Z2068⟩,⟨Z2869,Z6779,Z2869,Z2869⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4408 u87 87),(R Z7776 u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨Z1395,Z5038,Z1395,Z1395⟩,⟨(R u43 Z2247 43),Z5666,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z3189 126),Z7134,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z4640 u102 102) u124 124),(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1636,(R Z5288 u102 102),Z1636,Z1636⟩,⟨(R u113 Z2518 113),(R Z5847 u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3572,(R (R (R Z7363 u16 16) u80 80) u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3828,(R Z7492 u94 94),(R u1 Z100 1)⟩,⟨Z1029,Z4844,Z1029,Z1029⟩,⟨(R u109 Z1936 109),Z5459,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2750,Z6476,Z2750,Z2750⟩⟩,⟨⟨Z310,(R Z4112 u124 124),(R (R Z7659 u64 64) u94 94),Z310⟩,⟨Z1212,(R Z4970 u87 87),Z1212,Z1212⟩,⟨Z2100,(R (R Z5589 u26 26) u90 90),Z2100,Z2100⟩,⟨Z2886,Z6811,Z2886,Z2886⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4440 u26 26) u90 90) u102 102),(R Z7803 u31 31),(R u107 Z545 107)⟩,⟨Z1422,(R Z5208 u87 87),Z1422,Z1422⟩,⟨(R u45 Z2306 45),(R Z5725 u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7302 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4737 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5342 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),Z6120,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3633,(R (R Z7383 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z158,Z3866,Z7573,Z158⟩,⟨(R Z1089 u87 87),(R Z4873 u124 124),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z2020 u47 47),(R Z5496 u124 124),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u63 Z2801 63),(R Z6612 u31 31),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4244 u124 124),(R Z7684 u64 64),(R Z351 u87 87)⟩,⟨Z1242,(R (R (R Z4988 u26 26) u90 90) u124 124),Z1242,Z1242⟩,⟨(R Z2202 u110 110),(R (R (R Z5609 u26 26) u90 90) u102 102),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R Z6855 u64 64) u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z589,Z4496,Z7837,Z589⟩,⟨Z1471,(R Z5228 u87 87),Z1471,Z1471⟩,⟨(R u45 Z2330 45),(R Z5762 u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3433,(R (R (R Z7323 u16 16) u80 80) u94 94),Z3433,Z3433⟩⟩,⟨⟨Z954,(R Z4776 u102 102),Z954,Z954⟩,⟨(R u43 Z1789 43),(R Z5370 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),(R (R Z6256 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3677,Z7406,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,Z7447,(R u65 Z24 65)⟩,⟨Z995,Z4804,Z995,Z995⟩,⟨Z1862,Z5408,Z1862,Z1862⟩,⟨Z2664,(R Z6320 u31 31),Z2664,Z2664⟩⟩,⟨⟨Z188,Z4004,Z7612,Z188⟩,⟨(R u70 Z1131 70),Z4930,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2056,(R Z5533 u87 87),Z2056,Z2056⟩,⟨Z2850,(R (R Z6766 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u70 Z392 70),Z4356,Z7757,(R u70 Z392 70)⟩,⟨Z1360,(R Z5018 u124 124),Z1360,Z1360⟩,⟨(R u107 Z2235 107),(R (R (R Z5635 u26 26) u90 90) u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3078 u64 64),(R (R Z7065 u16 16) u80 80),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4592 u102 102),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),Z5262,(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u113 Z2506 113),(R Z5804 u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3505,(R (R (R Z7345 u16 16) u31 31) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,Z7469,(R u65 Z63 65)⟩,⟨Z1017,(R (R Z4826 u26 26) u90 90),Z1017,Z1017⟩,⟨Z1883,(R (R Z5438 u26 26) u90 90),Z1883,Z1883⟩,⟨(R u113 Z2712 113),Z6412,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4066 u87 87),Z7646,(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1173 u31 31),Z4955,(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2081,(R (R Z5561 u87 87) u102 102),Z2081,Z2081⟩,⟨Z2874,(R Z6784 u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4424 u26 26) u90 90),(R Z7783 u94 94),(R u78 Z492 78)⟩,⟨Z1401,(R Z5044 u124 124),Z1401,Z1401⟩,⟨(R u43 Z2251 43),(R (R Z5684 u102 102) u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7149 u31 31),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨Z764,Z4676,Z764,Z764⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z5303,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2524 49),(R (R Z5966 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3599,(R (R (R Z7367 u16 16) u80 80) u94 94),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3843,(R Z7511 u64 64),(R u65 Z116 65)⟩,⟨Z1033,(R Z4851 u102 102),Z1033,Z1033⟩,⟨Z1955,Z5474,Z1955,Z1955⟩,⟨(R u126 Z2762 126),(R Z6492 u64 64),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z321,(R (R Z4204 u26 26) u90 90),(R Z7663 u31 31),Z321⟩,⟨Z1216,(R Z4974 u87 87),Z1216,Z1216⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5593 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2891,(R Z6817 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4448 u26 26) u90 90),(R Z7810 u31 31),(R u107 Z554 107)⟩,⟨Z1432,Z5213,Z1432,Z1432⟩,⟨(R u45 Z2311 45),Z5732,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3335,(R (R Z7307 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z905 u26 26),Z4741,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1742,(R (R Z5346 u26 26) u90 90),Z1742,Z1742⟩,⟨(R u113 Z2556 113),Z6148,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3642,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z164,Z3881,(R Z7577 u64 64),Z164⟩,⟨(R Z1094 u87 87),(R (R Z4880 u102 102) u124 124),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2026,(R (R (R Z5510 u26 26) u87 87) u90 90),Z2026,Z2026⟩,⟨(R u63 Z2807 63),(R Z6652 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z360,(R (R Z4318 u26 26) u90 90),(R (R Z7711 u31 31) u64 64),Z360⟩,⟨Z1246,Z4997,Z1246,Z1246⟩,⟨(R u43 Z2212 43),(R (R Z5613 u26 26) u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z2989 126),(R Z6860 u31 31),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z599,Z4516,(R Z7848 u64 64),Z599⟩,⟨Z1483,(R (R Z5235 u26 26) u90 90),Z1483,Z1483⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5768,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3439,(R (R Z7327 u16 16) u80 80),Z3439,Z3439⟩⟩,⟨⟨Z962,(R Z4781 u124 124),Z962,Z962⟩,⟨(R u107 Z1815 107),(R Z5382 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2616 113),(R (R (R Z6262 u16 16) u31 31) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3684,(R Z7414 u94 94),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R Z7452 u64 64),(R u65 Z28 65)⟩,⟨Z999,Z4809,Z999,Z999⟩,⟨Z1867,(R Z5419 u87 87),Z1867,Z1867⟩,⟨Z2673,Z6334,Z2673,Z2673⟩⟩,⟨⟨Z192,(R Z4020 u102 102),Z7618,Z192⟩,⟨(R Z1143 u94 94),(R (R Z4939 u26 26) u90 90),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2060,(R Z5537 u87 87),Z2060,Z2060⟩,⟨Z2859,(R (R (R Z6770 u16 16) u80 80) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4372 u26 26) u87 87) u90 90),(R Z7762 u64 64),(R u1 Z414 1)⟩,⟨Z1387,Z5025,Z1387,Z1387⟩,⟨(R u107 Z2239 107),(R (R Z5643 u26 26) u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u63 (R u45 Z3121 45) 63),Z7095,(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4609 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1610,Z5271,Z1610,Z1610⟩,⟨(R u113 Z2510 113),(R Z5819 u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3521,(R (R (R Z7354 u16 16) u31 31) u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3813,Z7479,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1021,(R (R (R Z4830 u26 26) u90 90) u102 102),Z1021,Z1021⟩,⟨Z1887,Z5445,Z1887,Z1887⟩,⟨(R u113 Z2719 113),Z6456,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4076,Z7650,(R u78 (R u70 Z290 70) 78)⟩,⟨Z1204,Z4960,Z1204,Z1204⟩,⟨Z2085,(R Z5568 u87 87),Z2085,Z2085⟩,⟨Z2878,Z6789,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4430 u26 26) u90 90),(R (R Z7790 u64 64) u94 94),(R u78 Z503 78)⟩,⟨Z1408,(R Z5194 u87 87),Z1408,Z1408⟩,⟨(R u107 Z2272 107),Z5708,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u47 47) 63) u64 64),(R Z7229 u94 94),(R (R u63 (R (R Z3234 u31 31) u47 47) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),Z4696,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1669,(R Z5324 u124 124),Z1669,Z1669⟩,⟨(R u49 Z2528 49),Z5982,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3613,(R (R (R Z7371 u16 16) u31 31) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R Z7541 u31 31),(R u65 Z126 65)⟩,⟨Z1038,(R Z4856 u124 124),Z1038,Z1038⟩,⟨(R Z1966 u6 6),(R Z5481 u102 102),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2773,Z6560,Z2773,Z2773⟩⟩,⟨⟨Z333,Z4218,Z7673,Z333⟩,⟨Z1220,(R (R Z4980 u26 26) u90 90),Z1220,Z1220⟩,⟨Z2175,(R (R Z5599 u26 26) u90 90),Z2175,Z2175⟩,⟨(R u49 Z2902 49),(R Z6828 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z559,(R (R Z4454 u26 26) u90 90),Z7819,Z559⟩,⟨Z1447,Z5218,Z1447,Z1447⟩,⟨(R u109 Z2321 109),(R Z5744 u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3388,(R (R (R Z7312 u16 16) u31 31) u80 80),Z3388,Z3388⟩⟩,⟨⟨Z922,Z4747,Z922,Z922⟩,⟨Z1755,Z5352,Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3652,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z174,Z3885,(R Z7596 u64 64),Z174⟩,⟨Z1099,(R Z4886 u124 124),Z1099,Z1099⟩,⟨Z2043,(R (R (R Z5514 u26 26) u87 87) u90 90),Z2043,Z2043⟩,⟨(R Z2834 u127 127),Z6674,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4325,(R Z7735 u94 94),(R (R Z375 u6 6) u16 16)⟩,⟨(R Z1250 u87 87),Z5003,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u43 Z2222 43),(R (R Z5619 u26 26) u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3009 43),(R Z6868 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z612 u80 80),Z4536,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1503,(R (R (R Z5239 u26 26) u90 90) u102 102),Z1503,Z1503⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z5780 u124 124),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3464,(R (R (R Z7331 u16 16) u64 64) u80 80),Z3464,Z3464⟩⟩,⟨⟨Z982,Z4789,Z982,Z982⟩,⟨(R u107 Z1828 107),Z5386,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2633,(R (R Z6272 u16 16) u80 80),Z2633,Z2633⟩,⟨Z3707,Z7418,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3718,(R Z7426 u31 31),(R u1 Z8 1)⟩,⟨(R Z988 u87 87),Z4794,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1849,(R Z5393 u102 102),Z1849,Z1849⟩,⟨Z2647,(R (R (R Z6290 u16 16) u64 64) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z179,Z3991,(R Z7602 u94 94),Z179⟩,⟨Z1108,Z4921,Z1108,Z1108⟩,⟨Z2049,(R Z5521 u87 87),Z2049,Z2049⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6705 u64 64),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u70 Z380 70),(R Z4338 u102 102),(R Z7744 u31 31),(R u70 Z380 70)⟩,⟨Z1292,(R Z5009 u124 124),Z1292,Z1292⟩,⟨(R u107 Z2227 107),(R (R (R Z5626 u26 26) u90 90) u102 102),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3045 107),(R (R Z7055 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z617 u80 80),Z4555,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1515 u94 94),(R (R (R Z5244 u26 26) u90 90) u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R Z2482 u110 110),(R Z5792 u102 102),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3491,(R (R Z7336 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R (R Z7460 u64 64) u94 94),(R u65 Z34 65)⟩,⟨Z1004,(R Z4816 u87 87),Z1004,Z1004⟩,⟨Z1876,(R (R Z5431 u26 26) u90 90),Z1876,Z1876⟩,⟨(R Z2680 u124 124),Z6364,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4039 u124 124),Z7627,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1155,Z4946,Z1155,Z1155⟩,⟨Z2065,(R Z5545 u87 87),Z2065,Z2065⟩,⟨(R Z2866 u64 64),(R (R Z6775 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4402 u87 87),(R (R Z7772 u31 31) u94 94),(R u65 Z449 65)⟩,⟨Z1392,(R (R Z5033 u102 102) u124 124),Z1392,Z1392⟩,⟨(R u43 Z2244 43),Z5658,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3151 109),(R Z7109 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R Z4630 u102 102),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5281,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2515 113),(R Z5840 u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3553,(R (R Z7359 u16 16) u80 80),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z88,Z3825,(R Z7485 u64 64),Z88⟩,⟨Z1026,(R (R (R Z4835 u26 26) u90 90) u124 124),Z1026,Z1026⟩,⟨(R u45 Z1898 45),Z5455,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2734,Z6468,Z2734,Z2734⟩⟩,⟨⟨Z307,Z4106,(R Z7655 u94 94),Z307⟩,⟨Z1209,(R Z4967 u87 87),Z1209,Z1209⟩,⟨(R Z2096 u102 102),(R (R Z5581 u87 87) u124 124),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2883,Z6801,Z2883,Z2883⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4435 u26 26) u90 90),(R Z7798 u31 31),(R u43 Z525 43)⟩,⟨Z1419,Z5203,Z1419,Z1419⟩,⟨(R u45 Z2299 45),Z5719,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3305 126),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4734,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5336 u87 87),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2549 113),(R Z6028 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3618,(R (R Z7377 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3862,(R Z7569 u94 94),Z141⟩,⟨Z1065,Z4870,Z1065,Z1065⟩,⟨Z2006,Z5490,Z2006,Z2006⟩,⟨(R u63 Z2795 63),(R Z6586 u94 94),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z348,Z4236,(R Z7681 u64 64),Z348⟩,⟨Z1239,(R (R Z4985 u26 26) u90 90),Z1239,Z1239⟩,⟨Z2196,(R (R Z5604 u26 26) u90 90),Z2196,Z2196⟩,⟨Z2942,(R Z6851 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4460 u26 26) u90 90) u124 124),Z7834,(R Z586 u16 16)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5225 u87 87),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u109 Z2326 109),Z5757,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3412,(R (R (R Z7319 u16 16) u64 64) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4771 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1780 u102 102),Z5367,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2602 113),(R (R Z6246 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3672,Z7399,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R Z7433 u64 64),(R u65 Z21 65)⟩,⟨Z992,(R (R Z4800 u26 26) u90 90),Z992,Z992⟩,⟨Z1858,(R Z5400 u124 124),Z1858,Z1858⟩,⟨Z2652,Z6304,Z2652,Z2652⟩⟩,⟨⟨Z185,(R (R Z3998 u26 26) u90 90),(R Z7608 u31 31),Z185⟩,⟨Z1125,Z4927,Z1125,Z1125⟩,⟨Z2053,(R Z5526 u87 87),Z2053,Z2053⟩,⟨Z2844,Z6743,Z2844,Z2844⟩⟩,⟨⟨Z386,Z4350,(R Z7753 u64 64),Z386⟩,⟨(R Z1304 u90 90),Z5015,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2232 107),(R (R Z5632 u26 26) u90 90),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3075 u64 64),(R (R Z7062 u16 16) u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u45 Z637 45),Z4572,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),Z5259,(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R Z2486 u80 80),(R Z5799 u124 124),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3498,(R (R Z7340 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R Z7466 u31 31),(R u1 Z44 1)⟩,⟨Z1008,(R Z4820 u87 87),Z1008,Z1008⟩,⟨Z1880,(R (R (R Z5435 u26 26) u90 90) u102 102),Z1880,Z1880⟩,⟨(R u49 Z2694 49),Z6392,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4062,Z7633,(R u65 Z239 65)⟩,⟨Z1164,(R Z4952 u87 87),Z1164,Z1164⟩,⟨Z2069,(R Z5552 u87 87),Z2069,Z2069⟩,⟨Z2870,Z6780,Z2870,Z2870⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4410 u87 87) u124 124),(R Z7777 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1397,(R Z5039 u124 124),Z1397,Z1397⟩,⟨(R u43 Z2248 43),Z5676,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 Z3195 126),(R (R Z7137 u31 31) u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4656,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R (R Z1647 u31 31) u64 64),(R (R Z5289 u102 102) u124 124),(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨(R u113 Z2519 113),(R Z5854 u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3575,(R (R (R Z7364 u16 16) u80 80) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3829,Z7502,(R u1 Z101 1)⟩,⟨Z1030,Z4845,Z1030,Z1030⟩,⟨(R Z1939 u102 102),Z5460,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2756 u62 62),Z6478,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z315,Z4192,(R Z7660 u31 31),Z315⟩,⟨Z1213,(R (R Z4971 u87 87) u102 102),Z1213,Z1213⟩,⟨(R Z2101 u102 102),(R (R (R Z5590 u26 26) u90 90) u102 102),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2888,Z6812,Z2888,Z2888⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4442 u26 26) u90 90),(R (R Z7807 u31 31) u64 64),(R u107 Z547 107)⟩,⟨Z1423,(R (R Z5209 u26 26) u90 90),Z1423,Z1423⟩,⟨(R u45 Z2307 45),(R Z5727 u102 102),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3322,(R (R Z7303 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4738 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5343 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),Z6124,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3635,(R (R Z7384 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z159,Z3868,Z7574,Z159⟩,⟨(R Z1090 u87 87),(R Z4876 u102 102),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z2021 u47 47),(R Z5500 u124 124),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u63 Z2802 63),(R Z6616 u31 31),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4262 u26 26) u90 90),(R Z7686 u64 64),(R Z352 u87 87)⟩,⟨Z1243,Z4992,Z1243,Z1243⟩,⟨(R Z2203 u110 110),(R (R Z5610 u26 26) u90 90),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z6857 u31 31),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R Z590 u16 16),Z4498,(R Z7841 u64 64),(R Z590 u16 16)⟩,⟨Z1472,(R Z5229 u87 87),Z1472,Z1472⟩,⟨(R u45 Z2331 45),(R Z5763 u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3434,(R (R (R Z7324 u16 16) u31 31) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z958,Z4777,Z958,Z958⟩,⟨(R u43 Z1801 43),Z5373,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2612 113),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3680,(R Z7410 u64 64),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,Z7448,(R u65 Z25 65)⟩,⟨Z996,(R Z4805 u102 102),Z996,Z996⟩,⟨Z1863,(R Z5409 u124 124),Z1863,Z1863⟩,⟨Z2666,Z6326,Z2666,Z2666⟩⟩,⟨⟨Z189,Z4008,Z7613,Z189⟩,⟨(R u70 Z1133 70),Z4932,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2057,(R (R Z5534 u87 87) u102 102),Z2057,Z2057⟩,⟨Z2852,(R (R Z6767 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u70 Z395 70),(R Z4358 u124 124),(R Z7758 u64 64),(R u70 Z395 70)⟩,⟨Z1362,(R Z5021 u102 102),Z1362,Z1362⟩,⟨(R u107 Z2236 107),(R (R Z5638 u26 26) u90 90),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3105,(R (R (R Z7067 u16 16) u64 64) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4596,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1599,Z5263,Z1599,Z1599⟩,⟨(R u113 Z2507 113),Z5807,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3506,(R (R Z7347 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3806,Z7470,(R u65 Z64 65)⟩,⟨Z1018,(R (R Z4827 u26 26) u90 90),Z1018,Z1018⟩,⟨Z1884,(R (R Z5439 u26 26) u90 90),Z1884,Z1884⟩,⟨(R u113 Z2713 113),Z6428,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R Z4068 u87 87),Z7647,(R u78 (R u70 Z284 70) 78)⟩,⟨Z1201,Z4957,Z1201,Z1201⟩,⟨Z2082,(R (R (R Z5563 u87 87) u102 102) u124 124),Z2082,Z2082⟩,⟨Z2875,(R Z6785 u31 31),Z2875,Z2875⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4426 u26 26) u90 90),(R Z7784 u94 94),(R u78 Z496 78)⟩,⟨Z1403,Z5047,Z1403,Z1403⟩,⟨(R u43 Z2252 43),Z5688,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (R Z7175 u16 16) u80 80),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z767,Z4678,Z767,Z767⟩,⟨Z1656,(R Z5304 u124 124),Z1656,Z1656⟩,⟨(R u49 Z2525 49),(R (R Z5968 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3601,(R (R (R Z7368 u16 16) u80 80) u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3845,Z7526,(R u65 Z117 65)⟩,⟨Z1035,Z4852,Z1035,Z1035⟩,⟨Z1960,Z5476,Z1960,Z1960⟩,⟨Z2764,(R Z6538 u31 31),Z2764,Z2764⟩⟩,⟨⟨Z328,Z4206,(R Z7665 u31 31),Z328⟩,⟨Z1217,(R Z4975 u87 87),Z1217,Z1217⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5594 u26 26) u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2892,Z6819,Z2892,Z2892⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4450 u26 26) u90 90),(R (R Z7811 u31 31) u64 64),(R u107 Z556 107)⟩,⟨Z1433,(R Z5214 u102 102),Z1433,Z1433⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z5735 u124 124),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3337,(R (R Z7308 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z906,Z4742,Z906,Z906⟩,⟨Z1748,(R (R Z5347 u26 26) u90 90),Z1748,Z1748⟩,⟨(R u113 Z2557 113),Z6160,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3644,(R (R Z7388 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z165,Z3882,(R Z7588 u94 94),Z165⟩,⟨Z1095,Z4883,Z1095,Z1095⟩,⟨Z2029,(R (R (R Z5511 u26 26) u87 87) u90 90),Z2029,Z2029⟩,⟨Z2810,Z6662,Z2810,Z2810⟩⟩,⟨⟨Z363,(R (R Z4320 u26 26) u90 90),(R Z7722 u64 64),Z363⟩,⟨Z1247,Z4998,Z1247,Z1247⟩,⟨(R u43 Z2213 43),(R (R (R Z5614 u26 26) u90 90) u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2996 u90 90) u124 124),Z6863,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z605,(R Z4524 u102 102),Z605,Z605⟩,⟨Z1484,(R (R Z5236 u26 26) u90 90),Z1484,Z1484⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5771 u124 124),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3460,(R (R Z7328 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z970,(R Z4785 u87 87),Z970,Z970⟩,⟨(R u107 Z1818 107),Z5383,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),(R (R (R Z6264 u16 16) u31 31) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3686,(R Z7415 u31 31),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3761,(R (R Z7453 u31 31) u94 94),(R u65 Z29 65)⟩,⟨Z1000,(R Z4810 u124 124),Z1000,Z1000⟩,⟨Z1869,(R Z5420 u87 87),Z1869,Z1869⟩,⟨(R Z2675 u124 124),(R Z6348 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z193,Z4032,Z7619,Z193⟩,⟨Z1149,Z4941,Z1149,Z1149⟩,⟨Z2061,(R Z5538 u87 87),Z2061,Z2061⟩,⟨(R Z2861 u64 64),(R (R (R Z6771 u16 16) u31 31) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4382 u87 87),Z7763,(R u65 Z434 65)⟩,⟨Z1388,(R Z5026 u124 124),Z1388,Z1388⟩,⟨(R u107 Z2240 107),(R (R (R Z5644 u26 26) u90 90) u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7098 u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4611 u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1619 u87 87),Z5272,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2511 113),(R Z5828 u102 102),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3540,(R (R Z7355 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3814,Z7480,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1022,(R (R Z4831 u26 26) u90 90),Z1022,Z1022⟩,⟨Z1888,(R Z5446 u102 102),Z1888,Z1888⟩,⟨(R u113 Z2720 113),(R Z6458 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z4088,(R Z7651 u64 64),(R (R u70 Z296 70) u102 102)⟩,⟨Z1205,Z4961,Z1205,Z1205⟩,⟨Z2092,(R (R Z5569 u87 87) u124 124),Z2092,Z2092⟩,⟨Z2879,(R Z6792 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4431 u26 26) u90 90),(R Z7791 u94 94),(R Z509 u90 90)⟩,⟨Z1409,(R (R Z5195 u26 26) u90 90),Z1409,Z1409⟩,⟨(R u107 Z2273 107),(R Z5709 u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64),(R (R Z7293 u16 16) u80 80),(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4698 u124 124),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R (R Z5327 u26 26) u87 87) u90 90),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2529 49),Z5984,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3614,(R (R (R Z7372 u16 16) u31 31) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,Z7552,(R u65 Z127 65)⟩,⟨Z1039,Z4864,Z1039,Z1039⟩,⟨(R Z1967 u6 6),(R Z5483 u102 102),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u126 Z2775 126),(R Z6566 u64 64),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z335,Z4220,Z7674,Z335⟩,⟨Z1221,(R (R Z4981 u26 26) u90 90),Z1221,Z1221⟩,⟨Z2176,(R (R (R Z5600 u26 26) u90 90) u102 102),Z2176,Z2176⟩,⟨(R u113 Z2921 113),Z6843,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,(R (R Z4456 u26 26) u90 90),(R Z7822 u64 64),Z565⟩,⟨Z1456,(R Z5219 u124 124),Z1456,Z1456⟩,⟨(R u109 Z2322 109),(R Z5747 u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3392,(R (R Z7314 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨(R Z930 u90 90),(R Z4748 u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1771,Z5354,Z1771,Z1771⟩,⟨(R u49 Z2578 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3653,(R (R Z7392 u16 16) u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z175,Z3886,(R (R Z7597 u31 31) u94 94),Z175⟩,⟨Z1100,Z4890,Z1100,Z1100⟩,⟨Z2044,(R (R (R Z5515 u26 26) u87 87) u90 90),Z2044,Z2044⟩,⟨(R (R Z2835 u87 87) u127 127),Z6678,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R Z376 u6 6),Z4326,(R Z7737 u94 94),(R Z376 u6 6)⟩,⟨(R Z1251 u87 87),Z5005,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u43 Z2223 43),(R (R Z5620 u26 26) u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u63 (R u43 Z3011 43) 63),Z6870,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4541 u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1506,(R (R Z5240 u26 26) u90 90),Z1506,Z1506⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z5783 u124 124),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3465,(R (R Z7332 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R Z983 u87 87),Z4790,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u107 Z1830 107),(R Z5387 u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2637,(R (R Z6278 u16 16) u80 80),Z2637,Z2637⟩,⟨Z3708,Z7421,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3719,Z7429,(R u1 Z18 1)⟩,⟨Z989,Z4795,Z989,Z989⟩,⟨Z1850,(R (R Z5394 u102 102) u124 124),Z1850,Z1850⟩,⟨Z2648,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2648,Z2648⟩⟩,⟨⟨Z182,(R Z3994 u87 87),(R Z7603 u94 94),Z182⟩,⟨Z1110,Z4922,Z1110,Z1110⟩,⟨Z2050,(R Z5523 u87 87),Z2050,Z2050⟩,⟨Z2840,(R Z6708 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u70 Z382 70),(R Z4340 u102 102),(R Z7745 u31 31),(R u70 Z382 70)⟩,⟨Z1293,Z5012,Z1293,Z1293⟩,⟨(R u107 Z2228 107),(R (R (R Z5627 u26 26) u90 90) u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7056 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z618,(R Z4560 u102 102),Z618,Z618⟩,⟨(R Z1516 u94 94),Z5253,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z5793 u102 102) u124 124),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3493,(R (R Z7337 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R Z7463 u31 31),(R u1 Z38 1)⟩,⟨Z1005,(R Z4817 u87 87),Z1005,Z1005⟩,⟨Z1877,(R (R Z5432 u26 26) u90 90),Z1877,Z1877⟩,⟨Z2681,(R Z6372 u31 31),Z2681,Z2681⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4040 u124 124),Z7628,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1158,Z4947,Z1158,Z1158⟩,⟨Z2066,(R Z5547 u87 87),Z2066,Z2066⟩,⟨Z2867,(R (R Z6777 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z455,(R Z4404 u87 87),(R (R Z7774 u31 31) u94 94),Z455⟩,⟨Z1393,Z5036,Z1393,Z1393⟩,⟨(R u43 Z2245 43),Z5659,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 Z3185 126),Z7115,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z724,(R Z4632 u102 102),Z724,Z724⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5282 u124 124),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2516 113),Z5843,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3555,(R (R (R Z7361 u16 16) u64 64) u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R Z7487 u64 64),(R u1 Z91 1)⟩,⟨Z1027,Z4838,Z1027,Z1027⟩,⟨(R u109 Z1930 109),(R Z5456 u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2737,Z6470,Z2737,Z2737⟩⟩,⟨⟨Z308,Z4108,(R Z7656 u94 94),Z308⟩,⟨Z1210,(R Z4968 u87 87),Z1210,Z1210⟩,⟨(R Z2098 u102 102),(R (R Z5587 u26 26) u90 90),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2884,Z6806,Z2884,Z2884⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4436 u26 26) u90 90),(R Z7799 u31 31),(R u43 Z531 43)⟩,⟨Z1420,Z5204,Z1420,Z1420⟩,⟨(R u45 Z2300 45),Z5721,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 Z3306 126),(R (R (R Z7299 u16 16) u31 31) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4735,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5340 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z6108 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3619,(R (R Z7380 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z146,Z3863,(R Z7570 u31 31),Z146⟩,⟨Z1076,Z4871,Z1076,Z1076⟩,⟨(R Z2017 u47 47),(R Z5491 u124 124),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u63 Z2796 63),(R (R Z6598 u64 64) u94 94),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z349 u87 87),Z4240,Z7682,(R Z349 u87 87)⟩,⟨Z1240,(R (R Z4986 u26 26) u90 90),Z1240,Z1240⟩,⟨Z2197,(R (R (R Z5605 u26 26) u90 90) u124 124),Z2197,Z2197⟩,⟨Z2946,(R Z6852 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z587 u16 16),(R Z4484 u102 102),Z7835,(R Z587 u16 16)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5226 u87 87),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2327 109),(R Z5758 u124 124),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3413,(R (R Z7320 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z936,Z4772,Z936,Z936⟩,⟨(R Z1782 u102 102),Z5368,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2603 113),(R (R Z6248 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3674,Z7401,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R Z7444 u94 94),(R u65 Z22 65)⟩,⟨Z993,Z4801,Z993,Z993⟩,⟨Z1859,Z5403,Z1859,Z1859⟩,⟨Z2660,Z6312,Z2660,Z2660⟩⟩,⟨⟨Z186,(R (R Z3999 u26 26) u90 90),(R Z7609 u31 31),Z186⟩,⟨(R u70 Z1127 70),Z4928,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2054,(R Z5527 u87 87),Z2054,Z2054⟩,⟨Z2846,(R (R Z6764 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z389,Z4352,Z7754,Z389⟩,⟨(R Z1305 u90 90),Z5016,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2233 107),(R (R Z5633 u26 26) u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3076,(R (R Z7063 u16 16) u80 80),Z3076,Z3076⟩⟩,⟨⟨(R u45 Z638 45),Z4576,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z5260 u102 102),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u49 Z2495 49),Z5802,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3500,(R (R Z7341 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R (R Z7467 u31 31) u64 64),(R u1 Z45 1)⟩,⟨Z1009,(R Z4822 u87 87),Z1009,Z1009⟩,⟨Z1881,(R (R Z5436 u26 26) u90 90),Z1881,Z1881⟩,⟨Z2705,(R Z6400 u64 64),Z2705,Z2705⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4063,(R Z7643 u94 94),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1167,(R (R Z4953 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2072,(R Z5555 u87 87),Z2072,Z2072⟩,⟨Z2871,Z6781,Z2871,Z2871⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4412 u87 87) u124 124),(R (R Z7781 u64 64) u94 94),(R u78 Z486 78)⟩,⟨Z1398,Z5042,Z1398,Z1398⟩,⟨(R u43 Z2249 43),(R Z5677 u124 124),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7138 u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z4658,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),(R Z5295 u124 124),(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2521 113),(R Z5857 u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3578,(R (R (R Z7365 u16 16) u80 80) u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R Z7503 u94 94),(R u1 Z104 1)⟩,⟨Z1031,(R Z4846 u124 124),Z1031,Z1031⟩,⟨Z1944,(R Z5461 u124 124),Z1944,Z1944⟩,⟨Z2757,Z6484,Z2757,Z2757⟩⟩,⟨⟨Z318,(R Z4200 u87 87),(R Z7661 u31 31),Z318⟩,⟨Z1214,(R Z4972 u87 87),Z1214,Z1214⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5591 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2889,Z6813,Z2889,Z2889⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4444 u26 26) u90 90),(R Z7808 u31 31),(R u107 Z548 107)⟩,⟨Z1430,Z5210,Z1430,Z1430⟩,⟨(R u45 Z2309 45),(R Z5728 u102 102),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3325,(R (R Z7304 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4739,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5344 u26 26) u90 90) u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),Z6132,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3639,(R (R Z7385 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z160,Z3875,Z7575,Z160⟩,⟨(R Z1091 u87 87),(R Z4878 u102 102),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z2022 u47 47),(R Z5503 u124 124),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u63 Z2804 63),(R Z6620 u31 31),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z353,Z4296,Z7693,Z353⟩,⟨Z1244,Z4993,Z1244,Z1244⟩,⟨(R Z2204 u110 110),(R (R Z5611 u26 26) u90 90),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z6858 u31 31),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R Z591 u16 16),Z4500,Z7843,(R Z591 u16 16)⟩,⟨Z1473,(R Z5230 u87 87),Z1473,Z1473⟩,⟨(R u45 Z2334 45),(R Z5764 u102 102),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3436,(R (R Z7325 u16 16) u80 80),Z3436,Z3436⟩⟩,⟨⟨Z959,Z4779,Z959,Z959⟩,⟨(R u43 Z1802 43),Z5375,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2613 113),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3682,Z7411,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,Z7449,(R u65 Z26 65)⟩,⟨Z997,Z4806,Z997,Z997⟩,⟨Z1864,(R Z5412 u124 124),Z1864,Z1864⟩,⟨Z2667,Z6328,Z2667,Z2667⟩⟩,⟨⟨Z190,Z4012,Z7614,Z190⟩,⟨(R u70 Z1137 70),(R Z4934 u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2058,(R Z5535 u87 87),Z2058,Z2058⟩,⟨Z2853,(R (R Z6768 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R Z404 u80 80),(R Z4360 u124 124),Z7759,(R Z404 u80 80)⟩,⟨(R Z1383 u31 31),Z5022,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2237 107),(R (R Z5639 u26 26) u90 90),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u63 (R u45 Z3117 45) 63),Z7077,(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4604,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1601,Z5264,Z1601,Z1601⟩,⟨(R u113 Z2508 113),(R Z5811 u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3517,(R (R Z7348 u16 16) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,Z7474,(R u65 Z65 65)⟩,⟨Z1019,(R (R Z4828 u26 26) u90 90),Z1019,Z1019⟩,⟨Z1885,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1885,Z1885⟩,⟨(R u113 Z2714 113),Z6440,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u70 Z285 70),(R (R Z4070 u26 26) u90 90),Z7648,(R u70 Z285 70)⟩,⟨Z1202,(R Z4958 u102 102),Z1202,Z1202⟩,⟨Z2083,(R Z5566 u87 87),Z2083,Z2083⟩,⟨Z2876,Z6786,Z2876,Z2876⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4428 u26 26) u90 90),(R (R Z7786 u64 64) u94 94),(R u78 Z498 78)⟩,⟨Z1404,(R Z5048 u124 124),Z1404,Z1404⟩,⟨(R u107 Z2269 107),Z5698,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z772 u80 80),Z4680,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1658,(R Z5307 u124 124),Z1658,Z1658⟩,⟨(R u49 Z2526 49),Z5972,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3602,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3847,(R (R Z7531 u31 31) u94 94),(R u65 Z118 65)⟩,⟨Z1036,Z4853,Z1036,Z1036⟩,⟨Z1964,Z5477,Z1964,Z1964⟩,⟨(R u126 Z2769 126),Z6552,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z330,Z4208,(R (R Z7666 u31 31) u64 64),Z330⟩,⟨Z1218,(R (R Z4976 u87 87) u124 124),Z1218,Z1218⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2893,(R Z6820 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4451 u26 26) u90 90),(R (R Z7816 u31 31) u64 64),(R u107 Z557 107)⟩,⟨Z1444,Z5215,Z1444,Z1444⟩,⟨(R u109 Z2319 109),Z5739,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3339,(R (R Z7310 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z907 u26 26),(R Z4743 u102 102),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1749,(R (R Z5348 u26 26) u90 90),Z1749,Z1749⟩,⟨(R u113 Z2558 113),(R Z6168 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3649,(R (R Z7389 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z172,Z3883,(R Z7589 u31 31),Z172⟩,⟨Z1096,Z4884,Z1096,Z1096⟩,⟨Z2032,(R (R (R Z5512 u26 26) u87 87) u90 90),Z2032,Z2032⟩,⟨Z2816,Z6664,Z2816,Z2816⟩⟩,⟨⟨Z372,Z4322,(R Z7726 u64 64),Z372⟩,⟨(R Z1248 u87 87),(R Z4999 u124 124),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u43 Z2214 43),(R (R (R Z5617 u26 26) u90 90) u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2999,Z6864,Z2999,Z2999⟩⟩,⟨⟨Z607,Z4532,Z607,Z607⟩,⟨(R Z1490 u31 31),(R (R Z5237 u26 26) u90 90),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨Z2435,Z5774,Z2435,Z2435⟩,⟨Z3462,(R (R Z7329 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z971,(R (R Z4786 u26 26) u90 90),Z971,Z971⟩,⟨(R u107 Z1819 107),Z5384,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2626,(R (R Z6268 u16 16) u80 80),Z2626,Z2626⟩,⟨Z3688,Z7416,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3762,(R Z7455 u94 94),(R u65 Z30 65)⟩,⟨Z1001,(R (R (R Z4813 u26 26) u87 87) u90 90),Z1001,Z1001⟩,⟨Z1870,(R Z5424 u87 87),Z1870,Z1870⟩,⟨(R Z2676 u124 124),Z6352,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u1 Z206 1),Z4036,(R Z7622 u64 64),(R u1 Z206 1)⟩,⟨Z1151,Z4943,Z1151,Z1151⟩,⟨Z2062,(R (R Z5539 u87 87) u124 124),Z2062,Z2062⟩,⟨(R Z2862 u64 64),(R (R Z6772 u16 16) u80 80),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4384 u87 87),(R Z7765 u64 64),(R u65 Z440 65)⟩,⟨Z1389,(R Z5029 u102 102),Z1389,Z1389⟩,⟨(R u107 Z2241 107),(R (R (R Z5647 u26 26) u90 90) u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7099 u31 31),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4612 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5274 u124 124),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2512 113),(R (R Z5829 u102 102) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3543,(R (R Z7356 u16 16) u80 80),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R Z7482 u64 64),(R u65 Z69 65)⟩,⟨Z1023,(R (R Z4832 u26 26) u90 90),Z1023,Z1023⟩,⟨Z1889,Z5447,Z1889,Z1889⟩,⟨(R u113 Z2725 113),(R Z6462 u31 31),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z300,(R Z4092 u102 102),(R (R Z7652 u31 31) u94 94),Z300⟩,⟨Z1206,Z4962,Z1206,Z1206⟩,⟨Z2093,(R Z5573 u87 87),Z2093,Z2093⟩,⟨Z2880,Z6794,Z2880,Z2880⟩⟩,⟨⟨Z512,(R (R Z4432 u26 26) u90 90),(R Z7792 u94 94),Z512⟩,⟨Z1410,Z5197,Z1410,Z1410⟩,⟨(R u107 Z2275 107),Z5710,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64),(R (R Z7294 u16 16) u80 80),(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64),(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64)⟩⟩,⟨⟨Z776,(R Z4700 u124 124),Z776,Z776⟩,⟨(R Z1673 u94 94),(R Z5331 u87 87),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2530 49),Z5992,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3615,(R (R (R Z7373 u16 16) u31 31) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,(R Z7560 u64 64),(R u65 Z128 65)⟩,⟨Z1040,(R Z4865 u124 124),Z1040,Z1040⟩,⟨(R Z1969 u6 6),(R Z5484 u102 102),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u126 Z2778 126),(R Z6568 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z341,(R Z4224 u102 102),Z7675,Z341⟩,⟨Z1222,(R (R Z4982 u26 26) u90 90),Z1222,Z1222⟩,⟨Z2177,(R (R Z5601 u26 26) u90 90),Z2177,Z2177⟩,⟨(R u113 Z2928 113),(R Z6847 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z567,(R (R (R Z4457 u26 26) u90 90) u124 124),Z7823,Z567⟩,⟨(R Z1460 u90 90),(R (R (R Z5222 u26 26) u87 87) u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 Z2323 109),(R Z5753 u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3394,(R (R Z7315 u16 16) u80 80),Z3394,Z3394⟩⟩,⟨⟨(R Z931 u90 90),Z4768,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1772,Z5358,Z1772,Z1772⟩,⟨(R u49 Z2579 49),(R (R Z6242 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3654,(R (R (R Z7394 u16 16) u64 64) u80 80),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z176,Z3976,(R Z7598 u94 94),Z176⟩,⟨Z1102,Z4894,Z1102,Z1102⟩,⟨Z2046,(R (R (R Z5516 u26 26) u87 87) u90 90),Z2046,Z2046⟩,⟨(R Z2836 u87 87),(R Z6685 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z4328,(R Z7739 u94 94),(R (R Z377 u6 6) u16 16)⟩,⟨(R Z1252 u87 87),Z5006,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2224 43),(R (R Z5621 u26 26) u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u63 (R u43 Z3016 43) 63),Z6874,(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4542 u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1507,(R (R Z5241 u26 26) u90 90),Z1507,Z1507⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z5789 u102 102),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3467,(R (R Z7333 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R Z984 u87 87),(R Z4791 u102 102),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1837,(R Z5390 u102 102),Z1837,Z1837⟩,⟨Z2639,(R (R Z6280 u16 16) u80 80),Z2639,Z2639⟩,⟨Z3710,(R Z7422 u64 64),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34861 ok34861)
