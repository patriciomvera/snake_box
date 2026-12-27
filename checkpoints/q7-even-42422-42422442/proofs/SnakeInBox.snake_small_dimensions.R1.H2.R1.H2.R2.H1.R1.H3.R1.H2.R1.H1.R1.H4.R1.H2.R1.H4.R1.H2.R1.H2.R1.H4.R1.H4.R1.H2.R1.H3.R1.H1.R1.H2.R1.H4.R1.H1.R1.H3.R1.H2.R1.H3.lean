import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s10701 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 14564270233) (lf 131953610063926) (lf 77978150488493595035746308)) (node (lf 1253401) (lf 131957436268750) (lf 116556554731578) (lf 1253401)) (node (lf 4362592311) (lf 3359035) (lf 4362592311) (lf 4362592311)) (node (lf 8781650092566125265038) (lf 4496818234) (lf 8781650092566125265038) (lf 8781650092566125265038))) (node (node (lf 4899151881) (lf 6241820749) (lf 13691224140) (lf 4899151881)) (node (lf 1319061) (lf 991351) (lf 1080980467123880020) (lf 1319061)) (node (lf 614467) (lf 3490125) (lf 614467) (lf 614467)) (node (lf 132505178595533) (lf 1008889885857529880) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 385039) (lf 193520556769360) (lf 131949717749806) (lf 385039)) (node (lf 57727649128457) (lf 14020088513050675347548) (lf 130852622024752) (lf 57727649128457)) (node (lf 13490512007) (lf 3440993) (lf 13490512007) (lf 13490512007)) (node (lf 974937) (lf 16107044904) (lf 974937) (lf 974937))) (node (node (lf 14295408787) (lf 66528037642281) (lf 8265096208204882935862) (lf 14295408787)) (node (lf 1515577) (lf 3195157) (lf 1515577) (lf 1515577)) (node (lf 5167996939) (lf 3375485) (lf 5167996939) (lf 5167996939)) (node (lf 8120901717) (lf 112158508154920) (lf 8120901717) (lf 8120901717)))) (node (node (node (lf 1409359877) (lf 761883) (lf 1015866) (lf 1409359877)) (node (lf 6789122479188201341064) (lf 141303419363561) (lf 1008916274136809536) (lf 6789122479188201341064)) (node (lf 532543) (lf 3440961) (lf 532543) (lf 532543)) (node (lf 5436465225) (lf 123158389325888) (lf 5436465225) (lf 5436465225))) (node (node (lf 110511187370117) (lf 15101305037) (lf 136355548954736) (lf 110511187370117)) (node (lf 157234323734550) (lf 2039929) (lf 87970057420808) (lf 157234323734550)) (node (lf 46734412161093) (lf 3457359) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709085556937) (lf 954846689523875864) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 13825597574) (lf 9445746397716005191840) (lf 954863182198292534) (lf 13825597574)) (node (lf 4362477615) (lf 210014909087806) (lf 130852622024766) (lf 4362477615)) (node (lf 99135754527527676485861384) (lf 3260771) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 974919) (lf 123151745138728) (lf 974919) (lf 974919))) (node (node (lf 14295408773) (lf 1117024664621449416) (lf 113254932676666) (lf 14295408773)) (node (lf 31339772715033) (lf 3490073) (lf 31339772715033) (lf 31339772715033)) (node (lf 1679437) (lf 3539325) (lf 1679437) (lf 1679437)) (node (lf 6510288921) (lf 131949717749800) (lf 6510288921) (lf 6510288921)))) (node (node (node (lf 13221568645) (lf 614427) (lf 14227767360) (lf 13221568645)) (node (lf 7969822190145161576584) (lf 2007157) (lf 113258019799104) (lf 7969822190145161576584)) (node (lf 4228309039) (lf 3211591) (lf 4228309039) (lf 4228309039)) (node (lf 6510223437) (lf 954846689523728408) (lf 6510223437) (lf 6510223437))) (node (node (lf 109961364447364) (lf 1810637) (lf 4295442478) (lf 109961364447364)) (node (lf 15100813465) (lf 13872496543862660726840) (lf 87970460073998) (lf 15100813465)) (node (lf 112713432342661) (lf 3490133) (lf 112713432342661) (lf 112713432342661)) (node (lf 1745107) (lf 7600977376260437671960) (lf 1745107) (lf 1745107))) (node (node (lf 3288440841) (lf 1925349) (lf 954863182198341686) (lf 3288440841)) (node (lf 7583703081) (lf 17249009888) (lf 140749836845104) (lf 7583703081)) (node (lf 114912455598217) (lf 3252619) (lf 114912455598217) (lf 114912455598217)) (node (lf 1777863) (lf 100063880069160) (lf 1777863) (lf 1777863))) (node (node (lf 3691192343) (lf 68727060930637) (lf 954873077803057210) (lf 3691192343)) (node (lf 12416639129) (lf 3473695) (lf 12416639129) (lf 12416639129)) (node (lf 100344827939109294114897932) (lf 3441023) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15101272277) (lf 13690830894) (lf 15101272277) (lf 15101272277)))) (node (node (node (lf 9597689991) (lf 9224371956932425629850) (lf 1015872) (lf 9597689991)) (node (lf 221195) (lf 16712114405) (lf 123153624596544) (lf 221195)) (node (lf 175926223028272) (lf 3457353) (lf 175926223028272) (lf 175926223028272)) (node (lf 7583965257) (lf 109961363914776) (lf 7583965257) (lf 7583965257))) (node (node (lf 13758472325) (lf 1585320401323098192) (lf 131948912050222) (lf 13758472325)) (node (lf 417827) (lf 9445854497302006923448) (lf 10737926192) (lf 417827)) (node (lf 1630279) (lf 3391835) (lf 1630279) (lf 1630279)) (node (lf 102762089264516544363790356) (lf 475176) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 7748434236364146507923) (lf 6912794663) (lf 900819989354315830) (lf 7748434236364146507923)) (node (lf 2007225) (lf 3285391) (lf 1044949469739221040) (lf 2007225)) (node (lf 7969930299079227113608) (lf 3449251) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076798002143725928598) (lf 116553870213160) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 10268893319) (lf 7584211023) (lf 954876376337989690) (lf 10268893319)) (node (lf 11585104751532957843482) (lf 3277107) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 131405666967695) (lf 1335360) (lf 131405666967695) (lf 131405666967695)) (node (lf 15101272265) (lf 16107044910) (lf 15101272265) (lf 15101272265))))) (node (node (node (node (lf 1106053) (lf 16711884953) (lf 12214829110) (lf 1106053)) (node (lf 10330573011789929414664) (lf 131957436235982) (lf 123153624596538) (lf 10330573011789929414664)) (node (lf 4362592311) (lf 3391803) (lf 4362592311) (lf 4362592311)) (node (lf 8781650092016033906830) (lf 8321974307) (lf 8781650092016033906830) (lf 8781650092016033906830))) (node (node (lf 4899282953) (lf 8389369941) (lf 13825441870) (lf 4899282953)) (node (lf 1810593) (lf 8121147447) (lf 116007603929096) (lf 1810593)) (node (lf 1614019) (lf 3359055) (lf 1614019) (lf 1614019)) (node (lf 123709085573321) (lf 83571205586968) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 647183) (lf 141302345375905) (lf 900819985864540214) (lf 647183)) (node (lf 10994736874783047434250) (lf 1711436586065756252) (lf 140749837697080) (lf 10994736874783047434250)) (node (lf 99135754527527676485877828) (lf 3490145) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 729111) (lf 16643981352) (lf 729111) (lf 729111))) (node (node (lf 1253525) (lf 62129453998121) (lf 8855392018564662329398) (lf 1253525)) (node (lf 35737953558569) (lf 3277077) (lf 35737953558569) (lf 35737953558569)) (node (lf 13893214411) (lf 3391869) (lf 13893214411) (lf 13893214411)) (node (lf 5973385241) (lf 1008922871206674472) (lf 5973385241) (lf 5973385241)))) (node (node (node (lf 4630683653) (lf 680011) (lf 13422362688) (lf 4630683653)) (node (lf 7969714099905612644488) (lf 141303419363537) (lf 112158508154944) (lf 7969714099905612644488)) (node (lf 4228341815) (lf 3506497) (lf 4228341815) (lf 4228341815)) (node (lf 6510223439) (lf 1008916274136809507) (lf 6510223439) (lf 6510223439))) (node (node (lf 83572078723204) (lf 1843421) (lf 16107143280) (lf 83572078723204)) (node (lf 157234323734542) (lf 66528306077753) (lf 828737101985349640) (lf 157234323734542)) (node (lf 42336097181701) (lf 3375445) (lf 42336097181701) (lf 42336097181701)) (node (lf 132506252353741) (lf 1008889885857628184) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 1006739465) (lf 9445746397715736690848) (lf 1008906378532044854) (lf 1006739465)) (node (lf 62126769446959) (lf 210014640652350) (lf 17181179966) (lf 62126769446959)) (node (lf 128106595147973) (lf 3285391) (lf 128106595147973) (lf 128106595147973)) (node (lf 581655) (lf 131948911902760) (lf 581655) (lf 581655))) (node (node (lf 1745045) (lf 7449976939) (lf 116553870213178) (lf 1745045)) (node (lf 66524816023593) (lf 3359007) (lf 66524816023593) (lf 66524816023593)) (node (lf 59928551710789) (lf 3359103) (lf 59928551710789) (lf 59928551710789)) (node (lf 8120901705) (lf 12214255662) (lf 8120901705) (lf 8120901705)))) (node (node (node (lf 1006706695) (lf 1007643) (lf 15033172032) (lf 1006706695)) (node (lf 7969822190145161560200) (lf 66528306159701) (lf 1008922871206674496) (lf 7969822190145161560200)) (node (lf 516151) (lf 3375433) (lf 516151) (lf 516151)) (node (lf 7583965261) (lf 83571205537816) (lf 7583965261) (lf 7583965261))) (node (node (lf 5167489035) (lf 1843423) (lf 123151745237038) (lf 5167489035)) (node (lf 15033704600) (lf 141303956283625) (lf 1062927584633159694) (lf 15033704600)) (node (lf 117111478853765) (lf 3359063) (lf 117111478853765) (lf 117111478853765)) (node (lf 1728659) (lf 7822338305145354944536) (lf 1728659) (lf 1728659))) (node (node (lf 5436219401) (lf 1925351) (lf 1008906378532094006) (lf 5436219401)) (node (lf 7583834161) (lf 3162371) (lf 114354578505776) (lf 7583834161)) (node (lf 128107668906181) (lf 3375481) (lf 128107668906181) (lf 128107668906181)) (node (lf 1777815) (lf 116553870164008) (lf 1777815) (lf 1777815))) (node (node (lf 188435) (lf 131957302051020) (lf 1008916274136809530) (lf 188435)) (node (lf 16711622839) (lf 3490079) (lf 16711622839) (lf 16711622839)) (node (lf 114912724033677) (lf 3506559) (lf 114912724033677) (lf 114912724033677)) (node (lf 14564368585) (lf 13825065006) (lf 14564368585) (lf 14564368585)))) (node (node (node (lf 13355786375) (lf 6510321749) (lf 131954818023496) (lf 13355786375)) (node (lf 483355) (lf 16712114389) (lf 8265096218100487585864) (lf 483355)) (node (lf 1441187619047669808) (lf 3375437) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7584096337) (lf 10201563160) (lf 7584096337) (lf 7584096337))) (node (node (lf 1171471) (lf 1585320401323098192) (lf 1008916274136809518) (lf 1171471)) (node (lf 125355399856260) (lf 1024123) (lf 114359947362352) (lf 125355399856260)) (node (lf 5302198343) (lf 3490139) (lf 5302198343) (lf 5302198343)) (node (lf 102762974726248130400632852) (lf 524328) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 1220629) (lf 16040927463) (lf 7822338321638029361206) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 3375377) (lf 1098992666072973360) (lf 93696104730989123407855638)) (node (lf 8560262142083443769480) (lf 3506553) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1777753) (lf 123151745286184) (lf 1777753) (lf 1777753))) (node (node (lf 12282175639) (lf 7584210991) (lf 113258019799098) (lf 12282175639)) (node (lf 94905178124557991190806554) (lf 3359031) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8781650092566125297862) (lf 1597504) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16711950553) (lf 16643981358) (lf 16711950553) (lf 16711950553))))) (node (node (node (node (lf 1138823) (lf 761931) (lf 524346) (lf 1138823)) (node (lf 10330573028832560988180) (lf 1974385) (lf 131949717749818) (lf 10330573028832560988180)) (node (lf 4362592303) (lf 3375425) (lf 4362592303) (lf 4362592303)) (node (lf 1712209) (lf 8322048058) (lf 1712209) (lf 1712209))) (node (node (lf 40134926082057) (lf 8389369933) (lf 14228095060) (lf 40134926082057)) (node (lf 990879889287708812) (lf 974903) (lf 116012436029488) (lf 990879889287708812)) (node (lf 1630403) (lf 3408207) (lf 1630403) (lf 1630403)) (node (lf 132505178595529) (lf 83567179153432) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 5301985295) (lf 9445746397716005191888) (lf 918834384642457654) (lf 5301985295)) (node (lf 26941189349391) (lf 1711436586065690716) (lf 127554087092286) (lf 26941189349391)) (node (lf 99135164195684672269221896) (lf 3514795) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 680007) (lf 1015848) (lf 680007) (lf 680007))) (node (node (lf 14295441557) (lf 66527500509225) (lf 954863184882860086) (lf 14295441557)) (node (lf 35737953558553) (lf 3375385) (lf 35737953558553) (lf 35737953558553)) (node (lf 13758980235) (lf 3416479) (lf 13758980235) (lf 13758980235)) (node (lf 6510288969) (lf 116556554731560) (lf 6510288969) (lf 6510288969)))) (node (node (node (lf 10000343173) (lf 679963) (lf 13690830912) (lf 10000343173)) (node (lf 7969822190145161576596) (lf 141303419347153) (lf 954876376337989696) (lf 7969822190145161576596)) (node (lf 4228341807) (lf 3522881) (lf 4228341807) (lf 4228341807)) (node (lf 7583965263) (lf 1008916274136809539) (lf 7583965263) (lf 7583965263))) (node (node (lf 109960357789828) (lf 14832804045) (lf 16644014200) (lf 109960357789828)) (node (lf 157234323701774) (lf 13872496543863466164312) (lf 936823494652854280) (lf 157234323701774)) (node (lf 46734412128261) (lf 3391829) (lf 46734412128261) (lf 46734412128261)) (node (lf 132506252353737) (lf 83571205685272) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 3288457229) (lf 106994141370981130044981282) (lf 1080963973643714614) (lf 3288457229)) (node (lf 4362477609) (lf 141303956250849) (lf 936838887815643172) (lf 4362477609)) (node (lf 110514274869385) (lf 3375473) (lf 110514274869385) (lf 110514274869385)) (node (lf 974871) (lf 8321876008) (lf 974871) (lf 974871))) (node (node (lf 1237015) (lf 16846282987) (lf 123151745286202) (lf 1237015)) (node (lf 66524816023577) (lf 3408159) (lf 66524816023577) (lf 66524816023577)) (node (lf 100344237589254090412032012) (lf 3383707) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 5973286937) (lf 475182) (lf 5973286937) (lf 5973286937)))) (node (node (node (lf 4764852231) (lf 12765696388744587329562) (lf 16107044928) (lf 4764852231)) (node (lf 1269787) (lf 68727597867093) (lf 1080980466318344256) (lf 1269787)) (node (lf 516143) (lf 3408201) (lf 516143) (lf 516143)) (node (lf 62128917192777) (lf 10200924184) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 5167489029) (lf 1827023) (lf 8321974318) (lf 5167489029)) (node (lf 319523) (lf 9445854497302812229816) (lf 87970862841876) (lf 319523)) (node (lf 117111747289221) (lf 3424599) (lf 117111747289221) (lf 117111747289221)) (node (lf 64327135043605) (lf 376872) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 1225023082331226120) (lf 16443547845) (lf 7822320307239519846454) (lf 1225023082331226120)) (node (lf 11289920815357025861650) (lf 3227907) (lf 130849266188336) (lf 11289920815357025861650)) (node (lf 128106595131529) (lf 3408249) (lf 128106595131529) (lf 128106595131529)) (node (lf 1630359) (lf 123151745237032) (lf 1630359) (lf 1630359))) (node (node (lf 188423) (lf 131957302001868) (lf 109959484866618) (lf 188423)) (node (lf 136901614297241) (lf 3522847) (lf 136901614297241) (lf 136901614297241)) (node (lf 8117504253868195217548) (lf 3539327) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16711885013) (lf 14227767342) (lf 16711885013) (lf 16711885013)))) (node (node (node (lf 1122313) (lf 6510321741) (lf 136352864600136) (lf 1122313)) (node (lf 1269907) (lf 16443547861) (lf 954873080487510088) (lf 1269907)) (node (lf 565315) (lf 3391821) (lf 565315) (lf 565315)) (node (lf 114912858317001) (lf 83567179055128) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 122891) (lf 193520556802136) (lf 112158508154926) (lf 122891)) (node (lf 57728185999397) (lf 8389615675) (lf 127554087092272) (lf 57728185999397)) (node (lf 98531217785703672605851654) (lf 3375457) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8117540287063797563540) (lf 14227767336) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 1243006692703223812) (lf 1908841) (lf 7822347328837284118582) (lf 1243006692703223812)) (node (lf 93696104703966975552176150) (lf 3440913) (lf 140753058463792) (lf 93696104703966975552176150)) (node (lf 5302231115) (lf 3187075) (lf 5302231115) (lf 5302231115)) (node (lf 6510288981) (lf 1008916274136809512) (lf 6510288981) (lf 6510288981))) (node (node (lf 12282159251) (lf 7449731119) (lf 1008922871206674490) (lf 12282159251)) (node (lf 4362592315) (lf 3424567) (lf 4362592315) (lf 4362592315)) (node (lf 8191291231262545068174) (lf 1335420) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15101272217) (lf 1015854) (lf 15101272217) (lf 15101272217))))) (node (node (node (node (lf 7158066364012550996100) (lf 1007709) (lf 14227767354) (lf 7158066364012550996100)) (node (lf 10330573028832560988168) (lf 13577312604388730732592) (lf 954873077803057216) (lf 10330573028832560988168)) (node (lf 4362592303) (lf 3408193) (lf 4362592303) (lf 4362592303)) (node (lf 5436465229) (lf 123156241842240) (lf 5436465229) (lf 5436465229))) (node (node (lf 110511187370119) (lf 15101305045) (lf 15033401440) (lf 110511187370119)) (node (lf 157231907782670) (lf 16712130743) (lf 129749620514864) (lf 157231907782670)) (node (lf 1613893) (lf 3440975) (lf 1613893) (lf 1613893)) (node (lf 132506252353743) (lf 918817891968040984) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 13825597578) (lf 8302034753247350751392) (lf 927841584031416374) (lf 13825597578)) (node (lf 35737416622121) (lf 210014909153342) (lf 129753110380606) (lf 35737416622121)) (node (lf 99135754527527676485877768) (lf 3539297) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 679959) (lf 4295344168) (lf 679959) (lf 679959))) (node (node (lf 14295441557) (lf 1117024664621465800) (lf 109955995140154) (lf 14295441557)) (node (lf 66524816023607) (lf 3424537) (lf 66524816023607) (lf 66524816023607)) (node (lf 13893197963) (lf 3506557) (lf 13893197963) (lf 13893197963)) (node (lf 8120967257) (lf 123153624596520) (lf 8120967257) (lf 8120967257)))) (node (node (node (lf 11074084997) (lf 1007691) (lf 13825065024) (lf 11074084997)) (node (lf 7969822186296669536392) (lf 141303419314385) (lf 1008919572671742016) (lf 7969822186296669536392)) (node (lf 516155) (lf 3547567) (lf 516155) (lf 516155)) (node (lf 5436448841) (lf 10200875032) (lf 5436448841) (lf 5436448841))) (node (node (lf 109961364447366) (lf 1810645) (lf 100063880069166) (lf 109961364447366)) (node (lf 1288063580033433614) (lf 13872496543863466033208) (lf 140746615554056) (lf 1288063580033433614)) (node (lf 117111747322053) (lf 3473749) (lf 117111747322053) (lf 117111747322053)) (node (lf 696403) (lf 900803496679899160) (lf 696403) (lf 696403))) (node (node (lf 3288457225) (lf 1892581) (lf 100063880101942) (lf 3288457225)) (node (lf 62126769446953) (lf 17249009904) (lf 936849882931986480) (lf 62126769446953)) (node (lf 128106595147913) (lf 3482023) (lf 128106595147913) (lf 128106595147913)) (node (lf 12618104419557378146326) (lf 100059450884136) (lf 12618104419557378146326) (lf 12618104419557378146326))) (node (node (lf 204823) (lf 16040943819) (lf 8322023482) (lf 204823)) (node (lf 66524279021593) (lf 3440927) (lf 66524279021593) (lf 66524279021593)) (node (lf 100344827885064449117683724) (lf 3408255) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8120901657) (lf 13422362670) (lf 8120901657) (lf 8120901657)))) (node (node (node (lf 4765048839) (lf 1810643) (lf 16643981376) (lf 4765048839)) (node (lf 221203) (lf 66528306045013) (lf 116556554731584) (lf 221203)) (node (lf 175926223028280) (lf 3424585) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510223433) (lf 10201071640) (lf 6510223433) (lf 6510223433))) (node (node (lf 13758472331) (lf 1843297) (lf 123151745286190) (lf 13758472331)) (node (lf 352291) (lf 9187586568371679461560) (lf 936830091722620948) (lf 352291)) (node (lf 8412634141899923931268) (lf 3359067) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 102762974726248130400632900) (lf 12214255656) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 3422724115) (lf 7449944167) (lf 8265042165009354391606) (lf 3422724115)) (node (lf 12282388627) (lf 3260675) (lf 936856480001851440) (lf 12282388627)) (node (lf 128107132035209) (lf 3424633) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023575) (lf 8321974312) (lf 2023575) (lf 2023575))) (node (node (lf 450583) (lf 1957999) (lf 954875276826345530) (lf 450583)) (node (lf 16711622809) (lf 3244331) (lf 16711622809) (lf 16711622809)) (node (lf 12322785372643846045710) (lf 123151745089571) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 14564368537) (lf 15033172014) (lf 14564368537) (lf 14564368537)))) (node (node (node (lf 2751668233) (lf 8389402717) (lf 13422788680) (lf 2751668233)) (node (lf 1269899) (lf 2023543) (lf 954876379022393422) (lf 1269899)) (node (lf 581699) (lf 3457357) (lf 581699) (lf 581699)) (node (lf 123709085573325) (lf 954846689523777560) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 122887) (lf 193520556802128) (lf 1008922871206674478) (lf 122887)) (node (lf 57728186064937) (lf 1007675) (lf 129753110380592) (lf 57728186064937)) (node (lf 13893181639) (lf 3408225) (lf 13893181639) (lf 13893181639)) (node (lf 9003002018649834406036) (lf 15033172008) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 1243039678052057092) (lf 66528037642313) (lf 927841587118587958) (lf 1243039678052057092)) (node (lf 93696104730989123407757334) (lf 3178773) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7181279307) (lf 3219847) (lf 7181279307) (lf 7181279307)) (node (lf 5973385289) (lf 109959484866600) (lf 5973385289) (lf 5973385289))) (node (node (lf 12282159239) (lf 131957436268774) (lf 1080980466318344250) (lf 12282159239)) (node (lf 4362592315) (lf 3506487) (lf 4362592315) (lf 4362592315)) (node (lf 8781650092566125297806) (lf 4295442467) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16711885001) (lf 12214337590) (lf 16711885001) (lf 16711885001))))))
set_option maxRecDepth 524288 in
private def p10701 : Prog := (q (q (ReplayFast.packedGroup 6 0xadc26c8299017a003c266402b805e03441cb801f0456133c2558193031a1034207813f02a6058c00cc019005600e40088174817701bc06880e90a4a044c2678373032606341a2840d081e0bcc09f8153007602b2038c02f072e007c07980e1072e0ffc03881bf0822078c04382e506da0842012c025082606fc20881dd067a0db405d4343843e08f214dc06f010d07d615383fe837f07d411781b100d606fa108c2a5022614ba0e6c0a7042205da0dfc29b037d00962098397005e105c20c821f039a0092173c295082206c429b41cd8a76087c07781e9047a14d41a1834108220d141ac81b106b60b9c29b81cc8a7707cc29a84108a73065c120453583d207741a18341068a0d641ad82e70a6913f627e82c28a6f08bc148806b037d14d60778295039b0abc0e683be8a470a8415840bb817610120ebc08d0112075c00e82b704ba0522125c233045206a412341ff846607fc16681ad049513f615e840486430d1419043c58466148a012c40b09fa0d0c1a0834506b20d6c17381ef01de009413283c48a6710340248271097d0d8e03783628a4f03c4293453180de02a228cc5190235145602d808c85d7070c175431786b20c5a1e2c3c5010d144e158835306d70db41b582c689e7043c20dc4f30386070429442dd80460b72184c1e7057e043c27941b9835e06e2175c11b060a0c241b6835905d60d5c05483c5839a0ac21c7c0eb02350b761c78055062e0d6416e43c384c2099420d40c182120a84075806f03de030429743bf803e021a1dec11309bd0eee03d83fe86630d141984399805e000c1cc84ae8773003401543b587f206340c983f302c60fc21ccc01f00460e62116c1b104590e3e13281eb004604ec0c4814681830db4182835305ca046c15880c1010d0d8e15e82a101410c3e06480410a260462183c4f7060d02860878528805f00bc1e183bb0542028418780b1071e0424076806f0a5e0db418283b50235028e28082ae814300bc1e183bf03ce0c3c1dd80a301420f1410f823d067e0d0c1b2834506c60c2c1dc851105220a541de81b1037e07dc1c780ed0a290ca60d8822f0651024e10f82bb012514be175836b015214b610982c685130a24157452b8a560ab2294c1d30151149e03284ed80f607dc04640bb857e02ea1dbc1af052a06ea187c02f07860eec187838f01da01bc1dc80fd09da0cb2187c30f076e145e0fe8516861f0eec01783c3077e079c1e2821f047a0cf41b682eb061e14a41c7430f805e0f0c0f383c5043e08f419f836506c60ee4293851103ee0c3a293c3b70a2f01ec0788526883b02a420e811a8a2b03fc08b450b85420afc1634505813e0292280c4e906a90c0e1b2830285f70db417d433386da0ccc0e744fb820213b428a43b7878a0edc1dd802f0786039c15d84fa84e706c413943c1842613fa194c06503ee06fa18cc233035a07e4122430f852a0ef2186c30f06190be61a7832881270b1c282823c805f00bc1df83bb0212024c1e282bb059a0f0406983b901760c6408c40bb821e026c17c402f877602ec08483c50576087c017833d06da0bac1b582830a15024e28b80bb077614041df81fb056a0a9c04983b68a030eec1dc851701760afc07f850101360edc17c82a706da0ad419e81f503ba0ef2295c1c9028d14a6037832d0771149e031808c8a4b0aec27f4523845206ac122423b83ca065c11d452189fa01bc1a380a905eb0c3c17a42fd86b20bf228fc35905cd140605d850109fe0dac1b9836d068a0cf4179802f0412137a28bc3bb0126145a28ec22b03b5024e1dc82bf0a2a024c27f451b89da02a2286c2090479140605d8213040e137c286802e89f7040c27d85008a330c641b5451781e60eda286c50d05d5141e17985070231076e0d881be805f077411e83bd03b607a40d8822f005d145603b832c8a270c2c27780aa80630d141a1402f871e01940df4003805e000c01843b581920ed2288c2bd0585143e101808c817702ec1e2450d86da0cf205dc29107720a6c1de80bb077513ce11e833d06da0be6175836b09e502ee11180ff05f213d41b181cd06ca0bb4196400f801e02ea285c0ad00820ed2284c04f0159141e1a2830a8a0b0cf4281c36d06d514061528103058d13fe1528113058d13f60f4823c89f70dac1b68305022d13e609f815a89ef0d941b1432d81fa026c0544315865a0d9418a44f585760be4163836306ca0dba279c283015113c603d808c89df0d1417944ed822e1076175831986da0c1217cc2bb05850946119825085b307cc11781bc845b08b409781bc85a703b40f7808685130d6c1a282e882830504003427f85a6000212dc25b051209fa13ac2d905f109ce11781be84a3089c0f88246809309cc1288274808f0db41754005808e001402442638786098c20e426f85420ac4134c11b06ae0d641844267869e0c62127c269049e099a136c23303f60b3412441538466067c0b1817c8297054c0a581d8843309bc136821889d70804047409f813a027c00344e986ca0cb2273c15d02d90a0e0e682c6833b08d409f8163033a05f20c0c233034604fc0c04281846606a4114824484a70a0c129828089cb0bac1b682e4812303d4101809089c7026c15f80ab03a70b1c049c2f3068a0dca044c09303a60222270c10109bd07760ee821b0479137e03b80a8847308740c881e90471) (q (ReplayFast.packedGroup 6 0x43c285416b89ee13a411281e1052a06dc0aa816b05810a7e1098041015504de04d813683f307e40d184f884df042413a81c304dd0a2604d80fd05d60a2214bc15d0086029c12d817684c7011c2818262852701bc076810904ea08541b883730a3e13bc28482d28513026c07e841c84eb0a84084811b083a0c14109836a84c70424125c24d042614c207fc0ff0a3208b20ecc0fd00de076427282d28493011c28180ab042609320a7c14f0699084609981f7042208fa123c063026608bc0fb823f04aa01c400880d8817b02f405d81ad059d05560d782210295035614b829301aa09d40aa423f80ca09ca11dc2a1021213d211ac1f9034602ea0f8c29100d708ac0f8806b03b503be0f780ee846301dc1234137820a0c3a088c0770221047e08f8136806f08c401b409183e202420e4c0b1039108b615f80ff0499087e02382bd065a026c0e3814e826708bc0994167821e0a7a099c1f7026501560b380548123089c04841c98456072210cc04300820fca106c20704261482105c2f506ea0b220fac21d0045076604d8530808b11ec022843482eb0a940ba41d5843e008a0e4c1fd0179055e0f282408267019404840dd805e0f0c131842880bf089c0f880bc802701dc15181e7022604cc144823c8013002429880ad041a026404b8013027a017c08f8156816b02d405c80dc83770bc417c82ef008604ec09e820b02ed06e60f78084836307cc11640a3852a028a0acc01d02b1068609480a3814606da0c8c2070479059611081ba827f04a40dc41338412081c29440bf83c20a54111824a80d304cc03480be81df03bc1df4039834200e207bc11501ed044608880f7808202b203cc2ff05fa13bc1b881648047026c08782bf0835000e00180f700ca01e407b8023000604fc11381fd012204e60ed8255032201c400881390111064611381fd03b60244128813582a2036606c808880f30dec1bc8003004604fc07b822703fa076c128809102e604d40fe821900f20364046417580ee07d20a9c043049103de20c84110362103411081af027e000c01181fd045603a40ba80bb07fe03dc0ef840b0346103c0ae815281ef04fc001802303fa08ac05d818501d20ffc11081d5081e068c0d3840b082a04a40c881c901ee105c14a825f036e140415640f7827e14941b7837109d20c5c07b41d582ba08840d78003004603a40ba83ff02a70aec0a985248323008c0c880028363104420c813f00460064205800303fa08a405d819f081e04ec0ef8191835e03a41ff80770a4a0a9409e837082eb026c202413f804602c40014139845e03640ed40238832104c10f800303aa07dc0d8802f00ca08bc04881db024e0a4409f840b03ca065c11d8023067a0d04281817f062e075c0a28417027204ec0ba840f046a076429283ba827f0754001822f03ee01940ed82910826087c116840d032208fc19f84f709f900ae09f802a853f010c05541d583aa10620ebc02304ca14aa0eac4130822086c15d8405013613ca07bc003037206dc02d829101ee075a0e8c1d103aa023a0bac2a702ea0a6e08983fe8533042c04d84de8513074c19e424b814606ea0d2c1a504950a060d6822b03f202ea0e6c13b0086073418b814684ff0c5c0a240b3846e02ca0fac09b03e9096e17c82f083a7011c281816587820ef20a4c041022a074c056407d82920c540db405980fa016201bc03702c9073617783270399091e089824709fd093615082c6849704fc02a4175853e024a0b2c16502e9092609d8176848f0dcc27780ac848b07ec166809e82a7054c1b942198456141210ac2a101af0aec163405981ae0162108c25500e1080e11580ba83eb0afc085852880ff01fc156415782ae0b7a03fc1c90285004600680110121006e03f801b03b1075e10181d68313062416e41ed81360d8a0e7c09b061106f608784e281ab02e406a40c3816e030a0ddc1af037506de0d781b682a70d140a9413186a204c20d9c35f05c1060e1a7831e827b0d6409e417f86b20d5a0a5c365029505f61b2831c829f0db40a7417b86da0c020adc34b05c5055e1ae827e82ab0d241264153867608520a7c3370429052e19c8214827b0cd40e74137862204f2000c2d7000104c616a800082470a84050c2bf01360282074c0b10a2d02fe0d882d880b306cc02c40bd8466092205dc233048d027e1198244812306c40de4071824604da02ac23502f900e611a817e805708d40bd4025846a060a00fc07b012100660fc824a801f07e41404003804a0e5c0178003082e03bc00f801908160994007401983de07e420c82e705360a84144400f83de148c1ad834505d20a6a001c22b04660e5c01781fb00060b341e28319048a10342058185034e007c0f6840f00de04ec0ae804302ee0c8c1b6831305b60b940a38055017e021a001c22b005e105403880d100060e5c017801f03f608cc1cc8245095e13440ab80e903ea0ae2001c02f082a0e5c068801f001e102c00181990952090c256400f883200bc20a80d103f6003c1258532801f10640178415072e034400f807103f608ac1198379048602ec1ff802b037e10440078193031a1034207813f02a6058c00c813f0466058c0bd82a703f608ac1bc837b02b60564251814b026201fc04f821904b5003e15384ad094a003c159814f02aa136c0ec84d7036a01fc1dc84b6801f) (ReplayFast.packedGroup 6 0x4ca01fc25100be06ac167403d81ce13ea01ac06d0a2900260cb8156800f010c0f582a3020201dc0dd80ac80030024000800703fa01940588169026608ac09c403384aa01c406c4007800e00a40048001016208ac235809b01d211440858077054607f405d81c9055200cc24381eb059e06140d3848d008606ec0574033816208ac2358497057a08940fe80bb030a05a41408235092a0f64246827104c203440ae8049094e053c1434029801200040fe822b016202ec0b48063005204cc28e8135048d00a60048001016208ac074800703fa02ec01e80290066039c2328455089209c402640338012000405881fd045602ec00380e9007a00a40198455006a1122014c03f01ce118c0d38028807f00fc23184fb08fd00fe0d38029020212e4066817507a500f60048001016208ac0748007046a00a407380070002002407480b1045608d40148033800e13ec203402988ca117404b8448802f034c25e401181c2146a003c009000207f411580b10176072404082a9000e03a400882cf0542069c14d80170702119c234837f0065005e04d82bf058e0dbc087815502ba1242003c001001203a4058822b00c607f405d81c90552001c070808d00da0b3c110828f01ce042415084c501420aac11d844e800f000400480e9016208ac03181fd0176072415482cf01020a3c145828d002e01dc08482a1000e05d425a84c50992131c03c8295070a0e0c12b826b00ae035200bc1090972033409883d08023002400080b1045607f415480bc800f040407382a303c208840d080770546078411082af06a60d5402382fb09d2005c056400180ba001c004800100520a4419482ad0022063c02a80e70556112c230812900950046239817508ad0006150805d001205a403d805501c2004401f803d031e01540b4800900ba01ec070801100020aac156800701d604a41ea804b854208b40508371039602da01ec05d00aa001c07583dc802301940084001800e0a8412c805d001202041568001007a00fe23e81bd008210fa01ec18f0542088409481b706560cbc04280470a060924133804b058e051410981cb0151000615682a1071611cc1c6849b045a06f4050822106de00fc01e807309d206dc0b2812d0001015602e8007001204dc02a82910652027421f8007031e017403f800905220ca41568137025202e41ea82a1045a06f403a80a0817303fc219409d826e10ea03fc0cd00fe03fc239408586560cbc281818302260b1a03fc0cd04ca09ba02ec009040200a4148823f000e01fc075805c80ff00241008029052208fc003805d019a03fc23e8295090500a6003802901d6030c1f3405d800e0f8c09883e680ab001c014c2a1021204dc01481c300a900a6014814280b3010c0ae80b880ab09d4014c0cd0791005e06f80db0086005a013c041022a0922003c499000e114c292837309de0272003c00900ba12640b482a1000e124c236810d021e0dba003c06300f603c4275802900b20e241c38027000e0804099822f010a01c40a68055037a11b202ac03b00860154247405d89320894004848903d60174229807f092604a414a81b70656011c04ec111086d01fe22981f7047e0a4423682bd05320bb427b82c280bb00240318489031e1264112816900f603c41ed82650022124c094829500b9004611781f704220044047405d83d601fa004c05d001101d61b881cb009e09fa01ac0d304be0a22019c22103c206bc0c3815d027604a404e8325064e05f4274813d02da04fc0398075006a00cc00040998542140c12480990595017602e812100a205040758392828301740908051074604de08480c90082046c1248304817302b412d80b880ff06dc19784e904ce0d5403f412180ba01440a08121026d050e13482ae822f03f42888307022d05060f8813781860172098c295018504ae281812582120852090c295021208541ba830d024203ac1c84121823603241cf40c3844a08ea05bc3170285025e021815d044a026c07e82bd0156025c17681c70295013609b82bd01fa026c0c78225058a0d841b38369008e05ec10f8321061a02a405580b701f204840af8161023201cc03a804d018605bc17b812b026102e60c38176813b063c0ae815280bb01441d2805103660e72029c1250281014605c805d01da01bc0f7809d0542042413a8151014e0d4c172831b05220ac416981b900d6097400e8481044206d4028802100a6139c23a81f908f502e6149805c814f03b40f782a1021202e202ec06f00ba048c2374099807609dc0c0405d80de0aec150812300b9025e0ae8043030e0a5c05381c502960bb202ec1490861005600a809701320006000815b00b9047e15180e7055d002608f816b01820f9c1bb8008821b043410a416b813a11b2042c29d04e50026076806f03de0a8408482bb058e05441b8837306a60b9427782af05a6021414a800882a3011c281824a821b03f408684368227083c0b6410f81360af40b540fb85420afc087851280f301e408980da81730abc1a980470a0614b429840b7816e02e407d407182a20044038416f82de08140b841b3854206ca159c1e1076d0ab60f081eb093509660878115086503be177851f01dd06ce02081bc823f0eac15081bd00820e8204ec06f0245005e0d78165036e0ccc02b812d002e096402e81b3023d016604e8058854b))) (q (ReplayFast.packedGroup 6 0x2c025841e80170004213800906520a441a3830d06820c5c0bf8001084e0794001800f001606fc216400b86520a440328001084e047c00584ed0805003e007842d01ea00bc20181010021003e0008427032e00740174001800e02c400781fd002a1084003842d046e000200cc39b00de0ff400c802e801b077400d833c800f07ec006822b0162000c1cd801f08560b341e28319048a108420f81a7000e108a00fc00d01620e6c037800301a60ff402081050a0e02b200dc01307f90036001800d003e10aa006c1fb050a034c101842b030a0ff4020827b0019001e09d8006803303bc07b400d8962130400684ba80230334008400f859e0722006c17904a5001e084806f00b100161fb8007000a02c41ca400587ee00141fd8003014e0a44035800e800b001c0028243059a0ff41fc80030576034c037810909a60fe40c6819303320ed41f983f107de0674015803b04ee082c0564005801a0fec00283eb07fa000c08080e500de06fc1fa81e303a60aec18282e50462046c0278086800b00341fd82a700de00a40c2822b03f606fc07983f507fa0ad415c81e304460a4412e800507de00840e6801907e2067c1f9400587fa0c640d181a907f20124002821907e200d413884b2801b0034001822b06320fbc01081d907d90036006805107e1003e1fa802d07f9003600183f90552003c1f7825f01a6093c26e4007800e0fe400d8229001a0fec0fd80bb0046000a006c3fd001a00cc1ca401b8036001e00383fb003f08ac136400d800e0fec00683eb03fa007c00a822907f202ec0cf825307e6000c081827901a6135200fc00707f6006c16681c88037006c001400d83fa0034001801b0452009200dc02707f9003600f807b01ea143c00682a703fa08cc13681ff042e006a00cc18f0252006201ac035019a034421c40358796034c1e3403383da0fb2016c295014d00a60fd822b013d001e0038002804f0fc41fc804904e2034c25f402587f202ec011c19f01a60fcc1298279098100760f581d68033077c03e4017825e01a40d881f3006e016c030805302b2020a009c115008e0a7c2818047022a0a0c07b401181c6046a005c0110026005c0f3801d00320324082800b071e0f8200ec43d043a008c21a4019843a08f4013833c802f0064009c1e700520d0c11e821d0915004600e80b30006004c00b810903ce0a840498033067a011c281824d042602a40e582cb04ee092401d822d06820c5c03180f1006a00b4022848502c600940ca801103a100d6281822d005a097c242403383ba09040cd84a0805b04242818249045a00ec022819d08e9005e00e800303ce0a840848093005a14e408482a1002d00b60f382a10212024c019823d03ba09041048207093a062c163849f06e6058c01681a4806704240f382a10126005e19e8503049208b4165803b04ee005c022401d8166000c0098133024e0ca4148806503ee01ec0f38109006614e40f382a1067a0d04023850302fe0c5c12682af04260384054808f039600740cb81448067079c150810901260ca4148804b00660d4c15780eb07bd00ce281822d08e900b62778054805300cc014401b803600b2019c33d0a060a92014c33d004e10c2009c0130006079c08482a10126100a00cc1e7068604ac19e401782c600e2008c01d028d002e0f383050616140c0188016800f001c00880290022001c00583d102ea0f5a005c00b002204241508007019a046c13a826f060a01dc132850308b20b2c04c845f04fa10ba00bc1910499002e08482a900150046003801101d603b41c980e9000e00cc008c011000e0aa407f827500de0eb407884c301d20b42008c0070022005c07580ed01d20e4a00bc01101d2004400380190246070c037801701f60e4c1408265075d0066003801901820f5a008c007002200ce07583e70066149c1f2821b039e0f5a008c2a905a2001c26180f1002200ce1f3804d072500460608010805303ac07383d0803300441c94017802e032c06783cc802f110406383e88023031c1d140078552001c084800b85a2132a003c237007e02040fe812506de13a40038015002e088c00882b30016016c02b8028802f07f410180e9046e06b4000824708b605d423b4007807e07f40408237000e002c07480110052113400c8229088602ec0cf80d3088e010c0c483ce80230a541118511022e0d841b380e1008e0cc419680350565001e01f80e90022001c01e8019002d001e008803f03fa08a405d819f030a0064074803308e211e400384488067004401f81fd045202ec00c80e900ce02440b9801701ce040403b80a5012a146a008c03f03fa080c01f80e9046e00cc04d80fd007a0044000845a802307f411380670122076c12a8071011602240368010806708dc02e803f03fa089c03380910066076a014c029088901760148476802b08a40d580ba80170a5411181e1035e0a8c073810100ee047c05180bf06a60474005804705f60ccc27080ad016a005200bc2a9049e100406e801680af03c4278403f852600fc1118295047500fe0928375061a0dbc18182bb02120a841548057007e0ea404d81bd01f20464062839e80af04941b984ef046e017402b8251034e00041d383b10136059a02ec23705520b3c02f805780520eca02ac03b015501360f38109054201bc131820d067a1434294404b825e) (q (ReplayFast.packedGroup 2 0x75400383ec800b00240024007820e032400340098192041c08c80130609001e08c83050616140c01883430382035a000c009084e001c21680010031002600d8001073601bc0f4837d05ca0cf411c81dd048200242108425030a005c20f4001801600040068426801710240008427001607d4210400b884a) (ReplayFast.packedGroup 0 0x1000e001400140078006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10701 : (runProg 5 (evenMask 217) (s10701,get4 s10701 0) p10701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h22 h63 h64 h78 h79 h84 h87 h90 h94 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u95 := (R (R (R (R (R Z1622 u79 79) u87 87) u93 93) u96 96) u127 127)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u88 := (R (R (R (R (R Z1248 u72 72) u84 84) u86 86) u87 87) u96 96)
  have good : Claims4 f s10701 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u107 Z2277 107),(R (R Z5450 u22 22) u86 86),(R u1 Z18 1)⟩,⟨Z565,(R (R Z2837 u87 87) u127 127),(R (R Z5741 u93 93) u126 126),Z565⟩,⟨(R u15 Z1578 15),Z3589,(R u15 Z1578 15),(R u15 Z1578 15)⟩,⟨Z2047,(R (R Z4515 u93 93) u96 96),Z2047,Z2047⟩⟩,⟨⟨(R u8 Z159 8),(R u45 Z2334 45),(R (R (R Z5486 u22 22) u86 86) u126 126),(R u8 Z159 8)⟩,⟨(R u94 (R u78 Z709 78) 94),(R u63 (R u43 Z3005 43) 63),(R Z5858 u126 126),(R u94 (R u78 Z709 78) 94)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z3677,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2078,(R Z4974 u87 87),Z2078,Z2078⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z5582 u87 87) u126 126),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1008,(R Z3179 u64 64),(R (R Z7340 u16 16) u88 88),Z1008⟩,⟨(R u107 Z1819 107),Z3760,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u43 Z2213 43),(R (R (R Z5323 u22 22) u84 84) u86 86),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u78 Z492 78),Z2646,Z5693,(R u78 Z492 78)⟩,⟨Z1413,Z3413,Z1413,Z1413⟩,⟨(R u45 Z1899 45),Z3873,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u43 Z2245 43),(R (R Z5395 u84 84) u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u45 Z2301 45),(R (R (R (R Z5462 u22 22) u86 86) u93 93) u126 126),(R u1 Z37 1)⟩,⟨Z612,Z2871,(R Z5756 u96 96),Z612⟩,⟨(R u63 (R u15 Z1582 15) 63),Z3616,(R u63 (R u15 Z1582 15) 63),(R u63 (R u15 Z1582 15) 63)⟩,⟨(R u8 Z2056 8),(R Z4572 u96 96),(R u8 Z2056 8),(R u8 Z2056 8)⟩⟩,⟨⟨Z182,(R u109 Z2357 109),(R (R Z5503 u22 22) u86 86),Z182⟩,⟨(R (R (R u15 Z747 15) u16 16) u47 47),Z3052,(R (R Z6767 u16 16) u88 88),(R (R (R u15 Z747 15) u16 16) u47 47)⟩,⟨Z1742,Z3684,Z1742,Z1742⟩,⟨Z2086,(R Z5006 u93 93),Z2086,Z2086⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z2484,(R Z5657 u93 93),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u8 Z1209 8),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R Z7374 u16 16) u95 95),(R u8 Z1209 8)⟩,⟨Z1863,Z3771,Z1863,Z1863⟩,⟨(R u43 Z2222 43),(R (R Z5335 u84 84) u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R u78 Z503 78),(R Z2680 u84 84),(R (R Z5710 u93 93) u96 96),(R u78 Z503 78)⟩,⟨Z1421,Z3437,Z1421,Z1421⟩,⟨Z1943,Z3879,Z1943,Z1943⟩,⟨(R u43 Z2249 43),(R (R Z5413 u84 84) u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u45 Z2310 45),(R (R (R Z5467 u22 22) u86 86) u96 96),(R u65 Z65 65)⟩,⟨Z616,Z2946,(R (R Z5772 u96 96) u126 126),Z616⟩,⟨(R u15 Z1589 15),Z3644,(R u15 Z1589 15),(R u15 Z1589 15)⟩,⟨(R u8 Z2064 8),(R Z4946 u84 84),(R u8 Z2064 8),(R u8 Z2064 8)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R u109 (R u78 Z2364 78) 109),(R (R (R Z5532 u87 87) u93 93) u96 96),(R (R Z193 u72 72) u84 84)⟩,⟨(R u78 Z816 78),(R Z3077 u64 64),(R (R Z7056 u16 16) u88 88),(R u78 Z816 78)⟩,⟨Z1770,Z3713,Z1770,Z1770⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5029,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨(R u8 Z365 8),(R u113 Z2507 113),(R Z5666 u96 96),(R u8 Z365 8)⟩,⟨(R u8 Z1220 8),(R (R (R Z3313 u96 96) u126 126) u127 127),(R (R Z7651 u64 64) u88 88),(R u8 Z1220 8)⟩,⟨Z1876,Z3854,Z1876,Z1876⟩,⟨(R u107 Z2228 107),(R (R Z5361 u84 84) u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u43 Z522 43),Z2748,(R Z5719 u93 93),(R u43 Z522 43)⟩,⟨(R u90 Z1442 90),Z3464,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z1969,Z3883,Z1969,Z1969⟩,⟨(R u107 Z2269 107),(R (R (R Z5423 u22 22) u86 86) u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u109 Z2328 109),(R (R (R (R Z5471 u22 22) u86 86) u96 96) u126 126),(R u65 Z115 65)⟩,⟨(R u45 (R u15 Z633 15) 45),(R u90 Z2987 90),(R (R Z5781 u96 96) u126 126),(R u45 (R u15 Z633 15) 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z3656,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u8 Z2068 8),(R (R Z4957 u22 22) u86 86),(R u8 Z2068 8),(R u8 Z2068 8)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z2456 u47 47) u64 64),(R (R Z5547 u87 87) u96 96),(R u78 Z291 78)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3103,(R (R (R Z7335 u16 16) u88 88) u95 95),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1784,Z3735,Z1784,Z1784⟩,⟨Z2177,(R (R (R (R Z5316 u22 22) u84 84) u86 86) u93 93),Z2177,Z2177⟩⟩,⟨⟨Z455,(R u49 Z2591 49),(R Z5678 u126 126),Z455⟩,⟨(R u94 (R u90 Z1346 90) 94),Z3324,(R Z7673 u88 88),(R u94 (R u90 Z1346 90) 94)⟩,⟨Z1885,Z3861,Z1885,Z1885⟩,⟨(R u107 Z2241 107),(R (R Z5376 u84 84) u96 96),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u107 Z547 107),(R u63 Z2795 63),(R Z5732 u93 93),(R u107 Z547 107)⟩,⟨(R Z1490 u30 30),Z3559,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2032,(R (R (R Z4330 u22 22) u86 86) u96 96),Z2032,Z2032⟩,⟨(R u107 Z2273 107),(R (R (R Z5427 u22 22) u86 86) u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u107 Z2278 107),(R (R (R Z5452 u22 22) u86 86) u126 126),(R u65 Z19 65)⟩,⟨(R Z587 u16 16),(R (R Z2838 u87 87) u127 127),(R (R Z5745 u93 93) u126 126),(R Z587 u16 16)⟩,⟨(R u63 Z1579 63),Z3591,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨Z2048,(R (R Z4545 u93 93) u126 126),Z2048,Z2048⟩⟩,⟨⟨(R u8 Z160 8),(R u45 Z2335 45),(R (R (R Z5492 u22 22) u86 86) u126 126),(R u8 Z160 8)⟩,⟨(R u94 (R u78 Z713 78) 94),(R u43 Z3009 43),(R Z5982 u88 88),(R u94 (R u78 Z713 78) 94)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3680,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2080,(R (R Z4977 u87 87) u126 126),Z2080,Z2080⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z2481,(R Z5654 u93 93),(R u15 (R u8 Z309 8) 15)⟩,⟨(R Z1065 u22 22),(R (R Z3181 u30 30) u64 64),(R (R Z7361 u16 16) u64 64),(R Z1065 u22 22)⟩,⟨Z1858,Z3762,Z1858,Z1858⟩,⟨(R u43 Z2214 43),(R (R (R Z5324 u22 22) u84 84) u86 86),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z2647,Z5694,(R u90 (R u78 Z497 78) 90)⟩,⟨Z1418,Z3417,Z1418,Z1418⟩,⟨(R u109 Z1918 109),Z3874,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u43 Z2246 43),(R Z5403 u84 84),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u45 Z2306 45),(R (R (R Z5464 u22 22) u86 86) u96 96),(R u1 Z44 1)⟩,⟨Z613,Z2874,(R (R Z5766 u96 96) u126 126),Z613⟩,⟨(R u15 Z1584 15),Z3618,(R u15 Z1584 15),(R u15 Z1584 15)⟩,⟨(R u8 Z2058 8),Z4601,(R u8 Z2058 8),(R u8 Z2058 8)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R u109 (R u78 Z2359 78) 109),(R (R (R Z5504 u22 22) u86 86) u126 126),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R (R u15 Z748 15) u16 16) u47 47),Z3067,(R Z6819 u88 88),(R (R (R u15 Z748 15) u16 16) u47 47)⟩,⟨Z1744,Z3707,Z1744,Z1744⟩,⟨Z2089,(R Z5007 u93 93),Z2089,Z2089⟩⟩,⟨⟨(R u8 Z354 8),Z2486,(R Z5658 u93 93),(R u8 Z354 8)⟩,⟨Z1210,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R (R Z7376 u16 16) u64 64) u95 95),Z1210⟩,⟨Z1866,Z3823,Z1866,Z1866⟩,⟨(R u43 Z2223 43),(R (R Z5336 u84 84) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R u49 Z2682 49),(R (R Z5711 u93 93) u96 96),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1431,Z3460,Z1431,Z1431⟩,⟨Z1949,Z3880,Z1949,Z1949⟩,⟨(R u43 Z2250 43),(R (R (R Z5419 u22 22) u86 86) u87 87),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u45 Z2311 45),(R (R (R Z5468 u22 22) u86 86) u96 96),(R u1 Z89 1)⟩,⟨Z617,Z2949,(R Z5774 u96 96),Z617⟩,⟨(R u63 (R u15 Z1591 15) 63),Z3652,(R u63 (R u15 Z1591 15) 63),(R u63 (R u15 Z1591 15) 63)⟩,⟨(R u8 Z2065 8),(R (R Z4950 u84 84) u126 126),(R u8 Z2065 8),(R u8 Z2065 8)⟩⟩,⟨⟨(R u8 Z251 8),(R u109 (R u107 Z2409 107) 109),(R (R Z5537 u87 87) u93 93),(R u8 Z251 8)⟩,⟨(R (R (R Z828 u72 72) u79 79) u96 96),Z3089,(R Z7114 u88 88),(R (R (R Z828 u72 72) u79 79) u96 96)⟩,⟨Z1772,Z3716,Z1772,Z1772⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5030,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨(R u8 Z372 8),(R u113 Z2511 113),(R Z5667 u96 96),(R u8 Z372 8)⟩,⟨(R u8 Z1221 8),Z3317,(R (R Z7661 u88 88) u95 95),(R u8 Z1221 8)⟩,⟨Z1877,Z3858,Z1877,Z1877⟩,⟨(R u107 Z2230 107),(R (R Z5367 u84 84) u93 93),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u43 (R u15 Z525 15) 43),(R (R Z2784 u86 86) u126 126),(R Z5720 u93 93),(R u43 (R u15 Z525 15) 43)⟩,⟨(R u90 Z1443 90),Z3465,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z1982,Z3885,Z1982,Z1982⟩,⟨(R u107 Z2270 107),(R (R (R Z5424 u22 22) u86 86) u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u45 Z2330 45),(R (R Z5477 u22 22) u86 86),(R u65 Z118 65)⟩,⟨(R u45 (R u15 Z634 15) 45),(R u90 Z2988 90),Z5802,(R u45 (R u15 Z634 15) 45)⟩,⟨(R (R Z1650 u16 16) u64 64),Z3671,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u8 Z2069 8),(R (R (R Z4964 u22 22) u86 86) u126 126),(R u8 Z2069 8),(R u8 Z2069 8)⟩⟩,⟨⟨Z300,(R (R Z2457 u16 16) u47 47),(R Z5554 u87 87),Z300⟩,⟨(R (R Z932 u84 84) u86 86),(R u63 (R u45 Z3108 45) 63),(R (R Z7337 u16 16) u88 88),(R (R Z932 u84 84) u86 86)⟩,⟨(R u43 Z1789 43),Z3739,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2178,(R (R (R (R Z5317 u22 22) u84 84) u86 86) u96 96),Z2178,Z2178⟩⟩,⟨⟨Z459,(R u113 Z2602 113),Z5681,Z459⟩,⟨Z1383,Z3392,(R Z7676 u88 88),Z1383⟩,⟨Z1888,Z3863,Z1888,Z1888⟩,⟨Z2242,(R (R Z5377 u84 84) u96 96),Z2242,Z2242⟩⟩,⟨⟨(R u107 Z548 107),(R u63 Z2796 63),(R (R Z5736 u93 93) u126 126),(R u107 Z548 107)⟩,⟨Z1492,Z3572,Z1492,Z1492⟩,⟨Z2043,(R (R (R Z4332 u22 22) u86 86) u96 96),Z2043,Z2043⟩,⟨(R u107 Z2274 107),(R (R (R Z5428 u22 22) u86 86) u87 87),(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 Z2299 45),(R (R (R (R Z5454 u22 22) u86 86) u93 93) u96 96),(R u65 Z24 65)⟩,⟨(R Z588 u16 16),Z2840,(R (R Z5748 u93 93) u126 126),(R Z588 u16 16)⟩,⟨(R u15 Z1580 15),Z3614,(R u15 Z1580 15),(R u15 Z1580 15)⟩,⟨Z2049,(R (R Z4547 u93 93) u126 126),Z2049,Z2049⟩⟩,⟨⟨Z161,(R u45 Z2337 45),(R (R (R Z5497 u22 22) u86 86) u126 126),Z161⟩,⟨(R u78 Z719 78),(R u63 (R u43 Z3018 43) 63),(R Z6470 u88 88),(R u78 Z719 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z3682,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2081,(R (R Z5002 u93 93) u96 96),Z2081,Z2081⟩⟩,⟨⟨(R u15 Z320 15),Z2482,(R Z5655 u93 93),(R u15 Z320 15)⟩,⟨Z1151,(R (R Z3182 u30 30) u64 64),(R (R Z7372 u16 16) u95 95),Z1151⟩,⟨Z1859,Z3763,Z1859,Z1859⟩,⟨(R u43 Z2216 43),(R (R (R (R Z5325 u22 22) u84 84) u86 86) u126 126),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨(R u78 Z498 78),Z2648,(R Z5696 u126 126),(R u78 Z498 78)⟩,⟨Z1419,Z3432,Z1419,Z1419⟩,⟨(R u109 Z1925 109),Z3875,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u43 Z2247 43),(R (R Z5406 u84 84) u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u45 Z2308 45),(R (R (R Z5465 u22 22) u86 86) u96 96),(R u65 Z63 65)⟩,⟨Z614,Z2880,(R Z5768 u96 96),Z614⟩,⟨(R u15 Z1586 15),Z3619,(R u15 Z1586 15),(R u15 Z1586 15)⟩,⟨(R u8 Z2059 8),Z4603,(R u8 Z2059 8),(R u8 Z2059 8)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R u109 Z2360 109),(R (R (R Z5506 u22 22) u86 86) u126 126),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R (R u15 Z749 15) u16 16) u47 47),(R Z3073 u64 64),(R Z6823 u88 88),(R (R (R u15 Z749 15) u16 16) u47 47)⟩,⟨Z1749,Z3708,Z1749,Z1749⟩,⟨Z2092,(R (R Z5010 u93 93) u126 126),Z2092,Z2092⟩⟩,⟨⟨(R u8 Z356 8),(R u49 Z2505 49),(R Z5659 u93 93),(R u8 Z356 8)⟩,⟨(R u8 Z1218 8),Z3307,(R Z7428 u88 88),(R u8 Z1218 8)⟩,⟨Z1867,Z3826,Z1867,Z1867⟩,⟨(R u43 Z2224 43),(R (R (R Z5338 u84 84) u87 87) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z512,(R u113 Z2718 113),(R (R Z5712 u93 93) u96 96),Z512⟩,⟨Z1432,Z3462,Z1432,Z1432⟩,⟨Z1965,Z3881,Z1965,Z1965⟩,⟨(R u43 Z2251 43),(R (R (R (R Z5420 u22 22) u86 86) u87 87) u93 93),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R u45 Z2312 45) u47 47),(R (R (R Z5469 u22 22) u86 86) u96 96),(R u1 Z101 1)⟩,⟨Z618,Z2958,(R Z5775 u96 96),Z618⟩,⟨(R u63 (R u15 Z1592 15) 63),Z3653,(R u63 (R u15 Z1592 15) 63),(R u63 (R u15 Z1592 15) 63)⟩,⟨Z2066,(R (R (R Z4952 u22 22) u86 86) u87 87),Z2066,Z2066⟩⟩,⟨⟨(R u8 Z260 8),(R u109 (R u107 Z2419 107) 109),(R (R (R Z5540 u87 87) u93 93) u126 126),(R u8 Z260 8)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3101,(R (R Z7180 u16 16) u95 95),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1775,Z3719,Z1775,Z1775⟩,⟨Z2175,(R (R (R (R Z5313 u22 22) u84 84) u86 86) u87 87),Z2175,Z2175⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R u113 Z2556 113),Z5674,(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1279 u26 26),Z3321,(R (R Z7664 u88 88) u95 95),(R Z1279 u26 26)⟩,⟨Z1879,Z3859,Z1879,Z1879⟩,⟨(R u107 Z2239 107),(R (R Z5368 u84 84) u93 93),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u43 (R u15 Z530 15) 43),(R (R Z2786 u86 86) u126 126),(R (R Z5723 u93 93) u126 126),(R u43 (R u15 Z530 15) 43)⟩,⟨Z1449,Z3467,Z1449,Z1449⟩,⟨Z1991,Z3886,Z1991,Z1991⟩,⟨(R u107 Z2271 107),(R (R (R Z5425 u22 22) u86 86) u87 87),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩⟩,⟨⟨⟨Z141,(R u45 Z2331 45),(R (R Z5478 u22 22) u86 86),Z141⟩,⟨(R u109 (R u78 Z651 78) 109),(R u90 Z2992 90),(R Z5805 u126 126),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z3672,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2076,(R (R Z4969 u87 87) u96 96),Z2076,Z2076⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z5564 u87 87) u126 126),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1004,(R u45 Z3115 45),(R (R Z7338 u16 16) u88 88),Z1004⟩,⟨Z1807,Z3758,Z1807,Z1807⟩,⟨Z2203,(R (R (R Z5321 u22 22) u84 84) u86 86),Z2203,Z2203⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z2628,Z5687,(R (R Z480 u14 14) u26 26)⟩,⟨Z1384,Z3394,(R (R Z7681 u64 64) u88 88),Z1384⟩,⟨(R u45 Z1892 45),Z3866,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u43 Z2243 43),(R Z5385 u84 84),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u107 Z554 107),(R u63 Z2807 63),(R Z5738 u93 93),(R u107 Z554 107)⟩,⟨(R u15 Z1575 15),Z3575,(R u15 Z1575 15),(R u15 Z1575 15)⟩,⟨Z2044,(R (R (R Z4362 u22 22) u86 86) u126 126),Z2044,Z2044⟩,⟨(R u107 Z2275 107),(R (R (R (R Z5429 u22 22) u86 86) u87 87) u126 126),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R u45 Z2300 45),(R (R (R Z5458 u22 22) u86 86) u93 93),(R u65 Z34 65)⟩,⟨(R Z590 u16 16),(R Z2866 u64 64),(R Z5755 u96 96),(R Z590 u16 16)⟩,⟨(R u63 Z1581 63),Z3615,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u8 Z2053 8),(R Z4570 u96 96),(R u8 Z2053 8),(R u8 Z2053 8)⟩⟩,⟨⟨Z176,(R u109 Z2356 109),(R (R (R Z5501 u22 22) u86 86) u126 126),Z176⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u107 Z3035 107),(R Z6477 u88 88),(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨Z1731,Z3683,Z1731,Z1731⟩,⟨Z2083,(R Z5004 u93 93),Z2083,Z2083⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z2483,(R Z5656 u93 93),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1206,(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R Z7373 u16 16) u95 95),Z1206⟩,⟨Z1862,Z3764,Z1862,Z1862⟩,⟨(R u43 Z2218 43),(R (R (R Z5330 u84 84) u87 87) u96 96),(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨(R u90 Z501 90),(R Z2679 u84 84),(R (R Z5708 u93 93) u96 96),(R u90 Z501 90)⟩,⟨Z1420,Z3434,Z1420,Z1420⟩,⟨(R u109 Z1931 109),Z3878,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u43 Z2248 43),(R (R Z5410 u84 84) u126 126),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u45 Z2309 45),(R (R (R Z5466 u22 22) u86 86) u96 96),(R u65 Z64 65)⟩,⟨Z615,Z2883,(R Z5769 u96 96),Z615⟩,⟨(R u63 (R u15 Z1588 15) 63),Z3620,(R u63 (R u15 Z1588 15) 63),(R u63 (R u15 Z1588 15) 63)⟩,⟨(R u8 Z2062 8),(R (R (R Z4937 u22 22) u84 84) u86 86),(R u8 Z2062 8),(R u8 Z2062 8)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R u109 (R u78 Z2362 78) 109),(R (R Z5530 u87 87) u126 126),(R (R Z192 u72 72) u84 84)⟩,⟨(R (R u15 Z750 15) u47 47),(R Z3075 u64 64),(R (R Z6828 u64 64) u88 88),(R (R u15 Z750 15) u47 47)⟩,⟨Z1768,Z3712,Z1768,Z1768⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5027 u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨(R u8 Z359 8),(R u113 Z2506 113),(R (R Z5661 u93 93) u126 126),(R u8 Z359 8)⟩,⟨Z1219,(R (R (R Z3312 u96 96) u126 126) u127 127),(R Z7646 u88 88),Z1219⟩,⟨Z1873,Z3830,Z1873,Z1873⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R Z5352 u84 84) u93 93),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩⟩,⟨⟨(R u43 (R u15 Z519 15) 43),(R u113 Z2719 113),(R (R (R Z5715 u93 93) u96 96) u126 126),(R u43 (R u15 Z519 15) 43)⟩,⟨Z1433,Z3463,Z1433,Z1433⟩,⟨Z1966,Z3882,Z1966,Z1966⟩,⟨(R u43 Z2252 43),(R (R (R Z5422 u22 22) u86 86) u87 87),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u109 Z2314 109),(R (R (R Z5470 u22 22) u86 86) u96 96),(R u1 Z104 1)⟩,⟨(R u45 (R u15 Z631 15) 45),Z2960,(R (R Z5777 u96 96) u126 126),(R u45 (R u15 Z631 15) 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z3654,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u8 Z2067 8),(R (R (R Z4956 u22 22) u86 86) u96 96),(R u8 Z2067 8),(R u8 Z2067 8)⟩⟩,⟨⟨(R u78 Z282 78),Z2435,(R (R Z5546 u87 87) u96 96),(R u78 Z282 78)⟩,⟨(R u49 (R u1 Z849 1) 49),Z3102,(R Z7232 u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1780,Z3733,Z1780,Z1780⟩,⟨Z2176,(R (R (R Z5315 u22 22) u84 84) u86 86),Z2176,Z2176⟩⟩,⟨⟨(R u1 Z414 1),(R u49 Z2576 49),Z5675,(R u1 Z414 1)⟩,⟨(R u90 Z1283 90),Z3323,(R Z7667 u88 88),(R u90 Z1283 90)⟩,⟨Z1882,Z3860,Z1882,Z1882⟩,⟨(R u107 Z2240 107),(R (R (R Z5371 u84 84) u93 93) u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u43 (R u15 Z531 15) 43),Z2787,(R Z5726 u93 93),(R u43 (R u15 Z531 15) 43)⟩,⟨(R u90 Z1455 90),Z3521,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R Z2018 u47 47),(R Z4293 u84 84),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u107 Z2272 107),(R (R (R Z5426 u22 22) u86 86) u87 87),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R u45 Z2332 45),(R (R (R Z5479 u22 22) u86 86) u126 126),(R u8 Z158 8)⟩,⟨(R u109 (R u78 Z653 78) 109),Z2999,(R Z5841 u126 126),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z3675,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2077,(R Z4973 u87 87),Z2077,Z2077⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z5572 u87 87),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1007,(R u63 (R u45 Z3121 45) 63),(R (R Z7339 u16 16) u88 88),Z1007⟩,⟨(R u107 Z1815 107),Z3759,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2204,(R (R (R Z5322 u22 22) u84 84) u86 86),Z2204,Z2204⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z2645,(R Z5691 u126 126),(R (R Z484 u14 14) u26 26)⟩,⟨Z1385,Z3412,Z1385,Z1385⟩,⟨(R u45 Z1898 45),Z3868,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u43 Z2244 43),(R (R Z5388 u84 84) u126 126),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z2835 u87 87) u127 127),(R Z5739 u93 93),(R u107 Z558 107)⟩,⟨(R u63 Z1576 63),Z3578,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨Z2046,(R (R Z4513 u93 93) u96 96),Z2046,Z2046⟩,⟨(R u107 Z2276 107),(R (R (R Z5444 u22 22) u86 86) u96 96),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10701 ok10701)
