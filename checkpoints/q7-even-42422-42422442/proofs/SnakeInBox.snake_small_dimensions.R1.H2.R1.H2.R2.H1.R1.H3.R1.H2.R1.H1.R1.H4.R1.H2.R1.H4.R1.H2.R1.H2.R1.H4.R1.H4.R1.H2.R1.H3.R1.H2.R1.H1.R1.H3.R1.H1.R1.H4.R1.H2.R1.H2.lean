import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s39354 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 129753781469226) (lf 90117)) (node (lf 105014032031895) (lf 7600770206279531741200) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819292319) (lf 1080956277062467624) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 8707800026287440527368) (lf 15906709733) (lf 15906709733))) (node (node (lf 84122371432581) (lf 107212047613968) (lf 7674701321951836094524) (lf 84122371432581)) (node (lf 128104984289445) (lf 954846689523630104) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535388872717) (lf 8265096208204882935862) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429734148749317144652) (lf 6493920524759159963662) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 927828394321764486) (lf 878296495940796446) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8707709976289488486564) (lf 819741997224149020) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1080987069898621072) (lf 950362884595482632) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8121131123) (lf 127553281785876) (lf 8121131123) (lf 8121131123))) (node (node (lf 1677910035) (lf 1008908577555374138) (lf 1677910035) (lf 1677910035)) (node (lf 7852154917) (lf 7822176178857304195102) (lf 7852154917) (lf 7852154917)) (node (lf 680011) (lf 1098994320172548156) (lf 680011) (lf 680011)) (node (lf 3326217) (lf 7674611236765148987428) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 8781451916583824146480) (lf 7158066364012550996100)) (node (lf 303139) (lf 774698305845559312) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 7379535393577343860780) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 936836692819181580) (lf 16577847527) (lf 16577847527))) (node (node (lf 1812062219) (lf 1080971122617221136) (lf 8707908152260916215888) (lf 1812062219)) (node (lf 129204227498123) (lf 7600815246673852039192) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912858300559) (lf 7822347331036307374138) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449960527) (lf 6936741461720796839950) (lf 7449960527) (lf 7449960527))) (node (node (lf 10035389090457605734408) (lf 1080953531370700830) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7449600043) (lf 1116985074618007580) (lf 7449600043) (lf 7449600043)) (node (lf 8117540287063797563540) (lf 14161133582) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023667) (lf 801732003874881574) (lf 2023667) (lf 2023667))) (node (node (lf 6715326495144419672198) (lf 131954482479180) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841239) (lf 7600878300367170224158) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510321693) (lf 6493893499862860808200) (lf 6510321693) (lf 6510321693)) (node (lf 3522841) (lf 127554355527716) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 8560172052492199690288) (lf 11074183301)) (node (lf 1026915284114751620) (lf 7822257235954015617040) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 1080958476085723180) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404841) (lf 6936741460621285212172) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42333143965709) (lf 954870333587488792) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403964941) (lf 8855256894083166552088) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412361) (lf 8265069196502723313736) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913457) (lf 8781496933888400261134) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114910844559501) (lf 900827139401121836) (lf 114910844559501) (lf 114910844559501)) (node (lf 7583703085) (lf 1080963973643681820) (lf 7583703085) (lf 7583703085)) (node (lf 1728663) (lf 129756533358700) (lf 1728663) (lf 1728663)) (node (lf 136905574121688) (lf 846773497706807344) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 972865490711134356) (lf 1080987066810892384) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 103916399648923) (lf 954849988058906654) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709823844512) (lf 90169080578056) (lf 123709823844512) (lf 123709823844512)) (node (lf 3326245) (lf 96768163708966) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271623) (lf 3244397) (lf 104466221613116) (lf 13745036271623)) (node (lf 57727112241189) (lf 8265069165716397735952) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906121) (lf 8264979114614571089974) (lf 128107668906121) (lf 128107668906121)) (node (lf 8855486620552901755048) (lf 103363488743436) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43431850270731) (lf 109962102112284) (lf 43431850270731) (lf 43431850270731)) (node (lf 95119232770189) (lf 954846689524023320) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901283135817486237712) (lf 1080987063388209228) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192074417) (lf 6936723450620822208532) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220629) (lf 954870335600754742) (lf 1220629) (lf 1220629)) (node (lf 3691405331) (lf 116553870311452) (lf 3691405331) (lf 3691405331)) (node (lf 15101272277) (lf 950373882396278832) (lf 15101272277) (lf 15101272277)) (node (lf 16510730430) (lf 15973220462) (lf 16510730430) (lf 16510730430))) (node (node (lf 10478020865789331144716) (lf 756683904920027152) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 774711499985092648) (lf 4094009373) (lf 4094009373)) (node (lf 1925283) (lf 7674638242969750470664) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 8707709970787567370278) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3375433) (lf 7674692304856976687146) (lf 1204357)) (node (lf 855771900802187414) (lf 9150296708473952649232) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 499761) (lf 8265096200508301541416) (lf 499761) (lf 499761)) (node (lf 16443613413) (lf 6936615359831718608908) (lf 16443613413) (lf 16443613413))) (node (node (lf 92919001391241) (lf 878288798419763216) (lf 7674728343549600366652) (lf 92919001391241)) (node (lf 1044931881915957412) (lf 6346391613663047041048) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100344237589254090412032012) (lf 9150593966940080570422) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429720636300764741676) (lf 792721504877281294) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 26939175854093) (lf 900809546275553310) (lf 26939175854093) (lf 26939175854093)) (node (lf 8707709976289488437388) (lf 954849988058529820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1745107) (lf 950349690724188172) (lf 1745107) (lf 1745107)) (node (lf 16712114405) (lf 9002866873271107174420) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080563219) (lf 1116999922454822970) (lf 2080563219) (lf 2080563219)) (node (lf 7852236821) (lf 6715389548831227346974) (lf 7852236821) (lf 7852236821)) (node (lf 1007643) (lf 1062965524495695952) (lf 1007643) (lf 1007643)) (node (lf 3162383) (lf 96768029491236) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 114361021104176) (lf 4630585349)) (node (lf 1368227) (lf 8855211853688846254096) (lf 1368227) (lf 1368227)) (node (lf 954873085387358340) (lf 8264979109117012951084) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15503777959) (lf 6493992581253686394892) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 107212584484888) (lf 13624254603) (lf 13624254603)) (node (lf 8633913990596238000266) (lf 6715389545532692463640) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405532717199) (lf 8265096210403906191418) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 7674638246268285353998) (lf 16175194343) (lf 16175194343))) (node (node (lf 114908697059469) (lf 774711505823563816) (lf 114908697059469) (lf 114908697059469)) (node (lf 7449403407) (lf 94563100622876) (lf 7449403407) (lf 7449403407)) (node (lf 974937) (lf 14161182740) (lf 974937) (lf 974937)) (node (lf 16577781943) (lf 882796797167697958) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261056275853262868) (lf 954876383787122766) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1107989974220161190) (lf 9150404802561591132190) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305045) (lf 81372987424776) (lf 15101305045) (lf 15101305045)) (node (lf 3473693) (lf 7010609514903689986084) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 8707908134668730171440) (lf 2617319431)) (node (lf 3691307015) (lf 900799095412162576) (lf 3691307015) (lf 3691307015)) (node (lf 99135164195684672269221896) (lf 8855364991469339918380) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905372803301) (lf 8707628891700623392780) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 81000834017446539126980612) (lf 1116982327987077144) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350157) (lf 7600896311467144855576) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750412305) (lf 8855392028460266979400) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 738678309751390228) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114910844690577) (lf 954870334929666092) (lf 114910844690577) (lf 114910844690577)) (node (lf 7583703057) (lf 927843783054671900) (lf 7583703057) (lf 7583703057)) (node (lf 1108004269683425430) (lf 14161313828) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16443482301) (lf 1044931881311469616) (lf 16443482301) (lf 16443482301))) (node (node (lf 1269787) (lf 1117024659922944112) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 7822347315643144585246) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 106994141370981130044981282) (lf 91268592222216) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 97867675353126) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 129754989428796) (lf 40134926016521)) (node (lf 26940786647049) (lf 8855391997673941401616) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262138234951729288) (lf 7822320307239519846454) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 127552744914956) (lf 1925227) (lf 1925227))) (node (node (lf 2080497675) (lf 113260637044764) (lf 2080497675) (lf 2080497675)) (node (lf 130303739125901) (lf 7822347312344609701912) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353743) (lf 8855392031758801862734) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057660081) (lf 96766955749396) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46731190542357) (lf 1080963977066709046) (lf 46731190542357) (lf 46731190542357)) (node (lf 133603213631667) (lf 954876376337989660) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101272265) (lf 950367285460631602) (lf 15101272265) (lf 15101272265)) (node (lf 925793) (lf 1044938478381236284) (lf 925793) (lf 925793))) (node (node (lf 10478164998020038557708) (lf 900799095143366672) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4228341815) (lf 8855211866882985787432) (lf 4228341815) (lf 4228341815)) (node (lf 8929278100447367282850) (lf 103363220307976) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 96768432144426) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3539273) (lf 9002857878166480322602) (lf 1204359)) (node (lf 88521357598865) (lf 756683907336044560) (lf 88521357598865) (lf 88521357598865)) (node (lf 1614019) (lf 9150666016837537234984) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 81373255860236) (lf 16443547813) (lf 16443547813))) (node (node (lf 6198790635083801870468) (lf 900827137522073616) (lf 8560226102284798001212) (lf 6198790635083801870468)) (node (lf 1044931881915941000) (lf 7600770210677578252312) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1695823) (lf 8265042167208377647162) (lf 1695823) (lf 1695823)) (node (lf 15906726061) (lf 882793497424855054) (lf 15906726061) (lf 15906726061))) (node (node (lf 44533509398543) (lf 927831144039825438) (lf 44533509398543) (lf 44533509398543)) (node (lf 7449485355) (lf 774711497837576220) (lf 7449485355) (lf 7449485355)) (node (lf 1744981) (lf 846753701330124812) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 792723705108496420) (lf 2023543) (lf 2023543))) (node (node (lf 10671562903) (lf 1008916280780783688) (lf 10671562903) (lf 10671562903)) (node (lf 1387172460931465236) (lf 7600833264370896437278) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 1810587) (lf 6272523563778688778248) (lf 1810587) (lf 1810587)) (node (lf 3457297) (lf 8707655926492527198244) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 7010609521500759752752) (lf 4630814725)) (node (lf 3020234789) (lf 819734302119346192) (lf 3020234789) (lf 3020234789)) (node (lf 1630279) (lf 7600959372857044434988) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 8560027917512914272268) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476885643) (lf 878296495538143256) (lf 11476885643) (lf 11476885643)) (node (lf 33538393350187) (lf 7600833261072361553944) (lf 33538393350187) (lf 33538393350187)) (node (lf 1071971074416656526) (lf 9150593969139103825978) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1080995317913796814) (lf 104463134605326) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 97317584773263) (lf 1080971124227833896) (lf 97317584773263) (lf 97317584773263)) (node (lf 1450033) (lf 1080958476085461020) (lf 1450033) (lf 1450033)) (node (lf 974871) (lf 116009483894820) (lf 974871) (lf 974871)) (node (lf 13872496543863466164312) (lf 846770199171924010) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 84122774184073) (lf 1117005968225271886) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 8264979101420431556638) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 765699906710355976) (lf 778319) (lf 778319)) (node (lf 3408159) (lf 8707709969688055742500) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 104465550524466) (lf 13355786375)) (node (lf 819747502366670982) (lf 8855337954478412857360) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912455614601) (lf 9150539918246993887276) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899561) (lf 6936768482219049484300) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 95117487743109) (lf 92369915805724) (lf 95117487743109) (lf 95117487743109)) (node (lf 59927477723173) (lf 9150422813661565763608) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535388905489) (lf 9150666034429723279432) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584161873) (lf 10738630676) (lf 7584161873) (lf 7584161873))) (node (node (lf 7674638256168252833928) (lf 1080971124496269356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030800529) (lf 1116994970222805020) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120901717) (lf 1071972720797663268) (lf 8120901717) (lf 8120901717)) (node (lf 16376365244) (lf 846774597218435122) (lf 16376365244) (lf 16376365244))) (node (node (lf 3959660571) (lf 6715299469142098378768) (lf 3959660571) (lf 3959660571)) (node (lf 1548349) (lf 8855392005370522796062) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 93467615510536) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 127554489745446) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760605864921497911300) (lf 3424633) (lf 127556100358206) (lf 79791760605864921497911300)) (node (lf 10920940892388331929608) (lf 9150666003643397701648) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5302231115) (lf 954863182198439990) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 7231970430594467725324) (lf 15906726091) (lf 15906726091))) (node (node (lf 113809185431691) (lf 123156241842204) (lf 113809185431691) (lf 113809185431691)) (node (lf 103915728511117) (lf 8265096191712208519192) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085524113) (lf 9150666037728258162766) (lf 123709085524113) (lf 123709085524113)) (node (lf 1085498367919390896) (lf 9002803822876323872788) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117108257235077) (lf 1116999922186387510) (lf 117108257235077) (lf 117108257235077)) (node (lf 1089973376620322978) (lf 1008922871206674460) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14564270233) (lf 14161576004) (lf 14564270233) (lf 14564270233)) (node (lf 3326211) (lf 1071971071261786192) (lf 3326211) (lf 3326211))) (node (node (lf 10551960982613777399822) (lf 1008885487810871312) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 9150404808059149271080) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 129751499767816) (lf 7047258181) (lf 7047258181)) (node (lf 3408193) (lf 8560081977201117233194) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335435) (lf 3490125) (lf 8560226092389193351210) (lf 1335435)) (node (lf 88521290481808) (lf 9150341744470226436112) (lf 88521290481808) (lf 88521290481808)) (node (lf 46734412161093) (lf 7822239236948668891180) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 792721504743063564) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379454317793767399558) (lf 954870333050617872) (lf 8781695117560772362300) (lf 7379454317793767399558)) (node (lf 7181017131) (lf 9150296712871999160344) (lf 7181017131) (lf 7181017131)) (node (lf 100949364644900102929465358) (lf 954865381221695546) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 6936714440123032567822) (lf 15906676909) (lf 15906676909))) (node (node (lf 44533509398537) (lf 1008893184392323102) (lf 44533509398537) (lf 44533509398537)) (node (lf 4228210727) (lf 927833887449874460) (lf 4228210727) (lf 4228210727)) (node (lf 102762974726248130400632852) (lf 1062965519932293132) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130803) (lf 936838893184614436) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 116559171977292) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578662) (lf 9150359766565317345310) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120960373571738) (lf 7231754255613330292744) (lf 120960373571738) (lf 120960373571738)) (node (lf 3375385) (lf 103365099356196) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 8707709976285125509168) (lf 13221568645)) (node (lf 774711505958748292) (lf 8855256889685120040976) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13490512007) (lf 9150485875051465343020) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 91268860657676) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 15944059559947) (lf 900827138058944536) (lf 15944059559947) (lf 15944059559947)) (node (lf 24741897609229) (lf 9150359763266782461976) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523156041) (lf 1008916274136842312) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946257) (lf 7231970431693979353102) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 97316510998665) (lf 878301994438541356) (lf 97316510998665) (lf 97316510998665)) (node (lf 401425) (lf 100060658843676) (lf 401425) (lf 401425)) (node (lf 2023641) (lf 116011094507580) (lf 2023641) (lf 2023641)) (node (lf 136905708437736) (lf 1062942981286101034) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 119307280490633) (lf 1080980469741125716) (lf 119307280490633) (lf 119307280490633)) (node (lf 105016045559987) (lf 8265042151815214858270) (lf 105016045559987) (lf 105016045559987)) (node (lf 123709890961569) (lf 936836692550746120) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522847) (lf 6494019617145101828134) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 129754318340146) (lf 11208417415)) (node (lf 1035927981061849222) (lf 1008885487811264528) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906181) (lf 7379535399074901999670) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 8560081960708442816524) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 94567664820362) (lf 100066497314844) (lf 94567664820362) (lf 94567664820362)) (node (lf 103915728511147) (lf 8265042148516679974936) (lf 103915728511147) (lf 103915728511147)) (node (lf 62128917192777) (lf 1117005965339246668) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 90169885884436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013707411) (lf 900827140072210486) (lf 12013707411) (lf 12013707411)) (node (lf 131953274978448) (lf 1008916274136809500) (lf 131953274978448) (lf 131953274978448)) (node (lf 6510288921) (lf 14161362986) (lf 6510288921) (lf 6510288921)) (node (lf 2015470) (lf 13154648132) (lf 2015470) (lf 2015470))) (node (node (lf 12550660251) (lf 8264825971336519286800) (lf 12550660251) (lf 12550660251)) (node (lf 4094124061) (lf 9150666011339979096094) (lf 4094124061) (lf 4094124061)) (node (lf 1892547) (lf 8560054936911655288840) (lf 1892547) (lf 1892547)) (node (lf 3506485) (lf 7010609516003201613862) (lf 3506485) (lf 3506485)))) (node (node (node (lf 110510650499207) (lf 3416479) (lf 134154378182736) (lf 110510650499207)) (node (lf 97318121824393) (lf 837753097467166744) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772246155) (lf 7822347328837284118582) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 8781496932788888633356) (lf 15772246187) (lf 15772246187))) (node (node (lf 711647915559436422) (lf 136350381572124) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130304812884133) (lf 9150593950447406153752) (lf 130304812884133) (lf 130304812884133)) (node (lf 1008921229322158224) (lf 9150666047623862812768) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577880243) (lf 103364025614356) (lf 16577880243) (lf 16577880243))) (node (node (lf 954846693886673028) (lf 954865386523361338) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4094058533) (lf 1117015860944044060) (lf 4094058533) (lf 4094058533)) (node (lf 761931) (lf 16376291444) (lf 761931) (lf 761931)) (node (lf 3178761) (lf 8560036937906308562980) (lf 3178761) (lf 3178761))) (node (node (lf 105014166282395) (lf 6715326490739862650896) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228309023) (lf 8264979106917989695528) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 7674692286165279014920) (lf 7315693605) (lf 7315693605)) (node (lf 3522881) (lf 103365502009386) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 134151828045866) (lf 77978150488493595035746308)) (node (lf 105014032031887) (lf 7822131135164449013776) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015844192414) (lf 7822347321140702724136) (lf 105015844192414) (lf 105015844192414)) (node (lf 16443580645) (lf 720654015100207116) (lf 16443580645) (lf 16443580645))) (node (node (lf 92918464454789) (lf 711647908310794256) (lf 8560145037491505184828) (lf 92918464454789)) (node (lf 128104447385737) (lf 1008889885857382424) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 8855392018564662329398) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429734148749317144620) (lf 81373390077966) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 927828394254614662) (lf 819744752982736926) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8707655931444491223180) (lf 900806791724777500) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 696403) (lf 1071972718918615048) (lf 696403) (lf 696403)) (node (lf 8121131093) (lf 129752305074196) (lf 8121131093) (lf 8121131093))) (node (node (lf 2080579607) (lf 1008913531397734458) (lf 2080579607) (lf 2080579607)) (node (lf 7852154901) (lf 8264898036627138740254) (lf 7852154901) (lf 7852154901)) (node (lf 679963) (lf 950373883738456132) (lf 679963) (lf 679963)) (node (lf 3244301) (lf 8560054952304818077732) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3457359) (lf 103365904662576) (lf 1089541)) (node (lf 319523) (lf 7600833256674315042832) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 837764093791649836) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 1044923083876270092) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 1116982327450206224) (lf 9597722763) (lf 9597722763)) (node (lf 837764100167843978) (lf 8264898033328603856920) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 131405666967751) (lf 8265069188806141919290) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927759) (lf 96766553096206) (lf 7449927759) (lf 7449927759))) (node (node (lf 79724190736521) (lf 1080971123556745246) (lf 79724190736521) (lf 79724190736521)) (node (lf 7449436175) (lf 819749693805658140) (lf 7449436175) (lf 7449436175)) (node (lf 9003002018649834406036) (lf 950362884998135822) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880247) (lf 11141382182) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253401) (lf 136350381572172) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 7822239229252087496734) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820749) (lf 6936615357632695353352) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 129753378816036) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 8707746005082144538672) (lf 13221666949)) (node (lf 1368103) (lf 8264979093723850162192) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 1116987273641558060) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915977) (lf 7231889365801174908940) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42334217707533) (lf 1008895936929988632) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538393350181) (lf 9150404799263056248856) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843434569) (lf 8855365006862502707272) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211025) (lf 7674728318260832927758) (lf 7584211025) (lf 7584211025))) (node (node (lf 97317584773257) (lf 94568939356204) (lf 97317584773257) (lf 97317584773257)) (node (lf 62125695672337) (lf 1116992771199516700) (lf 62125695672337) (lf 62125695672337)) (node (lf 2023623) (lf 130856044986478) (lf 2023623) (lf 2023623)) (node (lf 8255266875) (lf 855780696961564720) (lf 8255266875) (lf 8255266875))) (node (node (lf 972861642219094152) (lf 1080987068958376032) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 103916399583387) (lf 1008893184392658974) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709823778976) (lf 6936714436824497684488) (lf 123709823778976) (lf 123709823778976)) (node (lf 3162407) (lf 6936768496512700645414) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271621) (lf 3309933) (lf 107764756545596) (lf 13745036271621)) (node (lf 26940786663433) (lf 8855364976076177129488) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769540) (lf 8855274924974350483510) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150634525732254580904) (lf 104463000387596) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2080514063) (lf 109964249595932) (lf 2080514063) (lf 2080514063)) (node (lf 130303739125925) (lf 1008889885857775640) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573321) (lf 1117015860944044108) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507191877809) (lf 6494019607249497178132) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46730922074131) (lf 1008906383028650038) (lf 46730922074131) (lf 46730922074131)) (node (lf 7717969971) (lf 123151745384476) (lf 7717969971) (lf 7717969971)) (node (lf 14564368585) (lf 1062965522348212272) (lf 14564368585) (lf 14564368585)) (node (lf 8121098337) (lf 16375873652) (lf 8121098337) (lf 8121098337))) (node (node (lf 10478164980977407000588) (lf 774698303697944592) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685107373) (lf 7600833269868454576168) (lf 12685107373) (lf 12685107373)) (node (lf 1990851) (lf 8560081958509419560968) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 8781496947082539794470) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 8560136020396645777450) (lf 1335429)) (node (lf 855771900802187406) (lf 6346436645261274316816) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 175926021685296) (lf 8855392010868080934952) (lf 175926021685296) (lf 175926021685296)) (node (lf 15906676933) (lf 7674485122781442850828) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187435657) (lf 756694357259911184) (lf 8560172059089269456956) (lf 110511187435657)) (node (lf 8560081976655523119240) (lf 6862900447727854010392) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827885064449117683724) (lf 9150666024534118629430) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429734148748914294828) (lf 10738581518) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 44531361898509) (lf 900827138461597726) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288686631) (lf 1008893184392282140) (lf 3288686631) (lf 3288686631)) (node (lf 1728707) (lf 950356287794053132) (lf 1728707) (lf 1728707)) (node (lf 16712114389) (lf 7674728321559367811092) (lf 16712114389) (lf 16712114389))) (node (node (lf 2080563207) (lf 109964249628744) (lf 2080563207) (lf 2080563207)) (node (lf 7852040213) (lf 6862963501421172195358) (lf 7852040213) (lf 7852040213)) (node (lf 104576584825608356753915930) (lf 1099008065611399276) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3375377) (lf 6936768495413189017636) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 127555160834096) (lf 2483134469)) (node (lf 1400995) (lf 9150359758868735950864) (lf 1400995) (lf 1400995)) (node (lf 1026930679425286276) (lf 8855274919476792344620) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 90169349013516) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403045515) (lf 878288798956634136) (lf 10403045515) (lf 10403045515)) (node (lf 1053944578863022218) (lf 6862963498122637312024) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532684431) (lf 8855392020763685584954) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 97866064740366) (lf 16175194319) (lf 16175194319))) (node (node (lf 88520417992841) (lf 878296496611885096) (lf 88520417992841) (lf 88520417992841)) (node (lf 7449600015) (lf 927836086473162780) (lf 7449600015) (lf 7449600015)) (node (lf 729111) (lf 950362885400789012) (lf 729111) (lf 729111)) (node (lf 2039929) (lf 936839992696242214) (lf 2039929) (lf 2039929))) (node (node (lf 1261056275853262856) (lf 1008919579315667022) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1107989974220161174) (lf 7379535385880762466334) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843421) (lf 8559955857719852957704) (lf 1843421) (lf 1843421)) (node (lf 3490077) (lf 7231970443788607258660) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 8781695110963702595632) (lf 9597689991)) (node (lf 6912663591) (lf 7600959357463881646096) (lf 6912663591) (lf 6912663591)) (node (lf 99135754527527676485877768) (lf 9150512896649229615148) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388489) (lf 8781415867995595816972) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 81000834017453136398098442) (lf 1116999920173121560) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59927477755949) (lf 7822257240352062128152) (lf 59927477755949) (lf 59927477755949)) (node (lf 62127843434513) (lf 9150539933640156676168) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194641) (lf 765699907515662356) (lf 7584194641) (lf 7584194641))) (node (node (lf 6493974569610265067656) (lf 1008900885470511148) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 97318390276241) (lf 954865381221548060) (lf 97318390276241) (lf 97318390276241)) (node (lf 1777753) (lf 950362886474530852) (lf 1777753) (lf 1777753)) (node (lf 15906611389) (lf 1062946279820984368) (lf 15906611389) (lf 15906611389))) (node (node (lf 2080612379) (lf 1117024662070427760) (lf 2080612379) (lf 2080612379)) (node (lf 855787295844155546) (lf 8855364983772758523934) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1892581) (lf 6936723444023752441864) (lf 1892581) (lf 1892581)) (node (lf 3424553) (lf 103365233573926) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 130854501072956) (lf 40134926082057)) (node (lf 57727649128485) (lf 9150539902853831098384) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443769480) (lf 8265042165009354391606) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 129751768203276) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301854223) (lf 113262784528412) (lf 5301854223) (lf 5301854223)) (node (lf 103915728511141) (lf 8265069170114444247064) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085573265) (lf 9150539936938691559502) (lf 123709085573265) (lf 123709085573265)) (node (lf 132506789224625) (lf 6936768486617095995412) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5704458261) (lf 1080963973643788342) (lf 5704458261) (lf 5704458261)) (node (lf 133602945163411) (lf 1008919572671741980) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711950553) (lf 1062965522482430002) (lf 16711950553) (lf 16711950553)) (node (lf 3162371) (lf 1062952876890751036) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 79169937702928) (lf 1302559) (lf 1302559)) (node (lf 516155) (lf 9150359772062875484200) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 107761266884616) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 6936768498711723900970) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 7674728333653995716650) (lf 1335431)) (node (lf 123705863954585) (lf 7600815242275805528080) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630403) (lf 7379517379178834346028) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 738678309214519308) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379382255801213173892) (lf 107212048007184) (lf 8707800054874742849596) (lf 7379382255801213173892)) (node (lf 1400875) (lf 7822131139562495524888) (lf 1400875) (lf 1400875)) (node (lf 61028331806735) (lf 8855337977568157040698) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175177957) (lf 936836692953399310) (lf 16175177957) (lf 16175177957))) (node (node (lf 26939175837705) (lf 927848736225869854) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288653839) (lf 837761893560287260) (lf 3288653839) (lf 3288653839)) (node (lf 64327135043605) (lf 950362884863918092) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147507) (lf 801730904363253796) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268893319) (lf 1080973874818842696) (lf 10268893319) (lf 10268893319)) (node (lf 1387172460931350548) (lf 7822194193255813709854) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 1728715) (lf 6493884492663606050824) (lf 1728715) (lf 1728715)) (node (lf 3490065) (lf 97867541135396) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 7231970450385677025328) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 7600878292670588829712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302198343) (lf 7822320301741961707564) (lf 5302198343) (lf 5302198343)) (node (lf 62129453998121) (lf 8707601870102859120652) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624500363) (lf 878301993096364056) (lf 13624500363) (lf 13624500363)) (node (lf 26941055131661) (lf 7822194189957278826520) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071971074416623758) (lf 9150666026733141884986) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1974385) (lf 127552879132686) (lf 1974385) (lf 1974385))) (node (node (lf 114909770817679) (lf 1116985077504344104) (lf 114909770817679) (lf 114909770817679)) (node (lf 401453) (lf 1116987273641295900) (lf 401453) (lf 401453)) (node (lf 103367511432038938879508502) (lf 116009618112550) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905775554793) (lf 855777398426681386) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88520954929289) (lf 1117005970372755534) (lf 88520954929289) (lf 88520954929289)) (node (lf 94902964506261946789871642) (lf 8855274911780210950174) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778271) (lf 792721504474628104) (lf 778271) (lf 778271)) (node (lf 3440927) (lf 8781496945983028166692) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3309923) (lf 107764085456946) (lf 10134610055)) (node (lf 1035927981128999074) (lf 9150485859658302554128) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128106595147913) (lf 8855446056262632734764) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 7010555458514021908492) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 774698310208405636) (lf 107213658325020) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403915789) (lf 900803493458673688) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192781) (lf 954876376337989708) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584161841) (lf 846764700808478740) (lf 7584161841) (lf 7584161841))) (node (node (lf 82814444134824463330082835) (lf 1116987276527599660) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318323159184) (lf 109956263641116) (lf 97318323159184) (lf 97318323159184)) (node (lf 5973385241) (lf 14161330214) (lf 5973385241) (lf 5973385241)) (node (lf 15839494332) (lf 855781796473192498) (lf 15839494332) (lf 15839494332))) (node (node (lf 3959676955) (lf 6862873421732043227152) (lf 3959676955) (lf 3959676955)) (node (lf 499771) (lf 9150539910550412492830) (lf 499771) (lf 499771)) (node (lf 1876131) (lf 6936741458422261956616) (lf 1876131) (lf 1876131)) (node (lf 3375413) (lf 129753513033766) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760605869319544422404) (lf 3449251) (lf 134153170223166) (lf 79791760605869319544422404)) (node (lf 97318121824421) (lf 711652306021744664) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302214667) (lf 1008906378532192310) (lf 5302214667) (lf 5302214667)) (node (lf 15906726059) (lf 7674692288364302270476) (lf 15906726059) (lf 15906726059))) (node (node (lf 87420906365063) (lf 123158389325852) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304812916909) (lf 8855392002071987912728) (lf 130304812916909) (lf 130304812916909)) (node (lf 132505178546321) (lf 8855446078252865290324) (lf 132505178546321) (lf 132505178546321)) (node (lf 1085498367650955440) (lf 97866467393556) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 83572884127876) (lf 900827140340645946) (lf 83572884127876) (lf 83572884127876)) (node (lf 1089971177395601554) (lf 1080980466318344220) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711884953) (lf 14161674320) (lf 16711884953) (lf 16711884953)) (node (lf 3350935) (lf 6494001601647080685604) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777367054) (lf 1080943082922541072) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 516127) (lf 7379535391378320605224) (lf 516127) (lf 516127)) (node (lf 7047258149) (lf 134149546344456) (lf 7047258149) (lf 7047258149)) (node (lf 3440961) (lf 8707655929791062081578) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597579) (lf 3539277) (lf 8707800044979138199594) (lf 1597579)) (node (lf 123156108132504) (lf 6715389541134645952528) (lf 123156108132504) (lf 123156108132504)) (node (lf 46734412128261) (lf 8264961094718503436332) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577798375) (lf 10738565132) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379454317793767399556) (lf 1008895936393117712) (lf 8781713131959281877052) (lf 7379454317793767399556)) (node (lf 90068884532266470469812234) (lf 6346436649659320827928) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929432590) (lf 1008908577555447866) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080994218402152620) (lf 91268994875406) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10035389073414974177288) (lf 1008895937332641822) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 2886000655) (lf 954855485616750620) (lf 2886000655) (lf 2886000655)) (node (lf 102762974726246480931749908) (lf 1098994316951322636) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2040055) (lf 1044925284241702948) (lf 2040055) (lf 2040055))) (node (node (lf 10671546503) (lf 116561319460940) (lf 10671546503) (lf 10671546503)) (node (lf 11437512784544503578646) (lf 6863008537417445982238) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810525) (lf 7674476113383164837896) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 104464611000356) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3473751) (lf 8781496952580097933360) (lf 10000375941)) (node (lf 1026915284316102818) (lf 9150404794865009737744) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8486430125394151096454) (lf 927836086473424940) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751456828358694338600) (lf 6936723446222775697420) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 42332338626571) (lf 107212584878104) (lf 42332338626571) (lf 42332338626571)) (node (lf 59926403964965) (lf 819738700165857304) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412365) (lf 1080973869248512072) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946225) (lf 7674692289463813898254) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114908697043081) (lf 837764099630121004) (lf 114908697043081) (lf 114908697043081)) (node (lf 925745) (lf 927841584031383580) (lf 925745) (lf 925745)) (node (lf 1777815) (lf 116011228725310) (lf 1777815) (lf 1777815)) (node (lf 136905708437720) (lf 1098971778305130538) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 119307817394313) (lf 1080980471888609364) (lf 119307817394313) (lf 119307817394313)) (node (lf 105016045559979) (lf 8855337962174994251806) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709890896033) (lf 6125057697579801018376) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178789) (lf 93469628776486) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 130853829984306) (lf 13356032135)) (node (lf 1384489) (lf 1080943082922934288) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 837769591349788726) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 8707655913298387664908) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 94567463469188) (lf 107214597963804) (lf 94567463469188) (lf 94567463469188)) (node (lf 97318390292621) (lf 8855337958876459368472) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750363153) (lf 1008922871206674508) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107217) (lf 6936714443421567451156) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013723795) (lf 107214598144054) (lf 12013723795) (lf 12013723795)) (node (lf 1080961228892078224) (lf 1080973869248479260) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8120901705) (lf 14161412144) (lf 8120901705) (lf 8120901705)) (node (lf 2015422) (lf 13959954512) (lf 2015422) (lf 2015422))) (node (node (lf 12550627467) (lf 8855121781696298680336) (lf 12550627467) (lf 12550627467)) (node (lf 33539064438813) (lf 6715389554328785485864) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892515) (lf 96766150443016) (lf 1892515) (lf 1892515)) (node (lf 3522869) (lf 7231970444888118886438) (lf 3522869) (lf 3522869)))) (node (node (node (lf 92919001325703) (lf 3383707) (lf 129757942218856) (lf 92919001325703)) (node (lf 128104984289447) (lf 900803493189877784) (lf 128104984289447) (lf 128104984289447)) (node (lf 1053955576127045770) (lf 8265069186607118663734) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1071986469458493610) (lf 7674728317161321299980) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7600770206283894702214) (lf 136352529055772) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130303739076749) (lf 9150666008041444212760) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080978823360086160) (lf 116009215262728) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1108019665060905138) (lf 104463537258516) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 116558232961156) (lf 954870335869190202) (lf 116558232961156) (lf 116558232961156)) (node (lf 4094058517) (lf 1117024657037197340) (lf 4094058517) (lf 4094058517)) (node (lf 1007709) (lf 950367286131720252) (lf 1007709) (lf 1007709)) (node (lf 3211529) (lf 6494019616045590200356) (lf 3211529) (lf 3211529))) (node (node (lf 88521357582479) (lf 6862900443329807499280) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911309471) (lf 9150422822457658785832) (lf 105015911309471) (lf 105015911309471)) (node (lf 7852564549) (lf 8560136001704948105224) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 104465013653546) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1106053) (lf 3342661) (lf 7010609518202224869418) (lf 1106053)) (node (lf 105014031999119) (lf 8264852992934283558928) (lf 105014031999119) (lf 105014031999119)) (node (lf 516157) (lf 8855364989270316662824) (lf 516157) (lf 516157)) (node (lf 15638241477) (lf 6493893502061884063756) (lf 15638241477) (lf 15638241477))) (node (node (lf 110510650499205) (lf 734173610343907344) (lf 8707718990081450033212) (lf 110510650499205)) (node (lf 128104984289417) (lf 1080947480969052184) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551661581) (lf 9150539923744552026166) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 738678309348737038) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1187857) (lf 878301993499017246) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486540) (lf 86866519113756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 942163) (lf 950340894631034892) (lf 942163) (lf 942163)) (node (lf 16712114419) (lf 134150351650836) (lf 16712114419) (lf 16712114419))) (node (node (lf 1677910023) (lf 1080971125435793466) (lf 1677910023) (lf 1677910023)) (node (lf 4093943829) (lf 8855193846986918133790) (lf 4093943829) (lf 4093943829)) (node (lf 1007691) (lf 1062965523690389572) (lf 1007691) (lf 1007691)) (node (lf 3293453) (lf 8707628904894762926116) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3490127) (lf 104465416306736) (lf 872488965)) (node (lf 352291) (lf 7822194185559232315408) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 7600896322462261133356) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 1062937482385784844) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403029131) (lf 1116999919636250640) (lf 10403029131) (lf 10403029131)) (node (lf 1053944578930204834) (lf 8855193843688383250456) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912858267791) (lf 8855364999165921312826) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194347) (lf 6936768483318561112078) (lf 16175194347) (lf 16175194347))) (node (node (lf 88520417992845) (lf 1116982328389730334) (lf 88520417992845) (lf 88520417992845)) (node (lf 4228177935) (lf 837764092583575580) (lf 4228177935) (lf 4228177935)) (node (lf 9003002017000365523092) (lf 950373880114577422) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023655) (lf 846768000148668454) (lf 2023655) (lf 2023655))) (node (node (lf 1261021641035644936) (lf 136352529055820) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 135802505322663) (lf 8264961087021922041886) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241820701) (lf 7674485120582419595272) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 130852890460196) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 8560226095687728234544) (lf 13221798021)) (node (lf 3691323431) (lf 8855274904083629555728) (lf 3691323431) (lf 3691323431)) (node (lf 57729796874249) (lf 7822347323339725979692) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915945) (lf 7674611223571009454092) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 42334217805837) (lf 1008913529116033048) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 7379535382582227583000) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523123217) (lf 9150512912042392404040) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584210993) (lf 8560226076996030562318) (lf 7584210993) (lf 7584210993))) (node (node (lf 114909770817673) (lf 107213927055404) (lf 114909770817673) (lf 114909770817673)) (node (lf 3288670225) (lf 900822184887795740) (lf 3288670225) (lf 3288670225)) (node (lf 1630359) (lf 134154579869812) (lf 1630359) (lf 1630359)) (node (lf 16443613405) (lf 882802294725836848) (lf 16443613405) (lf 16443613405))) (node (node (lf 972865490711134344) (lf 1117015863829921888) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015911276715) (lf 1080950779504328734) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709555343520) (lf 8560027915313891016712) (lf 123709555343520) (lf 123709555343520)) (node (lf 3211559) (lf 7674638259462424887334) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541666230281) (lf 3342701) (lf 114361826410556) (lf 22541666230281)) (node (lf 57727649128487) (lf 9150512881256066826256) (lf 57727649128487) (lf 57727649128487)) (node (lf 7969930299079227113608) (lf 9150422830154240180278) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579047833768) (lf 107761535320076) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 43432789811215) (lf 10939367452) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915460059277) (lf 1080947480969445400) (lf 103915460059277) (lf 103915460059277)) (node (lf 132505178595529) (lf 1117024657037197388) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057856721) (lf 93468420816916) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5704425491) (lf 1008913531129298998) (lf 5704425491) (lf 5704425491)) (node (lf 63225610002451) (lf 131948912148508) (lf 63225610002451) (lf 63225610002451)) (node (lf 16711885013) (lf 11946057778) (lf 16711885013) (lf 16711885013)) (node (lf 991345) (lf 882808891795603516) (lf 991345) (lf 991345))) (node (node (lf 10478164998020038606868) (lf 819734300642738192) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685099180) (lf 7822194198753371848744) (lf 12685099180) (lf 12685099180)) (node (lf 1990819) (lf 8707655911099364409352) (lf 1990819) (lf 1990819)) (node (lf 3522871) (lf 9002857875967457067046) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 8707709972986590625834) (lf 1597573)) (node (lf 855771900802154638) (lf 6715371526736136437776) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 565315) (lf 8855446054063609479208) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 720657313635139596) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261177481) (lf 878301992559493136) (lf 8707746011679214305340) (lf 110512261177481)) (node (lf 1044928033423917192) (lf 7379409281792660979736) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947084) (lf 900822185156345914) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177963) (lf 846764700405825550) (lf 16175177963) (lf 16175177963))) (node (node (lf 26939175854089) (lf 89620801486878) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228259883) (lf 1080950779503951900) (lf 4228259883) (lf 4228259883)) (node (lf 1990867) (lf 950357387305697292) (lf 1990867) (lf 1990867)) (node (lf 16443547861) (lf 747687708834709540) (lf 16443547861) (lf 16443547861))) (node (node (lf 3691241495) (lf 927851487487967304) (lf 3691241495) (lf 3691241495)) (node (lf 1387141673934684180) (lf 7379472335485979164702) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 1810643) (lf 5239505895649074839560) (lf 1810643) (lf 1810643)) (node (lf 3408145) (lf 7674638258362913259556) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 129754184122416) (lf 4630618117)) (node (lf 1466531) (lf 6863008529720864587792) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 9150422824656682041388) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 6936714439023520940044) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 878294296514854936) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 7379472332187444281368) (lf 1417261) (lf 1417261)) (node (lf 1071971074416656582) (lf 9150539925943575281722) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040943823) (lf 7010564466812788293646) (lf 16040943823) (lf 16040943823))) (node (node (lf 97316511015049) (lf 1008898686447255592) (lf 97316511015049) (lf 97316511015049)) (node (lf 11142328850567661961230) (lf 954857684640038940) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 974919) (lf 950367283447365652) (lf 974919) (lf 974919)) (node (lf 8121147509) (lf 792727003643379754) (lf 8121147509) (lf 8121147509))) (node (node (lf 1261056275853246472) (lf 1080977173353726030) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1107986125593821334) (lf 837756397210255390) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810645) (lf 738678308946083848) (lf 1810645) (lf 1810645)) (node (lf 3522845) (lf 7674692301558441803812) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 8781713125362212110384) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 7822320286348798918672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147973) (lf 8265096202707324796972) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388457) (lf 6567833600744187363340) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 81000834017453136398098436) (lf 89620801110044) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59926672416781) (lf 8264979098121896673304) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750395977) (lf 8855446071655795523656) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584194609) (lf 792721505279934484) (lf 7584194609) (lf 7584194609))) (node (node (lf 7674638247921714299016) (lf 1008913530458210348) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 132503030833321) (lf 1008908577555300380) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510288981) (lf 950373881590972452) (lf 6510288981) (lf 6510288981)) (node (lf 16376496348) (lf 1098975076840013872) (lf 16376496348) (lf 16376496348))) (node (node (lf 1946378259) (lf 684626310076760080) (lf 1946378259) (lf 1946378259)) (node (lf 846779546229620890) (lf 9150512888952648220702) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1925349) (lf 8560036922513145774088) (lf 1925349) (lf 1925349)) (node (lf 3162411) (lf 104464745218086) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79790579942186610048679940) (lf 3375481) (lf 134153036005436) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 8855446040869469945872) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443753096) (lf 8855337975369133785142) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742763) (lf 134149814779916) (lf 7315742763) (lf 7315742763))) (node (node (lf 81605370651179753903570950) (lf 116559171977244) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318390243469) (lf 8855364980474223640600) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178595473) (lf 8855446074954330406990) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367919587536) (lf 7231916391796985692180) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5704491029) (lf 1080971125167358006) (lf 5704491029) (lf 5704491029)) (node (lf 133603213598867) (lf 1080977167783411740) (lf 133603213598867) (lf 133603213598867)) (node (lf 15101272217) (lf 14161510460) (lf 15101272217) (lf 15101272217)) (node (lf 3195139) (lf 1071960076145508412) (lf 3195139) (lf 3195139))) (node (node (lf 10551960965571011592206) (lf 927820693310242832) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228341791) (lf 8264961092519480180776) (lf 4228341791) (lf 4228341791)) (node (lf 7315726437) (lf 114358336749576) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 7231916403891613597738) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 8560172049193664806954) (lf 1597575)) (node (lf 123705863954577) (lf 8264898028930557345808) (lf 123705863954577) (lf 123705863954577)) (node (lf 1663171) (lf 819749695282135084) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 747685508469276684) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454313395251101828) (lf 927848735286345744) (lf 8781587031169715273788) (lf 7379454313395251101828)) (node (lf 3959791659) (lf 8264852997332330070040) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644900102929465414) (lf 9150485882748046737466) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057823917) (lf 1071944681774759950) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44531361882121) (lf 954852741804097566) (lf 44531361882121) (lf 44531361882121)) (node (lf 7449485351) (lf 900812289282998300) (lf 7449485351) (lf 7449485351)) (node (lf 102762974726248130400632900) (lf 950367282910494732) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147447) (lf 11007164452) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282175639) (lf 1117002671837872200) (lf 12282175639) (lf 12282175639)) (node (lf 1499191) (lf 8264916051025648255006) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 76974940848136) (lf 1728667) (lf 1728667)) (node (lf 3522833) (lf 6936777502612443775012) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 7674692308155511570480) (lf 10000343173)) (node (lf 95119098552453) (lf 7822239221555506102288) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217785703672605851654) (lf 8265042159511796252716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500509225) (lf 8781388846397831544844) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7453250302387237781643) (lf 837759151089598488) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416811) (lf 8264916047727113371672) (lf 59926672416811) (lf 59926672416811)) (node (lf 1071970524325265550) (lf 927851479636213832) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129856946281) (lf 130851414065166) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114910844559503) (lf 1116999921246863400) (lf 114910844559503) (lf 114910844559503)) (node (lf 401449) (lf 837769590141796380) (lf 401449) (lf 401449)) (node (lf 1777875) (lf 93469226459178) (lf 1777875) (lf 1777875)) (node (lf 136905641238745) (lf 882798996190953514) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88520954912905) (lf 1008922875703066708) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550665770) (lf 9150422816960100646942) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843297) (lf 10738532360) (lf 1843297) (lf 1843297)) (node (lf 3473695) (lf 9002857874867945439268) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 114361155321906) (lf 11208351879)) (node (lf 1035920284480454790) (lf 927820693310636048) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035269) (lf 9150593961442522431532) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 7231916387398939181068) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 79174300680324) (lf 94568939094044) (lf 79174300680324) (lf 79174300680324)) (node (lf 59927477723149) (lf 7600959361861928157208) (lf 59927477723149) (lf 59927477723149)) (node (lf 53331750395921) (lf 1008919572671742028) (lf 53331750395921) (lf 53331750395921)) (node (lf 7583965233) (lf 882793497827508244) (lf 7583965233) (lf 7583965233))) (node (node (lf 10134659219) (lf 1116999921515298860) (lf 10134659219) (lf 10134659219)) (node (lf 131953275011240) (lf 927851479636181020) (lf 131953275011240) (lf 131953275011240)) (node (lf 6510288969) (lf 950362886608748582) (lf 6510288969) (lf 6510288969)) (node (lf 134156258083004) (lf 12617777212) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 10671579283) (lf 684626313297985552) (lf 10671579283) (lf 10671579283)) (node (lf 4094124077) (lf 8855446048566051340318) (lf 4094124077) (lf 4094124077)) (node (lf 1925351) (lf 7231889363602151653384) (lf 1925351) (lf 1925351)) (node (lf 3391797) (lf 130853024677926) (lf 3391797) (lf 3391797)))) (node (node (node (lf 84122371432583) (lf 3187075) (lf 114362363281476) (lf 84122371432583)) (node (lf 92919941079177) (lf 774702701744455704) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772278987) (lf 1080963973643862070) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 8560136003903971360780) (lf 16040943819) (lf 16040943819))) (node (node (lf 113809185431687) (lf 131952334995484) (lf 113809185431687) (lf 113809185431687)) (node (lf 130304007577741) (lf 9150539907251877609496) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353681) (lf 9150593983432754987092) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085497268139327664) (lf 6936777493816350752788) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 954846693886673028) (lf 107214866579514) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1089973376418857106) (lf 1117009263874179100) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9150593986187708924056) (lf 15570985064) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3514795) (lf 91270471270436) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572064459407374) (lf 1116971880478375952) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576148511) (lf 837761894768394280) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852630117) (lf 7010609499510527197192) (lf 7852630117) (lf 7852630117)) (node (lf 3473729) (lf 8781442906086034505770) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335443) (lf 3359055) (lf 97868346441776) (lf 1335443)) (node (lf 123156108132496) (lf 6862963493724590800912) (lf 123156108132496) (lf 123156108132496)) (node (lf 97926681079912863791333380) (lf 8855256905078282829868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 846764700271607820) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 1008913528579162128) (lf 8781587032269226901566) (lf 1006739467)) (node (lf 102815948431499) (lf 7379454317788934766616) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644899552838074382) (lf 1080966172667117626) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 6936723447322287325198) (lf 1957999) (lf 1957999))) (node (node (lf 10035389090457605750796) (lf 1008893184392585246) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7449436199) (lf 1008898681950502940) (lf 7449436199) (lf 7449436199)) (node (lf 134704470204565) (lf 792711605313208334) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130791) (lf 1062939682751217700) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282224791) (lf 123158389325900) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503480342) (lf 7379517371482252951582) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510321749) (lf 720654014831771656) (lf 6510321749) (lf 6510321749)) (node (lf 3424537) (lf 107763145932836) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3539287) (lf 9002857881465015205936) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 7379535378184181071888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 954857684640301100) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 6494019602851450667020) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 15944059559941) (lf 927848735823216664) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538124898317) (lf 7822239225953552613400) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843434573) (lf 1117002666804346952) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211049) (lf 8560136005003482988558) (lf 7584211049) (lf 7584211049))) (node (node (lf 97317584773261) (lf 878304193461829676) (lf 97317584773261) (lf 97317584773261)) (node (lf 7583703057) (lf 954863182198259740) (lf 7583703057) (lf 7583703057)) (node (lf 1728711) (lf 116011631378500) (lf 1728711) (lf 1728711)) (node (lf 1121531563521933528) (lf 801737501433020464) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 720660063086346376) (lf 1117009266760155220) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105016045559963) (lf 9150485867354883948574) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709823844560) (lf 6272631650169745866760) (lf 123709823844560) (lf 123709823844560)) (node (lf 3227941) (lf 6936741474914936373286) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7305658333200028598407) (lf 3178861) (lf 134152364916786) (lf 7305658333200028598407)) (node (lf 26940786663461) (lf 1116971880478769168) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668971721) (lf 7600896327959819272246) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150666052579048063176) (lf 9002803818478277361676) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 94567664820356) (lf 102265520603164) (lf 94567664820356) (lf 94567664820356)) (node (lf 130304007577771) (lf 9150485864056349065240) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843385361) (lf 1080980466318344268) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107185) (lf 9002749779680795328532) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013756563) (lf 927848737836482614) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 1117002666804314140) (lf 1466419) (lf 1466419)) (node (lf 5973286937) (lf 950362887279837232) (lf 5973286937) (lf 5973286937)) (node (lf 1949886) (lf 15570567272) (lf 1949886) (lf 1949886))) (node (node (lf 837756402512576650) (lf 9150269686876188377104) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 499757) (lf 6862963506918730334248) (lf 499757) (lf 499757)) (node (lf 1990891) (lf 6936768480020026228744) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 7674692302657953431590) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110511187370119) (lf 878285499884830736) (lf 134156257230956) (lf 110511187370119)) (node (lf 128104447402121) (lf 83567984214040) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710789) (lf 8855364996966898057270) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 8560226075896518934540) (lf 1941613) (lf 1941613))) (node (node (lf 927820697673220230) (lf 878294296917508126) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 130304812884109) (lf 756691601501437980) (lf 130304812884109) (lf 130304812884109)) (node (lf 1080987069898670224) (lf 950356287525617672) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007157) (lf 107762072190996) (lf 2007157) (lf 2007157))) (node (node (lf 116558434312324) (lf 1008908577555300387) (lf 116558434312324) (lf 116558434312324)) (node (lf 7852236851) (lf 6346436652957855711262) (lf 7852236851) (lf 7852236851)) (node (lf 761883) (lf 1044951124644003900) (lf 761883) (lf 761883)) (node (lf 3227913) (lf 93469494558756) (lf 3227913) (lf 3227913))) (node (node (lf 105014166282391) (lf 7379409277394614468624) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819325111) (lf 8855337967672552390696) (lf 12819325111) (lf 12819325111)) (node (lf 7852564517) (lf 8707709954294892953608) (lf 7852564517) (lf 7852564517)) (node (lf 3178821) (lf 107763548586026) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 1138821) (lf 3293511) (lf 7231970447087142141994) (lf 1138821)) (node (lf 720663361889681550) (lf 8855148803294062952464) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 516145) (lf 9150512894450206359592) (lf 516145) (lf 516145)) (node (lf 15638241445) (lf 78074720927756) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001325701) (lf 711647910458277904) (lf 8781505966376422457404) (lf 92919001325701)) (node (lf 792726454291169416) (lf 1116976278524887064) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100344827939109294114947140) (lf 8855446061760190873654) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429734148749316948012) (lf 747685508603494414) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 9346855575561) (lf 878304192522305566) (lf 9346855575561) (lf 9346855575561)) (node (lf 8707709974640019669132) (lf 927828389891653660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 679955) (lf 116009215295500) (lf 679955) (lf 679955)) (node (lf 16443662549) (lf 9002857866071852417044) (lf 16443662549) (lf 16443662549))) (node (node (lf 3691192343) (lf 1116994973108994106) (lf 3691192343) (lf 3691192343)) (node (lf 7852236837) (lf 9150341752166807830558) (lf 7852236837) (lf 7852236837)) (node (lf 614427) (lf 1098994320709419076) (lf 614427) (lf 614427)) (node (lf 3326221) (lf 8781415881189735350308) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483101701) (lf 3539279) (lf 107763951239216) (lf 2483101701)) (node (lf 1351843) (lf 8264916043329066860560) (lf 1351843) (lf 1351843)) (node (lf 1026937276696404162) (lf 7822257251347178405932) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577781927) (lf 6272631652368769122316) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 89620398440472) (lf 11476770955) (lf 11476770955)) (node (lf 1053936882281627786) (lf 9150341748868272947224) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405666967695) (lf 9150512904345811009594) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192090831) (lf 7010555459613533536270) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 97316511015053) (lf 1116999920575774750) (lf 97316511015053) (lf 97316511015053)) (node (lf 7449600039) (lf 900814488306286620) (lf 7449600039) (lf 7449600039)) (node (lf 729159) (lf 116009215361044) (lf 729159) (lf 729159)) (node (lf 2023607) (lf 855775199403425830) (lf 2023607) (lf 2023607))) (node (node (lf 10330573011789929414664) (lf 954876381639639118) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 855784546461073558) (lf 8855256897381701435422) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6241755165) (lf 8559928836122088685576) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 134151425392676) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3440993) (lf 8781587024572645507120) (lf 1006706695)) (node (lf 30239321546759) (lf 9150422809263519252496) (lf 30239321546759) (lf 30239321546759)) (node (lf 99135754527527676485877828) (lf 8265069181109560524844) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108608430249) (lf 8560054939110678544396) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81000833945388945089052676) (lf 1080971123154092056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926672416805) (lf 837753098675372056) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192783) (lf 8265096218100487585864) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194665) (lf 8781587005880947834894) (lf 7584194665) (lf 7584194665))) (node (node (lf 114910844559497) (lf 954857689941966892) (lf 114910844559497) (lf 114910844559497)) (node (lf 7583703081) (lf 102259682131996) (lf 7583703081) (lf 7583703081)) (node (lf 2023575) (lf 950356289404665892) (lf 2023575) (lf 2023575)) (node (lf 16443613373) (lf 936845490254381104) (lf 16443613373) (lf 16443613373))) (node (node (lf 972865490711117960) (lf 1117015865977405536) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015911211163) (lf 1116979577060163614) (lf 105015911211163) (lf 105015911211163)) (node (lf 876645) (lf 6494001586253917896712) (lf 876645) (lf 876645)) (node (lf 3309863) (lf 8560081975002093977638) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40133852274697) (lf 3457393) (lf 127555966140476) (lf 40133852274697)) (node (lf 57727112241161) (lf 8265096187314162008080) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560226109437932765320) (lf 900819986133090358) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052578913616040) (lf 114358605185036) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5301739535) (lf 13086851100) (lf 5301739535) (lf 5301739535)) (node (lf 130304812884139) (lf 1116976278525280280) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912858284177) (lf 8265096221399022469198) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057856689) (lf 6936741465019331723284) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1946361877) (lf 1080963973643681827) (lf 1946361877) (lf 1946361877)) (node (lf 102816619585683) (lf 136347495530524) (lf 102816619585683) (lf 102816619585683)) (node (lf 14564368537) (lf 14161428530) (lf 14564368537) (lf 14564368537)) (node (lf 991329) (lf 936852087324147772) (lf 991329) (lf 991329))) (node (node (lf 10478164998020038606860) (lf 837748699420655632) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564735) (lf 8264916056523206393896) (lf 1564735) (lf 1564735)) (node (lf 1597603) (lf 97865662087176) (lf 1597603) (lf 1597603)) (node (lf 3359035) (lf 8560226090190170095654) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 8781496949281563050026) (lf 1138823)) (node (lf 855771350710796430) (lf 7379454313390888255504) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 581699) (lf 9150593959243499175976) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 6493920523659648335884) (lf 16443547845) (lf 16443547845))) (node (node (lf 110512261243017) (lf 878304191582781456) (lf 8781532987974186729532) (lf 110512261243017)) (node (lf 1044931881915957384) (lf 711652309108768792) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100344827939109294114897932) (lf 7822320309438543102010) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 855771899660582926) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361898505) (lf 107212987531294) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288686607) (lf 1116979577059786780) (lf 3288686607) (lf 3288686607)) (node (lf 1728659) (lf 14161117196) (lf 1728659) (lf 1728659)) (node (lf 1117027414004498644) (lf 765702107344224292) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10268893331) (lf 954873085252239432) (lf 10268893331) (lf 10268893331)) (node (lf 1387172460931465252) (lf 774706002426953758) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 1810635) (lf 720652915320127496) (lf 1810635) (lf 1810635)) (node (lf 3440913) (lf 8560081973902582349860) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 134152230699056) (lf 4630683653)) (node (lf 1351717) (lf 7379517363785671557136) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 900814488574951468) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642313) (lf 7674584201973245181964) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624270987) (lf 774708756306296856) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131685) (lf 774702703892070424) (lf 26941055131685) (lf 26941055131685)) (node (lf 936862535504150670) (lf 8855446063959214129210) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040911055) (lf 103363622961166) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697059465) (lf 1008913530189774888) (lf 114908697059465) (lf 114908697059465)) (node (lf 11142328850567661928462) (lf 1008900880973791260) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 581655) (lf 1062965520469164052) (lf 581655) (lf 581655)) (node (lf 8121131113) (lf 11409817642) (lf 8121131113) (lf 8121131113))) (node (node (lf 88520954929301) (lf 1117005965339246627) (lf 88520954929301) (lf 88520954929301)) (node (lf 1107989974220062870) (lf 7822257243650597011486) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 794719) (lf 747685508200841224) (lf 794719) (lf 794719)) (node (lf 3359007) (lf 8560136017098110894116) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 103366038880306) (lf 11208302727)) (node (lf 127005875314855) (lf 8265042144118633463824) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035271) (lf 8855392013067104190508) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899593) (lf 96766418878476) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 95117487743115) (lf 107212987154460) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538124849165) (lf 8855274908481676066840) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843418185) (lf 9150593976835685220424) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722499121) (lf 801728704534691860) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7674638256168252850316) (lf 1080958479508570156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132503030833297) (lf 1080966172666970140) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973385289) (lf 1062965521542905892) (lf 5973385289) (lf 5973385289)) (node (lf 16376496316) (lf 11946688562) (lf 16376496316) (lf 16376496316))) (node (node (lf 1946378251) (lf 6346364587667236257808) (lf 1946378251) (lf 1946378251)) (node (lf 855786745484361882) (lf 8265096195010743402526) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990885) (lf 6494019600652427411464) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 114360350015526) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79791760533807327459983364) (lf 3408249) (lf 114361960628286) (lf 79791760533807327459983364)) (node (lf 57727649128457) (lf 9150593946049359642640) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663051) (lf 9150485880549023481910) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 7010609501709550452748) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365067) (lf 116561319460892) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304007577765) (lf 9150512885654113337368) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353737) (lf 9150593980134220103758) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587504) (lf 8707655917696434176020) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 117108257235091) (lf 1116992774085738550) (lf 117108257235091) (lf 117108257235091)) (node (lf 837769598262853778) (lf 1117005965339246620) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711885001) (lf 14161526846) (lf 16711885001) (lf 16711885001)) (node (lf 3293443) (lf 1062963872007028816) (lf 3293443) (lf 3293443))) (node (node (lf 10551960982613777399830) (lf 954842291477118992) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516151) (lf 8855256902879259574312) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 127552476479496) (lf 7852597349) (lf 7852597349)) (node (lf 3375425) (lf 7674638261661448142890) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 8707746001783609655338) (lf 1204363)) (node (lf 123705863905425) (lf 8855193839290336739344) (lf 123705863905425) (lf 123705863905425)) (node (lf 1613893) (lf 7600878308063751618604) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 765699906978791436) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454317793297612932) (lf 954852740864573456) (lf 8707908141265799938108) (lf 7379454317793297612932)) (node (lf 3020251147) (lf 8855148807692109463576) (lf 3020251147) (lf 3020251147)) (node (lf 100948774286038799349235726) (lf 927843783054819386) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175177901) (lf 90169483231246) (lf 16175177901) (lf 16175177901))) (node (node (lf 44533509398541) (lf 954870333990141982) (lf 44533509398541) (lf 44533509398541)) (node (lf 7449485327) (lf 92364077334556) (lf 7449485327) (lf 7449485327)) (node (lf 102762089264516544363790356) (lf 950373879980359692) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986896951) (lf 846766900637040676) (lf 7986896951) (lf 7986896951))) (node (node (lf 10671546515) (lf 113262784528460) (lf 10671546515) (lf 10671546515)) (node (lf 11437260579116744491030) (lf 8855211861385427648542) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1663131) (lf 6936606350433440595976) (lf 1663131) (lf 1663131)) (node (lf 3358995) (lf 9002812838871671652388) (lf 3358995) (lf 3358995)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 8560136023695180660784) (lf 11074084997)) (node (lf 125905692598437) (lf 8264961079325340647440) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893181639) (lf 8855337969871575646252) (lf 13893181639) (lf 13893181639)) (node (lf 108807751488355205487820840) (lf 6494001588452941152268) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1155085) (lf 878304192119652376) (lf 1155085) (lf 1155085)) (node (lf 33538124898341) (lf 8855211858086892765208) (lf 33538124898341) (lf 33538124898341)) (node (lf 1712209) (lf 954873077803089992) (lf 1712209) (lf 1712209)) (node (lf 7584211053) (lf 7010609502809062080526) (lf 7584211053) (lf 7584211053))) (node (node (lf 88520417976457) (lf 819749701120606252) (lf 88520417976457) (lf 88520417976457)) (node (lf 3288670225) (lf 900819985864507420) (lf 3288670225) (lf 3288670225)) (node (lf 1777863) (lf 1728672) (lf 1777863) (lf 1777863)) (node (lf 1121531563521933528) (lf 936842191719497770) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 119307817394325) (lf 1008922877850550356) (lf 119307817394325) (lf 119307817394325)) (node (lf 94905178124558541550665754) (lf 7822320294045380313118) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12986944728738600517712) (lf 846764700003172360) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490079) (lf 8707800041680603316260) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 127555295051826) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 954842291477512208) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455598217) (lf 9150666019036560490540) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803241) (lf 7674638245168773726220) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 774698310208405636) (lf 107213926793244) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292645) (lf 7822320290746845429784) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843418129) (lf 1080977167783411788) (lf 62127843418129) (lf 62127843418129)) (node (lf 111225344864161882050265136) (lf 6567779561946705330196) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10403094675) (lf 878304194132918326) (lf 10403094675) (lf 10403094675)) (node (lf 131953275011216) (lf 954873077803057180) (lf 131953275011216) (lf 131953275011216)) (node (lf 8120967257) (lf 950373881725190182) (lf 8120967257) (lf 8120967257)) (node (lf 16577847487) (lf 12751994942) (lf 16577847487) (lf 16577847487))) (node (node (lf 10671579275) (lf 7822104113566684741648) (lf 10671579275) (lf 10671579275)) (node (lf 4094124061) (lf 9150593953745941037086) (lf 4094124061) (lf 4094124061)) (node (lf 1990887) (lf 7674611221371986198536) (lf 1990887) (lf 1990887)) (node (lf 3424565) (lf 134151559610406) (lf 3424565) (lf 3424565)))) (node (node (node (lf 92918464454791) (lf 3219847) (lf 129755526299716) (lf 92918464454791)) (node (lf 128104447402149) (lf 819738698689249304) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893197963) (lf 1116992771199696950) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 8707709956493916209164) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124972175) (lf 131954482479132) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915460010125) (lf 8855446045267516456984) (lf 103915460010125) (lf 103915460010125)) (node (lf 1080987069898670280) (lf 9150666041026793046100) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16443662515) (lf 9002812830075578630164) (lf 16443662515) (lf 16443662515))) (node (node (lf 116558434312338) (lf 927848738104918074) (lf 116558434312338) (lf 116558434312338)) (node (lf 8929061901273685835922) (lf 1080987063388209180) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 761939) (lf 15839420524) (lf 761939) (lf 761939)) (node (lf 3547567) (lf 6936723459416915230756) (lf 3547567) (lf 3547567))) (node (node (lf 88521357615247) (lf 6346391609265000529936) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228341791) (lf 7600896320263237877800) (lf 4228341791) (lf 4228341791)) (node (lf 7315693637) (lf 7231970428395444469768) (lf 7315693637) (lf 7315693637)) (node (lf 3506497) (lf 97867943788586) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597587) (lf 3408207) (lf 8707664940288851722288) (lf 1597587)) (node (lf 123156108083344) (lf 7379472327789397770256) (lf 123156108083344) (lf 123156108083344)) (node (lf 97926681115941660810297348) (lf 9150404810258172526636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 882793497290637324) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885787659) (lf 1080953530431176720) (lf 8707800059272789360708) (lf 2885787659)) (node (lf 129205167038635) (lf 756688305382555672) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405666967755) (lf 1116994970222952506) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211023) (lf 93468018163726) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035389090457605750792) (lf 1008913529518686238) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4228210703) (lf 1080956277062172700) (lf 4228210703) (lf 4228210703)) (node (lf 9003002018649834406084) (lf 950356287928270862) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130743) (lf 792724804620124198) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159239) (lf 131952334995532) (lf 12282159239) (lf 12282159239)) (node (lf 105015642841255) (lf 819741998700740638) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321741) (lf 6124958618387998687240) (lf 6510321741) (lf 6510321741)) (node (lf 3473689) (lf 114360215797796) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 7674728336952530599984) (lf 13221601413)) (node (lf 1026913085091496068) (lf 7600896307069098344464) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729796874309) (lf 1008900880974053420) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 93467883945996) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 24740957921293) (lf 954852741401444376) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723179) (lf 8264961083723387158552) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535523155985) (lf 7822347338732888768584) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856913489) (lf 8707709957593427836942) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114909770817677) (lf 900814494413422636) (lf 114909770817677) (lf 114909770817677)) (node (lf 3288702993) (lf 1008906378532012060) (lf 3288702993) (lf 3288702993)) (node (lf 2023635) (lf 116012436684880) (lf 2023635) (lf 2023635)) (node (lf 136905708339416) (lf 11812470832) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 7969714099905612644488) (lf 1117009268907638868) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916399648939) (lf 927828389892030494) (lf 103916399648939) (lf 103916399648939)) (node (lf 1013430876934635680) (lf 6493992579054663139336) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309861) (lf 8560054953404329705510) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3195245) (lf 9002857882564526833714) (lf 1122313)) (node (lf 22542605918217) (lf 7822347307946563190800) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035209) (lf 7822257256844736544822) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579048063144) (lf 97865930522636) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1171471) (lf 107214866432028) (lf 1171471) (lf 1171471)) (node (lf 103915460059301) (lf 927825091357147160) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192721) (lf 1117009263874179148) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074449) (lf 91269397528596) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7748434236364146507923) (lf 954863187500105782) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 113254932774940) (lf 3959873587) (lf 3959873587)) (node (lf 8120901657) (lf 950367285326413872) (lf 8120901657) (lf 8120901657)) (node (lf 16510730430) (lf 15839002732) (lf 16510730430) (lf 16510730430))) (node (node (lf 33537050976269) (lf 711647907975233552) (lf 33537050976269) (lf 33537050976269)) (node (lf 499741) (lf 7379472340983537303592) (lf 499741) (lf 499741)) (node (lf 1925315) (lf 7231916385199915925512) (lf 1925315) (lf 1925315)) (node (lf 3408183) (lf 8560136018197622521894) (lf 3408183) (lf 3408183)))) (node (node (node (lf 110512261111943) (lf 89619861569552) (lf 7231979464182001549372) (lf 110512261111943)) (node (lf 97318121808009) (lf 927825091356753944) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928820162629) (lf 9150512902146787754038) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 8707800028486463782924) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 927828394321764490) (lf 774708756708950046) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 6936768500368374268044) (lf 774706000279355420) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8855446076609906933904) (lf 14161084424) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 66528306159701) (lf 114359142055956) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1237015) (lf 1008908582051905594) (lf 1237015) (lf 1237015)) (node (lf 3422855189) (lf 6862945487022662680606) (lf 3422855189) (lf 3422855189)) (node (lf 778267) (lf 1062965523153518652) (lf 778267) (lf 778267)) (node (lf 3293449) (lf 6936741473815424745508) (lf 3293449) (lf 3293449))) (node (node (lf 105014166282383) (lf 711647911062257680) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325087) (lf 9150485872852442087464) (lf 12819325087) (lf 12819325087)) (node (lf 6778560549) (lf 8781496930589865377800) (lf 6778560549) (lf 6778560549)) (node (lf 3195205) (lf 127554758180906) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p39354 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1424291521f831a478a90ec7f7238607c290dc5090a3d24a6426884a813724a438d809b0e75465e33786d9232d48660e883d703c9026e2a585730aca15ac2b7809aa42f06a490ac1e5242746fc3cd52118396060c8da81eea41f435c0d4520d8306478a04dcbe717ca2f7c54d85af0b3a140c5888be102d2133420c851721de46b204cc099000a026a905c5ab0ea1473632491cca2d318643009168a4131abc8ecc6ad238924ae0338448925348245f3856b0e364764494892b0b561d4c3ac866f238a186439f52078e36481a904c71b125224ac3b48be9240f1c1438491fca40b05b48e8520382d2474628191d0a4030f9c8ffc71b0eb547f63ac91fb8d4a1aa42f451f98ae607028fbc87b1085472e2b991caa3eb075c0778206a3bb154c28191dc8fcb1fec3f251f3909647c642687f6a3df140c2a9818302d606a43cc879b10f621e43d7882d03de15f428c51ed8ade195439f51eb820e078a8f4c3fb033a42fa8ecd1d90e162f928f3c3fd234d479621b846aa3c716cc1f681d303dd478641688791015477e0b681e4905f21cc41751dd8a3206a48edc82d10f21e6a8eccb110b4a0f4438d83e50eb60ffc1fe8b7d17b6475e0b691b6a3ab20b443c87b0a3a715ac8de51d18a3220bc43987a703c9473e30c8758a39b1c6c31e85e90d4a1d628e5c1950381472638d87590d521a948e3c73b238b1c1438485e8a38721343db51c186be3d3a8dfc8790f4946f62d585c0a3771ebc43d87eea373065439383aaa36f072c86191b583ca46ce3d7887b0f4546c60c890bea35f159439d51ad8ab216da119c031046546ae2af81aaa237029c88d51a98c52189c2a451a78e4e1d6a8d2c5ef0e5e18da87cc2290c5243e21bac5dd0bc205741ba51a38bc217540278254a34308ac8689105054d467e01d80daa33b029c069519b8c02197a8ccc6030cbd465e300869a8f7b1ef443588610d05457609380d285fb0bf48ae51678c3e459a8b7c0b10b310376116916e81b3036400380dca32b15bc2a451938ae6070a89ac6250cee44d412c51918ce60a928c7c6e70c02187c13d865e8f9b08b43e6518d8c3e09ec8a9518b8a721d628c4c15906df08b41b75187845a0e7c12951858bba460e1168374a30307fc201517f8b52148a8bec0ad054d45ee30e8464a2bb00ec8ae5179a15a036a8bbc00501f1200e42088028d1319b4344517585b60aa28b9c6b522d9217635a885ca2e31034289841e86ef08b42ea85dd04b200441bb516f801e005c12c85d706ed45b63358682a2d7158c2a451698db2198287cc05b04ad1d0602190f88e731ce429c8740a2cf015412c516590f621b28b1c66f0d351dae3b580028edb1db40015161840a03e28afc86b10c1457606d915b8e9642b2854c22721511dde3bb87a090bb19ac30a86830b92217443a8850a2b3016c2a451578c321982217c411085d4556113803d05ee08e28a9c05504a945461288253001e1754155511f8c2208ee113823a90cb089c88f47cd82b2449a3b9c77310c91f0e43a87c28537027c24287cd0535453e11380450c2608fa8a6c6710b310a7600b829d06e9090611386110dee09040048372a26f09cc113914d047a172c2e69136a29b001400382550baa0a9a8a5c673054d452611380070481451e3089143844e450a8a2c2270481450e01e8240a233089c88c514188220114309842aa27f10440228613085944f620880450c2610ba89dc2270c0e08ea89cc6730d3544de12a9135801e0a9a899c8630d1144c6431878590821e12897c5ad0a4544b60fe821ca2571e0c894c86b1001449e37b8374a24b00f406b512390c2448643587bca23f184437b83750012090288ec0ad223719dc15347cd8d0a1f3443a885ca2330ee41b783710012173c12051178b5215842df51158f16444e43d87aea223181432e510f8c161d32080c5330f6621cc41c40ff81fe003c080510d8dee1c3a525ca4b221e443426784b914c5292e888910d14a212f45255111a22232ec25f8cc2a223135c2658cb4a0df41bc2029064a21f137426884c519ad443652a8a5b09862922885cbeb0c6630e2884c28f050e181c32e51078cba0a043008306a20b02cc2cc51038a6a02ac0578598a20302b433982aa901f21a440746678ad213c42df46658cce172c33250ff8a1215842a44dc584ca09746e24459814e0b6c069444d88b211342a450fd8cee1ac287dd0cd041e11b60eb802088cf11b429b8466a1f3104428e860f085d43de33a8598a1eb11d42cc50f38ae2070a878c571038943be42290ed90f220b2875c5a50a2e078c874c82f10e61e9a873c5a103c616dc872c7a510f22112871c3df0815209623884888eeb1dd441250e1886e12ca86fc43721bb138c25750db8cee0aaa86cc5b30abe060c0f981ab21af1ebc43d8798a1ab15cc0e250d383a20f641db41c78cf216620dec1c70a7606f2868c3c301620aa2867c66d0d0543360cb81d5041d432e1f7833920494326301865ca18f431c5a683d5165d431e1eb83e1185143161a484d701820472861c5b3039642ca860c6910d3217a285fc1d9041142f61f490bb86be0e6a85cc5430a7242de0478468a16b0d7c1e98390a1670fc485846bf8d7e1ae484b50b1831a07ba857c5af0b6233ba856c0a501521662855c5e10b9a42a60208240a14f05641b950a5844208ca851c03b01a9) (ReplayFast.packedGroup 6 0x42cc38a818d0f6648e41ce52ab8ece4aac956c76918ad1dbe00188410edd4aae3b385a10a3e072c2d9809b23ce307c85983f1031a1ebc3d9887b10e6210c3f08245073a1c4429487590b6e310c35584bb18954aa630085e8a54b060c0d452a18db21d3a291c5ad0ea2148c1e8816103c94a7e0ca90f0a17f16cc8594e378a0605b49524901886e48b247fc4ed095d147e04d851f0b5642fc47f929f23a615ac2de83df254227dc1a2890125520d6c38d91ff0eb20f9c1fe869d08162e243f7824510f61f3c19780e717221abc5c780d904a6030471b52a9896e49445c68b8f00d2169c060812103d24a9e8df878c920305840b68900a54312dc10b84f509d613c45448b9717222e340b3843300d6157431981a50896203c3cf52658b4e499294fc51f217e2e642d5809b25462a24950821913ee17042e1834500ca15a494f809906b636ca950c51f217e2e642d592a31512026c95392a09067213441952a78abe16ac92884f5171a16f403585611726140c2d28169034a1e6c43c882d254b1c0c28c52a39732026c2b685c10b7a085c4fb8345253e4a863b28b96a53f12dc92884e9171a2e445c780692502030440881210f2b1fec3ca529da46a1e3a94ac799103b21ec40e50bfa5122fac1ff90bf042a469c94a529981360d1494c529b8eca28a294ac5ab01360cd41a99025252a4a668979297a4a2036472780c118821d94621529587de286a85fc5ab217e14ec2e0514b868e0d14514512f813602646ed806500d22ab2865ca1f00d6273a0d6c22b229506960d6852b03492fae2d58b7d8426495228fd0cb172a2fac8ff90cb0a3e086c5ca8beb013623fc38d875907fa2e241228b7d1e45147e8658b9517d6147c8ff490197ca2e4a28fc51f0772432c5ca8beb0ae6240447f912f239b1c6c90387370df64732865d28921954a4e0c3824524f20e7492b87eea52316242bd81e4a51f05840b68be518994a360d4928ba46a1fca5f2c50917c94a261ff91fea50f13242d085af08e24a0c3c5879110f621a440e8849092e149c2db527f8a5614a41ce50cba4fe432a942c5030aa205b438185a50a314a0e06084bf02394a0631a855b00d210cc262844aa4ff0fec8d350cb8a3e0f4404d90cb2502306c62a8ab50abe49fa940c767183e2ae42ac927f82ce061c0d4879d10e61fcc93cc33523630fbc20550cba4f2306c1ff91b10422432a93ec76518a5432e8658a26a4f30ffc8d882110ece307c51590cb86a6432a433c86910cd499606081e8a4c714ec2a3873aa4631c7431e8736a23b152439b865508752df631282528a3f147c5ca8b7d0436479c5c4809b120223fc19a82450ece2e6438d8759223a44be3b48b96a23b481c354874f04a61b7478f4beb8ece2e625bec90111fe1d9c5cc871b0ae61d643b48b97240e2df228fc3ff03b20f241e5822d17d644bc04d911d1835108e211851ea25f0ffc0ec83c9045a2fac1e58767013647fc60f911d87de09147e691350eb92fae393911d24492fa61228fc097cf059c8ee4be58e1644ba5f1c87b17bf1fbc8714bdd8aa6493a5bec74f0db21cda588c24507392a6e27290e0941721a43e84823a1ae07ba04dcb1117ce282c93c8b7d24ca2f741f685ab0e4e1d6434e81cb0b66498c1e88be701362fac3b28be924a21aac5ef8be3086603ac0f887af0f6a21ec43487a3104648c424e85610ada15e45f28a9b24f705a40f25279941649de39384010eb5498e58892791536282c3938be724ee1d6c2b0840117ca498c5be527997ce15b493bca0b0e4e2f9c04d8beb0b5616f43ac87530db61d945f45275807e0532939d213035144761fe81d924e244741e55271833a49be0ec820ea4db07441ec926b82ce0792934c0c103c5499e38385e8875305b42d2870323a10e9e1d38547075149968f38a0aa4c7060c0e5809b17d6157c2d2816903524774930c79b0dfa21e43d2922f03c9497e25380fe97cf026c5f5876717cd020604590f080eb020403a8020a4bb15c40e047e990f21fa292dc5030832145292cc03301ad495e43d87dca4ab15b42e05165a2ca1f7241bc87b106e14ca929c7210e4a17a2928c4ef249315a42de524786f23c523fcc7fb0ff12f86434882297b7019c0d54a0ba48e2c445ed8be124a22df404d8beb0ece2f9c2b4856d042a2f7c04c8a9b14160d4c19c80671bb52f865ed809b17d62c445f08b7d21861ed443488230ece2f9c918c5b301362fac3b28be90b5648c25f0d24724922f9c109821514162a6c588809b17d61d945f485ab0b7a13bc5f080d917be026406080671b2949462a5818d01362fac86187af10f61e643b38be70ada158454d8be5249f05a40d4524d8e2a42ea923cb1117b6491c2a5924917ce15a42b6856117be2a6c5f281870a0616940b481a90f3621e4416851708322f82925c4f50b85491e923924981361d9c5f55247a37a2f9a869c35f21a549161ff90bea48713b425952418e3e1cea91fc68d0e9948f62aa84db0b6d0ede1db835d075545fe284917e8f731fec3dc523b8f660e6c91cc8730fc148de423923590e61e72919c71d0e3217a2918c5bd096e13d427484ef14162f845f18bdf08e203942198496a45f0f44905522d8d5612b28fbd1f70f5d48ae2ac85af03a6483c0f75229807605cc00b80da8df7143437d5227864640ea912c3ff0ec1488e07b84aea443)) (q (ReplayFast.packedGroup 6 0x30a45ca83ed1f8a4b3295cc5af0ece30b45cc92cf03a20f5c90ec3ed243949a634685e8a43b4b8490bc7af066a21ec859c7ef08151f7628f809b17d649dc8598c29218e315460d83e90e2a091493c87ef10f61f741af8398a167147c1389277013616843b38c2d183e07441eb92790fe221e43d2921903ce05844048a2b2163030462148098322084404581be8fc316ac92842718a3e026c4258271186a30842d591bd0b7a2fac0e883d7042e13a45c68a1f186216cc1f692b884e3147c04d82710b5646f42de8beb042e13a495185b303961f846168a2b1896310c1f692ba8fc3072c2d984b70c6a156c90b87110e4e0fcc3f0880921661ebc43d87ef257a102c1eb8a1c9013305c8588a1a8fc30d1450e8a23143610cc90f818d0f5e1ecc43d887310121f8422582630739485e3ac86df0dc60cd481542718136147c4258c29218e07441388b9507da3f143ac87110e4e306c90f818d0f663f9e43987e121793f162d986ab188e0cd43e5c0eb243909c604d8c550c6a431c93b8c1b1f8a1c9419a824524f21fcc43987cb04e201a45138d1d1fce4a046234fe7a4ee026c1089217066a49a27e2d277183606444a5809b0eb21aa43558253188e0cd412292d91fce08447e284c5144d49a660d8191129a252c04d8253048a4b7410381d503ae49a296ec1351f81485e60d894b242e026a96cd1bd188e49dc60d894b01361d643548253048a3f9c7e29281897230fa7f3c6df0dc63f1a7e2cfc50dc23f9a858c0e52501212e42587671871212e3b392d903a20f5c97187270b5e307c1f4884b173242c43d7887b10864b3c96f484b8b4216bc96e87f7109a212c91e92df1a3a28aa971c5af0eb61d641f386ab25be210c425887b109a1ebc3fb92dd24ee1d9c970cb99189603ac0f852df8aaa16842d787670b6e130462552dd8ece4b6e93c8c1ea5b31d9c61652d78f4e48d40d250f98e12458c3a94fc59ac23f1487c8548a39315cc8e452d58e3e1cfa969c6ab0eb14b4610a924aa50301a494052cf8d564b363ac875d25971c9c2015223886e139c91152b7a4a61d62934c0750389485e1298e37848a3f3a68ec6ab01ee2f7e3ac8543248520b640e88089047140c28b45238182079a28fc09b0a3e208c19a8523240220b2554c55d242d20b60c181cb0b662f8c0f745238a3e2f7c29188230ad62abc8f392af07be169c554870b256e46da411c82301362f7c28f85230b5607ac4168e370ad2199468e8c3918ae18cc1aa902a9a3b208c291851f03d616ac5ef882d1c6e15a41aa8d1c9c6f026c2e085bd043205240a284f10cca347455c8c3918ae01ac3198de29a3b1994934809a905b0cd404d482381362f7c28f85230b5607ac92892c50a72152c2b08823259234740e585b321c61fbc3f8887b10f21ebc41681ef1c6e060c559482390464b261f3875aa58f1c0c8ee48239a3a072c96391e710454b1e0e585b32166063438a87af0f6621ec439879910561f8471b839d1566098c8d54d1d87be3472962c5c10b7a4b0e27a8218a58316945f34d1d8b662ae462881670b4a48425efc5230a3e347404d91d3042e15b40e58335258248045ef52c1a4024b025efc1cb0b662f7c43d87af01c607c2960ca2107be4b0c2d392c108154b0e0b0816d17ca2892960c1e5252f46fc3f84d1d8a3e072c2d9809b1a3a14ac294929723ce307c85983f125371ecc43987e116214a5e291856d0b56170410b92970a3e148c2d5856d0b7a170410b81eb013613a406c929b1456312c621834525854a6e291856d0b5649442e082171a3a156c9608a1e9a3b148c2b685ab0b7a170410b851f039616cc04d8d1d22964a6c8f38c1f21660fc45f1cbe30f5d4a6e291856d0b56170410b85bd1a3a4a5e1ad809b22964afc94b929aa57f026c8a5866524d31d9461b86352055347625b851f0a4616ac2d9809b24a213a468e8a2b1872312c621834501ca10cc23892692505347606c85230b56494428f81cb03d6026c68e8345257e30c461792c381ca03041a980ff1c094afe1a28069257a21ec3d790c3257e0394940d281023e2034439878ea583026c1a280d90a4616ac9288c2f01820d4c72752bfa3ce305a95ec06910121e2c9408121018230ea68ec5b303d6026c5118a1f23ce10cc50d8353066a03fc8598715031a03ac68e8100a5770d1407281f1222a4a0a95cc34501ca487690e840aa55714e43ad528f8866112a3e8c8690fa20cba934c497249f20743c551d78b4e49a271bc5a51c6d148e28f81cb25564a3c8eb8ab503064ae43d7887b0f321e8c927854b0aa63134284870b187e169c29152b9a1864ae2927d24f035231340b092b38aca2f928ebd28f0a3e4aac8eb809a904716cc6098aa900d6060c41181aaa3af479c1ef85a123ae15949598167256f05b455952b38b6646dc55483f324214a3e28f92ab256615cc1ef928f256e1c2c62685a5236e4ae68f38c1aa56f15cc94783df256e490460d52b7a36e169c61f51d18b4a474295ac5730e754ace955851f0136479c2b991d6a55f1c6c39d51d7839616cc1ef91d7255e42cc3d7887b0fde49e2957c93712721c6c8ff87590e6e1da460e91cd0db20ee43a751d787be168438592af0ed230748eb8c4ea55f1c2c1ef92af236e05b4958c949128e481a957c9371272481a955c09b0a3e072c9558c550b66479c60d83f3048a) (q (ReplayFast.packedGroup 6 0x16c424e449b8b62126a24ac5b1092912662d884988fb71fec3ed4793909a1e4a3d5c84d0f551df6435877c8edb21dc3b647ff90ee1ffa41dc87710bd205e43488168f2321a43c8477190e61dc241cc87310e11f5e43987d6902b21e440a47d590f21f522c5c87b0b15054e43d81528fcf21ec3f347cf90f61f3a3f6c7ed10b520163f68804886b210421a477f90821dfa2e4c8750b911dae43a876a8f1321d43c445c990a21722403c8530b91162e41f858a8a6720ec2994797907a14ca3b8c8390a6510d6403843482a71e5c0a940038ee2000a126c22304994ab60c681ef8b6607ba951c5590b6f16bc2db52a1878a0a942ee82a32533005c8c144238b5a108a949c57325a920262b88808a2cf08a48b3517d845645f28a9c22922a5446e115911aa20308ac880510d8c224432893c22d224d49f631290fca1b708ac86d423f844e08fa213c411084d10b6208842ca1a308ac868415f8a1e057a11ec227047908e6113823884af08a412b425984520962151c22b05450956114825484a708a4129425184520942292c5090a491486284852088f7105423d4429882210a2215c411085510ee209843a855708ac15542a584560a92154c22b05510a9e11582a686e708b41b94371845a0dc2853c22d214d49c60ca90d4a4d30fec938522b8e421bea8c6c229231944de16b913691631594458521da0fa144c83b5215886e139c23551f1802205e28d6c5590b5e06ac91b91aca3c3060c91551cf8ade471e32a8736a2bf051404c514b8bae197a885c1870739108e284870d084543e639291cea1af1c3438391faa19705ac9634c258d1a494a610c61b0cc52f9621b854895570e2c7cc4947838207140b78074927b114c2a448198e361cfa400c6850f5f457c40047a5909a20623d0c19503851e7637e873a81e7478422340ef81de03cc010451f832249121a3d215034909c604d851f0f5e1e843d282710aca15ac2b7893c84e309c43d291ff06aa0f9c3d087af0a3e026c4a383470f3a0f5c6114a1d8e6e1d34316867d0dad22c6385873a8f3b2aac6148c250b5616f41ef840b0fe621cc3ce88b0928f314c4a38c2a8f4b1e843d782710a3e026c61087a5143a2f943b28c550ad2158496d4be58eca2ae250ecc530ad215845f247a581361e941a387a10f5e09c43b28ab918aa16ac8de85bd143a086427881450292199461c910b00d6378a50ec7a118aa09c410a835b1439431e2d9818303dd28763d08c550b561ebc10a9299145524ee2d2816924311e9604d851f04e21ebc3d08c2118a62adc2d591bd0b7a24ec1ad929914511e863d782710a3e026c50e87a50aca15bc3d0876917cb2adc627921d186d1e9650e91ff07ce16843d083d7066a102c3f888790f4a48640b08be50ed22adc0b48c4e8f5f09c43d785730ada287493e8c548f5f026c28f82710f5e431c1eb83e5066a0d5481150c78e361d641f28c2b0ed230a42d590f925691ebe86383d703a209c450e809b21960d1c86b85ab237a084c10b92a30b660fb420587ef10f61ebc0f8876501c628aa86bc76518a9432e86383d704e2287404d8c5718a616ac8de8213042e16f4951914b06b628a425b83ed257e102c27187f51882312443480c101ca1e4408e50c78a3e09c4610cc2d0eca30aa50ec7672559251e2d585bd237a0f5c55b893b229628a420580650fe61f744398c4f0f3a2f940b081a4927708542788b9721ae30da458c1a500ca01ac50e84f1184122be0b081c08f431da4615427184e224ec2a585730aca15ac04d851f0ade24f42d085390eb21a9435487a103a20f5c45888af128d2036439880c8a2f140c0b4921921d2145a4a3c3e5129122be37e91c5128e480c4574949a5421ce249ecc351852313490e8ab4927709c438d893b0e7d22c64588949243a250249dc2710e361d64370851f12760f5c04d83e5066a408a49dc71b0eb21aa4352893b127a471a7e2c5e9238a1c6439b4c278d2649a2612c16102d22f9461347b78f6e47c42054c2387ca408a408d1f3081509c628f809b04e214e43ad83e7102215a42b88563257616843b38ab9185a31441eb8169066a212e90c882da52e102a408c09b0a3e09c429c87590d561d6c1f3854b109620b47e285610f4207441eb88111846431c03587dd184a3142863cc3318622e342d281690b624842612c7dd1726311407590d898472ac454483350f9716c43e54811a25e432a3d0c6ab155630846138c2500d605a42198c23034a12e420c87a108921fec4084fc5a5ba431c62a81d125263f1493b8b94905b14e43ac86ab0d3a152c2b68567186a31546268c470c6a16c42198c3f097211c420c8495105a111a3d6c7fb0f594b76616876718514b6e61c8c51243b01ac3eec5a502d20694909921884e3147c04d82710fba1f8490e92bb9852431c62a81d1257649dc949521d8b5e16843b38ab9185a07441eb92db259e48745cc52db87ae49dc96d87f125b321e43d2926ca57b0f443a847dd813609c428f87dd10964ae461a8c29172a2ad486bc55d00d6060c0d590d723c54ae62d592c48fbb026c138851f24ee212c3ee83d7219644bc9498c54a25f16ac96850cb8136026419a8353225e432c6ed5293956a306c1f5871525251f7604d8aab184230a403585ab25a20cd404c83531bb509c628f809b04e21f7495c87e11852431c0e892bb8fc2) (ReplayFast.packedGroup 6 0x17743874f13811a4ff2764cf131d920dfc1bd8f169e273b3c7a883851e2550b60ea8197041150ae9ca841c82bf07540af542986e21bdc3a852cf8a9a16843d89113237e43b442181e3104612042db40bd8a9a169426a80c10b6e21c44228587102a43b424692cf0a3102e605e80b8a84f4a140b683d906be1f62a12c63900e2508e3bf8858a843059c2d09273a4e649b2a0fc4a709f95076053941b80660352a0cc4bb282f11c424c47e38d2e1d4a1fac3f50fc6487a9ecd2530eb54bb60c393d8a5d3066c974523d899e11c491e92ec9c1b0304706541582d2154c0e5920ea82713ac57754118aa2156c56b540f8ad213c4235540d901a1cbc223540b8ad213c42e24be78b4a061c5f354098396431aa03c6970e9d4bf62af806725f90fd60c683f4a80b177434d51c388f616623f1d1c30fc5500e07593c3a78607d2764ced306f23b221fac3f52499483e0c6920f2559500628c87d98fb20e429ffd1210f054ff632c84f308cd4fee34b8308a7eb4fd49fe93fb1fd60b3c71e53fd855e0b141618e40a7f70adc15c8e50a7eb4fd47c58e29057a3dea9fad3f51c4e0b247bf53f9855e0b1c161900ca7ef0adc15d9038a7eb0acc1588e2ca7e705540d051f1800a47c29f8c0410c3b18448a245578aae18729f7c69706011f960c1920f218d1e5e3f28796a7db06340c38a988c3b15442af8af0889f117422785488c37187430d8548a7d7167428c4ad98a9a154c2a78ad8a7d32bd42ac8cf4a793180c9e453e786be28da9f2c69701ad4f8e30682fb22894f8607b8206a7bf061c0d453dd8832208a9edc007054d4f660c18ba89d130ba40d64833a46a06a23ecc8330fb1380e7018d9d02263a2294fc08f253d4f5e0b381a8a7ab46fc0f3417da3ee4eba0bbc17d001205da9e9c4d5018221c29e8c56f0caa118a992c61f04b147ae0c181cb0aa605a42d293250a3220ac41a91130f5a47ac0f652cf8dfa4b3a9e7c6fd255d02e606080b9279b1074001c80500054f2e25790fca79318043a753c78cee0a9a9e2c6e90b794f0e987849aa783309437853bf82d606a29dec0a7054d4eee92b8798a77300e421753b7882a16629dac94b240d4ece07581eca76330dc3558c30a75f16742db53ad867a4eae071811ea753106484453a78c32180c2f453a587f2038c0f953a383a6194e1fb81f08c8f191c32985e8a74318249cfc66f0bd1201e403880308394ce6072933909314e7632d873ea737161c246539981ca046a9cbd3971566156462653978aa6153455a5395900a1f029c9d31f10494e4635786ad0bd14e3e910921b0e9a05c49c6c60b08554e2e38a8730a71305b407953818eb21d6c34e83e72702126a9c3c1cb03dd4e1621d8548a707039497d5381904e1ee40f8537f8f46444c40e933da67a07b29bed11303e14dee3078426a6f316b42b3922121ae4d9c3ac537781ca3a4a9bac54308d54dce21b84aca6e347d4480536f8b0a12329b6c1cb03c94dae03d819323254da620c8f58984b1a4c61253678a8e07029b2c43322e94d8e2b993618cae1cfa9afc0f500414d7602a8258a6b747dc2db5359a1f219829abc08903794d5638d8758a6a702240e25351818239ea9a7c5370a8a070a9a6c6510bd14d2e32c84f306a2119c14880430c2610ba9a4c08f21e54d1e2a381c4a68b2f8442453438322071299fd33f0a314d06411933fa1da21142db533d8a5e125a99dc4bb22e94cd62b89334a673161c0f65337886e13f299ac65b10314cce2d59322a66348dc8b9530d81824c32997c18717b94cb620b8488a65700fc21553298146035a993c6570e714c969088518a64715a42e053218dfa145298fc41702c2148298ec72708021d8298dc48d2633205c3d453178096024a98ac3ff0eb54c4e0088172a6231d6c3ac83e70d3a07cc24c930f97c21ed28eec16b23b94c362d391bf102a078c985c58709114c2601d80d2a3b7476c0d2530788ea1a9c25653059076215a981c01702e54c0687b84a908f54bfe21b84aea5fb061c0d552fb8866125a97cc03908511cf6304873c8333067c0cc52f78ad616f297ac03f01b54bce421911303d94bc68d981eca5df02342b7865b24294bb620c8823090e205c41840f38b4610640798822a5d715848de52e9832e008276ac4191da94b9e307842a9e17106478552e58b56170a971c69f09354b862b585c4a5bf11c424b52dd8b0e125a0afc19702bd4b6e3128258a5ab43dc35852cf8cfa1d3a963c5a702d22f7420c90ea8edf1dbc40352bf8b56492295dc605085548f635a8494a423476c0d352058b5215842de5203808a184c8a251ef87ce469a8c8d0d70eb145d62388494a2e7168495151518cb61ce289ac5430e7d441e021842aa1d7476c41150e7806a00e42904dc580a21522555c43708c906660cc80209027121c24a881d1025251e88386649203159c4a3429b8bee0a6a43dcd1d259d21e62d2920490ef16cc90848758b4a480a439c50321d521c62d790e690d716cc8f7486987122aaa42fc4e51201216e2d7923c846717fc119485384524642428c22b22a121362f69172908308ac8c8483f845645d241ec22b22691fee1318dc4853b006414e41f18b6607c220ec40d0839107e206841e8843103421044978b62125a28cc5030a31145628185148a37140c28d41f58b6607d20f6c5b303d907ce2d981f2893b)))) (q (q (ReplayFast.packedGroup 6 0x53ca0d8c1b10a91373613f823c9b7713ccab247fb9b763e3c3fd8f7904d23732a56d4af295955de32c86eeaaeb08bca4482d1295555ce1e38598aae355bc80082c71fd155be15782bb205942de2b884110826196485b556d8a16104c769c7271da555ae8198eb9061e401aab4c4b727a2559eab384bb099a2632ab3c9970982262aab2c4110826558e045857108c95586276955ca75312e49d4555f9c9e39ac15a8e3eaabb1054209922c9f1f36ec6f18f8f04be3f1a9e8c41108264f42a3ec59d28fa4ebaa94c2812a5105e63b48178aab714e4290554b8ae6142c209954aaab345cc872926caaaf05ac0b388ee82fb05f40f7554fa4ee086a0bcc5e90eca10444e381790e3647fca6789b72a9e1044a6789b70a16104c2b9854903fa065448f89652aab23cc767c3df1d9d553e462954f2aaa260c1ff821aaaab154c0b581a90f3646fc49d88f2aa9f060c0c3954f123d554e0ce83aeaaa30b7434d554b8e3e3b4e0ca854882f317a43b289c702f21044a6789b7001a007c479817b02da0f7c76941798822533c4db91ff07a2552c0bc91e707fe55420bcc3d10822533c4db91ff0e36142c209898302f215cc2a48195032255464b2891f11e63b3e0b685a5236d05e61e889b7001a007c462817911e605ac1f385a510ee3b3c48f835f2a9f10044b2554d8ae64abaaa5d1ff003e48f61dc9182907f029c41f447781e211dc25745898866169c2ae841902d2208c079882b103a48f228ec69d0c5a1bba216c5a90a410ed628e842c87670ed42c483b2a69b19149a648758aa621d2aa4c56d2379551e07580e31445551605693c6aa87001400780d6aa8300fca9fc60b085d54f60028007020554ee30f82730c0e08f4a9cc00504a93a260538e88aa6f08b411583ccaa6b17541535533a86218daa4cc03d293154c62e6823caa5f04f410e552d807e10baa95c0a7054554a63039527807a08f2a92c13101fd548e30f8252aa43074c863551f8c0e0a0c01b823caa3b1efc3bf806caa371dfc3df55198baa1a6aa8bc137038554563128252aa27015412855118cd61a12a87c04f04a954360278250aa17013ca84c61f04a9541e0238070aa0b041c023806caa07189412a550180920932a7fc04b01f91b0636094fd8c2a18e2a7dc0ad21b553e60e585a103c54ebe2a693aea9ef12ec50854f58c4a454aa79c5730e7d0e661dc839f06e10e5e1cc8531072d53c62b78573012d4fce0d893f2818f00b420e912b018d53be01390a4a9db19cc16e917ca9d717e4a7394e9a2461a12a4bc66f0c4a1b6ca4b54e780564292a72d141085600e41484ef3a9ca3bcc1c28f92a9cb0dec1bc8ed8a9c710cc2608496a9c31a7c2638498a9bf266c4cc8020a9bb151c3ac875b0c4a0e8c12c54db8dee0dcaa6cceff1f3e0dfc82a54d78066048ca2d4cc3998632ec2608cd6a9ab3e8c1bf9058a9a7056c1d08372996b134c65a54d1897a130c65c4cb5898e136465a4cc38976133466154cf8aca16b4385921aa73312fc9cc473d8c021cf242ec5ed10b9533602a944ca3ef149c29785b723ee07baa65c7150c6a1cc2a64ce511f160b4c81c54c7854a0aac053830888b700e4302845b08555316339860d05c61a6aa61c2e1007a036aa60c2e328d152fe7d08def04be3f42a5ec965118a23cc5f389b6a97716b421754b98016006406d54b78016006406954b58c16183c3a7463196b618c458a4f73963e18bc58a4dc7887e32ea6ddcdc704d609941378dba9b8f3dcc13682611b8d3dce7b98dbea2ef45dc06a54b380120352a58c6ab09f21bd2a57d4af1f5a0ae473954af857a0adc71754ada01239141678f80a91352b4a448e41057638b2a44c2c1291152b673b8fb105724032a55d4ab057a0b3c7c254ab9c920adc71954a981aa0c1aa53c2c1212552960938141095d528e13082651f15528636c919aa93f07dc05580f8a93b006c00680daa937004c00a9252a933183411e5497894e1ac299fc54d267d05f62a6817ca92b0f6443c549381820482a48c6dd0d351f6e38187daa91f4f2432f548d9c2e0adc709548b818a02fc518548985a63dfaa43c03d04714f569ea87b0a90b0d7c61654838cde18349ae9144a9030abc15a82b31f2641649f18e5ea21f16b4386910f243551fe0e88878a8fb43940f347dba50a05b441a87db07253dce1338f72a8f70914791547996a20d7c5a1547784fe08e2a3accb106be3222a39c677054951c60c394218ab25082a37c01702f551b6856919101a551ae82e8ef307163e4a1d4c551075151a6306823aa8cf00ec0bd535d8016003492941e98c4a4d720f0c1e10afa07a2a32c5ad0d261c343a65463893251862bc85b6a8bf16043b8545d807e516e05180d4a8b3029c06a545790b218e2a2ac003083d514e0208524a8a301040228520a89f17642ef86b0a89b096439286250ec1512e86b846d0de151263a9846d0ea1511e3da8be10f6616cc07284330ee251162c08496a887157c0d4543da43650f49105441a1821d4aa1fc3710df21d6aa1ec04302e550ee279865908d53a9e0738ea6a85b175432e5191807600fc29040efa85a03ba236cc2523210836300828a81df03bca16820d0416066c2365439810601dc01053e3807a4f8aa1bc0a301f94cc69988bdca86b139435586f2a867173c1b854318fda1f02a17c1d907914ff60ec820a9ea3) (q (ReplayFast.packedGroup 6 0x14bc24d465383a6194aa30c7b522262f844219461092d5ac60f8832d14161ed2b57c7590eb61a741f3946303e215f42c385b7268a1262b56c57d0b6d5aae238933d81ca4cf2b54c81d10864a8aa31c7b522262f8442194628ca7038c329522d89da48b2b53c7530ea21a4c38756a589825362b51c5ad24421d440b083d108695a86a3290d72d3f48ac8fd53478a724d1ab4ec1690a315a6e005801d02e55a66a32958c87b70f6ca9852d98b4e4b62292d2210a4a158c8a0558dab1a1d6ab4bc2bb1e615a56020817aad2710644ce5691a1f2586c864874c876b010c1da568f8e0621aab46c537095d4b9e29092e724415a2e0208238ad1306341f881f2ad0f1a5c1f2524b8b56492a955d2ab23795a160e5968382ce1f92b40d11323c559fe0209456acfb0f84a984449886612e42244b11831a0fe4588567b8c16182490d529b831a0fe494d90bea787130c21980eb278559e634e9364ac1b150c29c86592c1959de279846aaceb12ec0759416a65b11c499650d18ce643429e1c3f70d3e4f0ab39c67d2abe0b041668fe8a5c710cc9715671a52e079ab37c57903cd54c62d380c503cd0b8601e80a705c254c4153566da22a047ab12d62503e159ae06491310d0959a605f81e6accf2d5c25c8b68accb2cdc25c8b3aacc7015407c4831883220c49b25661a3220352b2fd6230d5613a42c784ad0a861d62b2ecac909722b129b2c4b926c9596e19c833b13b54c66238931909114eae19c93aaa6fb4df43f756598b3243dc23d565789e61bd29bfc0e508e24dfc0f356558f5a209a3bac7750fed594e2a88703039659460b683df23a1592e25d92de906320c4b25564f8832592ab26c7951069592e2a885a30a2958ee07284712c755926170919c8ec31c9c1fe8760ac8f182c213564588061d6ab21c43709ce569a9a4c195269159062749204ac7f43e432e563d81d64e02b14c7fb0135587e2b4961e88574504b14842aac7707cc9879632ac7319e423d4825897e2092b1bc339023958d684484851ce558ce25f8496a70713442389382ac6314fc3ac562fa0460b6c7fc562d8b961ac28bfc56122fd58ae2b4843709c61192b14c60b0601206e3ca881a9257134449556278ac24644af25625a22a0472b11c6ab09d2462c2de56218e4e1d62b0fc4e30b795876046961b8c021972b0cc33b0666314ab0bc33506763032b0ac3330135584e3869220a41f060c90792ad06f648eab08c4bd01d656fab07c4bd01d607d498795beac1b0234235483197c220c2a1ac6ab2869582e01e9456ac1341b41c28fa69de73bcc7cc904f06fe3be2b03d1a904ad58162e885d90cb9580e30d865cac030a1c8b38290abff028cafc55fd8b0a1222afdc27f2b9957e602580f8abef115c22a913d052157d62148427228200e43028290abe71b6c3ac54b5a96a109aa47d0f9291d57c694e811eabdf18249fb55ed80825722af5c0a301f157a60ac91828bc3174c2f0869aabcf09441298059235157962b0917f25ce10b2af1c45721ce10aaaf0c67f0686030c72d55df81660aaaa02c5cf2809123e113822b05fd122e2458579091d57762278500abb7408c1bd901cabb30a44143861f21914aee22a92baabaf038c19e811c8873183411f407f887201fc23455d589d611eaae9c5dd055557460258090ab9f15442af8af2ab9b18441769526aa5b183ca9654d5a9aa3c0aae5c47126214d2e046934aab9318348a2535f81e24d7aa2bc611047d50d627684b090bf1aac42f516b886e45aa207c40f28ad217e42f943508ea192c95b468f8d1e17a2a58d4b10ddd4dbe3a9867d26dd571e3558759184a1d4a99bc469266e119aae2c0e527013d462e68f5094a3133452855c381c607c2ae0d0e7037d56fe34f9416ab7b001400380f8a3cb15a427191e4ab7711c407281ed2b734c3c24b536f8af64dbaadbc5a3219556d67c893a51fe5466e209850b0a913dce8cd84bb16a918c631886351ee556ce28485ad2159466e25c84cd16d5410e8cd86012a31405e82182cd0566405a821d04305823fb29b3c53926cd56c60c9805cab5f51a411d95ad8c221d32ad5c22d04520eb2ad4c53f0a1a460c1d64eeba06640f42898eeaa0ff421483f847f2101569e23584650c0a10baad2c04b00660252477c8ed11de0082ad1c8db11b20082ad0c19526a5567e27392feab3b1c9c3908372ab3715a427185beab3314dc2df555189d616fc29b853b095e165c10353dd8b464f72a75c2d329d553762d38522a7af061c9eb53018b1e4c02079c54f01e553462af938aa7ef19ccaa84cc3996a330a9f4c4c729a14cfe2ce933ea74b0abc9fb536d8aae4fa2283c18d274910d62d0936c82a7141c0a9440f881e10d21dac60f0769528630c94a0a7e70164a6e404d809a4fcaa61c0a7298551de01b9476a823157ca085597815a0a8aacac56b255d08ce110823290a70b74429559385ba2102ac8c6f90bba175c3588760a68315342ce9340885b1584216558f8b564bda211c5630845563639091fb0eb945ae284916aab1713042198494ab131664980c0af2601204e2388812ab0f07641035585842206440e291f500e9560e23894e2ab03142c20985730e361522abfd0691cc21214831557d811a13daabdc0890cc155e62b085a9243552be20884130bb217442b484f108c61194046865e9f1f03144494f798e36) (ReplayFast.packedGroup 6 0x29342d5962314be10cc4eb8a03031a16cc2ad87152dca5df42c3858102015df63f08a4d0b56588c52f843313ae280c24b84b70b16170ab72c5b31042209c3b887b92dc9275e2d589d714825dde0ec83ff0eb61d742a3853f2b1249ba4ebd277146a5df4534977714d60fbc5f589d7030e27bc3f094112eff49349dd93d6aefb5ddc3b28a6aaef7016c12a5777aeee5de620091feacab59549365777946a1c6c2b58899112e47fc3ac8beb2b1e16ac1f383ff0d3a275c25b8a4113de0f5cbba8a690676102c3f887f50faa219c50e86fd02ce42d2bbac71b2be6481c3a6577387de102c8dd975eaee327bc2b98899112e1c6cbb88a3523fe479c3ac92af24ee0f9c520976d0e0a1c2450181d1043a4e44ac78a5f096e03ac9c0852f2c1e295abb8c9ef07be47fc1f3833b08161fbc88990c314062fac3b48a66aedf14342a4576da4e2472c0ca85730e364abc9aa92930e0a1c243e686190bd20eb413e91a2ad6303acb58527387c61d4a512c16724e5162e4f785ab03d616cc0e582190ada16f452b84b709d2297c23883df1a22162c3f18a249a2327bc3f08a4d0866072c2d58d11144a0f8c34b8a411132225c3a6920714d60fd451a976b8e4e58f2688ca5708e21f84526843313de072cb3e87a3103a5daa2c5c2ad018a162c06c8d10a6df275c2d5936eaed703ac24b536f8306478c88987ef07da102c3f183331449162e06285a72a621e8c3d4858b102e4dbabb4c56b0e361cda956c7b725595d9e2a0853503855d9687392e6aec716a487395e4a0bf180439c4807881a201a7dac71b0ebd3e5e1858311061e3c8c7b094f51d153e5630f91529e0f3d5476883891ec53bde23f8441083917162b685c49deb0ab434d44e18d72124c2704edd8282036276dc4b509f53b5e76b905f1dea0e1c1bc8ef69daf3b5c76d8fb507063e5276dc37b07123e5a76bced71db60df476e4ef5a0be3bd41c08f06a0bf0e2c1c2837f20bd52ae007800701215226a4494ab05aa0afc71355118d725442a8dc0292a3601c2bb0c21528155d7e075975d831a07cabadc6ab256d49262789248aeb3085c92a4bdb8aba2f6ababc59f09aa4a8abaac04b286d5d4e097975183aa081aba7ced123123d3a8edd1db27b95aae40e911303965aaa98cc5a722fe55e40b0841726320782aa8c4eb2aa147de07583f303e247dcadc468985761a22ba6d5890eb14cdeba393370a014f9e9f38a42ae97006c00680d6ae93183c99557478ade15ac280574588ea12d2ba1c011002e03f2ba0c36f2312056c0df573f82ae0772978c227045a25bc49288f9039606342d081ed25e21ec40b091bf1d920f440f3573d844e08a4143551baa3608cab9dc6b10eb14bc60e592f129f15ce68a7823f0c0e11a2b9bc0ad0555199e10a8666ae6b0a44144804f04b15c5eb8b8f14ac2b0cd4b0a573387fe07643ad875d0a8e55141075731806e5cbe303823eae5b143c284817aae571d2c2cc55c18ace05c4ae057298dee0dc2933c5ad28ca499c3a65727808e00940838070ae4b17b430b84450d9218e2b91d28502da20d43d681e0adc3012c049800701f95326a6496e0a99b14ac297844aa89b5134a66819b041d41b682e906d06f23e9ab90c24506be3f22b67c71d0e3217a48e296ceae3f1aac9aa571d801e0952b8dc09d01915c667c48fa104ca3dd276cced907063e9aa64d71929920b0c1628e76a9935c6472d82cf29915c6616882d3058e3942b70d7192dc238a416a94c8adc30b2cb7057199f2238cc1648fb0ae2f3cfc1358f5cae2b46a49c2571382ce21da99ec81d22264cf2b88c471097e039c24c970fa49e4a0ab86c5ad0e995c2e0ab8172ae13023c8f2570789aa4d6c2834b118e2a2c42aa8c0f72aa208542c78591095e151410356e58b0607d2080c10103e91f1e26496e528c6210caef40bb881a1f143e387ff0eda1dfc20e80bb00e146160048007077e0b7c8c282a8ae0b110c20e5703878a436ab80c39f03d15bfe17195c8adfb0dbc1b880110bae0962b7dcef91e0a0e1c76c549583a25252b7cc69d10614b8627a92e0adef1c6c9b156f58cf20a9ab79c1690fc9067e0cf83aaade305a443b56ad832a1c7cad5560d8caa4a4aaefc1f303e214acb565339903a444c99c54638f6a518c5f08527093556fe25e95beaaa30854aa854cb8ab6532a980c59726014fae2a693eaab4b13ccb0653dd8a9e4f72918c1232b490dde33c95de81bb0e7c1e280dd06ee0aaa88ed231223951b6284946ca71f16b49c75447898a511a9c4c54f27114b1e2a992c68537089414d4589897a1622b77c5650e16490289ac53722695bb63b48a70add71da4678432f87e60ce4071832eadd3155461c56e784f60d62b72c4c92d995abe07596aeadc705ac99f4439860a10e417f56e1859a38b2b6fc71d0e7d5b769a68290adb70ee41d74e0b9c16044c75456d98a1e14341b956d781d631f2b6ac35102995b1e07596c6ada74d1424b56d1802a006c20980f9095d5b3e3248738ad9b207488980e503e607c429792dcad97060c0f956c9867228e2b1bc0e32c6d18fe325863ead8f0fcc0f9463f8c7e17a29dbc50b276d5b1619f811cad87188c35856c18eb21aac35485090ace435c2a4801308755afe2e885e30e1d5af6286870ead7701f487956b98306510ab5bc349067e3072b5ac65908c54ce607293392d67))) (q (ReplayFast.packedGroup 6 0x320cbd797d5190d1f762d2816903c511ce2b792ae800711cc0018c8314721f744b4d7af190d1f7625b958f2f9111ce5a080751582000c641816912d2037c37e8a39257a321c23983df22a21f742d58c6307c61d428a8cb41183a5adc05f811f0beb4a9c0f04473947201d4560806718da018402f92bd190e000c6418553168205a42d2896901be1bf44b5896708e617d43c5878d0f1e207487692351046454420b85fb0a5e0604b1580b918fa4b740f1447380ea2b040338c6d00c2018c02f8553168205a42d286fd12d6259c3d187a7103a48d44179151104614bc0c084728beb25a406f85f488e7105c2fd962b18fa125c2388473279917d651c85f51681454603a8ac100ca2fbc0338c6d168205a4a21915119154af663a8b4100ea2b0451c800319064ebc42291bf02d202f606081e107a202f2001c96901be28e495e8c872f5e000a2fad6c92f660472001c075158215642888b4112d6259c8b98845109e1e5463a80c10236018c033806102ce20548df85a110e24c348eb85f5083e07340e78002a57b5f4437e917f02c216a42b0896901be2d0451c933503c21ea43c896c9023a12dc2de49698dfa28e4be297cb2f86322cbeb917f02c216a45a08a3912d24af40f057d780ea2b04beb8c6322fe05843d39235288605fc1ff926eafaf55e48bf80430b5215845a083d72e1a16f49c684b718ea138c060931918f95f0eabc917f008616a42b097c30b795f568bf81612fa7475c63a57d187be2d02be7c4b7240924ae03a8ac1086210dc636855d12555f363d48817168231d4412c5a701822092be5d7c519061bf451c97cb191615ac03a8ac116821c6c98a873718c61f74033806518da196c5f757cb8e06320abe4c70319155f1e2d68598af8b321c51c97af168201d456085a10ab216dc42291bf043e5f14631820b83b20ffc10557c5968207441eb94dd18e905c62b685ab0b7a1c2ca6792b302e25f0e95d8738af83444c9c3576f842e474ab6bc1910422561ab1bc2170b894cd64b48a38a51f1cec384866092d35ecc5a04075adae321cb1b80750897318c98a871b2f3501d6be0844b00ea28e45a096d7190e16843b3885b19164cd4636444baf822d04b6b8c870b42211442391bf101a48640b0979b00ea28e4b6b8c872c6e06444b4896d0e3615cc39f92af23262fec316860300be31b42aa84db251e4d542258c7d08625dbc9c857c196825b5c64383d717de01d451c83450ece322c38d85730e7e1684b1b81912f821fc43fb91bf1252486442d816118da070c229854906b2356a03ad6d7190e58dc0c8896912da08448fa876719161c6c2b9807503895f068ff83e7066a102a03ac5730116022403a873f0e76143c301861b0cc15d4e0c8821123ea5d4c03a56d797d658deb6b8c872c6e5ef451c5637adae321c2b69637096e160ab1bcb41174e072cbd99115ab864454b1b57bf8f2258da9bfc1cb018212fc9bf57bd842e5522bddc2951e615ede32984d526b55b5e5d397b702c25e6c2b983f3168216840e5896912da4d541ef81e50f46444c0f896d70d5a1abcbdcd1c5255d5ede5a08ba703965e6c5a085732566320c1ef854d279e21e2bdac2cd1bf95ece0608c74af6302240e157af89aa31d2ae1c3f32b855eb620591bb24195eae0b587e4af5343dc9a657a78eea1262bd2c67508f51e4e3c987f6af4715bc39f57a18c0a1cdabcfc56f17c95e760c791f8af371d9c6455797968216842cb922318fa5e5c2db9799897631d2bcbc1d918c62d0442291bf24315e562b7846aaf273e6c7e6825d20495c3e2a4845303895c162f89704a02707641ff83ca9d8b402c7ef831b1d793b0e238970f092d36967628da508863b0a6ebd0130886375abc8c69724e5517e26693ae8b671ed45f087b30b6610cc075945f093921c6060939b10e143c604790f0af1f1c2c2b292ae814b029406a578d87e20fb4632578b845a08ac1e757898a1a460abc3c33914e15e165d9835f174d5e0e70c81071b652e6e1f983ef07d62e6abc0c443018d37160c98dc488a30b047bd405188a2014421d56c38a9243dcb61577d832a06442015775a1ee127c23d45838b5616f22bbc18727ae059c1ef87990f3620dc8df85830aee0792ad0c56d042e56828cad1e728e61d624ebd3650aaa167c4eb46c98cc2197c38f91948d7f1b2435f90910d6a424a364d09521321b2484d5771827a049c10353a5aee24fe49d28feaaee33e2c7d882b51efd5bee2d68750ad0346cc8ef56098c3219bc0bc4869adf621a4b045525870e3e4aa01c37d20d94dbe7cc8381209d44ee140913a8d4f1a9c9b952718a565a043d151df8b4a477a92ac2110a3d3446911859317c92fee2b9939c94d70f7c2d091b694d31b7c9aa4a6783fe549252fcbf90ece2fea52bc2eb28ed29361df9182946b17e416994e68b0316ac2c04a03a39649c401a817a93df10cca01489982f6070a44bcc250b171b743ac41018b1604045338899112e1d9c3b48a6b14d21c6c3ac92d3240e1a7452f91cf14ae12ec526855526ca275e9a285b68b17040453385a113dd04064eb8a35020227bc1eb89d7140616ac3f0858b2c46293492a8a5714be12e4688936e94831a743ac41019482275c0808a3594d21d9453591d32ee20862080c5ab13ae280c44c889723ce588c51a8a5f07e603ac0808a6b0b035dd4ac741018fc2) (q (ReplayFast.packedGroup 6 0x3a1a1b2c25b1e5e0b0470b82ad0636103c42c877f08fa0d940238071020a141413980d91c25141606c8e1488fb096c79782b51c2e3c4478f8c6d04ea0414a838db2881f096c2fb86c70c710d961b28daf04e636b21b2c27904fe3c320a9c25b0bee3cbc160866d056a089470b82ad052e0c6c18e831902a60d94363863910ae1ffc20e847f081e31b470c813b1e8d103e13f8e131d0a00cc09c932886cb0ab46d68db31b1e36740b1c03d1e95054e2fb840d00921c4c42a885710b21f0c2e4876b0ffe1dfca8085051dee5c1420f807300e2061c1b287170cfe11f42a98163023a1e2c3c8881d02a612642bf840f0a651c4e02485f7081a18ec31c97250cfe5c1440387fd100a1c4c3e1876b0f0254040398071030e0d9408e839b24721e3a870cf2f056a0afc70b867d055a3c3c63a8f41007a43841398f2506363d2c74650e18cfa385c8708f0ea2a30ab411c50e1855a521c63a402f805e45c286fc2ad24050936024861704ce093286ec6072285435601b823897df04ec5f74fb5855a51da3d7c14118c51a063d786809e97028c8ae4f3b887a5d2279acf151c2f0aec7974c7598ea387470b82bf1c493c3e7878f1d057e3c5a765cecb05a25a5a765cf39056e3daa6e6c2ad047536c601b8dcc9a2300e49c64c8b99163c3c1678f3099170af415c8f16990f3d2c05f80c316cd31d663a8f39057a3daa63ac2d505823cc2397cf630e5e3d72405c2ad17de318c6368c871916183463a90a9008a00dc68882b31d963cd46d881130e8e3cec289880b02013d2e52e80c513e934466318e1a90171d2c4054c8b9916385c1578e1299170b141598f0e990f31f41648c8385663cc263ece1d0562385a63ac2ad2b922fba636cc6317de3cb470c82bd1e821d2c70c82b91e220af47a08747055a18348548ecd2b923d3440580451e8a144c08080bf01862d82631c2ad01b12fbe1568ba701b22d025d3cba7059a0b047964ba79e720acc7a54b419c32389415a8e169583022486a4a3981ca072c05f833f023a1e2c3c6933d237e59ba4b5d28b081525a61f681d32f55259e2b7871f273924ae2ff841f272a08ca43bcf1f1e22097c6d9487180aa03f2070c0e127b9202e02294528fbb087c10e819124dd1bfe1f894148d4716940b483ed07ae21da350d2e90a9117ee26e93ad01c61e2c3c79113101a53340f9449b8e3e15cc9479292892b10cc262849a8897028c9f241ed8ae647320c2c3e103030ccc20540a182d2208a03ac5ad25661c2ca67874d00864e32001c07515822d040b380a1190e16ac001807515822d049248c6d03022e9c10a92ab25d60ffc6418c7518c64f74874893a83030fcc5a081cb00ea2b040508c870b56000c9248c6d0aba1f92050c0a119061d9cbc78c8a814301d4560855916821684050879b246a46fc8768847104645cc0c08ba729f2120463a418181421e6c8df8184814301d456080a10f4e06040c18ba7030b2d042d092190895060603a8ac117ba2d02050c07515822d0441780a118fa2f740c0849518d9060600180751582060c5d380f702fe156427390e12f2e083c3ab8d110ade5e6a050c82f27d62d042d080751582156441186a3108a46fc421881d0d4217ec63a84bb08364cc42978181030a4cec24b80a103d91a8e5a0807515825e648b946a188e231d224ad3dd18e9028604e80a10fb907b634e896b12ce1a8c350876f0dfe4d5464540e1905620749b2406183b21662001ca3900c212dc95e80611472320c4b480751582154c0018b410b4a05a428c88350f5a28e48f58ba700c212dc2d585bd0a7224ec98a8c6280c71694b4e406183da2d0403a8ac1147231d40608061191615ac1ef816703c21e8c3d387a9237e207491a88170fe2069402f806700ca31b45f7865b23ca31f42388825082e11a42189633092a043434e840b07ce3ed2030ca3900ea2b04405806718da01840318b4118ea03040f6800312d6259c1ef81672e46078464187a30f4e1ea4902881d0fae48d440b84e30726510c63e852f030211c441296330bfe0384a2a480b80ea2b0451c8b4118ea03041ef816725ae0782237c0c12d561e2c9cc41ed98ea01d45608b41190e16842ac9173108a28e40608815237e07b443881e10cfa0f443a98b4100ea2b046439173108a15642d0800321da5a742d68c8283db01d456081671681078e00780d480072d0403a8ac114721bf40018ba70306072c8a8880b00ce31b42378c870b4245cc4218845222646fc0f681070fba078c64181610ac616b4910446f947201d4560880b00ce31b402f915100062e9c37e8c751682072c03a8ac1018211bc64181690aa621cc3ee84170f4658acb558c7c88df2d0406085a7039601d456081832af245fc20b8161261a475c3d887a92f9a07b440b8c7d01be122423790de901745445a08003174e072c03a8ac103061bf451c92dd190631d42d380c1235a55e48bf841702c24c348eb87b110161e6c3d497cd03da069c40b8c7d01be1574244892b18da11bc86e51ad968231d42d3915100062e9c03a8ac1030646b464352dd9682072c03a8ac1030605a42a981a70f3646fcbe951519682000c5d381cb00ea2b040c186fd1472454496e8c8302d2154c0d387990f36444c8df81ed02161f7296eca39096e4af6bd79205190d45465a081cb00ea2b040c18115021e07b43d891bf0fba) (ReplayFast.packedGroup 6 0x1d3c59983d103a2148a323c85f09ca0d4c37693070c8d22c69aa87670672039c599928718851c4e309871312962acc4584c298b3e5c1a597c5a103964d6c85f4ab38e0e1c3430987670ed2254c4aa8c5723f65a64786962107ce0f4460f83e516660ffc2d08b9921ba5c4c55c494b8e26184c4a587670ed2254c4aa8c570b5a1d44b4c970d184a1d64b5083b907c9252e389861311631d9c62847138c261c6c9aa869d0e2646bc95a92af156615bc6198769189e4b4c61e8db318da3112389cdc70e161da462746139296315438d861311623132309c61324ee306c3898c2907a60d7c5978bdf82da0f9482791891df1289ea06882092d324ec9098bdc92971d946298713129a252c78f8c4d0aa21c0c6149495165d184e6dc8c550c262ad42af8713129a252c3b289691e3e314a309cdb918aa1c4c3098c3f0e4e36e462a876518a64b4c6238b9517be588434e8713185211c4513850d186a3fec24e4c35886210cc76985711869289e3938db918aa1d9462992d3188e11c45ca8bdf2c421a9434e8713185225344a591fb28ca31343818831186a18fc2b88ffb282e127425b84bf086211ac0458a269ff7209c3dc93a29b731c4c6148b9503a625344a5871b23fe4d541f38ffb0e121c149c88c4701d630fc6dc8c532923583c25e852f27014e5e01497049ff71c6c38991af256a4e5c4b48ab4867b0cf406096249d231a9433d4713a3ce1c4c55a8b2f04e23fec62a876518a65244a438b95183609c44a6894b1d9e3a44b4c8c4ca90f151cb9981d907fe4954937875d079e1aaca435491a3ce4c54748875a9ff72cbc3898ab523ce306c38d92b525121c2c5ca8ecf18991c4e8f38ffb18a61d9462a91ff27621c4c1384ffba3ce306c0d1894d12960fbc597827129223fec7ab83ff1d213fee8f3821b043e5ccc0ec83ff06a23feca2694cda04a0c2c7e65491a40e4c9aa43d7432b39068600a801f0342466aa3bc96b17b551567e8826b1f81514e1fc975ea8933f0c752831b1fd5511ea8a9354a82b253c3b4894aa79b09c49d8cb2f0ed22cc24b4cc29172a25a46264c6d8b3e31b26d9cdb32762133461d53b5808610a29d6c21725c14ea60b591daa73b072c2a996f2a72b15649eb537d8e165bea5efc0df01c603ac5138c470d562f7a99ec2532a2a1c943ac41dd8036007c0ee93b6a66b1bf4905530d8bae198a96ed469223e1d3a961d37d08154af61388b32a42f485c0f852b98b4a5bc2958cb9915fe1d9470f528f8b4e4dfa945c55312d14a0690993dea49f2adc6158c4f166247ce9979213127547ae97592c32409479603395f117b546b62ad94469c3f16ac2de84b7172e27dc3f0962306722e345c78e1f172145c619c806701ce11c408f924f092d457619c84c921c3102c8f993aea1bb25544a983e7166616841ef90dd173229ac0e590c31d9e058495687b1222631449bc8331237e210c2b396a3043a512c25b84f32dd216da86ec3df12aa254c1f383ff185a521478f81d118a23d168ef87a3237e495c3f387f11e6b0e5c1d98f298616102a78fc3e51e1b16b4a244e9198aa306c38a894b129a0f9c5ca818d165e0f7c0e590c31d9e4ab43d98c4d06620ce441c9239144e0e6c1ae96a10eb23094ad2970d0dde30d437e862d0ab64e2a743c4ef24093a1619c8e1f81ce385e2198ec29c2b019c5ed833901ce57c23bac7750815384e19c80e71d8530660c38be38aba289249bcbdb067225aa389c9370ed20cec60d81870e260f9c70992352472385460c8be3165d385660d8187185242f429481a89c27306c0c383e70f661fcc60c8c291b5b0f4c2054c19a5122e549c38b2e926f24dc9aa871b0d56314c60e8c191162313a60cc5590b3a05ac9ef9235108e16dc62084cd2eae30dc9778a28926f24dc6238c1718924d5438d81870cae384c8e7873718764ec42b284cd188a05ac20c9340926f4d5434e8936927312ec8b949378e3636b449c8937183a481c95791cf182a15946098c191b5f05ac0704dad8e36061c6d78c4118a6156425d8dad186e196c2b787370dfa1c2cb718c4e9b5f061c6d78e138dfa36e46e3859d23b9371e38592b09b7325349da4daf8e364abc8e78daf1b6736cc26092809b6730d425d8c2e9b5f15942a58db3186a36bc6194db38aca152c0c38dad187e30f46d7c16b275e48dc9ef4dada6ca208440e9235108606a43898d9d8b3e16da636d6a926c92fbe0e589ee90ab1574403c4330aed1e3e2d397128ed715ac95c4717a29a1d32389c16102d64acc626461398362e541fa8c288aff2adc60e86ff166114ce29c92c48a0b0f7c1a492ac88fb10f4b2393a8881f12046e343658cde52420a9cf3502a63cbc1b290df055a0ad47a282c11c3e00f47a591551d2209cc18d8f2886cb054c79782bf0cfa0ab463a8f650c26450a0a9cf3502a63d7479782c10cfa0ab41b2913b16810d9615690dc82a7385c79782c106ca054c221843f056a0ab4788840f1c250d960a9843f0886438479782c1056a19f4156836514ae363c207c0d9027205046dc43659c3236cc5f78f4682a7054c8708f2f1e6a0b048aa8e1a82c7049c06c41539e5e0b0470b82ad02a600a40b183651c2636b409c80d886cb058c13f8db482c70ad479f41539e5e0ad479f81530c2e3cd41398f2282a73cbc15a8f3f06ca054c79782c1055a3cd41398e1502c6))))) (q (q (q (ReplayFast.packedGroup 6 0x7fc7034a1b8672019c4fb8c3b182e524c94e92fc93ef0ce421980e71d8647940c38c14939f14542d596230fc2287c5118a1b139e156c2d884330e2a15da2bcc51511aa148c4a78a21171a15e45998b9913ee0fcc5c549f791aa253c2918a21166615e45c685150b56588c4fb8b9117261314544856d1c3d2a264fb8a89186a2e3a5ccc7e10b560f443a994b501b22e6410c92c50b8614e4af94b998b560f443a9856d2a9216f437286e92056393c813844303be376c0da8ee89717072c4a78523144215e428a85ab2c462e2a5c6c94f0a4628842bc85150b56588c2b092b103960f7c1f98b8baa8e4b0a599c5790a2a16acb1187e1128224fc6188a1f171a03940e58b331e1a5a641e883e725852cce28a87e1171a594c61945798a2a1f842d5975923d64b1429c875b07ce15e45c68aad273a30ca2bcc5150b565d6496285390eb247ac27a827106a21f842bc83d10ea652d481486d9204e10fc81545798a2a16acbac92c50a721d6c1f387590d3a47acb118b33183e15e2510c5150b56101c2048a212eb249245c5962323d64b142bc8b33173214e43ac869d183f03ac5c98a8902d203845c74b8b8a2a16ac51092492eb2101c5cb8ab7186e2e260e5855d2d0515e628a85ab24925d64b1191eb258a504429c87590d3a2ccc5cc85790866161c0e581d1093a2e4c5448b8b104205a48f3923527be2e225cccb8d155a4ae46194b3395622e4495c8c448af32ccc21985789667207c41391bf0f7207c45c98a890b4a49ea2bcc49d26ca15e459987a3222607c45c74b3383ca30f40b48aae9443101c28a85ab067228a44fb87e12c46072c50f8a2308662ccc0f887b517c228842b0856d02024e744e74a218a2a16f425b92df14412cce28a85ab2c46551c4fb4ab98b4e03040e593d5217d253e29185150b56315c599962318962ae45cc894f0b7a12dc27a8c431456169cb5580e526fe1e2c2049282957314542d5962318961f8461c912f17d649dc5158ab9183e13144a1c1871c29148e28a87651666250c5cc9277188e14e42b093150a463142623c7650a2a250c5cc8b330d6616ac8de821514560d246238c5128da0d5c8588e4e988f14545f58ab924ee307c0c3816925822f7437e879b241646fc1e890b103c1253e28a85390ac215b43ad8c5115720f9c9ce49438eca2ccc28a83df128614e42b0856d0eb6314455c83e72571250e3b28b330a2a16ac2de84b707e6250c62584eb18860cf4515494387be072c1f9833b0f95235628a856b1286565438d873f0c06563c2d593550e0a43e436f88d711aa2cc49c891c5165619bc19d875307a20f948f3928916465dcc57f4943929e14542b595950e361bf439f860323a609c48ff93550e161c1432283e71286311cbb78215155e30f44358b8e92871ab44a189450bd1311e28a8c472b1e15ac38d873f04e2196c27d4c4d8cde1ac2624c1ff01fd311e4a78515128625142c04c3f88c65e5430793b892a34564b8a494f987e14542b5958f04e212dcaca935510321c2c38487050c5a195c32d8c4f129e254461b9389272210cc6244c3f987e0cec35985152b2a15ac38d873f0c06474cac785ab04e247fc9aa870b21f2196c8b1937b0ea60f948f39289077a311c27581490d6243dc09f8d0b1abe12146b14c4793ee04047678a1a987f1acc28a856b020a03041a480d92b2a1c6c39f86032b1e16ac13891ff26aa196c8b184fb0ea6127c1f28357077a342c2cc4c3582d2019c9ee964d29250cf60e580e3067930b6005969b2bc930ae00f800d02e657925efc1cb086a46cc0f7457f8e0615fa597c45f0a012ace7eb8f7507023f224aacf7506fe3f224a9c6f7214d18f638e863d0e7d252e8148fcf04ba3e7a458c5472172023c3a090f28fb3376c6e4825d1b811c5e20c90268e2716b428494cf0e164acc39c91af08221814021969b0e3a1c64b8587170bd1191e1af974e8c273d3c9238f548b5f1c0ca13457fa50a0f640b687d88a2b1c4c30987670ed2145462b871b23fe15fc5cb84012512307461585af256a2adc0c38969276116be3b48c2b183a5ca41af83d307ca413a2bfc5150c261da438994150ece315c8ff83e726aa1c6c4a8854d0afe1bf43848705272221ac6248ab72d5e130461b8bfb279915fe30987130a2a1d9c3b48c570e364ad455b857f23ce30ac35193b08a2b184c3b387130a2a1a743558647189616bc51584c901ce4ebc421881d282e310a323c5150d56184c3b487130e3647b432386fd1b6622c40b6933e9163235c46a92068c8f47fc1f3871b23da145435586130ed21c4c39c89491b66195c1e8809b066a43822d7c7670b5e479c60f83ef16661444767816d17320ffc92a81771df516be3b386ab189615342d7872724ee2e64b5784bb188516be3b38b330a4730b41eb8c1f290a2f7a28ac6130ece1c4c9aa87592c421d744a98955184a145429184b70de20d4495e45238ece307c2a685030b5e191c9d785231085191e1ff8b33165e2e62291cc1f0e4221ec2018c4b0a46061c55c821106e252147a745238e2220dc2198c392b4a4af228ac6130e261d9c9aa8a2b12aa1d644a98c250a2a12dc26d86f10dda30e432c83528a2b4d543b38a2b12aa1d644a98c252c42307c39085430eba16742a693af1086211488991bf21da141c5cc83ff185a22c46258c430c8e30e420c85150dfa) (q (ReplayFast.packedGroup 6 0x119278fc329062e0c8c7dc4f0f89ea085488b4ed9885a4fc4abc4ecb83a64f0a759c3b11c3f16ac5f581dc9c2b1044209856909de5ad26e3c9bb1366263a6dcc4330982518261fcc3f28d60e0476c4db3908630ba6ced4cf02f5358e0bc88a09abf1a5c3774c6d82f223da62bc51518a755d4a444c4fa0da54949b74c4ba6b64e1a456c4111159311662288f30b4a26aa622c5a10b3a26a2460c71b0bbe1764b9d48b3842a474a455c69d26a905f6460817d0762310a0bec8c1115605f445988c4918322ac0be8895188a06a446288c7143624e449f88a910fa22ec45c88c107ae0744a6e84190f52205c4124c45915605f4622888d118931162ef85e30bce17642e8899702f12ac61088ab0932f084c8e948ada99e245a455c8ad115622ce209850b0ae63b4c38d83b12c8922ae0be88ad1156225420888b3299e23042a688bd8e365aba459c895098e55a446348ad8ed205f444a84110352231c45494cf2ad249dc9aa83d703a22304459869d275e210c422884f103a46fc3fc88bb29ba49e49b2887d115a3c4c45c41a9832256020bec17d111a06a40bf852b030e265c6228965186e22f42b789b713221694b498516988b05f444681a9030e265c0bf85e30bce17442ef85d902f2311449d91bf108a4ebcab48c47a4ee000a622c71b2336159493b8960835306a44d481a902fa2234a1089aa97b71044a6789ba8353154c28885e30bce17442ef85d902fa22340bc897712d223ccab493af108e48d4aab81a892ef25a447b488d8e3625dc61e4873931e47cc4ac480f90e6061c407487392c22234439895a901f07441eb800d003e006c00a89690202537ca6e921317b51126006801f00360054ad188ef1102239c47181870aa62f6c03384190f3e203c224493989de4f420bec3b1127205f4621c5ab03b905f62ef85e30bce17642e8817902fa26ac35188f282fb1044a67920d2226210c0be89a9137655a48b9417d83a60fb40c186a302fa55a447b4c2f8976367249cc8950822533c48b83b1119e077449d85ab237e247c4878845127126ce27993d0935710444d549ad931a21d24d5d4cf136d26a6208800d003e006c00a94cf11dd265e006801f00360054bbc95a2931b1bf4aca4977a3fe07f48e9495d86be0fa4828493f8822003400f891382e610b2475c71f187922f62b2871f233522564758c430bbe178c2f385d90ba222544d6876502f226cc2b591d30e3647fc2d5919b034207f40ee41a1a3ce4c540d04895988622f42088895135615643b385a11366533cab489a9254605a44228847237e48d490c93df12ee479c4ae4895988622f420a850b185e16ac3f0898d0b3207244cb891309ea225403392d723ad244e20a85ab0a16166462188bd0b06170c902853913521d6c49f81f91225310e62189ab0ada311410991bc988b104c2858c43135615b4769895d11d610444898c45135210b40b083df236e169c4cb4c458826142c62189ab0ada3b4c4ae8c4511d5310e20888eb0ece26cc621895d2b02533c0c889a9188b3b3c4894c438ece552c4d94c4183b24eda61fd46b1e0a0dfc7d34c3d8ad6466a61dc2832e6130e67658f0e986f1c7c61ac19d233530ce2f185e70ba2177c2ec8178986312dcab29566985f10440b08169085a26a260fc5ad0a41307633585f90d06448ca774c178ce645f260ace2b1c7e0aec7354c138b221d4a5ccc1531ebd2e5e2d0955897275144b974b9185d6447a5c7c5ad247e486c20885e88d1f04fc06c45ef8d2a1a3a017c5ef088600ba186d4cd06320c347e043d987b2434c0b69290971b153c90893dc971704246c74b339c9e38ac1578e3e8913205c244487383a2157420c80c102d221ca598c71302ed2cb632b86ee9657059c7684b29a8ae1ce2593d433047d2c960448ab69647370c1318f7695ff56441b94ab7850e4c941484ab183222b02557c3510cae1bd2556d0f724a52a26385875094eb1bf43a64a2980ce4ea250fc71f143d288e38f93609443061c85d4a1f8ad64d82237c4bf08dd286e10a92e093ef1c2cbe149e389ea563a4e7c16b2549253e2b5925109de19548f685a90e72150c61f4941906e20acb27493f83064b1a46ac4eb2c6d1cb6337962d22c515e6a28861c8a473f44759831b1ffd145628a85ab11aa148c4a7857916621f84b118b2716561cb44f1893f17d62bfc0728b292706209c3dc968927462c8c8f38b24927f16acb118b2b0fc22c9c4f184c514ea019c49f927712862c8a49fca7513c6086457f92ab01ca0f9c86c472d91aa253c2bc85150a462cc43f08b270ab616acb118b2b225e5d648f592c515fe29d4596853903061d643ad869d07ce03ac0f985b316521cb4418457991aa148c28a85ab0af224fcbac894124ee085460e92eb25560ffc927494191aa148c2bc85150b5624fcbac8ab7129e2e5c0e58c4107be059c2d381e524265ae249fc8d50a4615e41ab8a291882036406083391c9d15e646a894f0a2a16ac3f096230af244bc5f59277139e0ce449f8ab1155a10cc26280e71d862aba49fc8d5129e14542bc912f17d649dc4e785ab2c461f8449f894100ce27dc622816923b630ea4fbc4c513ed250619c8c31182630cc073932f0f3e1e449418c2e927f23544a785150af244bc5f59277139e16acb1187e125d648142b0946d096e286c4a0893f186230bcb4c80e70182) (ReplayFast.packedGroup 6 0x1e5434e811b023e02fc1988d5f128911be4d4846f1335235e23784c9275e210c42793390f2a1a749cc811f01860cc46af88d6934b13249e889a501ca3a4c2da821c934b1044006801b121e22b4485841901aa4d4446749958b6a13f400a801b01f6225435185df0bc6179c2ec85d102f216d449189a1043a307a4c7c20b25121a8c0be889512ea4d5434e88df126b0ce4b8849278ade11a2447c339250d1a8e44988950d46222425d859f08e222040e591f68d4705f4944888e841f05e44c2420b84162694107817d131222544c789c71856265425c86a324aa249a351c20f042e22540be8989126a177c00d85d9002a07ac0818e9309ea272c35886a2985736eca5745c589ea17124c7c8fb02fa2624107820b24aa249c0e5889502fa262410789a504164954493859f186211c48fb493581be03acb6b8926841722544d28471041e05f44c485d9002a232c4c789c7097623ec8b98843222620746158c33124e47a44b88259126a037c10549358822538ca708995139613cc7898f2b048a24d2619c18303964eca615c8cb134a22540be8989041e263c4e384bb11f645cc42392351086207410d8c2b272a25c2615d26901be505c34e8760931f23ec4d2898f139630ac25c8c34985730cc27a8c2b186b1f844ca4c3389ea4812615c8cb0822003400f89bf02ea05a4785498f9196269435994af132a162449f89be841f003400d88a511f6083c4d280d50182386a107c20f0432229444a817d131230cc4c789cb0692132c47d800d0036269406a80c1185615a461a85bb188130d6208800d0826005472b846508c60a140484c2b91f622944d280c1001a006c06a889502fa26241078c33131e272c26588cb002a265404984fb1855263e45288cb11f6003400d8015131e269406a89950126030425f80671b36363c2dd8c41043130ce00d801501fa05f44c48c33124e083c10f820a9867229410788cb138e225426480e5030623ec0e592f322e5083e452820f124e225407288fb0672072cae187b50f224a0c4d2420f82fa26240c881d9003600541ff80fd041d30ae0338d9a983f12fc9bb4977801a006c2e880d7047a4fd4b144913a0123fbc1618f8090fb30e428a46a38d3e3a5212bc765000505f643e825702fa1d9c4bb86a312261f840e883d712ca23141f490b71b7624bc44e834508161fc48df94dd1339244e48981a3183e15dc3f089b6983f25a40c387e112c9244e2b885690ac61d9c4bb8965118a47cc4db46a392261d9c4bb87e10e4e231460f8563136e1a8c93b891e983f157c0e88411233630d40bf891f12d20fb43f289b702c2307a4c7c411001a104c00a85691c2a13bc7d349778fc223ca489c50b0826244a45dc211032202020bec87d04ae05f44c7880f1376142c20985690eca25dc45d8ed3118d22ee35188bb124525de0018eb3118e061c4bb49bb8eca23da4c7c87d131e1d944dd498f84ae05f40068563082216b4290801f02e60ec470f880e922715c4769487d84ae05f444a8913138e23ec40781d107ae21f44df898f114a1324a3e80c11349263e6dd88cb0d46249c4b4818724ee25c2489c17d12263acc465491384ae15a40be887d137e154c47d893b02d21a8c3d38927246a4f7c4b888bb8e4e30d243ec87d138e3acc49f487d8ac621f420888fb0b4216b4290921b02c21bf490c87a70fae42d4291897090fb158c2bbc411001a007c2d681730a4111263b2857684af11240be8257101f30cc4e585778ece270a224c17d04ae3acc224876507621044006801f11f6232c2d581dd24ee25c40c38969122626fa224c3b11326272c70f88f70ab6231c49f89bb10fa268212bc89504ae15dc40788bb076216ac70f81dd24ee22a46158448901f203c45dc3b1225e310a43ec5a70832145a407c8bb097210cc1d885ab1c3e077493b8c2b101e384c43e48bb876216ac70f81dd117649dc615880e9173019c1a348738d2e1452408c4710972169ca9880c5263515de12b889511c615dc44883d71316169c9bf890b17d622e44719277185621ca2bbc4f52c6e481445c898f0d4644bc48545238a16104c2b38ed284af05f41d888950bbe006c2ec801504ae148c4088767132249dc47982ab04b2259421987670aee2274262833901ce3b0c4ce45778e2a10cc2ad87670b6210441a8899d0b4e3c7c40f91bf243205842d78577136e23142b38c1e9e3f12e4238843326ca3c7c24b4da7897211c42198843109e20743fc9365092e0c5c20548118762177c00d85d9002a271c4ca92770aaa130447d82ab04b20f5c0e885a10b6e210c422881d237e079c4d280c12b064d94452832306520c5c1a88fb88a4705f444a8811112a1d9c4c8891f0866267423884b901d6247c44a8ffb092d095e12b817d112a148c408c9c7124e26540e984c1134a11c42cf91f68a47095c0be85d10bb2198c3b38991125e18d41d885df0036176400a82ab04aa040c291425782fa17442ec8663076222542ef801b002a095c4088767113a264449792770c6a0aac12a8965066a09147df8fc7052a367e1a785149023271c49a89950aaa13044d288fb07d6167c1eb8335102216da12bc895001a006c2ec8015020a02546d38935132a49dc034825712e203f407382451b3d369e0068015020a02542e885d90cc6225400d8767132224bc31a806901fa039c6d34fa78122))) (q (ReplayFast.packedGroup 6 0x3544a34d5f826207fc10c821d0ada0d64140828506ae463453384032efa1e8439383ad0f9a56546af8d8f8b1a588492f85bc9abf1c9c7698be50c36015cb0d80f9014602b418348bd917a0872634d6210805312eab992cb0a91243e1198907211920a613c890e89c326ec220912910521382621ce791f660b4c84d4c4186720cec5364b33966631047c482b31ef9310616282b91fd130f61798356986b30d482586c7209930d635b86bd209130ce213937b2f4130c69c893549857006c00a80f90d5612d260fc4431c01107e221841e90e3028c09484a710e12fbe2f68615109a4c1431c4a398dc6507a497c031125d278e0129504925700c449540a18aa602824ebc5612ec5272e3939194937717dc77b46898bf21a223e3c0e50f8d257e287895e85370b0414d49b3825251724d4c1232bfd018e2a980628d4f11d4353495b882a256a4d2c593260126761769528932b0b9c868499185f652624c7c0b32c71263605996f4931755740524977aac202922ead1530baa45f24bac0a5223902e620680b88fcb157c3f249738ace4e3a4b6d5f72be925862da8f7292bf1504ad4429b8cda0a6a4add6d101492566046943a92af16ac3f1494d8b52589a38ec71d0c3e53ca4a2c5a1189525061f096689273532418485149007200c899492f8bfe50ac119490f809e540a485c4d109ba1a12483c5f9214923f646f93ff1469237e015848302160322467c3c102ba449a460cfa104ce3dd243bc8771e46225613187d89127224c6e48fc104de3f42449c89304c609946f748939bb6099c815489191262244b8c4893a8aa3dd2448c25d04c240aa340c5f929dd10862fb8681084120de1bf8f4e90230dfc1c5901d2e5240ba351c5cf2295171692285472449140e4af89610ed21d9c0018c85240e4d5438d8c710d3a1aac8e78c790976275c63444498112464a105c2170b8907c60bd8021032624020bec0eb07e607c207dc5510a0616c42198940814b082c0be80a503d62254006801b01f616ac46b87e10392112441b80d5116e12dc3ca851507c2230435188931122204433e87530e9a0f0c30e8c14918302fc7c748b78b56170c2c1856d043120de07d820b09ea160c29c85ab112a02940be844911ae17443ac875b077a0f1c3f187530a2a52741b283e108df408c73082b31ff1112646b81c90fc2239c47184330972112444084f50b0614e4b1e4449897210cc46b81c9001a007c00d80152b7606348f395a281f7082c0be80a501f6479c3b388f312ca0fcc0e58715217e4a6c3d89113125e43b43f78185129a0f8c34b87e30e9e16b44ce86fd136e52f4b2790b71321082e0be80fb23ce082c3b2896c841703ec4dd80fb02fa112446b820b077a513c3ae420b81f6029422488d7039242fc88987ef07e20f7c2058715031a1ecc91c839d014a07ac44a85df0036176400a81030d6203ac18a8ec082fb02940f5817d0416310c4c140a582fa0294105883708de260c46f88b7082a142c2d5893f24ee25ec2cc89570b4a05a40e4932f24c22f9a237c20b106e11bc46280a501f61cac00685e3003e17444798655136e05d40b488c123d20fec934821f02621c3c3818f09080e3bc2460c655136e1c0ca5e446f88de0292456c547262920de05288370322006c00a83ff24aa03f49374837814a082c0be8beb13051f7638a8187106d19562d68c40841f1f749fe420b8ece03ea052c0fb014a1d9c48f40a5919e235c2d580fb0e562254006801b002a243c081820b2d7e24fcbac8889014a03040738e068417235c0e488cf0b561044abc8751122e0f441d440fb841e05f432a8907041603ec46089e3119e24e448788890182003400d80d511fa242c99386fd115a235c3ca85150a9e07241f0887891fb22244858411001a005447e809500d2366420c88ac91d749cc28a465581f6082c0be88950caa2514aa588b711d605fc49f88df12f65b1c2a985a50f6243b44c6969c928b479c32a48d7882a142c45ec5ab0b31195610580fb112a195445e88c19182082a45ec93912b6256425c871b25921d6461e869d02fe2fbc46d48ab839607c2427c5150f2b16acbc846a387c228e232ac0150036083c08183f1112a03ac32a84031d61195600a85d904b2105407d850b0b561664105958f23a615ac38d91ff26aa23040d08c3d078e0ef436f86e3275a1f8c0d9936312ed03ee10780fb041605f44c1891f0caa0ff44b29555135519568ff820a841f03ec1058655041e06a4462420f81f6083c32a820b0346087c47981a3113a003400f801b135614440b48175133a03547064655911a082a237c5ab1881083e10786550415083e07d820b02fa22540d4820f130622dc50d8215127e2614a0588df12f616244b9420fa512082a07dc20b01f611bc32a928902fa22542da85df0bc6179c2ec85d10d4625cc4d9820e8d4712ec45589d68cab05f4944897488df082c460820b01f64d544d99567112a1a74237890f13ae242a237c9b308de262c2aa9567117a2252237c9b32ace225420894cf0d6611bc40e8843185e4ebc2aa8dc688df1a74b3a411fa68a4eba08dc55526ca20746d940fb8416263c4ca8015003603ec35185b5112a104420989a509f215bc32a846900be039c264811f121e22b42cf854d119e16dc060884f0f2a046a08fc411299e132423793af11ae210c42788e72672) (q (ReplayFast.packedGroup 6 0x4d443e6935a86fb3c1c1bdcf551e9e184c1bd837d1da259fc7b1535b9eaa3c541c28ed0a6a33d547b183871e294d169a28a1709a628429a2c4df09aa30020cfc25304aa1c9c0cf4f07a68a3c1c893800928ad4d1602095e90b9e08fa0c9c1932d754ce63b48b1ea65f4ad410d532589ce1ac26a8d2071aa13fce7f99192a63713549d7816d108a46fc05e530b83863fce0de819104391eae5338f911fe60ae472d47a581821eac3d2930b29b94c4e4a883aca607038c0738b0703a20f5c1f5833926054c163f8840aa6072efc06093018b4e471a401c5f7100632ea8e3d671081545f61ef83d316a14586bc68ba907d22ed2883d74f1e2a0e047b14ba78eca2dda0edc2a7131a0a940ed859896832e9c5a048fd85a623f2874cc1505820b4c7be4f39a15a467a78ed02f1f120e0480e4e258b5a584a6a8c56f0e36471a6a1c53f21ee48ca69cd579220e45fa699c3df02da477c698d0e927b9340e1ff942e99f7012c253812f0ef932ee2fb802d08391e0e6448b4315862e5c632477d815a03f22c5c6e10dc611aa0efc54903be3892214c5f304da42920efc58b0262152409a812d0852002c0ef8d3f09063504a7680391ab2463474a8d33063a350a2f5ca850d3e29fa0efc1310a92162c284913d03be34c415c82d31ab253b46a041df826204d409684290086008c284913d020a32eca7685eb10c21e0c0668d311a7e350469385f903be544469c8d4305b255122f5ccbb026204d409684290046142489e810522421df467d8d03084e172c2e6917d0696454c2f54d038a1244f4235918d0bd734cc2f58d3088531424ad384289977041409681310a1244f46ac81351976340a2f5c04904be01c4852843d0bd6109a681c09f19f634c46a0802501921e1c3b986889977027c284913d2a7e591c01c800b004610f48c68e9501921e0c3be8d33063a340c6a8804904be01c22c5c131026a15242c58d3e9973172ca8c458b8a92162c71281350b1a04b423281310b7e33ec69e8441090232ec3b48cb89c4b049c0988d068b1715242c5834f026214546a081532a8a1d62302c7050df511360a98e251e720ae478e42058b56566a055c6190eae1814226820500a656f405594bb0b311136302844d0a9219742b2964680a7014c8b052f38c0e0a0432f52e18ade119296fd01b1cfe0ae47db42f98c1a0be485452d78c4a545412a805b0d91155e9b685570a9a154c57c52c7a87a05da95ecc8528e233d2958d329000a50da955c7a30a565f02954c00526254a960e891b50ca54a760e883a8a1a343446e5529184da3c5a93dc007260530ae20980a512ee30aa930c16b0e063c128fdc53b23f6498a92dc6050c06486a927c00901290fde1fb833ca48f01a42fd52418c1a44ca91ec1ff1d5d484e38d856b242356548fdc6030e7d47965f6835f17f1476e67a821317a543468688fdea33705ac541519582ee3be28bbd24904311f960b387e4a2b30c6c1918fe2a2970fcc3c7513385fe44769fa8514841b1834106511786024e9428a50ffa7ae14a451050dd8ed2000a86ccddd04ce40da868c26d1eed3626287978889b715cc92044a5894a136c6c450bb83fe04cc10e50b986620a226c2cd2f1b16144c6c242e785ce145285bc2e30a291aee35d866b090a1a12836c22b0a1a142c83650b18456143428586730c1a17a2836c67325510b7e16f8514a09b003c86d504b8a1a142c9d340398a1214f429a953f2c8e00e423544a589021292824c39f25b540ae284913ca04f143428593a09fdf07fc10d4fd185f214527e7c50d0a1214fc29a8fc78c221cfc3874fbf825657427d3c58d0ea13e3e284850f0a8214d444c4f738a12143cb4a4f2b8b1a1d52785c1471e1304ec1814ef78b1a14d42de4e958c323a52778c1490b793ace2c6853527893ac609e821e9d2b14342858601273d3a4e2c68752989b1b746264e33808e04340384e278606145270fc03b2e5938560ff91769c271434287923c885314242144e0d8a6a1662270c10f08fe1382700c2b11ced360e6c18e011c7a0afc7284e0185aa0b047f54d839cb63fcc15e9038989f59ccaaf82b32001312eb39902c94cf299c16282cd05663e12533ca671c660abc7244a67856a0b1c71348bda28259fc90d46358c6a53aa26dc4851b0512962418d848943136c26f8cba81f3005400d80f8815f380462781ff14ce1294098821d0b7614fc10c856d0942151c62584e906b20d5c92f80af117a527c009801500aa01ec14682ef046e19ec9294e0183fe04c4627925f0eb1376e86092729b8f21a41dc8c3e9b77153c92d4db39b66135c2698a4e9b67292426f8cb89b33150c3ab84ac9b1f072cb12433d89ae0cf22f7c7250e4217ba627c1ff0262313a057c13103fe02bc3758c4e9abf399c6af8e6a928f251c9b7906c989f22dc10e40af82620d5c05783e3189d357e23f8e64989f04c40ff8403043a313c29a8d8e989f07fc09895bd231a0d641428c4f043a4b2c20182192efa15b41d685490f42056402b949f02f616a42cc4c4f83fe100c53384a92c41251ea018c4e917b166425085bc815f04c41ac828503fe086410e856d128e070c2a08053293e03e405788bc928f04c40ff95bd128e02ac057972d1179251e09881ff043206bc6af821d0ada299c07c805700220d5cade817b2e5a43fc2d4861b0e3616f425084e32ae6) (ReplayFast.packedGroup 6 0x54a63b28c852a52479c6565529aa5254fe93b8bd2aa530f5c1f69525a41a444c3f7833b08155466638951199ee1d9c6794c7198e21d9467a45038a063202a83c4750cf5541626984cd19915406647811b1941078e00281e2a9f3072c0e88baea9c70b6c06c54e18b1e1d421edc1d107b5217e4df84cd0976332c42f8ceaa8c7039421984c52701511e94d8c08a88709146044cd3875a334c9ddc01104a94e1e2c284989e4308445588c0b288e091479052e38e3659128e4c08b2af543fe3f390d299bf044c79f4cdd842247a266dc0eb25c5334e2b9863d26c6226265bd487262932663b48bd098e31d9c3b48cf691330954a87800511312f0619a92ac96c31ec48df894095c312d40524a1ba226570a4cdc18307e64e1a4ccd23323d925d605f81e08f570f7c3d545058a0a32dc5e045058a0a336c669850519b65de4638897516c122b645692448a0b26642828bc0933349dc5b08c71196e2f042d589992eee32624ccccb717822fac570816707be061c1f489990816266c66f924d2776510a4cdccb717820ce419d8101143633724ccc3e912ea336c65b8bc10fde1fcc92b923521fe2fac5704975872a32dc5e0899b133216d4a718cdf23923264a388ae10ed206442b98cdd0e364734903971f1b120dbc0088974a39332dc9448bc0996f141466d8cb729f146b68f3976c996f141466d8cb719a71d9c66f4cb7996e2b844cd8999239132de2828cdb133626643b38cdf1aa232dc2828cdb0ece337c0c193552e3e1a7466980eb0982518cb6345058a0a33748d68cdf133626642c051ad8a0a33748d6965f29c231c48f38cd302022d8464c80e503960fb41eb89ef86724b0a282c5050eca337a282c9ef020214141a48c7123ce32645b083ed03a60f5c6d6c0e3258527be4f78c712f7a36b457049ef96c2072c0c683f10b56563c9aa9249096e13ac34e8cb713de334a8d6c50502021d9c66d91ad29c353841058ae0a35b1d9466e45058a0a336c3b38cdf235a53e63b48cdca35b0fc49aa971f0d3a1f1c669450587e206345b093870a0a337c38a876519ba597c3f08cd3235a32da282cb6103960fc44cd89990b02141466e54e1a9c2538e3b38cdaa9c35384a7191e718e1538e1f987950a2a2d848ddd0c323760612a70c1eb03461d9c66d85ab1b5a14ce29996449b5b266c4cc91a723ce0f9c64c81d31b5a33742c08cdf0fca2d826d6d20d22261fbc19d8daca9bf039c24b4dc984c23722a66c98f2ae551461d183a512a122f61e1898f0b311496a2888bd28ae149217fc00b002615cc2b7809280c30dbcb6c806081374fd417f809aa8c31a5ca3054bd807a5cba629c51525ba314aa59d1c50e9d52be7fc831b1d5d527e1608df092ab255476f549d86061b644484d5f8906357a74dce9b1d460c6c7e054999dd240bc1c1901c9d370c2c1878e9aa1d322541348f74982b43a48008c1505723e8aa44d29928cd3ee67dc825d04be5152a42d69f256d25162aa89449f23159c7c6c509232245e2489c9131f1a0adc7c84f8d9f1a3eb2986c5cf26192e5e08d84cd15d232845cb8b68a39f1a4ca6792330086473c9c64b4196821452a37d5c90c3a1d3aa35c13f1e2d5186002800f01b550960248617284951566ee82b71b9d513e80783171d4150f612c86270eb14fe62ec825891ff105447f4ff19fe2396415e90369fdb40cc72a82bd1fd94e9615982c920153e3648982b11f193e4680482af20693e1678b8f31055e3d027bdc413082a12b405242cb8a2a4e949fc8f7b05620b2c7c24f7b9f220afc7bd53f9a74a4fe416895b49b07360c28a4aa1954250f472782cb1cd550f616a82c920592a868118e61059a41a254fcb0b01d62daa54eca9d1542046c54f4a67814e299aa1dd2330e7d50ce9ed823ca85f4f5c5d151658d3a2edc08d8bc89b7748d49eb4bf78b4636ea5fad16514412fce5fb8bf917ea046c5f9542ba8563e647fc82af204550aea158fe905863df2a15c2b705623e22a13c5ad0e0e1d427dccfb91f7a0abc7e14fb985860adc7dc48ff882623fc052542182ee21a2a0accad16a2018c5684e4999d6332c67a811b19bd3806aed8ee89b07360ca0a8e4905663802724d415201a0b24724541585960b3415a8e40a8230c4c7de47238a125f1a1b5c5e50e4600841b586faa7731d1c9dc540d801600740bd53b98df6309a9c4d3b9271106e62b9863d238a5b3c95a41b183725cb40d85403802200140bd53d5a03a3e4c1639058a7134e247c453d1807600f461f53cd8ace45229e2d3b12e7d4f0e919873a94cf00cc06d445194ce114290dc0b1040d461601b951f0c3a1ce28a4c5ad0af3480c2bc4e3d85663ba2627cee520060e0c7fb42a5854a0a8c2e6914885530aa48c291449897313c62545798af2486a3d5c5a12e2511463d58e3d05a6114271ece29057638f29dcd5711efa0ad47d153b78c36198a9d9cf891dd20dfc80e40d3802e002406950e5a1ca30ba9d8c00728dd4ea601a8172a74f0b346ad537f9b124dfa94cc0170012036a154c5cd0b9e4a6415453a182d64e3a9ccd0731df60e2c7cd538f883213349a05389aade3fa29bfc8cf0b314dde1988119021a382a9b7c71b2f454db67918f5d04c23c528c5d18b23790e9e0c185591289067e1d38625033d4d8607395be9e0f0bd416d874f18260f34a6d8613802e52ca1bec37b06fa)))) (q (q (ReplayFast.packedGroup 6 0x4f7c4b4879b195e29148df80bd19390e9e0b485530b4a1da462091ff26aa0f9c1d386af0d5a125449d83d7105912564c1897f18c2290c8e293df0f3648d48df88150fe6102c1e8874f0cfa326c06091d709ae4e6a1d3d3550d3a05a42a983a7127607441eb87a30f4e21d440e92350dfa4f7c63d8a3701ce4abc24a856f18d50e9e6518a432e22326a050c3a711660e9c38d931501422b8c3b48acf23fe07441eb927707ce000c1af8f4498bf15bc39b4ae3814205b462f43db87b62b8a62fcaf7067647fc1f3871b262a2b341eb85a51095311e2ee86b081431c6c98a8c5f0ed2311c3b481690aa616940c393df17ce25a4998879b246a1bf48df90ed108e028464e8c2f271e12046528c9303c2488c1e894e098bf05a42a9871b262a317c657893b0f4e48d49ef8c4698bf49dc2a9871b262a16948ff935507ce317c63081d107ae145c43a86fd255e15bc635841918e5317e0b48553030e4f7c5f389690f3648d437e90ed0fe60cec20583d10ea21d3c2c7866f19364f74648856f24461cdc32186b095231114a1243a7874e2a4462f8e81151e2e7c0c38be712d24d54ac785ab0dfa2eb4275920b0e9a0f8c3964e819d023b3c55d4e81a4024e7262fc56b0e36479c62f8a8f178a2eb42a98169127607441eb833b23a21ea49aa958f0b561bf4433869d096e287262fc51118be2b9419d91d32b1e13ac0a4813302ee2b7c0b680eb1d01317e1f9939c978747fc1f3939d15c52a461d38a9117732f0c3b48bc4952347fc1f3939d137f2b8c3b48ae4874f4d5434e83a7137e2a5c3b48a952b1e13c42758a8d15222bd60b680e0937f0e9c38d81cb10be563c25b84f109d626fc56ac47101d64e042979310937f34cc56a485f839647fc1f3871b0a22086c42f8af7137a2b3c1eb817702da34cc5ef8d27259e2b6c0bf817d0ade2f9457649bda3ce3b3c001485fa3fe0f9c2d2876910be2b344dbc3d7067605b4425485f8ed2479c7678abe874f4d5434e91ff07ce14440b4939d08e6474cac784f109d605240bb83a7177603845e543a78ad61c6c2888c332b1e12dc2d5816923fe0f9c2d283a706763bb420c8bab0f3f0f4c416926c874f05a42a993550d3a1c6c8f383a70c7f4f7c19d8be70f3e1bf44338a1c88e747fc1f3939d02d211cc5ea938f177618fc2018bb312ce24ec1eb8b85237e0cd4982463f82d24e3c5dd856f23ce000c9e78be688e747fc1f3939d02d2154c2d28769067618fc5d881d107ae145c8e884190dfa11cc5dc463f82d2154c8ff83e723ce2e949ef92350fe6438a2c4c0eb29210e9e0018ba10b122e72125c7710c7e092c57a89bd17a6266c1f991130fde210c0c28c51136e33d428283a72eae217c1a78100936f092c31f8af517a60fcc4cd91130fde1dc44db81850f2a31424dbc77104962bd431f8bd313361ec48df83f3039626f465683d7136e155c67a85050b420e9cbdb953110be04041a78c50936f092c3b88af50c7e2f4c4cd87b517c2597c67587e10a665884665869d2a91092e31f8771136e2a4c0e5876715e2597c2d587e115d24b1456b80eb0a72092a4dbc63f136e1d9c5e787e583960fcc3f249b78c7e1dc4b2f89b723ce317c2d587e10f2a4b1428a8539030a1d643f7869d137e14124dbd65f29f226dc2d587e10a66588434e85050b4e26fc3f787a3030a14543f183d124d5323e34a864d0de9317e1f783f3174526fe889881d13362f249b28bb6936f0fac1f98bae8c7f1dc462f89b7137a26fc64783ff115a4c543ae821f0a8e1c84612869d0d561a949378e49026218fcb2b4c8f87fe597c456875d19d6085434e8101126a14124dbcc5f03b21dc4aa383ff2f161d9c45691e7262a26dc640821f289a151cac68c2507de49bc09881330dea193430397931811317e3b88c5f15ea32b464792772579323e1eb81d1225e1f840808ccb0672019c9534c5f8ee2317c647876715e1323eb2f8ae9225e1f840808ad70672039c21984c51d86141262fc77118be49dc64787671951323e28181870abe14142d38a2498bf597c93b912f0fc2040497e8ca118be1f7464752fda25e040419c81d107ae0fac69a424b88664e0425c850484930924125876e8fbb039c2d8855f25fa13142198799103a51143ee52a78a0a1344a4992a729b931c63c9811c8a6716ac29947718ee231c4a888beb17a2072c2b685830b5612dcbac81012a5344540608504aa235444638c7710eca31c45f58bd307e616acbac81012a330cf42824f2983a20f5c0f34cf787fe083a3b8d5192a52555caa38cf724ee000c38a8af3030e573c65581d107ae0fa43b88101067234d620587f1237e55723b8d277000632ac1f485ab0cce0854aa88cc9237a462c67484330a761a7428285b123ea4d9486d8821104e48e43b887f9073a3ca469a5559a52e0782aabd52915e633dca8c85ab17a2072c0c1955700061c5485f83f10f66444c91a92390fde46ac1ce805f048645dc664969125fa01ac0808c0b051e0cc41a5840b26470f8428a5177a2ee4c8aaabccf70396469c1f387e4aa5354a4a8c87652aae0cec1f79547195a07441eb840b0fde1fc440e91bf2ab20404aaed4dd0a0955662d58667042a5544665918b0b8633ac219869d096e45d428255578eca54a45e99555839642fc1f891130fde0cec8715549a6ca1412aa3c5ab2eed54a6a94876515e9) (q (ReplayFast.packedGroup 6 0x28603191ff0142479c200821b0e3647b41238a8b151a07446998a8e848f14440bb82468143018c405928907be146405086fd0e3647b456c93550d560294903949511690286944851102ee4d541ef85190e7219243ec836f264e548c36f86e10e3647b435286ab0d3a47fc1f385a512920f9441680a115391f6635580a52d3e089c61f40a18022005c00482ab047e025ca4e894b0fb202dc05081d121d2471a416c5a5157e2b34551816d049114660b492890e3647b456c93550d561a742d2882d0dfa14648e8882b106a161c0e8881d0eee4f7c62e8c612b163162416d35523fe1ce499386e12a4605a428881771da23ba476f81ff06263a0a405c51102ee1b5e10d851b82da3b42123c1691da102f60758db902f902e620a8c2a8143597456340638e36018c05080b90eb2146c00196ad2a964a4c26d90f923b2146c00184db0dfa4a4c87c80bd23fe0f9c38d87590d6219bc2d582468a373b3c05ed1ff07ce02f44cb816d07be0ce420587f1237e07840608bc483df26844cf9390817b265c38d91ff0eb20f9c34e80bd0006136c37e976f140e0f7c0e640bd905a085c46a940b1d9e2f145e58af5177502e628880630142265c2b9871b23fe1d6405c80bd020a563c2d5921103ba100cbbe96ad2526136c87c8705238a30c433b866f0cea1d4c1f2937f075a5b9c0f7850f113209f413b81c31c3e0c0a05ec063014202e48ff83e70e361d644cb80bd0b56077420196ad2526136c87c86fd238a19bc123c75304430f440e641ef889e25420e6c1cb101502f605c91ff07ce265c2d2976f136e27ea05cc573017a02e4ac784b70b56072c38d87590d3a47fc1f385a52b2a1cfc37e862d039a07bc2959650839b0d243d887b5237e219c4a086d70a2a19f493940b9817a265c2b992130e361d64ac784b70692479c34e91ff07ce565439f86fd0e0a18b405c8903120a30c45d09711173d02e61ef816d069216941d3840b039a1fbc3f887f524ae46fc3ea90ed10ce07841c985190a361b5c05f80c1044217e42a7927f0172091c49740bd817a56540e591ff07ce1bf41ef880ba3be4aac43c40bd932e479c8ff83e70ae61694bb788891106221444389f902da0f7c19d80bc87b3175c623436785e61452050c0630142202c42f83d9043a0d9c8ff8875080520b67678a0686cf0f6410e851106ce20b21ecc3df12324a248ff840100060f9c49d87ef0fe21fdc3f391bf12524ebc26a83d9193924ee48c833923fe24761f3840a923315342b99289148a4f3ca4a485f8ed2202a1b3ca0307fa0d9c8dc480b8142202c53683df10be2f540e596812b85217e62083df251232bc0e883eb074d202e050806310be08744058875ad5a552c8d6480b90be14448ff840326aa47fc62085730e36202c1ac835710322fec1f1873b0c32194414282810a023c1c3828ff312b6503461890c121fa0c1a405c21d10160f7c7a0480b87c60eec405851490bf1c6c94483df26aa47fc0d48c410ae6144439d873f0e0a1c2442f83e50e9221d41ac82d92dce0a145fd8ff3268650340fc81ff269a30c487b84ff149634946ac831b1aad21d60c892890ae61c6c39d851118824d541ef885f0e921d1c39f86190e1221d43308d5b205a113c365902890eb15cc38d873b0e0a1cfc8ff83e726aa06a4620851102da0e9c7748d5b03925034bd4485f8ae61cec38487050e7e408c1ac8357050a0a047f993b1281a436cb0490a3060d11ce5028ecf146d073e0e884728143018c2b985a5039e02841c8885f26aa20b40ca96ad2a964a4c26d90f90dfa1c1438491c92722070c0b093eb105620d488987ad24322ecc65281cb02f9217e8f3882d80060f7c9aa8573255e1bf438287091d9e1c6c4908923272205b45e5933f27d6130441a8bbb0ff22fec93c8b848f3b0e5c18583b28143073c031879d02da47fc1c88caf07ae2f5405084028f3b49544de8bd4839f1da403185730e3614448ff9355039e5df4ac0839108064a4cb5684db21f21c1438491c91862070c3e683ad06761e7496b850f11311e762b98bfb04f6356c4a84391aa9a1c241c8463f9fbe1b1c7f04391956215cc38d873f11764d62124d219252e49e2050c4db0dfa02820e7c3df23fe0f9c2b9871b039e072c0b691df0f46444c0f7852b0f3a47420e7d25523ce0cec8ff83e7174a05b448f891d123624642b985a5017b0e9c20581cd039e1fbc3f892570faa43b438d873b0e7e1bf4382870921f20e4c1c8851b0a3217a42ff803106c649fc33482488143072c2d281e524e24742031c0a1017a15ac24a80632512596c1ef91ff07ce18fc0e883a68c7f274c0b6840b0fe246fc0f080c1158d018e2b58063092b08648de406382d2154c944977900c6000c0c393df258225a491a86fd148a1fcc1f78339245e102a031c56b0e364d54ac785ab0d3a12dc31f83df092a563c25b93550d3a47fc1f385ab2ef24a242b5871b145a0d24031840a8c7f05a42a9863e892b07444d640638fe21fd4876886700c61bf450e40bd817a12544168769152e217c4df482d952a217c5e14495817a028493b84950e361da498a8acf0006276c0e883d7105a1fc48df94dd15c920b61f7965b0815125693b8af713b20d2455f9289159a07441eb847387d20e9e41691de817b028405e91ff07ce4e742398bb8817b05a42a9871b262a49dc1d38003030e) (ReplayFast.packedGroup 6 0x105c19a8f1314bd26fe87292188f9f11ac4a58909065b0d7c4df4293a4ee0f7c0b68063191228644ec8a6f19ee226406f869d06720fbc20587ef0fe21f3c8df832d03c20a4c05f901307c6315250cd27700c63224050925513b311ac6589475137f07441ef8f44936f48643d1879da4ae1f9c3ce45f5818217d486249ad8cb2595a4cfcca7251e327a4a8d3dd1046254466745898eb60f9c2c4499b99622ed464f890903964b4c653899788e212ec8fb496986760cd46084951882e15c404584e7155525263558a9a87ef0fdcb2f8002891316945ec8bb5178e597c3f081d1018253745e68bbd0f5211c420c84889233072c5b090c28ebf0c6c798451f8426147a37fcc7f14764a3c63b46a38ed25bb46598ce503a20f5c26a80c128f9155e19d97868a2f08449ab40f3886612e4079446b87d60fbc63243a799120fa4658424794760fa4523416986720cd450c40ef86720ccc51540a180c605a41238ad103a2028407792770b5645dc56e8d3315cd0bce075843309864e020b4c553014203bc03185a502d2091c2d591a722ee0f9c17992b9176a2ef428b8419178d0bce07780630a220f441eb920b176a1bf44cd91d52829091e8f380a0839f0fac5da4169a4ee0286077806301422b0c1ef8ecf153205a489789dd07de1a8c19c83a703a22b420b4c063014203bc5618ecf15320f7c2d28afb0aae27741a49547039e2b42050c0630a2205dc07781691a523b4405082f325da091c10c8bdd258213d43cd92350dfa46fc3f985ab0f2a160c905923f0a2a468429c83d11dca4b240f082b308150bce07780a12cbe14440bb806302d23b4410a82f3147631fc3f080e718de3a0c03396e11b510bce0b4806305e645f423542f387fe0fbc77d40a180c605a407785a501424bb41238bdd25821e6c37e91bf24160f441f181e103ca14540e580c5178d0286288817700c605a4768855301de0854050800314760f7c1a485ab1df23ba4aa38c6507ca52541798a748143018c288817702d23b4407782150aa6061c9ef89690f3646fcaa3917d0142291c36bc0c1193d1a8eb2f8aef115a226410a869d13ba0ce4b888ae68aaf16ac10a95510cce155c8de85c315de2b74573881f1042152c25b843308e2106440a880d088e1b1c24345578b560854aa8866723162bbc56e967915cd14662618cda848f018c9769161048e4ae4351446b82d2154c0c393df12d248d43f983ef08160ce4523976102d2154c0c393df12d21e6c64f8c9521da4f72123c06307a20f5c632933517cd03be03180ef08d61c9c1238af902da0f7c93b92d315322bbc0e58435236605f2123c5190436091a28cd27708d714440bb80630b4a11ac561816d07be3b3c7688a9907de3bec1ff81ff15a23a0c0e8921906be0e9c3d1830f0fce0eca235c0630a2205dc07781691da2086c10f846b12820d3c8be83e51df111ae031851102ee05a4768821f043603bc2ab85a51dd21b5c2358d1d0a3231fc63287830a2e0cd4260841717e23c4c63746d78a2205dc768821b07fe267a351c9691769146e9e98c768a33018c0c3851912d24cc496986ab130e262425b93c08a33018c0c389692662329c25d8c9e88d732c48f98c8881df03bc031851908d60f9c9ce81b888d7469c07780631296146437f81b997ae1da45ec40efa4ee018c4a8894123ce07641ff80ef00c614442ab944d0a3606e43af85c50dae14e42a1871101ee04cc09590af08d60a3c4498bff180e2a9c4038bf08373146c351806301de0ffc0ec944d0372146c1e583e310be4c544569483024a312c28a46a390be4c5407b872521f909c6025877c837322441448c1117e20cec0cfc3ef204903be03180ef03722544200931d132e1864351819f12324eec8c141b9928203be03180ef24ee2542077c3ff0eba479c30c851b01de252487e40ef80c6146c1ff81d9289a5e2c1e581b907c603bc303885f228a03dc0048afe81df186407794a1271209c2077c0ef050d146e2888177043e146a077c08d0106581432e80ef0b9e04ac8668372933f101c77d499784f624624a8c909129647cc28c494ba1ba32224a4c0f710bd2506456821f127704c442f49198e4e1004aa94911843e22b236bc6d7244924266598769196124164e287691391240e3ac869124a522d675292271fd522661ff875c910f020c55b48838b1e19ea43cd4d7050d02862d280a090bf4c5436bc3ff0a8e49ba28ccaf906031da457d41b987fe07641e740a183c23ca40b48ad080c71c6c03180a12dee06e4105899726aa217cb5696450a325da4ac786e30601146600580190456089c9aa85190dad217e03181b92e3e02942c046d78dc21b5a0dcc06303720282416cc132a6d0c0611582270016006418086970e8e036c9fa8270860308ac16583e306010b2e115822704e252e42284221a1b653ec90d41b9a6aa1a9435591ff07ce1c6c28892b529e61bf436c86e10372202c41682270456088416541b9814a5ab40dc480b8e3647b49aa86a50d5647fcb7b857310165914bbe882d0026002ca0681c323f2084404a482d814a06e2405d3550e3653cc36f91ed0d5602943529315037208b4113891b281a2424b5289108fb300440c7938486030c04b05830485970c0416546d781aa19262288e268143018c05093550ad6206436f958e8a331b649aa40a1814214440bb81eb0dad))) (q (ReplayFast.packedGroup 6 0x33a2555cc9908371c7c4d58cf3179e26d41ef81cb23ce47fc9aa83e70d3a0cec5518af10ae606548d684db25260874384870521f2472461881c319ce1f340be80eb075a106c3da4aa38f6e431a4a2c0630a565e3c38d91ff07ce2a8c5558c990ed2000c1ef818d2186444c3f7894517f649e460549458a0a54144a28cc8955747fc1f38cf3179e32041ef81cb06764ab2551caa319321da43d58af2954705dc10d8b2b15e12a7651b8bc1142927de05284ed1ef515962b28736934f12e497d48bf87be5c4a3f4c5050b4224544d381cb132d14ae03187e90a5627dc93b92890202563c25b8beb0ad61c6c44691ff26aa48441f3869d07be0ce454e88bf15962af41af840b2b2a1fbc38292570fce2074618839721a60ecc574831b270d2a761ef816708161fc428291bf24c92a6e3eb87f2951f5d0c8664a8d8b5249442b58d3924b61ce253ac21325d5297e2d3850494973abc194906a8a571fa403192892f1e14aa4bdc3e9081610d43f7857b21fd25e6a67841125661c2c2d6923f239e2cb2295c10123fe1004281897b0b4214143b480c109aa25e479487a3237e495c42285b70a5614a485e497ba3fe0f9c0808ca906720f7c0e88d3492f325ec4bc8caa86eb0dd487b405780ae12ac3be4a1f81ce4a1a50dc0c52ab206123f4c8b30fd126f60c8821126e1202eb56954b1201011602284668fd307ac03191ff25121004bc785050a0626f44bb87e912f251c44058a03ae3e4d5434e8b97117e354456b4979ae3e4d5434e89791aa254023f4d71f26aa1a748ff83e707be26d46548ce71aa20d7c6639365103e208441387e924721fe479a49bd8b4e47fc20092890a060f9c38d89bd0ed232aca38835f15e615cc1088f2106e25ca4ba085cf0bae472439b49bd99e60f7c654835f067610d44de840a93fb510c1cb49bd8fde059c92b8af1137a0e5a4ecc003048a30324dfc4af014926f61228ab1181126be071962493370304672497583b20854aa885ab237a170c29a853b1c1a561c8fa95d5131e04a409a914d24e62d024a8c4c929bd247605b93fa9163072c0e88bb4911f46fc425d4dd19c518f6ac792930dca16ac3a986eb143e4eb43ca863d077e145406c95af08a1146e4ff89fd018a146a31ec5730c7a065438f8cd2905f0eec1df83aa904702243d047d182a614523bdc0c514b11db61698e1c8dff0d3428a46a7868a01a2351c0e7111d01a626880692925146e69881e089130cd421ac3d71095106e12187d0814306442b982112b0a02840ea93e087ef003c12c418983120eb20e6c5a5176605b490c418b8cb622c45fd41898a9246a4bbd4159a64603a64ba8514814306442b9871f2396280c45d850f02b24c4a031c063031645f405080e90ada0624359820b2cbe16ac2c18beb096e0fdc0e58ecf23be1e8c20d8727234e57cc1f3874d0dfa073220dd78d14765b3463f43f7891228220c4c063031645f40c4841b0396477c8df87f107ee469c2ab891c87ef03a4050856d0b0612dc031818b22fa106c0e591df0f463b3c0c4978d14763194b668c7f07ee31da20dc18902da018c0c5917d014203a42b6858317d62ed45ec8a0903a22f1c69985f5177a138c981418b87be062405080e90a3e018c0c5965f23ce0a4c76786fe85270f7c5048ba9179a2f1c1f7833901ce102c3c9928283170f7c0c4806323ce0a4c0e58ecf0316477a149c0e923ce0f7c0b681890142147c0318bd914122ea41a48bc7018207848df87f12361062605097bd01d3018c2d2829301d205b41ef81890836153435186a703963b3c21a87a32226146c39392d313364a940be8a648a37146c51d46a78a9a05b45da8a0903a24f4c5e346a380c6062420d80e90d45106e0c483df02da03a403182930b4a2f5c53792a5196106261ef816d01d2018c4ec91e70312072c7678435031728ec50d87a28313018c14989d901d2282498d8bc681d3018c14980a10346169408289510a9a05b41ef86a7137a21ec52589bf039610d43d187a7237e444c4178845104616dc2068417096e0fcc0be8bdf115631fc4d78cd9031606240749621271e106c23f876d198a1dec04584671e2601bc37094a1180e0cd46f249bf82da15342d289be94973b3c1f7832d176926fe5da8bcd137e2f1a4dec95100c60a4c1ef86a70ed205b42a680a10b4a06e44848ecf086a0fb44a587a30f4e46fc5ef9621103a20bc422852f0d3a208c2db8ce52676105c25b84cd19e2334421b95628d4f0f7c0b689510a9a018c14985a5137a479c3538ba9039610d41f987a3237e444c42288ab02fa16dc63b80df18fe13343558a9b18dd1a9e031829312a205b44de897707be0284767892507de2f1c9c78bbd0ae213cc0458a4b09762f3496992150d4e192c9294a4ba1c24d0419a84171e262e1a515c3e3280d26f64a88063052606e43b489bc92a3018c14980a10b4a2f5c0b683df0396477c3d187a7222620bc4ec8cb123c614ac0be8cef12a2338a4ecc06305262f5c76787cfa3ce3222149c06324ee0a4c3e789d908d628ac1968a3b263631da515c063148e4c6c64f49d98f9e028467b93151132276435594872e8628661f1959d1a05276603182930f9e1da4b76931b19c91f3e149854d24ee05b405080630b4a495423587cf10f627646328c7f137e31da4ecc3df02da0cb46538c9f09764e3c9a090e1192a) (q (ReplayFast.packedGroup 6 0x8ec28a8f231e2a0f847aa83bb02a63cbc7af82b906364bc444b47838666102428a83e31ea90ede034817100c6092c42587cf0f06087c2e2894f0f3e23244658ac315a2280c44b83b68f3f01a48be879e912f225c374898a8f3f1684034840b0fe648d49ca879e929f01a419c89dd147651c4523478380d205c4031824b10961f3c4bb894f0f06266c4648f0d136a280e031806904962324786894b0f9e16840348ad11586018c125840b0fe246fc3ea921907ca1a5c1af88112e1a1bf41c7499b80c601a412585a113361e7e3cf8c64933725dc4a5840b13361fca4dac34f07c91e0e034817100c6092c425894f06620cd41998515136a2fc443d8697135a31fc63784c10f0526d61998515066a0cc40b8806300d2092c4bb884b129e252c3e785ad10f61a5c3a689b515de2a9c4d68add15ce26de2aa8da7185d26d64da9471130d26d61988977289612dc8b98847133748d49ca494f92ee0ffc0ec978b2d311f3e1f383ef12e225bcb4c477d87de0fcc5d445c5843e0ffc0ec820f0b8a49143e7944d0d56066c793877d06163cca4a5c06907a20f5c4c38f0c926b100c48bc3e30a29242651d83f11411212e034884b17ae2be4031824b120a0fcc0e58aa300d2018c12589090e4e27144e38171066631542d686970eb2435c3a6490980d232244258bd72186444c3f783f100c6092c4e289c702e2061462a8909122b100cb4c490980d2018c12589c5138e05c41f18f0c920b01a44e289c702e20f44786484ba4ee01a464483ef1096087c53788ad067232c40e883d70816223e44787f0909701a457c8c89109632c40b3876b0b4e338a425c06919120fbc4e289c702e20ffc4a088ad2b1a217c0999025066a0ccc6078c8f0a291f3e1ff89411e850c061a585148373104c20a8ae082e3018c034877102e20c044078909120a07440dc8cf90b421f3c5ec884b0f1a5bac4cb8ce4909701a4484894b08060634861875b0f661c447f347cf80d20c0448480630ee205c42b381b907d633e42d083d703a249dc4a5876b02c21a9c2ab8a711336471a3b5c35f07d60f5c4db897a837301a4180890903a2018c3b88171120a203c3b4876b0372555464487270f1a33bc2c48ce28f1b588439381950ace443c2848be527221c1c4b9476b80d2018c3b881710ed20c0448483d703a2159c93b894b074e0cec4bd840b02c21fc435391bf109629ba0e7c3ed039d1a9e0c8821103810c0603180690ee205c42b383010372203c8f3910f039616b44a583f12186444c3f789052aaa33e42d08a6b02c2061491085150e0e49cc4818ce52722265cb75430180c601a43b881710ace14241ff81d92f16203c98a8899221e16b4556417180d205c435388b122fa06e448483eb0ed61684b8983008ed733e457c833b15450c0603483008d4f05c410d80690372479c4a583f32186444c3f781850a2a0f8c295c3df1ea905c60b8821f00c601a43b88557115a242493b83d712963d5479f8c3d076f5c34b9491c082e305c403483b70ed2242493b8afb28e2000a1dbc06300d21dc42d6850903b20ffc42f875d0eb603dc87b87250d6105c60348cf915f205c465881d107ae0cec1f58167081625ec21a87ef191215ec3f3819d0e4e10041db441ba0d63fe41918eae82e301a43e7806919f20ffc19d83ef1eae24ec812406980c614ac20d817100d21c2c546434587e24ab2034c76b275a15ac08089151446253c03483450c7b0f444ab9322868b072c28294dd251e1ea43c8958f09d2300c3538cbe80d31dac48a894f0ad6288c28293ad020203042d38b81176e0d14034878d237e3ca431e8bae922b1dac9d681010a0a0f7c48a965f26aa2f2434e8934922b2ae4947965f18f122fe38584da8e271c2c38f856b22fe55e4021920525761cda0b8c41b117e05c438988bf883614ac03191d32b1e245438f88bf122e072cbb781012b1e251625b9528922f474cac7871f117e5dbc0808bd10692136c38287092ede0404aa596ad26aa30c434e8a02917f16ac52f821922ee13ac48b81cb117e2bcc664818302ce0f7c55448bf839626d41f988be922f2f44549816723ce469c5d783e7067610d248ac41b0a56018c4a2976f0202245448b800307be2ae42824917aede04049009518922b2f44bb781010692245448b856b0e364d54908869d2b2a1c149c88a0397925c4428249458836563c2d591d30a56018c52f821922ee13ac282894526aa480434e83df2e262af456b8ae9218626e69879364936b2b5c1798ae8928b474c10c85052b1e13ac2d5917715262f245db855d26aa1a74a17929526c9106ebc7841a8fd341cc7cd838120a1106e20d852b00c61fa44a289ab89b65ab42b9956d240d25164d589450fd214142d091e723fe5c7c1ef83e7014a5c4c50149ab937225165e781cb2e3e251467388270f7205f23f4c9ab136a15cc38d91ff26aa5c7cb7b96450d4a1aa405287e9238a47346a88737077245a43a749b98a0a245448b93552e3e35448b249b5936a072c2d091ff26aa5c7c1f386a50d5202943f491c51aa24abc1ef971315ae152c05e8ae8936b14145d18a930ab24e5491a88472e3e30bc5e449ab979e320486187b517c225164da89ab26aa5c7c6a8869d19ce5524663441b8a56018c4a296ef083616842828aab03961da45ed89b907be47fc9aa83e72e262bcc4cb84db2412) (ReplayFast.packedGroup 6 0x16acbac8a0914e2229452e88a30e4e072c2c4878d14c9073e8f7806903ce05bc0df81cf02c209248f3816f0ac216ac2de84b70a1201a445887271da6588421884a302e24c0c2fa8bc727023362124c06902de5f3c6728bd901c603046c741e797d605ba0e7c5572b4225a20dfc19502de5904052878282e3267c5da416f80d205bc0318cf503ce32c41eb8555138e27140b887ab074e16140e8888e82df079c0b8806900c616840b781bf195a040428283d703a2030426a94dd0f5246fc3c8884510b6332c19c8a1f023a33ac06f8948837f05bc2d081e7076e05c403481cf049206fc523917d0912159c2d692212e52057c7128989130e5a64b5086a70eb21fdc92989290d46216c64a448983ce01a40df917d02de291c12484890d4f11ac2c2c339081512260b087f1237e1b5c0f041bf8d4e0fac1db85670b5a12242908417037e07441eb85a10b0a0304a6e84d50f4a1ea43f588172bfa434a2c2c6a700d205c412481cf07d60edc2b385ad0912148420881e724425ca471281bf03221dacb6085430e22268c97385852d325a8492995c123025d122c2c35f07ae1684034833908161fbc3fb92570fce2074494839b21a6216c297858512a233123b5c15f0ace16b429084111c4a268cb4c96a10eb21a8c92946a780d205c412481cf0912079c1db85670b5a4884b94815f0a42104471281bf03a20f5c2d0896f2d325a843ac92530d4631bc42d8845237e537463b44898b42058490c87a70fae05bc0b8848907ae01a44bd90b501de1bf434b970c891305c4a32806904920fac0df85a102c248648df884510b6079c8c4896f12e231bc78696a109120f944818bf1069a55da0dfc3b70b5a0f5c12481cf0322159c0b785a103ce05c403488a3114a28ec12396991e1a0f94a3286970ed65c340b0972921ae057c3ac854324a629743518a532eca06fc4db81ff2e8a2992351c5670a420644284925d084a07e42cc847903260082124d277039f01a40f3816f043a16841db817122fa073c124898713122ed463291b702c24de2124c1e7039e0edc0b7821d0ace59142a388af03ce073c0b8964500d205bc10e83b722c216b40ee872106e209243ab94650e4a22c42b385a124321e8c3d391130fae1a9c4928ba90d462e3a353c543217e4e8c4b78a3b01be0394929974518fd0926b4c89051ea5073e03481e702e222ac1db856702de079c0b880692ada1c9c96987ab039e1d6449289b111461a743e3416f82e205bc03481e700c632b43e78c85076e168428281d111922f4c108887b0ed605844049367148239220b7c3b71196064410891f500d2079c0b88d1d014a05bc4c3890082df01a41db88cb0f9e159c35381e7042206440b8816f1a3a02948be935300d21a9c0b085a12b0a25bc1248932920b0d7c4b748cb8f9e079c201806908d605c44bb969910f6004c1168019124a261c4d8896f020603ac1af8eac8f9f01a403187cf2a7e01a40f380630f9e32b40e885050b4205c4464c99710f633aa455c98713121eaa3e7c3b7032a05c44bb87838e4e56ac3d544898b421222351c6fd216915560b8806900c633d44e389c514de1eac0f38069138a271c0318cf502e224541db806300d233d44e289c7137911360c89370817b155405e41e7a3ce1a8c3c1821d00d20edc0f3856702e216b4a329791229203bca3687cf0b4214542268ba91476072c5b095c2889b0f8405c8069109602fc48c8e191c3a249444b958d07761132425c069141224240e592ac8f9f079c48280690f061a8c6448a6f17ae0fc40e5833925591e0e0f381710cab07641ff978b0caa5a62351c3b70d4649542d081e702e201a44bb878303960fcc3e785ad28ca5e4428a967d0f46444c86188ab12de265c06f8c7f286a1f4623a975a8f9f01a41f9817103ce16b4bc88515237631da3c1c17112ee16841db81e70ace1424034892517520f7c1f785ad2d323c34a329791077a0ee428a85992d4206143ac87f124a6205423a8bc7179a031450d84bb27251a8e1db81e70ace05c403489c7138a322492a890517ae072c86183f1255a1ed4889833117c21fbc0c2833518aa303c2f78cef0d46338a2f7c6ab09da1d642f786f08d4703ac2388761199e13cc32c89590de610c4351476188e2269a351c69d0939079e0b8806900c633d40f381010f063214031850500d21d8435586a319d51e0e031806919ea14140f3810107be2ae45e980c109aa33dc06f83ef067231c420541e780d2018c67a85a10a0a0edc0b881e7190a33745e981cb0ec21aac4cb8cea83cf01a403183df19ea168428283b702e249545e981cb21860fc43d892ad237e0cc4b3e81e718a202dc4cb86972f2228ac1f193fb19d6304c2c7910d09da4b4c6cc83c8876f018c034824b02e20edc3c180b90f9e23243d547cf82e2018c034824b0f060edc05c91e712961c9c42585a10eb60f9c3d5971312491eae39387590d521a948f38f0d0f3f5a1c9334783a4ee0eda2c3c58709390ede425806300d2092c0b887cf076e086c05c88cb28ca1e0c201894f2b1a1e7c4644783817201a4031824b0f9e3d5c3c18f3f0fa224943d588c88fa33c3444b83bb07c61f447af48cb82e20edc05c821b00d2018c125884b0f9e5194465840310f656344d880130032249407581031d1d232e0318069049651943e78f570f063cfc1a8834f267a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58848d3869d07ce5a145e28bbb17962ecc2d3965526c9147e2b091bd08da16a42de814502920924034969108421254031855f185a24fc28491e700064f5c2d087990a4a579c88987fb21862e12236c42108d907861ef816700c6157c12485a92eee49dc001871527ae0fbc3cc879b24ae46fc51081e1148a030464e449580c61d94210846d00c630b4124893f0ac216a40348a9715b6072c8de85bd028a12dc275814915da10cc24a8acf07ea5dac00144958b525a448f380030b421c5494d8aa488db158424a44218ac2108410a91bc884330b4124893f0ac216a428491bd0b7a443c27d8d390e0e4e443ac875d24a607e487a4347830e018c38a855f27ae1e6492b90bd194a1f746494249a3d649dc2b085a90b7a59048de91eb1e1e494449f850900c6147ca328d390e0e5ca4616888f2d425a64786846d23fa0f9c0fc81ff03fa0f441f2871124a616643348679049210842d386350abe201c1a38a2f030e28921a3d64103a2018c2af85a702ce10d493683470bea0cc43d1806b141a28cc18186ef103a09dc78f480780c6157c51f8a2d147a1f762d888068c6b27444e9835f1d56416c1918ff6884329545188a4913aa16c442a4249896e092406084891c0e0cc408683030dde36541418524849301a403188930fba1084633833904911086359851100ce18d41a683030dde45041418deb1be2365401684208c6b14248af8525276e37c46ca8def0c6a37023eecc5b191a1f7464b4893958e2aec56f835f01ce3aaa447c5610b52464406a927b1299147e2b085a90b7a59048de91eb0a1207643ca85990d1e14548a4898f0a3d216e35a8bee8aab164c2aa484b86a226b2270c02909c1107e2f8841e908b027447e43b785a60eda404c13514711fae13397248853009c21447cf890a32ea302c7190c091f1e2a391fa8f4b00a44dd478faca6018a3bec03f25751dae3b3806280d31cac03446d78d521a9435580a50bd11a9e9aa86a50d525c7c05291c48b0b04d492f40bb804a02ea2bbc5712e1d155eb9e96dc8aab163cbba446b9316512a17ece1f05f90ede04e88de867b0bdc06c4293a80a1d3a123ce032f0604345c541cf97c21d820dfce872cbe15842d4850923ce3b4cb1086a90876001400795e52e7e59620b8c3ef091105be1f989f88243480c76c40ef84ae018e031806902de03bc3b8824b0ada46f409083d726461e54656412181de018c034816f037e1414642824b0b6a476c10b8ab9020103be123816f024259040e787e101de4bac0df8069067a05c4109846a82e305bc09087e1037e03bcb22871100d2590490284f5039e05c48b092eb048e0cf41af8293074f063491d90c2867b319463b8c6f0aee07442d382130aaa2b0a123c16f240a048427a964101de12dc975806914ba291c2d3816f0fc201a452981bf1476091c1098c1913b9091e0b787e1076d079e38890bc824303bc0b792eb00d2079c123821322fa04841a4858519c9048609081e702de4bac123821300d203bc458917d037e458490284b70b5215842448345178d091e03480ef22fa079c082816f0ac2048490284b70b52091c1f4855709122b9c124c16712f5091e35381e7824203bc0b792eb037e01a40f38217042645f42ab884a83cf03bc0b792eb037e01a40f38215148e091c52e83d70b4e155c20587f1237e092490c41e781de01a48be816f240a4bac10c84eb00d204849f685a922ee03bc0df9161096e0cf436b85a70ed6430c8db87b1222605841d381e7102a1fbc21684710816105c36684868ed701a454c8be317791b5e0348bc715ce2e2465e433d95a2327c3c78bb4824303bc0b79205096e4bac0df806918ca000c1eb81d10dae28ec1a48c77018253743d48791218a04843b5821306791dae51d85a91586019c637961f01ce31fa36bc0ef00d206fc63283d702de4bac2d482152eb245845d48c770f1e2b0a235c069037e03bc235816f240a12dc2d485610c7a336465e894315cd1a9e03481bf01de11ac0b79205096e16a42b08c9f0c7b0ce424445f5a50248622bbcc7717524a3c63f451f96661ba460a40ef87be05bc90284b700d215dc08285f50a3e1a9c3ca851501de02fc31e81cb07e626ba353c10500d2155c19e863d0d47072c1a2463d82de481425b85a90ac206fc0348bc70efa12262d380c10912102a19ec1bf00d231dc0018ba90efa0cf22fad2eb0b525ddc10c457782de4bac0df80690aee085c28f8a3b109603bc3ca85568aef01a40b781bf25d648142d485610a1215dcbbb91eb043245dc2758145029204ccb488c2d0b42579c4b488931d462e1c0758c068b4315848878d390e0e16a428494e505220a3c76c93f32352376a2c2c1bf00d2000c55c8bd88aab059c45c44898fe21fdc8df87a5263e07820b8c171148d0ede0348a0914a629940e5843301d605f423895b8837f05bc2da806900c616ac0df877104961f842b685bd237a5d6466584b709d2476c282810119d6038c19c8e16837f0f7c0b781bf24ee47ac2b0816f00d20edc8f784890676059c034840b0fde1fc488991bf28122f1c2d391e711620792244c06919ca452c5ec43b78b562bec5738a99237a1c9c0e582190b7a1624a0943a782ce2bea124c16713b9079e0b38aee839f18f40b741bf82de06fc2d585611c4a10b40ca85bd2bc6070a0dfc3df03ce06fc0b78069039e) (ReplayFast.packedGroup 6 0x537467041e180c614543b2869700d60f7c031871507de07841658331033e0ce444e889b27ce15fc080970d21ae1bf4377862d0cb2293c2ad87310f3a21b2165c3ef0d2e01ac1ef806308161fbc92b87e70596227444d93e70afe0e5c1d98101048a0c74b8690d7142a5ca41a6902085970fbc1ef840b0fe246fc0e8869729ba0bc41a682cb07de0cb428242cb84b60f7cb8686fd2e52102c3f887d5237e1fbc3f3835f21a6407c1c7857b0e860b2a178c1d107be1fc48df94dd0fde495c17883ef00d60cb41af89fc85e30f7cb8686fd2e521fc43ea91bf0fde1f9c92b83ef06be434c1cb838f20b215ec3a18245059753ac79441e187de1a5c031806b130625fc521833921c61fbc3f887f324ae43b441c9285195214242b3970d0dfa435c0f0834d0dde18b432c938b0ab632420f0c98112fa2fe4af3824524fe0e5c7ea8fd327160d8c42e40c182b24954035806300d21d9428a81e114da5ddc67085ad018206fc3b842498d562a3ca6d41e187fe1d7498a86ab151e28620dfc06307be5c8a0cfc339066a28520acc76b00d6018c0cf8a950eca2bdc0e58159156a06fc39391e72c420ccc1f992d3159a1a7457582952d61067e93b819e839b24ec456419f8ed6067c0e6806b157e01ac56683e9030a1fc48df83da833f0734035876b12820ffc55f8333033d07360ac8514837f05640358ab5157e2a541f0842c82df113c32e415980c61d94031815902de1d9c03580691186231457b8acd037e1eac3c7824a837f01ac03183f5157d05be0ac83e300d607ac10d852a82b301ac031876715ee2a540ac80630ece01ac5669277157e0fbc34b88c5118601a4196835f04965a64b8690d72e523d3c82d821f03fe0d3c755831720390566031876700d62bdc54a9277157e0fbc034927707c622b442f8a2b1282076432a83ff07921714092910d27f50316178851480d70314034806b03961e3c3b8824b0ada082c08085ab128a16f2035c0630eca05641ef80c500c601a403585ab037e07340b797590aa21c0ca3f89fa839b2fac03541bf8b5601ac2b6815907be03140348beb02de5d642c1816d140e13bc3ca851b0a2905be080820b0ee101ae0b785ab00c60314034824b250a20d43d687770e0605b42a8815907be0ea4b919495039202dc0df8a8b13f607348bb81a50a662eac27a92c500be01ac393853516fe5d34b6a41bf849605b40bb92771da208544e993d7145905be03180c500d2092c2a885a502da1c0c1ef940106ba1f6c11781772e463be478283e30e8e145416994d482b3018c3b283df00c605640b781bf0aa21c0cb91949501822fac5d6416f82b20f7c03181bf2e4602fc060816f0a2906fe2b680c500d214143b887e117d6160c5db84b709d23a145e4415980c60f7c0628069049615440b68703250a5c8ca4a883501821ddc3d6815902de2b1c5d693d724ee316a0b7c5ab0f2a5ddc5e240c580c61d9403181e10b5205bcbac81cb018a158428481bf0fc216f4b0f84b70492291453183f500063b4c39384312c7909262b085a90b7a12dc0e583df018a0784284824900063b4c39391a708620f9cae2863d19ad09261ef82cb00c506fe0f085a902de5d640f585610a1216f40df806303c203142d49759072609240b88a44872715842d485bd03c25d640f58509072606fe0df8ed32c42128c27d439387be0314031824900060b2e1fa8ab91939092606281eb2c8a16a42b081e12eb216f40ee92cb2d321d741148019044e08ac36d86df0dc60a24b3083030595073e0be80eb039e1ed20b8c3f5000505be031876502de03140f085a904925d645038889110a06fc48a416f80c61d942d4816f2c3e07840b787e1087a0f7c06285610b5214242888a7517962f145d985a7018211c425f91bd1e524c643d387a90dfa1f5c40b8825091a105c33e85210ea605840d787cd07ca42d41c982ad000624ac393825b031105be03183df018a07842d4806902de59041248923178a2eec5d989210b4e0304b488f290f1a25cc3d187a7237e000cbc286fd24ae1f5c41c87f107d20e5c1c794cb0816090c11790b9170905be08281e114ea05c40df81e114ea05ba0b8c4fb116d05be05283df018a07842b085a902de100c5cd85bd096e0ce4244890d2d3105be001810507de2df45d99785080603fca1f93031d5903160318765018a05bc8f3800282df018c06285610b5216f425b910f03c25d64124871502de296c503889f1142169c0e590c307e206341ef8345236e1ecc3da842d02c248e45f0851524420e74939870706260c5448194172722298a0b7c16f03960f7c19c834482df03142b085a90b7a12dc1248bc507be0ce40b840c58ac216a42de84b703c25d6492891e70f2a4c8c28a8249084203140e5842d291605bc5188333260110b60e58333068903163ca93230a2a59040528249110a27fc50096990b4e03141f3818514361fc40b08815265a10b2210c7950a2a02fc21081cb222910863ca93230a2a590412485610b5210845d08b9d1d0a2e7a210c33f02e202fc19f8bbf07de06140738c70868f0cccbb9424994ea07861a385a922ee018c3b282490b520d1c33381e0849316a41a3866707be09244ed8ae50b4e03042108acf24ee0744001965b07de471a210c5a92eed0d1e031876508da108424a80630abe09242b085a90b7a13ac28f83470006)) (q (ReplayFast.packedGroup 6 0x5240b6419fa1aa08e402081bc830b1c7424d416d855a05b20becfb31cf20ae4807416da9924fd4b3d913881df06d44eb40b98e1605da034c005046a221a031c0b900d21f94031406b843e3cfa034c76b00d205f41f2851500c61d941ef80b9034601ac19980ef139649dc10d97bb176103be05c80630abe0f7c0b3816d00d20f940358c6112c6000c811889701dd05f6034851500c602e42af81a300d60ccc0be83ef030a36ec3f9417da3ce2e94b9983ff03b225047f4944d061905b69ef83ef12d502fe7b6831d1e6101a605f872700c61d943b391e70eb60f7c1f3816d017e02e4031855f034601ac0349685123e246c5ea8bb10f5607441d4824a82db49dc05f4159aa1e0532074c6d72c4102fe03187670eca02fc07480030d2e03be03580b907d6258c4b281d107ae018c2af81a300d20ea4125970d0dfa435c3ac871101de0cc4377862d0e6231cc96c886e81df02e40b3806b086a169c63940e9817e0fa405c818700c6157cbbf40bf80c61d9c3b280b9034601ac05f896512c6318400183df02ce0f8c7869194817f018c3b387650172061c03187150abe068c035806907de02fc4bf8983195e4f5cb4287990f3648d45d8925721da1fcc1cd839d250a438c1ae824b062a0c4cb5096991d6a07fc7b040bf80c602e42af806b07c602fc1ef968520c20ffc5ea40bf87c602e40d180690fc628ac37e85ad17ce092a05cc76b07be03a4077816d033e08dc0ac80b900d20c240ca87272b56148c2b38823017e1e340b081cb00d60cec6768ce102fa169c8da40bf8ace208c1f981610396438c3f891bf03ca169c03580630eca338205cc159032a1c9c0e580bf00d602e4969878304ae1e3c6738505039e331a12bd34b269108de0ac8069046e095c184c78f0ee1095e03596170396018c1f990e30fde444c0be82570a461d944e0878c84af1d9467642378e4e05640ca80bf00d602e49698783046e1e3c19a8c08846f01ac1f981cb0f1e1f2c673419f817e05640358063043a067c94f8a4f065a01ac39381cb25a629840e78a58833f01ac39381cb00c6067c1f992c301d62984969832c82db03bc03580bf00c605b420b41bfa016420c18c8fde82db018c03580bf123e246c8f387ab17624a745e740ef81d206fc031806b017e05641f9816d04ae022411b80ef06121d941fa8cae861301ac03180690e2a063486186a30f661d9440783312c3248e44e0878f07c60e743b89427048616b493990c121f20a3a11bc159011201ac05f80b906a20c24201823712c61e3cb4c8c80846f59143888403017201ac1f98063031a430c35187b324720e7412184212b1a19341458333046e1452210c3f512fd0c261a880bf01720564035830912c61e3c64085670b5a5a64786979107720eec2168c1a86130fcc0318715031a430c35187b30f6a48e45f0839d06120e9e199851486130d4405c806b0d2e5e441f1882d109616b42f783130f1e1414663876119cd095e03583f300c628dc23987150d460e9c080833318824f9c2d6830882db01ac03181cb084205b4b0b86a304ad05b603583f3017e05b42019061287e0f94828834f23ca0cd4812416d817e02e403583f3039605640b6896317da1e3c19a8c81258614242b385ad221e5a6478680eb077a31ec3e8859882db018c03581cb0e2a1a8cb0a97910b3616b48db816d288d10861f98a9c837f03a405f806b140a01ac05f8063174a0564210833106760ccc19a8bd5172a2e0c2368bcf0b5e1f6c5d8822f037e0f8c48e446d923e246cb4c846d0805108603580bf174a018c48f891b084212242018bb10b5e2f3cb4c84168913056403580bf07de018c3b28bd508da2f3c94288350ff2438a236c351123e246c2b385ad1e1a5a64bc883b907762e54216d1492d421d646128f9108a1108603580bf174a0fbc031891b170609143b2933d17aa3f347e08fcb069e225c5ca8fd30842100c1dd8fba88430aec1608f7522aa38e2045c08b2ced0f6e2ad85b281d303a41ed83df0e4e1d6c1f380e3039627ba074c3db01d201ac1ef80bf176201ac05f81d100c60ea45e7891f12361eac20bc76517a90f6e07483db03960f7c05f8b9b07c30ce46d643db80d602fc082821d01d22ec45d2835f2c8a1c841b88f4e86135e4428a40e987be479c19c806b017e03a45d281cb07e636b2074c0630eca02fc0358105043a056435183ef1236247c5ea840b0fe246fc8769285179e16b49bc979102c203a2060cddd020e3a9205fc76b0182056405f925504220f8415683e51ea902fe0608159017e0c2419983e1055a0d5c611432d8eca29b2184d1e7066602fc1ff81d9289a0ffc1568357204a3f04b9983191fd102fe1568cb700d60ab41f283e101b2398405f877a85e31d1c60a42cba71a0c22060c76b24ee03020f0d061247a3d52060c159018207840318191042247d403583df059631844b2896303a20ea44808502859714540318765059608440318765065a0bc21c9c831144e4d92196d35702c2191a178c06b267a3c8c4ec834f1e7e3e5c18983151e5e3a2ca7d8f60859701ac0c8821123ea32bc34b834f0596212c64d8c9112fe260c48095f526d232a2165cbf9267a51ea0f0c0c102b201ac0f08a37067201ac63083eb03a20f5c20587f1237e537463941e180c61d9403581e1188229b465783ef07ae074420587f1237e) (q (ReplayFast.packedGroup 6 0xa0ca0e89388f2b1e5406a46a386761a8a04bc00f000e025a11bc98f299a08da326c339066a278231ac64d0c691e5601982868f1f2f6c4c288c72516248a3c6c78d04ba09947d7478d9eee09ac7ef47878c32188439f4783866a0ce450b477b806e5cc459447779fba11fc7ed476da0120c2c7ee47438d9a1b4c84b4731899a4222388c1d90a291afe4e5883c8d7703fc98a94fa8d733da41328f248d6b1ad4750830b1d391ad618794108c9b04640898e728b5f16bc6fc81111b4518f614486252e6914462888e8c83333ddc1898e98819b06641d640238046408a065cb670ece2d8a000c0cb00020332011c6b500461bbc9aa85b28c2b009403845d58e821cda250c0ad2cc5008e0118c3b004612842ea81050c2a453c7308aa11bd241ac834957f20c6009406685f70f0e1dcc35d45b38b662dea30ac02304ee41ac18a8fca8beb02b402945d58c2a008c25085f50d7e10f435c86b50baa18f432646c19fca3f6c2898ee08d7f008c8a086150942193431e8de88d734df489e464daafe0cd450845f58d6a1a8c30a8023094217d4378464793ea1d9c4f845d59b2e37f46ff85d51bee1f3c33584850bee20022fac607044e17d40528647087a1154326810d1bd2044c70e8c492b1919367309069005a418a323c6072282198c30f8de90c7a3f2cabf8263142118f60898e608beb13942fa46359b2e045c6f646158d6a1854351410d821a365c0848da28c2b128401186590beb45047308de92afe044c4f54305860a360a2ead7b51b2d043608681131c11171604a80990ae637122d9c76707522dda24acf55024a1252250c4a10046530c7aa8125062d09be13782631fbd1696221885a8b4336046bd85131a5514460868db68943008c01e964901aa028c18b44959d5e0c3c7fc4317a89e0c441878ec08047408c18b8f990d6a008c88b8939014e09ac12e84951fbe3f8422d8fdb0a221bc47ee847f16c91256011826b20ce008c12d950a86d30da46e1826f1f5d0da613582691bf50c5e7cc802304d237a2163cb2304d209746e5402386d2008c6ee82c7055a24e40199117233a04dc7a042c780460da46ee82c70de240d481c903b0d6e3e2c49c94d71d4a0ca47e18317206e116c13e903308fe300218bd03920761adc2fc8615094240cc18b8857234a125479d903c862f40e481d86b70bf220ec2fa42c792720da40118ddd0066445c05382c68047008c49c8317026e3d5218bc93900661712011c3691bfe008c18b8da280470da449c8023024a36da011c6b500461682250c43f0941168637886a280470da488b8939014e008c6ff851180660b1e09d80d480470da449c8023027e04ec6db40238d6a0da488b8939014e0b1c15680d5004600cc01f8dc31bfa243c33584078bf21ef2163c515233a00cc6e182c71bf90e9e2fc94e90d010da602f8939222e0da41d385150a221afc20390351f1640e481d9037088a009c2fc849510ae21643ff877f0f4a40cc01f919d020a509403885a5008e168475244078d7e017c20385b3062a16942d086348b67017c01382c72126425c08c84450be61b04a1288590b4a1dfc719863d0b430a442ea45119272193428a91171272101c3238faf0b663a642888fab007e51ac8ce4511888614421d3c369055a0e9c7c59039207630d460e43a78d6a0da4377805f05222c7a1b4c93906d21bc488b80a7074e40d47c5903920761ae42d082ad01b62d9401f847f2065168681d90350d7230721d3c5a1074d16be08c810d1d75168683582ad0d6a3e6460e9068880f426c1638fb286d30da488b840720760ca47528327206216847a04407880e0c541898ec0880f445c18a8407210e16847b6436986d219343238f988b4b16bc7bb436986d2408c2d28eae86d33e641b482ad02521c4481c903b0d6e3072388c6a30d6b1b34362909a8d470ce44f9436986d21a8ca3580d88d470da43268515058e036409f8f6a8c9b1a3c7a046478a2a0b1c834463d9d4a0b1c75f45b3825203622d7cfc3058e3f821b4c3690b6616bc7e18fe3062e3a7231ac3171d3117d681c916d207516be30f82550b5e00142e2d459222d16ce88b8f951f86101c7ec8f250b4304a40538e1486d3017c143864d0cb219043be85a11f32418c1b485af827e3a342d28f4086d30ab411987c10ee617fc359805f222e169c1b486690d06169481c4369814e08aca6392730f2a163c27c80d5096a0014006803b269e2adc2f4926906d2086476445a79d82307475f45a5862e41aa2d0d62122cd16163718585082e188498a457f8cee15ee16d93bc8a6753ec8f381e88a570504292c2f501b1147e3728b2e8a371b6c8b14511805217c471994230d81140e375845f0911128623f892e88db11b424dc4d50941125635a94fc891b18341778db0818f027408580c6805b00b416684850f9e44ac066446d88da134c52840c7887e031a244c1470a01031e24085f1018d11ce2f684852f0111b652d84d9149110d6305932a885b27cc5ad8067150910862a989ce882f129c87e40d7855a035a1efd04d25b50f5e1f583ef16690ea62d58752865b4fa466084cf19a90c362678a588613038c07589ec84af2c145818419161108de8b782aa83cb0ddc2cc41d982a63daa0e8ce611f320ae47fc41cb9ed61db478b416d9cc23e64169906882430ab409085610b52481497584f5027e) (ReplayFast.packedGroup 6 0x216c43745c58d6a5122065c0cb0047018c01142658e661cd449e85c484c7436413282631bf5249681182631bd1125616384951f151856024861492475c2c10347d182f224c231fd4570e9d18467f086cb1fb9140e6db823b9c3a04547b34239847608e42e693da84bf07f410d40cb8a06089c065825f0e9e184431f8705229e08fc00683590fa205248ff871b0ea630c42c684f712462494493cf690d8e3daa492c44f29a60dea491d57f0ed524860318a848fa31f443b580630ed22d8a3b5cb650ed6338248fcf670d963daa31fc5030196097ca4787530b5a44f43d68359026a0d5416b863f121b018c2d947ad91961f4448e450384be032c3d6850311fb018c99c8b1c8a0723f42818147121a24760318b6489cb523c272864a8f5b032c1ac44e5904a050c45c40cb89ca032c16b92dc81971d3c272822b0f5a139412f806304561d3c35385030195246e6fe84831b2d21360988c7489cb13941a7825f18a5139612f830709ca089c3a787ad8d4e192a2ffce3b1b9604547ee44e584be0c1c3a785a504be0c1c3a7861109ca089c05f86e10dc6262cac685ff015e3c922ffc5ff015e228c13381be8bff3da41338db689cb0d4c156825f060e1d3c27285a5806e515a272c6b30f7a1b843718ec509ca3f8471d8fbd0f96372c7ee85ed004a027c33684832cd5139613388a484bf1eb416d857f09ca16940938141027a04e4361857b131a1734258952704be303460285ff097630023d6c5a5027204f40a084e50f5a0ab4176825f0e9e1d4c2d6884d119621f60318b1e909b54b409c813d020a523c9e4935522ae10f46db8f251e2e3d94024951a8f5b22bc2d246c980c62dda2d2c35909cb139416d857f0b4a050409e86ed133a029c8cf935a8b4b538c272c4e52b9a1d3a272c5a509ca1b8437186a50d521b244c594b30032002c06a46c9909a192e03187ac89cb4d5427285a5827a0d3c43e44e58d660d4c156864b0dda1f8c3a785ad2a5a169427287bc8c970d4c3758f7b0d92192c3f187590b1e19ec929935d00320352364c7592792308202cc0590d9124563129515122a095248cc71d0e7e15bc04c4915801e479c86d490f9ba637f41608d968bab5d1c2ea93368a07213447e850308b61f4231fc90f0c7d1af635e90970d6e4262487cec50d8e403418d8ebe8d7b1af4363909a921b4194365906892133fe483482bb1f31097e7928db704be3c5a482d4f3262e0a32480c4dd1b6523f67e58de904be3e62465c8cb21261b1c84848cb8d961b4484b46c38d86425435b90928d871b0c365909a9147374c18c8df49113232c451484d9112419a40bd08f1fb60ca475c47a99bf2365c0858da28bff1ea47ee45a5904a16942ff908d211e30746fb45ff904a08cc2ff87c10ee6213440b90cf201d237e465908b114711146fb489d91462272465c43f088237ea464d4af1f95231e7048e9d1d7a17cc74c48c5804a2a4231bc6371e49230e84b8faf108a39d245ccf171e4a09847b448b1869e22be09e871091573564691831b1aa920e67b48db71e4a185c41c48a59b460c6c6e948a391463a7418c8ea091470c9418f8fbc9143370c6fe82bb1ba5227675b8fd906364012449cf7f1eee0c6c74c488991123f2a3d5c7ab212516967d88fb31f5e370c2d28faa911f3e64833826d1bd122261308f988fb71f6c71d48239cf238ec18e8e4090031ef405fc823015e02fa3e8c7d12126200473b46379c3a17cc78b429f90a20944129829f0eb2172ca4d45f38c2e17cc31b943129cd209641290d0910f42641948ebc910b3afc70482d31d3121be7d4908505a639ba42ec25104a6003ca9a485b815e072a3eec7dd1fc121563ce8fe0904b209413082671b85213684d900d063a3f8241dcebf1d320aec75048398be609b4a998428906b0c8c7b6482d9ba637fc1918da2904b3ebc6fd825f1fbd02fe05f8f24904720944118fe30632403a412d005210e0c747ec44e5a4621394baa4823864e0c847de48178cd61a0c42685f91f5d201e25a892709f12006240908c8fcb3ecc1948e988fbb38ec1698f768fb739e41948e08860f0c1c62b47d7a1263eb41698e728fa358d4241847f1ce11f2e7ee8dcb021e3a723dec7bd1fc63ef41918e9c8f7b1ef48ac831d1d811ef680783291d411eae80482bb1f591ea684a83291d751e767bb82bb1f7911ce04e810708e51d0e8f382aa8c8f1d945a1449584be3772060c0c11ca1008e0119022860b043c75240238752008c18287430e9e191c3858b730e0a1c245bb88f70dfa12546188b6d16ca12ec7bc96e31509191e1828743004616ca0b8cb0d02e22d3a011c74f092a1a9c3de80230e9e1aac3a985ad0dfa1a74323884b0f51191e19c86468f3706ec0d98548892b089c1159116860b1f2c3d5879b00461d4c2d583050e9e1c149e48619045619dc636879c860b125418247cb8f560cec2d947ab8f36008c30c87ab0f961f4488b89770f391f4630c94bd2e5e0c14006879c8f974f2430c86630fc21ef619a87ad96421d9c58e47ab8f361d3c37e80230d3a195c42586ab0ea616ac2d687a981961ea45bc8b6b16e220c45ac47a98ece2d743d3c11b16dd1e8e7b58f6508fe3d9a3cdc79b0d451e76115867729651e6e01186df0c9a195c35286ab13161d4c2d586470f36445c1828283007a516c2d7479ba79208ac92986bb0b5e)))) (q (q (ReplayFast.packedGroup 6 0x1b841ac8305827a3d5216dc2db027a20d479842db80da09ec0f19508841f1dcc867410d8d0e171c34540c1821a03020fdc2ad230907de09b941a83771664ab980b121b5068e0848e8c82db15c410f406d80da008a065c305206901fe2888f4080db3f2c036807f0196232c0a489268197068c065807f06961454082806d04b606ec0b6812d026a04c4aa281cb1ed207ec7b585ed1cc20094a1284450886480c844416da0d2032c036807f020a0d441a581a3037605b413f81f7278e001ca3741f78196096c44387db1bd217b40129425121a10f42218739102e1c2c89f416d82da14520ddc3510696049c09e857f11423a320d1c0cb00fe0d2c28a80bf109a23220b1d009294e39ca05fc34b115d01fe03f81a300da032c05f88cb0d7a058c2c294fa82c741a435e835705ae0ab42bf88cb04b61b1c75e8e751f5e027451a802b0f7e1e143bf81bb1bf607dc0b180c883ef12142448457211506ee4379726817f01fc0d181bb015a02fc03680cb041e012cafc8f5501fa02bc10f81f7011e1d7467d84a90e464be43d6420f819601b40d1807f06ae0b5c14641fb9b6e37fc057885a8377068c03f806d01960d5c16b81bb0456292c7aa821f043a06cc03d808703f643ec107801b21b507ee486875729e506ee14680ca82c7096c6be8ebd1cea221c4618f69020e0c94848821f043a37ec841808f032206ec27f84a30eae152205fc07f03460b6c1ab407f80da23240fd81a3110a2324065807f060e09fc05f889302c602bc404823b84760c647208115201108ee84081151cdd058e404823a80ff232403f8163201901fe065806d034623240df80a301be02dc19886c7110a03643648327096e26cc08e879110924ebc05f84a709fe03f403f856f0ac61dc42d943278d8e0ab4051832704b6535c44987a3015e24e47bf90090d0250c43f5432785da44920fdc8cb10121af20dfc3a7037d068e83480cb069a07ec0d19545064e02bc7aa43a7815e3da20d1c1fb0346032c1a686b300da096c1d3827f14961b8ca398de912560f242f68e61118a41921e4cebd064a420c7b483c51a0608721d3c34d0d8614520fdd0690196068c1a685151cc20b047fc41a3819601ce1a680d880db032c140806d00e60d2c28a87dd027a3c92039c06d01960a1403981a3074e0d5c16d83c903f618442ff888487930e9c065806d00e6068c1ab82db055a3f841e48406874f032c036807305023ddc1428dcb1fc2096c183879d1f7a19b440088090c220e9ca2e877687931adc7f141a3850a0a041a686eb0a2a1f7442a80a70af64ac47929309260e4d3c10f407381960a140368dcb1d3a011c7f0828103460f2420b851505b638ec03981071109105e41d83c9819601b4140834d0a2a03643ee41a3850a372c74e804705023ddc0138fe104b61e7428a8907069a1efc3bf83c9034618421e4cdcb1d3a011c44287cb0347242c792406d80da41a20b1c319210a02bc7b5406d81960a1414086b502c614541a5806d0d961adc1e483070b4e012403981a303f619a47b641fb8c32105a0d1c6cb123e02bc8374073860e1adc065825b03f617e410f821d034607ac0398fb31d3238b430c90fd013a041c4f1849101da1e243bc40738346032c12d80270d021efc3bf80728bf31f9478b80718d021efc3bf802710de01c20fdc6cb04b624ac7d681fb123e068c10f45a79a0237e46ff8619082e368c6db821f043a06441928df50eae57721e4c06d0d6e032c0b1851506961ad4142828105b60f242d3880920d5169e365906487931b2c065825b114a1eac3af83c91d320c6c7bf43c98092009c34087bf0efe242a0fdc0272a3a1a02036c0cb02c614541a586b5050a0a0412d806d060e22142d385f9080e1864a7d841723ce08ec057821f043a07dc0fd875b079214e40e189530e9d101e140866904b63db470e8f170cd6101c51a4669815e1d722fcc3071b86365c2fc8a350f821dcc4228df90d0619a433597370b0a37fa422cd97146a1f043b985f912361a2a2d3c885060e08ac065825b108a24ac2d3861921fa128c3f2821f043a0644ad88cf721b6001c00d90fb0eae577469181071a251f9670e81071d19169e3f287db020e169a495c92b1ce6041c75d492b822a043c70448459a02370c6cb8da3108a0ca41928df91bfe37d43ab8db7043e08740c895dc80db032c0b1851505b62004036892b1012037c28a82db06960a04198892f1262087249cc3190cda3ea41d3945d20fd24c6b17831903c124be12d87a39e2e3cc433683a728ba1e8a495c2851127228c0578db680db032c35a81630a2a0d2c16d82850502096c449806d114a012401386810f7e1dfc3af890b843e068c039c07310df10f4280406d8bf20a1412d88a5004e1a043df87c10efe1dcc03687ab9d760c6c804406d809214541a5825b0ebe087c0d1806d00e6043c485866d1d411d7e3af8e8c82c7032c0b182810d873e641698e6082c7058c15687ab0afe3b7436147ab81960a040b186cb0d6a1eac0a0883a82c70ab476e816290770ab41ab4327a0d60c9c8304163855a058c0658281050a1ad4437892b0afe1eac41d810f187204f4442492b81961ad415688a11d1a04f41ab48a186520d5c09e8f6c910b018c4f9486f855a22842bf8dff0652058c6d1485b864e37d235ac28106a20d34370851501b2310c1948885064e) (q (ReplayFast.packedGroup 6 0x80c081475f8046053404196ff0b890db60118711013619bc357875f06d703c407b80f525de1abc306822723fe1c6c3379163228208d439891c5186218d49af836b06da100a398c5e302f226845ed8993138610643984773a38a4ad47f7475f844e10540a691c505061ce2388c023013619bc388875f0d6218643b1d57d05151d7e388809b0d5e4bbc24f8287011244cc04d828900463444a6791ff20da06ec3a2942084bf097c2a447118046026c33787110e3b1ac430c86b48e23008c04d84a70d010d361a687110ec65bb2388c76514dd1b4e0318b788d971eac7ee46c38cde18648b486b109564b82360c289050e1864b0e42338466394235ec4af0e8a1ae629b92ae8d6f3bac360830b200e3b9c28990108d6b4dbc27b468b8e36317a0adc15b06dd1a1e8e293c28d0702bc2814681a98a171211dc23b114519ae7ee900906324202334cc0118162ff4b238419083518fe8488df90886422231bcf690da63d02308c6110daa1b4481b46358df64302308d0350da64242196ccb506590c9e19387370e0a1f448e245f9813a14522f9cdd30572370a106c29f0c1a171a084c20d021217e2288c5111ca1171e14f8263006e08fa2d3c12b0d723d022c2c2b31ce5106e7388fdb1f5617cc8454197832e5d4220ac413082a26fa106c5851c1106660dc80ca8137026c01181990b8e53120ccc023013608ac2e38199015a06b49aa841a8333169c011809b0c2206e4339822b0eb2032c9298515041a299c0cc46118b8e169c9aa948f053e192a2e3c0230b8e026a2fccea5021640d22e3c22b06421a5c00d81ac8b4f008c04d85c70c1a169a2e3d4ed037216be339822b256d169e011809b045619cc16e94ed037212542d785a706aa0a342d9c1431ea916be011809b05ba0d5c2d3c09b004608ac44b44958c024ada162c67303b5066624a81991f8640ec1948ea483330b140cc45859ca204447394511853e3f0c7c585f3206d13fe004836e8347068c7a044959ca238ec1898e0885b718dc7b442339f160b6c7529033005608cc9ff971a8213045c0848eba8913135436444819a9635741628d12864f1c643e89232862b0bbc89d426f806e0c9a04dd3550135098e131826f1f850b6e81984812069026e04d82db006e0c54011946f044e106e40780ca85b7106c40082db04de0a3c325426f84c609ba20dc09b10020c5420d84890046171432590f9221212540998f548837106c18a880105b613fc362906a89ff0d3441181131bd112563ac85430a72089c7bd84650196480a17dc2fb265109be1378dca891324947e544578d2e51ba225c6351bba394408a90348837008c04d82fb01b10c56011809b044e0c5420bc9f706410c56011809b10021ef420b86970a2a0b6c41182b30629105e01e844a86d30bbca3443159f7a0c54807409b86d22004899809b0b8a048c14344078d2e3e1428a43698136200489985c501461e52149c70505250d36538876714d90c866128758862f182482f42c7858e44ca076cfaf1cea0ae4805409d9916387204dc09b26aa192a04dc80101360a7c9aa948e81372004076809b062e27dc011868d0d264d5404e92b6862f008c34686970d265d2ca5b92b681db008c40080ed0b890b6e7e18feb063a40ea163c69701b10a7e3c68fc3294640da13dc495058e3f0a076c6970a2a4fd405180ed02464962076c4951f723dda065c699120502764968767126501c68e2875080db0c5c45a402786d23e2c6ee826d206d008e013802280b716bc0658ddc804f01b40139137053e09ec13c805b064215fc93e84910d7e0ab41a5853300e23ec484b8dfd05b639dc75f8429008e07ac04e81070f761e240764071853e01b4013832100b61afc1a582ad0afe09e413d825b226e0d3436388cb1cea37ec75e8faf008e041c038434d853e01b4013832100b61afc1a5857f04f209ec442834d0e3653cc10f83a78fca36da1a6c05b12190c86036829f04f61af402d93551219072e49587a880b70a7c0368027226e0d341a88515039615fc41e954528e649a402d41cb853e0d3401389cb053e0d3428a835100da009c89b87590c4e096400795430546226402dc21d0395016630f950900b6016216dc21d1ed50a7e0368027122a0b6cb10806d053e009a16dc06d004e272c42e41e18c4a5c749e3402780da0784013830704e6189412a80050c7d07860368027060e078419082db060e09cc20d8135229e1eb2193d4f10e7d0c860f0806d004e0c1c1a785152a761bb40a481d883c3106c06f906b1ff20c847aa81e104390b6e114861f231a06e49798753110652ca0f1d509000a5cba013c02720d101ce3ac87272679009e16d806d00e620a41d381e3004e01540f492772bd5078e09e81e306961c420f1c8fd06aa0bb41938db6804f0e9c036807310520b6c1ac835704b609cc15681e3080e1b1c7d78dfb1d7a009c34080470f7e1dfc4858f68880f14049b7890c83c701b431288cb110a37a4203821d24ee078c12c44079d1a043c7b343a7916201b41d38273069a242428a43a780e601b431281e304a902fe949871d04b101ce16d8073074e02fc03681e307935884a1e43a7874e04e41ac43a791fa0d64093813d06aa0bb44168327a5223da2039c2db0dda050403982db0dda05040f1806d04a20954394875885b701b48c6832705b63aba193c06d04f6) (ReplayFast.packedGroup 6 0x15bc30c866f2f71025e04b802300ae02141aa82ef041a050c45c88fc841b008c042805706aa0bbc055416f882a1ac47e291c50855025e04b84150046015c042809b0cde18648b486b10ade567c21b858f29c201c4385800b0b66569a0a7c06311e1025e011808500ae0d5417781470136025c055c82511f9025e3378619264a45a2042c05700460214a47820d0c95021604280570136008c8ff814f134a507c04b871b0e560ab424780ab0c221e0c288816f009609ba0b7c44b04c6285a055c71b0cde18648b48e950d6215bc2558be501564b842fa83c6829f008c04d871b010a053c2e5860d0c121cf489994e10a6e5d1c9e5414f8046026c0429163091e053c0b7810903431844442416f80ae008c04d866f09fa5d1c35785c7064d053e04d802300ae458c247866f0c3245a40a78415238a538497f86b0829f026c011805722c6021428f85c505c603c613d88fc810b015c042948f0c96098c2d38057010a523c325829f0046183413180370475021604d8023029e021404bd5452482458a042c0970046026c02b814f010a1c6c39582ad01e2012c095826f053e05ba078c0970046026c02b814f05ba02164d291ff0e3619bc300861922d2465c358856f091e03c474a825f2392021421c94fb03765c0c0d086b684bf19bc30c86c302a210443b9414f80460c5c04b80230136015c38d91ff029a053c12f91630b8a0b8c16d425f8c0218648b4919723921184229848f1d2a097a04bc0570046025ca47864b053e098c3068037025e08ee11e82e30b89025e011809b0cde025c253871c812f008c04d80570476025c8b1860d05b70a7c47e40978046026c02b823b0d6a008c04d805704760b6c357849f09ce0bfc22e80231a22533c2478699055a47fc3958057013619bc17181bb053e19a43a2832702f248ac2b980972e05117602b83c78ef644ca17fc0230136015c11d82dd84c623f216dcd551a460c4c6ae423b8cde180430c916909ce11740529163091e5ee20dfc50d03761d6a0b7c63705b5015e011805702de0bd40df812706ad06fe011805702de0bd40df813906ad06fe011805702de0bd41ab805702de008c04d81bf05ea15fc1b2872d232e182c30494e1294a14dc2a1873d1d8a17e436541bf85ea05041ab416f80ae026c011816f05ba53b42ea835705de1a64404823b05fe3d5404d802306ae2024a7680af037e19ac3ad86d10c421c841e3836c85ff1c6c40c873926de53cc17f8705120a5b840068c3084770d5c156823b23fe02bc3958f671ed23c5c36888388bab015c16e81311ea90b7602b80230d020d5c16e88c8885f140434c871b0baa4cdc34592b3082210bc382800b21811a0602b85b3119205bc01194c5051917fe0318b7a8bf31b44233888919a21d9c666442ba9c25a320b7c0570136008c1428619189a05bca7684a7085617e411dc34d0bfe1a0c11d45f98046015c215809b0c3231340b784a7050a47fc32d80af0a0622147b3846d061a36ca215c057004605bca768281069604c42fc416f80ae008c04d8619189a0a14300842b06ae1a0416e816e8d03008c04d866f039610541a684a900e2226c3b4889e8953163c35e416f8c32140432d834d115622741d38757225a05ba215c34b232d015e011805727c621e421544899e4a3d041858f308857008c07a8056878f1b243b389c8878b1d9c5bd423380c61d943b48b7881eb3a242e24057813603d411983c72266015c30c86af0c42184435d848880af0f1c899822b013608cc07a842b29f6551405683c52512015cafc828a878b008c1a6836d08961c8498a95f880af008c836809b2a8a1a64a7d866f0d6212a402b822b0e3647fc34083c5015606ec39886b78e8a18d2215c023013619bc35883c7226608ac11980f5082a042435c834c878f08cc07a8023013619bc21586b10c3218441e34489821222121e3d4c50ed6221436484d5078d10ae011823301ea5314215834d078e112c141861109121daa215c023298a026c35785c5095612a4360936f04661844011809b0cde089c30694c522c608d42158731299e47147e2857302ee1dac36483c70d6e5412360c023013619bc07a8233044e1834a6285c523fe1c6c32d82831d2a02ac398844b26fa471408092b502ee1ada119c0f50046026c119913309fa507c28086af093e1a041a680c10a3e0a22340c22b23fe196c3458745204e06ea119c023013618348b180f50046026c171941f0b8903d604d80f5004608cc36040f58046026c33780f50d621864340841b051d103e6618ccd19c212e467643c78eda40d207ac09b004608cc1e386af0d0212ac07880f701ea18341139163046a0db428685e30e420084207841b82563d52207c1510436063c2a4857122110f1e011809b0cde0f1c35886190ec6026c011866f078e1ac430c94c50b8a04bc14743c78466008c04d86af094e139c2e2961b298a0a221b6c80f218108ce082825b0046026c337872b23fe1c441b69133078e1ac430c828b0c2201dc046823329f602b41ff8102846732e468882ad0466106c46383131fbe38ec2078fdc878f0db4899822b0e2247fc011809b0cde1abc977875f01e212a4a7d95452e060f1c34c86050e4630c4b2387308ebf105435cd1c529c21ae4257436d8e22008c04d836d0ebe19bc358861923fe0a3c03b88190e7214d43a295892206))) (q (ReplayFast.packedGroup 6 0x1d6c8f3904900da3a24038942b0a2901c6407836d0c6a14343a290ad283501b613a834d2266042442080970345015e0298059009e009c011806d2a1e468ca8485d900ad01b602c80530046009c02dd355009e09f405f873904ea08a433786250c7a47144b3800d0125016602c80530452008c44b802300b21a5c28a833320450166013802300e21494011807100b2009c029822900da19bc31286b1069a4fcc03f805b0a02128c03b868e80db008c744806c80e3016401380530452008c0388357069a4fcc0e583a70332025e27e8501086e08a4312807786da1434390816d0a9101c602c802701820d3202cc027004601c434b80d900b2008c038869700a608a49be868d004e01dc37386dd0dd24b740e581010372223c89a820d1422283c259847d142501de02c802300e2014c03b82550c4a025a03bc697000a003c22b81ad22650166011805300e208a444b80710cae008c029822900b21054379862502b10166038865700461a5c029822926fa009c36d80590c5225b4403898d04dd01c6029802300e208a48ff8073267a19bc31286b1073e095418b8605002a30c2038c027004601dc03882f506ad01c60558071004e016c0d040ab80ee01c4013802303a24cda03bc0530452008c038827b082a4d5433786250d6205bc055807684f701c401380530452008c149827b06ad0a4e01380530452008c06093550cde1894358842f05261afc899860d1ac630c2038c02700a608a4011861f0cb64d5433786b10a0212a420a8070851f08a43129391189909ee34c8691266e5d1c208943a84e306e4190420d862e26620d1c1a31c39015e114831700ae48cc48c4097837209c202cc6f303721a4c346897901563f1429b856f2c8e201a013c027012e008c36e805300b2050420a82290641025e011809700b2083401341d1a6fa5502013c02300a608a401388ff0642009c011809700b2014c312946104a9009e04b805300e6008c04b80591322014c33786250d62543c12a801503a2009c325866f0c4a08a402b41d18cde074203bc077095d07463128229294207448b441598d1a015a02cc059012e01cc0294059812e014c011862500b21b7436d815880b3025c13d802300a60d54177862504aa005433795150e4e20a4114869921821d6c286918700b2020c447864a84f7014c04b8023122a44cc30691630c4a0954002843883a3139cacf84150155025e04b8305012e0d441a5851500a609cc01181d1197219cc42982a723ce0fda11dc5f31b2d025e11d809711fe09c602982290642008a137d02320d60c447fc426383f2086a12fc029083d08ee011809700a61aac36d86d90c4a19bc47f82290d261a5c7868c2700ae563428a86bf0a1a08ec9f195410c7a0a447899451011215d211dd3f504ea053204bc0970372014c114802303df1d6406596210c4e0964036800f0359025e04b80f081eb05dc76440f18466026e2ff87670d91025e0298625004619bc11491ff062e025c35f80dd0106005400d874304b1025e01183170cde014c31286b125de08a404b85e3082205e4ab581ef17b610644c9409780460c5c33780530c4a1ac48ff871b0452015c8e2939126fa09dc91592b5209247c44344083a466471431a40778a6e150c39e4057a38a1ce2029c09b00a61aac02b8083004601dca1b80a3000a4f92041c09b0046014c36e80f500af01dc04d80530d56008c36e8083012e44cc13880230136014c36e80970db20a7c36d81090512015a04bc02300a6020c01b8084810701dc029802301361b6c4c586ab0db21b74337844b04c6020c14591331116015c35d95450d2a494a02bc09b00a601dc3558a13142a008c36d86dd29ee015a041c0230136014c36e86db00ee262c355866f044e1834929958d01061aec62484888107008c306809b00a61b74337823b0b8a0b8ca1940778136014c01186dd00ee025c04189911d1204dc203408380a6008c04d86dd010644cc12f8515035a263424080b10b3208ac36d898b0d261d14ac692a12d3d020e04b807700a6008c30680370105025e03b809b00a6008c36e809713223a24078812b824a101a078c09b00a6008c04b8e890dba171204bc0230136014c36e80770db6262c355814d02a2025c89986972a89025e113860d2b1a07fca9e80838d2e08f203bc09b00a6008c36e807701e2048c07a40778136014c35580230db21b7404b8083051644cc03b812b29f602b445681028107008c11d80832b92097e011869700a508ee0298023013603c636c86dd051d025e029802301361b6436e82890136014c01186dd0db6053404180858d2e572202bd0351d760c4c7ee405380ae008c042899100a6523c325829f104a0bd409c835a80a7008c02b80851322026c106809700a60a7c07a941f0c221e0c60693452069014e04b802300ae021410691ff0e36026c337861922d215bc35880f50146014c6b68be4812f008c02b8085041a264416d802300ae0214106809b0c02025c07881230d86550401f823a841b0bd41aa40f18136008c8cb8023010a0ba42e240ab8b1e01c204bc991027603c2042c057010a0d640118057010a02ac04b84e481570bbc1aa4097810a015c011835505de025c09680ab025a04d4011805706aa1a6404d866f0c3245a436186b10ade08340059643047752ec544420d8822026c011805722d2) (q (ReplayFast.packedGroup 6 0x1fcc0b585531065068693b8beb0b562ce45a18a77000647fcbc7834907ce2cf42058a290fde2cdc40e961f060903fe93b8beb2cbe1f8417a80ff02e207bc0d0820d8b561a5c3a693552b1e1a9c37180190016089c11580d506050686543894316b905c6b2f80a511ca0b7207fcb392cca0b6a02dc20d07ca03fc4f5827b13ce16acb2f87e10d2e27b4041874d00b6277c0e981ce80b7597c4f687e1010610cc2ad85b113ce2fac93b89cd13ca5ca41eb81870e2a0d7c02d40ff87a2083407f827103421d940b841a1a34e1a8c1f3840b0fde444c0d08653051d09c61068beb24ee0f4407f82710b561a8c1eb840b0fde495c40e83272c3e1d9413c4327860a1c540b6c16d1692288453f416d864e11c407384992b7e05b42f5430580064d8459d428f8eca2d3a07fc28f060a22dc3f0965f06820d2c5cd80ff08061d7437183391d4d0d2e5838b4907ea2cea1a0c1ef234e58841f3869d06822c1c5a481d307c10d06238833901ce5e9c205431783a62b52182c7e12cbe0c1202dc05b1aca1e5a182d27717d60c145a48b3b16aa29fc19c812a860b49dc1eb8beb03de11c416d87150672039c8599257103a4bec5a28a2114f50b6e59b8a77086645c2147c7e12cbe2d1c5af8b53051e2c140e983f528c61c9c59c428f8fc22d4c5f5927714fa2ce41eb8187126d083648b80d9862e083415683d107ca16ac8f3977701b2220443f89df13ea27942b5871b23fe0a3c90883b90c0a5dcc61889ec81b30ab41f285ab2eee22dc18b820d05b6036406183410d460d5c0618d0b055a0f9425b85ab07e60c1472983bd0772235c2cc8e4d069657843a38cb9280a17848a68e5d0bd218341c08e28869717fc5b6849f26a90d062d59777055a03645878b0d051e15ac38d93550cfe48441ab91631cb50c9e26b84bf16d90c5e106827b05b6030c15683e50b565ddc45b84b7041a0f44147831707e6102cbdf87f4862f0ab41f285ab2eee0682182c3f304950bfeb2f80a510fe16044fa42f5acbe02945b788e90b010ba6b2f80a5119a1604587420dacbe0b6c15683d107ca16ac3f091e72eee22dc25b820d13be27b41a389e4841b0cfc1068097160e2c04219847107de039c3ba8496841b0cfc1f9830904190b6e15689eb05b62d941a1827116ce47fc1f383d107ca4a248f38b0516720b8e3db850685bb16045b342db93d6597c5af82ad07a20cfc1f285ab23ce5ddc59c977316090b1e1f697ac853f10642a78433072507a620c85a303d10a4e5438b5116de2d744dc920c851f0d0419f89f284fb06845874279950a27cc13c800284f71d944424279969e04ac5ad42758c8e000a106c40b0f260832138c76516c909be38f9293032a117c22790f31c3e343a127c16125662dca125c0e52d9a1e2c106c0c32d8907be26884bf16a90476061867f023a206c24541d18aba074203bd5d900ed07a6219881283a3168c0b5841921d6273a0e5c3332ee629fa0dcc18723b9068e1a38b6883431d94586419984962dd20b7cffb0a3105b65108b4e82b318cc6d5412b830e0fa4a3b41238c5a1bb2084c1d3068903e63178b3681eb018c47240bf80c62c22055c06313cd026e03189de812f018c581408380c627a2040c5cd285901fe6da8cdf1c3501deabc8291050e115430f911080e71c548854071830e0fa41af90bd072e0ecc296831d22e9016e38a8a2080a7084c02940578222045c6c64055822a3812013c0271b29014e2b69342804f527c6e840238046014c013805700aa04b413c83530d2e0d6202ac02300aa015c0298229112d0156029802700b601c4013802300ae53b4029807300aa5884393875b292e02bc03b851506ae049c04e407786960bd4281834c80ab014c039824f00ae009c011918d00aa1ce405f83170e0a4d54114866f051e05e48f392770f1d01ce029802700aa0202038c05300ae008c139836880af014c013805700b753d4039405780a6009c011805b04ea015402b80712266020c4d44071a20201fc25040578452015c0978c170a663dec065405b804e008c038805b012e01dc1634097804e01c4011805b00ee04ac89940778d2e305a02dc053004e015403b805b2bd6020e93b808183d250f202dc05300b64fcc0138077024a008c03882912c02187c300865d2c421c9c040866f0d621d6c8b5970101e901fe299889880ef009c0118071226644040298c1700aa1a648f3853327f216ba038c07100a6009c02a8229004601dc03f83212c424fe203fc1e90d5649dc07f40778046014c0388229082e008c0388697004e014c0f486ab24ee54f4a37407180a6009c02a83c900b6014c13b8023004e525c308809a80db237c31f405b80b64c9c02982290d4d016e029806d00e2016c011407180da106c013406da3fe009c038960100da014c011839f26aa1004337860501f2155a038c053004e015413b80bf00da087c7aa406d80460c5c0138053045201b4b008291049e259c8f39101226604a421a91ff26aa0e7c33791970e62020a036c053004e008c9aa866f0c4a525c1b586b080b3018c5ad4057824609d4899402780a601640138279105201ca013c05300b2009ca87862500e5009e02982290046015c138802300ae1a5c02c805304ea009c35f82c680af014c114802300ae06e40f7405780b2014c13a827d00ae013c01382290046189431e872727e6) (ReplayFast.packedGroup 6 0x6e0d480a5001a142c20980150036017c049856f0cb60cbc25b84e301fe31142ac85b7108e48d40d3817f030e152438f806311b5006e03181a9014a1044006801f0036005411b821f043224fc2b5962b186e23bc47188db00ce061c5c688e6846f06a40528411001a007c00d8015080e24fcb15817511de239c76a88e28353018c0d491d3014a178c38d92d306d506a60d48236869310240114237843a029402d895b09d216ecac081af2a96177c2f1801f0ba20dcc3a9869b046e0bbc7794237aa9600342f1801f06e608dc03183491c01103e03184078bc60daa1a4c881069223da1fbc187277d0426393810887271c9c0ca95ab07250f1e0318b62878b018c5af43938e4e148c2b38393117e0f1c11983c4878f16b402d8753284e443c9cf8758878b018c29183930e4e0654ad583c90a12159c76983c7117e0f121e4d27723ce4b3478686a50f3d0f1e2d687270d9223d402d92050ea6509c3ac84a321821cb21dec06316a10ece03188f4874f018c468439787a62d3a1c9c5670a121ca476986230eb10dd60318afc86db0e0478a430d931a166204ecc8b291a027213dc27b08da293c1868a6c86070c0ca20436b8ba217642f385df18d90da60318a7686b7018c4fa427b893609ea1abd66d2d9509ee13d8ccd09a233821a5c187241e15f486543418c8a5b7a197c4130822118a196d3470eb10c9ea0181bc862f5be458c430589fe2c9a181c0190016035424742538b9e0dca128c25304a2175c008837285ff018c59042fb967e2c4458542f58f9a449c0e18011249d0ba6a2f90ef17ed0b76515851485b71a5ca54834f27dd0b2e2b980f38d4e4aba070c0e10a3a03ca11bc01f08223672050c191042247d411b954b01410a7e8a082ca852712e414f424b897e092a0f4c4b903d109f6196840e84f70414480427982520bea090c05b0241022e2b8808a83a30cc40e8427580b6482a0f8c1f102e509c61a785ee84df018c5d3425780b6255a121c59f132d08de0ca880a81435ab4050420d8a1e1f620d8c035036107be6c4837483bb121440141d1848622520cdd51304a2066c937416f81d605ba0d0c7470d261a34a4241718a8e5df43ad416d96722cdc08d8b3a82130654ad540ff80c623ca072c063167d03660318b0a817f018c5864071a1ea1f6202dc06300b60394ac784eb096e4d5434e85ab24925d64bc7807114fa29ec5408a7f08324d942a785a3021101c602d85ab2eb2492407288b326aa1a74ac784eb2f1e02fc8ff83e700e2036407f8b6916962d5c4dc952081ff4a2c0b840d9968e4a2c282407180b616acbac924901ca22cc9aa869d2b1e13ac06c91d3029203fcbc780bf23fe0f9c38d856b24220f4448b83e30666458c205874d0fde1bf4889807110d65a240758b68817f2c145398097160e36bc05f410983d2207c33e90ed26421d3207fc71b0ad6479c3898177186603fc084816d14fa29e453f81d30b1105b60c1816d25162d1c0b8c1d1168905b65b48b4b1d962d5a084ca7304ae02fc19d816b1dd903fe5a78b0d150a4a2c5b940e581fe036402d85ab24925d641e8810904ea05b413e817101ca1d945438b5103a64a2c1a28b750d8a4814275829282e32d3c1fa85fe82db16ac92482152aa24bac8de918b0b8614d429d869d096e47d4bd2859903aa01840b6876528f23d3a0b6cb6516b617fc5b6829f16e504262d592492eb249dc8d383e704fa04243b28a872a4a2d42084cb65169e2a145ad81d3030605b40e7920509d62db207fc05b0b56492406c897523ce5d6413e8275031a03fc084816d0eca2dd454381d116b905b654285ff2b6e2dca084c3e3122e16ac284920525d615848a48f8d09d6052445e8b3281ff2d94072c76516cd036602d85ab24925d64b2f92d109ea4b148f5958f0a721d643ad869d07ce03941f286970e9a1bf407f80d9052604245b48b4b2cce0c5a084d68f14f620c453f40ff960a2c3c04b8b07106202fa072d65f00b616acbac92d1258a14e43ad85350eb21a9411b86a912ee245c1f183bd07723834bd28007003202a49dc874d0c3a305206cc50510d629f2038cb0114ee21ac59e405b80b603641e885ab122e01c445b81dd096e03944f5887f13ea279c4ef871b23fe4d548e981d30432100c56a929309b627b487c91d881cb016c06c89170a2a0f4403880e501fe0e549718b0f16f62d441a4810881ff0f4402d80d9122e01c428a80e501fe22dc2d581dd02da15ac38d91ff26aa474c908821908061a8c92f977d2d5a4a4c26d8705186213ec5fd826f08be113c1ac8cfd020e347a0b6c4b7161e2dec5a88b430692074c1f687272c422a8c34e8a870ca62b542b681950f6a2dbc50584a3065e1524121895e81ff2d945a38b050692074c1f68dac81cb1f8417a82ff05d205c41068b5d01ca2d447fd938280e32fac93b807113ea279c17f89e5139a5e3c1f4818702021a8c0b58553251a102a038cbeb0a2a03fc0d081ef24ee2fac2d580710ad61c6c8ff93552f1e474cac7888d24220f9c34e81fd096e1a8c20587ef0fe21fcc3fa9257103a43b491a886702da128c271854904f2143450e8c310dfa23845fb88ec82db05b429885290a5a45d453f93bf16d101c65bd8b51150e135c1a483e9081604ac3f78b5d24ae1f9c40e961f00e22dba0f7cb65168e2d9c53e834907d25e3c0c3840b0a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ca2efc3f11ead176e198806300b60f445bc82e313e20d4413745d9972214b439c45d584561d749e485d38cee10ba2e8c5ed0c2e099c31c45c7a6ee382c0838e568b8b018c5a6451586762db2236c52320250ab6156846c85530ab4154404d809a1452186c2ad061901a603485148af30ab42bc419f855a067a14fc29f0a2916ee156925884730ab411c442b88561452162c2ad058916e615691968b6f0ab49e645b3855a4c2228dc2ad0a3509c613885148197032c28a41ad855a06b22d8c2ad22f116be15694888b4f0ab465c459f855a3ce22c4c2ad1db11606156914683b70ab40ed40d3855a034a2bec2ad2531159e156952a8abb3c2c28a4559855a5a2a2abc2ad182d15261568cb68a770ab48b14533855a3d2a1b2c2ad06c914c61568db08a5b0ab489d4529855a447a292c2ad2285148e15697328a3f0ab4acb451d855a2632288c2ad0c39095e12b85148a170ab4ae44503855a57b227fc2ad208513a6156953a89cf0ab4a8f44e5855a551226fc2ad278d12ce15693f089570ab491444a9855a42a2253c2ad233d1286156911a853b0a7428a449b855a446224cc2ad10c90906156824086070c0c28a44978d22145224ac2ad21550bbe1778514846b08d428a42eb85d6145217bc2f70a290b96172851485db0bb428a42d785ae145216cc2d90a290a861508514847b0ab411e4353855a0d4a1aac2ad06a90a8e15682a281b70ab406d42a7855a0a9a249c6990a290f9615683e4819f033c28a40d181a21452006c00d0a29123e0318b7289173a6c7f4448987ba102a171c3ef05c50a961568feb2a56210415294c888fb356423e82b1055e352a23ecd5d056e351a236c13924b111765a6835f167d115e031947888ab115416482b11b2111566c982bd1b9d113e0d291270311037606e8f7c82ff0ae40bf444d9cbe0ae47c9444b80c6278221cc67705b500360069440879300341e44435801a1132217c00d27b1068600681a08857003431a441f801a125220dc00d0d0d0c860068320819b00340664417801a1a82138c00d04e1032e00680ca882b0034b4f4413801a3542208c00d1a85103e006958c8813003461841f1801a07c2203c00d184d0f8e0069438874b003478643a3801a5d4a1c0c00d25d107b600681ec86f70034933436b801a5d6a1a7c00d2d410cbe00695c6865700349bc4325801a4e42191c00d23890c7e0069252860f003487d4303801a430216dc00d0bd100860068020858f0dec9a8895326b50a2e1dd9388838b14d42a081c4821304243eb4237a1220b5473e410982120b4416a8e2e836f096c3188b7b0c662d720aac2b11b79013634b81b70a761d2c026815b187e05540b892c6809b06dc2a393f30eb61d641f193151b8e0eec28a804d05fa465c599828d06a908a6a5081e19122192a0dbc869128e429ca1381b702ed06e60318b04836f06bc9a841a9a19a49a4a6d41a7843a06967688f6307163c520c4ced1106e3c520bacd491af20e046b34019989e00640ba417f9cda0e0472f41799fee3df41bf8ee480330e0c00c41759c7a38420b9d1af256a05da06ed00307023fda045c08b02e605fa045c08b1f460d3c0bc80dd1f3605d40bfce9702623c520bcc5152a560f9471582d51f31037628a83bb1f320b5471581390282049c053911b1b823e7c74b8fa509c24bd47ce408b8dd253b47cf8e971e2a05cc0bc8fa506563e6c1948f75069e0d4442e83a50746352406e818901be145409e8e2b02fe3e6416a8fa310a6022c93485b5043606dc779417f87760f92045c1431b8205cc0bc8fa506563e6c1948f75069e0d4442e83a50746352406e81890a6e124c25b80df131a12c437388531f4255cc93484450b723304045821a82e70d3c28a8f7d06463e9436e8173182905e61a785150dba15fca398fa31c560b540ba8f9907763e6a0bac351069e0c7c7be832506563dd40f08fa482e704f478a415985da09cca93414f9f0e0b3c72541099f6e0b3c73f40f587063d8a032cf0320b20e0c83e401d9a9a166200cd4812039004e0a98f6e8017002c19880650ece1da4031822b044e08a447a88f906660ce419a851510fe0e9c34b8657155e3c24145400b80ca1d9c3b4806311ea23e408491ff07ce018cb8f88e900ca0074005801900265e3c47790e1097603d2084c22b044e002c00c83d107ba0b6c28a40938b3a06e2032c14f00160074032817300b6089c1168ef280cb018c02d8065042623340bc810911b2056443f85ab012605d20bcc22b045a07240e983cd11b905d60318227003a002c116834507ba14543f188f50eca23e4544817b1de5024e2d5805b06620cfc049851482b3085c03240ff8dd20c1a052c3d3058d0196975805b044e0074005822d02f6019476b4093801a17942ed9759060502461158227091e4472032c5e50ba6474c387401f859e3e0a00dc3e7234e2e6a00ac5ab2c3d003600a80ff00c600343b388fa802b0054b2f80a4802b0054031800d0eca23ea00ac06311ed00360068015081d003600680a509d6563a006c00d002b5c7c052400d8352003403188a8801b0054006816711ee177c2f185e70bb217440bc81a923a6223410c401580c62202006c1a9014a1044006801f0bb2174400a801b0122018c47b88d300ca069491a8847012624fcb15817511c619840ac409381fe31142ac84df0b6d) (q (ReplayFast.packedGroup 6 0x3efa025c47f0062043443083c1224244a475590a50f4a107412e8de7087a4074025812d0129043608686890d9e3fdc16c901c8783218443191210f0a42941db825d1cbe031480e43a19ece38841678f18873b444c42187b517c230bc293964a871759fc2d281c286ff050c09b8e2686db536c4a9979c86cf0cd41a3c00b0d4d0d1687b9354866b016c031807316161da45864331873e5bf2195c1b5043d0c262b2817686070c7c3ac41118a0a040426a84bf19cd0136439804c821704440858d92821f043c2e340559c16046402a42e780b608740c4424f80c601cc57e42299b8236a41c58df2818f3bf47088f01018e3a0a0aecf6306da3d3a026c497122e1d2c3a3805b09260b9c7e883670016032c18f824f009a05cc9578c3f0a6a15bc1b7815d2dfa005cb9595890aaa0b8c11483090ed508a636a848a809b1d1c7e8824f009a002c02d8493092e0c7c065891706ce08a431e8e9521f2197421586b117ca5bf4230828684534cf4114424f8016016c2498497063e1d6c06587471fa20d9c93b824f0606192ca508891073e18942154303892e0c7c3ad80cb06560c0c87c862505110cae2eb850d0df60f641cf83a105120a1c32e846117c9093e02d932f049d0c2602d86c9099a016217dd2a3246e0fda179c76916c90bc6289850485c75364b94826e82bb0f040ae836e84df3e7c77f838b20f1093e0b981a4848701cc583423189a6131c1e2415386ce0d943ac4103818a054c2bd85cd0a4a040a0f6c6030dee002c30c819583de0b6a081c0c502a606241df856681bf016c10d40bd9ffe41ec1608e68814b058488340759d063a5c1bf8eaa80e701d41d880730e4e1d64052876903a607ac031800b00b602f40ca839301be26ac43a929309b615cc10e860321f247243a487050646070c204867528064ec45b6973f020603ac690859881bf1da43b3872700c617fc9698b6f04862d9a05ec07500e61c9c3ac80a50ed21d9c031800b017a2a1c2ff928b0d520f245ba40bd814a1da403a83ed00c602f4490928b049e478205ec07507620f9405281d300c6002c43986a72e3e104cb8680df25162d5c05e8b6881bf018c53f80bd14f501ce0f580750762100c052807300c647fc0e540a580ea037c0e980630016016c052971f08260f1c5b581cf16b1029606f807507624d5402d807301ca1c7c0e981eb00c6002c364833b014a2a0c0ca857309b64a4c45f88750f0e1c2438287490646087420481ef23922dac1d681c305e6500c5ac896704a9037e06f805b04de01d41d8807303d6002c02d80e5259a1aa41e4805b00c62dc41e380df0e0607b403a83b107da21cc02d806307a2074c1f081f503d64b3443d869d16d603ac4188b591096485c58e41f580b627c20f6c07507620f9206fc06300b62de203ac07523ce037a0f3d6db075901d606f807500e6079c02d80e500161da400191ff077207b20f3c07300c6016c07281cb8ece2d0a06fc0df00ea068c3b4806300160b2c5a741a381be018c3b38b5081bf018c02d8b4c80eb016c06f85c50ed2037c0318b4f01be07ac00592cd00361a7435581cb0826068c03a8ac9158a046c56340758306037c1e8833508161fbc3f99113246a01d4b6384211941072e3b380df0779068e96686ab0d3a002c02d86a708264c9c5f940df80e6037c0d1876700c6479cbc78b42834701cc02d91e701c9037e06f81eb00c6016c10d8a8316e205dc0c0c16b1da1037e039806300161d9c3b491e700062d0c9aa971f08261a740b6407380e6018c02d80df03022de41fa89171699060606f8073031a0e540f580630ece245c5a8921f0f6648e40f3964481bf47fc039839503d624d2039c0df07ca47fc1dc8605001606040f693552f1e1c6c2b9807307e2018c1e8876903460ccc1a3848916da1fdc35686af064a24a419187370c9e2d94a2f8b5a83030f441f881cb03ea108491a87f30301072e06f807300c60f443b4935512421aac0e541f581be5e3c0d1c0df00e6018c1e881f52e3e068a0fac769091d037e1e880730ece018c06f83332ee62dba06fc23103ea0f441f8800b0d5613b43ac854324864c1c06f968922261fbc20583310de6107c378423180e61d9c0318b7b0ed201ca0fac3d106660b8c03983f1066612243f791132d121d9c3b4806313ea2214b8f8308833f1a740f4407380e60f940cf91ff031a0fc40f5806300b60f4410e8b7906665dcc38a8489068a2dac3f781c92226495cb44839b01be0d741e7851d286a08c20cfc18d07e20e540f5806300b60f4420183bb04360874199977309122dac3f7911324ae5a240cf8b790e2a0bec1ce8b1d06360ca40fa8351046308cc36441f59fea1aac137419f801615cc045d3550d5a1abc19192ae80e70e540f580630016016c1e885df08060ee41dd833305c627c4039808b03da5e3c0cf8355267a2fa458e419f95824d5c0c787c724c6519c25482f08117016c039806306660f4417189f100162de413781a103ea2c740cf823101164e220fac00b00b6018c19983d105c627c45bc826f03421c54039818d07e2176c4258b590ab60cac5b8845126ce4b4c3ac8b6b0d3a0f6c075843303ea5b942c3445180b60f1c9da85af0832405c72a432b8a1216dc2d6832b0b3e1142039c33307e2018c02d8a8309121fbc3f9911324ae48d4b65842116e25e3c5bc8f2f0636) (ReplayFast.packedGroup 6 0x1424282807d0a7e1b8c3ac407d894a345468c847f1a2d01e602b85930a7a0bbc03c80a70dba3acc37484ad004601f405a83512982356415e8d0e816b142428281010222030c68b407d814e1b9c29f853d0dba1834113850d02b201f2053c0a705de34dc41d858d0a6a3bc2053c07905de015c28482270a7e15042c685352c623a5439f875110760d543b884b32f622dc43b3819880fb18ac203405780ae01f403cc60d0a7e054a02bc07d016a015c177860d001a164c29e814103e21ba41b28eda80af015c05a807d0c1a056417785950a7e15047d38499075a3bdc03c8c632ee2100c5cd8d3a80f301f424680a700f102d603e82ef016a163429a85bd07ba008a05ac0b500fa0bbc3748103829220ea05ac58d00ae01f417785350b82008cac983ec80af34dc03e82ef0c1a0d9403e82ef00ae001c01e81ad014e01f4177860d0a12003489f850d0a7e14d46ac80b50e1e14b439f40b58b420af468a810d1a09015e03e848d05de183411385950a7a14fc11e828104e618ac85883cb015e015c09e8c62814f029c03e40578b2a164c02b40a785de12cc17c8fa680fb1424287969500f9015e05a805680fb3a4c08180a70a12003489f850d0a1e14fc2a082eb00fa293470983731ab20ebc16082731a2a3414294810d8a26346a081c0a70a12003489f850d0a1e14fc2a08f731b0a449c1b98e9303ce09cc5c840a79aee3dcc0538a5704fe169479540a7814e040c1758e9282075d9c284800d227e14b46b88d0f19fe34a46ba8485088605ac56940a7844e165401e82ed0206387c0868d7700fa0f3489b80a70a66015a081ce1f02063564176803d0a12003489f812f0a223612097c2ed00fa0afc6b6410d9f6a0bb2081c2ed007a089c89b80a7107e147c2e6853100ad01f602d8a57020601e6bb38eb0805b437c175400da05604ec20f800d006e00b4285810c805b089c09d800d006e14f429a8c3b08c600b416f80791ab201347e7805b1ee610f42ca85930a1a143c29f8541084210d411f85cb085601f401080b5025e42ec1e7837322a6079a097c04d05e101e62ca85930a1e01e409780b5004110d6047808d0857087c178402d801a30ec28685090a7e14d47e38434801b003429a853d08d2107c09d8438801b0034026842b083e04ec21e807f0059003629a853d08d2181c113850d0a12163400684359ee610d2215c42b089a0f746b6444d885614d429e84690c0e089c28685090b1a1134006c70f0c860032226cf73085610d66b68d79071234a2215c5350a7a11a47b9841f027610e4026844c88430134286850f23061084215843503bb19b40ee444d80b610f42a090f3043e0414016cd0f1aee356c6b88063005910e608682270a7e3a543ac44359a0a346c1c18d0c885734bc6c583831ad510866c38d2d070635a220fc53d0a6a107c234852d05d60bbc749441f8b1a123413f8a570b4a1d52178cd071a8234f424282f082774f8c01e853d0a6a04ec23497390c0e196c29282f70a1214343878f2a82774f8c29e858d0a6a30ec231813b18c60bdc3a9441dabf61d52178c5091a7a35141788d2687ef018c35142b7856e120200cc019189e0fdc159902e87ef006473643f59fda0acc164900687e300dc28542c39fda0ac472142a59c8e0a9473a42b79a160b0c684417da012161481a414f82fa053c15e82b71c690fb66ac82bd1a0d055606e82c302aa36fa1f1c0630ed227c21f0d069058239821edc0f70bba11ea1e0cf371ece0adc78c439d9e36388c1678f6880af150429e850f00ad03b673f82bd2035007e076801f057a0e721dbc6090a750ea66bf8d19059e353a1cec2b71c610d0e3048274855b016c1d440ff81fe44ca154c46f05520b2415e8fe88553393c1588e3e854b0ac472c401f803e391a129d1511b9a002412942a3835a001cb7f42958e8a0b1213cc6ab064109ae19983d5052a0a920f9c47109760fcc075839d03e6577c29796d2832f47d40cb83e284bb2de49598b7080d30c04034411d86860472116c2110869032611580c8841f0aa416f41f1807a09e20dfc22d0dee0b6a0bfc00b069e519437b86d682eb002c0f8411d89ae0472087c721037d042e0318b5481bb51546df405d80c62d7202bc05d0041015602a8ded00ae042c6d04055821e015202bc05726ee37b206bc5810e8e312c08680d701b9043668793a71aed03763a4830c80af4ddc02b40d78e8e144400380d707860a8a06bc5811895032630c843881671c6c0b94095841e1f02025c74d0b5a16ba018c05b01e100ae0158031128e01347c98175009603748ad817e8097251c0ba899501665caa018c947009a00c422681ad1fed00c64a3804d094e30fa015d05d1f2617f44a38c3f20b200ac829803108fe02540868861224244a485287a5083a096c6f3843f006a415c025950b1565025682c8f9327aa0aec1698ff71cbe15fc9e880a720b614cc1568eab09c2379a015d0591f2630fc021802b27aa0aec1698ff71cbe029c06b813d1e9d00ae61f804320b241747c985fd128e00ac78e86cf012a032472f82e501ba433c4309121061e53bc75594d71bcd032624194e72246043204ad059187e010c0158f1d1f2609ac134905708b6379a015d05d1f2617f44a38c3f018a0b6472f80dd0056120c344809f10c2218c8908785214a0edc064825b1d5604547a78de7036a))) (q (ReplayFast.packedGroup 6 0x90200dc01b00b601a4078874902ca387c85689172e7e166401d80d510f65e94966406982ca006c70f8749215a43e401d80c50c0601a4087866301aa002c27988bb08d605da087ce1f0e9242b4005803b070249dc06290a300fe11ac116813f0252248a03fd403164a05da034c1650036387c3a490ad007649dc87c80c52192466406a88bb011a4aa455b401b8e92180c48b8165009a006c2ca859702ae043c71381592e7e43e406492770a8e150c86d875d03f2080c25a80692192466487892a927522ada034c917009a389c86d81650de201a4331885109e6117c03f8877089501a602d865909f201a40ba410f803616543018165001643e408781bd063e0b6c3ac875b0e0e1b840fc820102ee15dc86441bd80360b64026859700b63a44078410fa1f20b642cb8603122e0134005805b278a5cfc383927b05b605c474890c9233243c4180821c80371d240b289170c06002c08781bd003607dc6b7875b0eba43dc18f41f7a1f21d2463486e1040e43248cc828503ed06f687c82d90e92180c026800b00b606f4864919906020a140fb82070eb20c7ca8384fc840f180c00582070d5a127c8258598840f4b541ec85090e1d07de12d81f70e8211920fbc5450a8614f421b96c30eb106f6301800b21f20b64026805b1b3e1b8437f86eb0eb200b433185390a8e150c18f874108ca541c23c832b29fe081a087c04d1c4e1d24301810f0e465af42cc410f922e0dda064c75901920ddc0874195ab3a1d6a0b2c165187e0134005805b2e1a245c031807301e2064c0ca8b0f16f22d9c93b83710b9e177437c836b0eb22dbc36f84bb04dd065602d80f100e6018c3b38703161649dc1b8836f2dfa177437c80171fae0aac3ac90030dc20c2c817419380c608943b38b7082cb245c0b282d90c06013400581952e521d2487c81bd0dc21bfc6cf840f0eb200b46348663056e14e42a38721063e11e40af819303861c3c8738020837b0594301865f21920c0414282e7056e064487941958e4e180c0b287490eb249dc87c86e10cbe07b418082e682cb180c026800b02ca1bdc3a488eb06e243e40ca962082cb016c078804d0e9223ac301800b081e06f471381f70de21a94825816483ef01340de8e270c06002c207874911d61b7c3ac8721063e1c3c33c92cd0e4607e40c441bd8e92002c0de8f510d4a11ac3ac877d2ab506f6301800b081e01343a488eb21f2016c16d831f06d60aec0de8263031106f6026850d02b20b949d9805b02e207dc98682c1037a07e410e812502f20c3c03a42c18112506a0fbc57703ee43ca15dc04d0a1a05648e142b780b6087c0c440018bee1214342913100010a6679f8f6106223cba14bc53f0245099e7c488111dd1069e02d81a682b342b40ac41c1a1e60704229879a82b30564713425f987e49ec155425b8ae2158c0bb42539c3e19220adc05b043e06920a8c36f002e0dc437c96d90016056c20b805b0436054403f80730135093602d806300e62c3c120c76701b108fe03280ad059a5262056c0ad1c2108f602d821b034908960318b748447016c10e8f5a83e316bc06241df9b8e0dc461f415b83861e840ad419980c62d9a0b3c74923fe245c0b2c377037502b673683831cbd009e96f80ad05a6009a056ce2f1cfe0aec72240a3815a028c3244159816244120a9c0631639048e1e1830c818715cc1a040bd98c614ac09e85c281773d4477a8752813f151c29c85bb0b66070a037c75d0eb619bc18f404987a205ac1c6404587ea0b0a01bc0370089011e2028022805f163c016ce91060500a633e8122804f3e041608e2e804b0ee41f24005982a02f46258005004a009c52b80291c7e0afc730402985820b547fc4025800a00b46258c150052110c012802f05821f3c7dd880504e61e042ac8dcd1dca172c8a98e9f020e011c239816700dd00be71c82731b9a45442e59538804b00140168029081a17b460a82230c2e0124012824d072a027c71f82bf0cda0c6414b8e611cc6126c0178e5e813f001401682670886030c36385d0805b312c60a809f05820b547fe802d1ff1027e6258c151cca38fc01682bf07c100963e487ed0f8a1ffc22193970cfe1742002cc4b182a40047358225057a027c8348a57005a009c83b8443004a10342f8800520fa2e44259825b04e63c0c7e9804902a61f1405d87ff02ca097a0a9c0490c2e089412683950532090482c802f86c20d8c3b74005857a41a401690770be21bf40a985591b9a454478180650b96001401782530ffa0e543e1824d04aa3f4a0a9c443081a089412d82731fa6185c061863b0e061c0412f87fd05321722061c44310ae21643ff877f272e030c30a413b8f5e318c09e92e4825f0a1439f40b5816a0ab2086cc3b0e7d02d6005856b0e361cfc39e935521f219bc20d40a7856e120416482cf1a8d01e631e86ee80af163403c8057014e295c20e40a780ae00f4053813d016a016c7c7821e816b015c053813d05da00f46b680b5057e11646ac40b580f235da053c0b500ae0bb403c80a706a20b845cc40b580ae00342c9853d0b1a14d405a85bf014e529413e8d3e816b015c0a080a780ae0bb401e807908b22e6202bc58d00ae016c03c875280af150429a853d0a7e0034284913f00f2015c2c9850500fa029c28081df09ee12d40068509227e01f42c684f7044e1434ad68324814f) (q (ReplayFast.packedGroup 6 0x3d604f8021014a0b7c00d809f0042029402682d900b6057a05bc0a5013e008416f801a813f029448b80b724ee0b7c07a815726aa1d2438481670a6a027a07ac0a5122e0ddc05b927705be013416c805b003601a43a480f5021e057e37780f0821f53ec0dd83df1ab6354c1898d2081eb1d743ad90db0a7e056205bc0a501ea49ec0bb89172e7e16b40528917016d03d607a805b014a086c48b82df047a113c3a488cf002e02da07ac05b014a086c16f8188816f079486d9630814b0f9405283e50e920eec14b875a815b002c21740a5814a0efc07a815f015a0b7a052c15f05be0294056c495021e0a9a052c15f05be016c05680b7054608e429180df043a029409440ad82be0efca6180ac82bf057c1df8c3f07761d7448b875b0a72443c9d884de82bf0eec00585d30eb902961dd83510eba1d6c9b384df0a861c940a4847721f901a648b80a502be058c8c4806882bf057c0b1c185187d057e026970d02ed02960c5816302be02940d2418b88062e6c3f491892731058e0c8816304220884196416382ae0b640b1818586de0dc400b95d282c7006c1488f1d00c619320afc05b04360b640ab801b0522016c0af87fb0c95057e42883bb0335055e01091ff07764d5433b82ab002e0dbc12f412f8a724dd2091cec7015e3dc2090c6e9240904362b085ab00b60484005857918c60e9441d913281f3018c4b040ed82c603b416a82bf1c89034e07c80028193540c3ac40b9804202e2038c03100e21ce438d873b0ade028c064817303bd032605080308147173c2eb86608143008402d954f014201c40108b310311028693b80710e3e008405081730479028637b91ff0772534c12787050e121d246c483e505d60e649b687350c3606fc0f78c68812700840bb870b2e1901c62ec82ea8043008403840359b3e1bd2010c0a10042553401a8093032215cc38580a301861c7c94980d303ce245c41d81850192048c87940d38dee57a46c481c105e9028601a954d014208441b640a3804255343a3870b006a024c0c8857300b6030c38f92932c1a0bd40f383fb122e06a406483bf06a6028c98585bb16650326a01950881871d1cb9494db122e0efc1a980d30c9100d601a954d001601c43538390806b00d41a3954c806b00841ac802100b615cc01a930b2a9a59fc3a3807125124d0c384874900164d548ff808b103243e404f81f904a64b5204fc71b01922062038c3672a9900d6aa680210b4a0d9c01a835902ad00d60c8954d004215cc01a972d04ca2062020c2f3078d009e2c8874c804315cc013802109b64ad439c92630e3211240e18285050630fc1b883bf06e6005c48b809f1665008601396f7008201c4044812306ce0134043808f26d6030c2b9800b0e920c8c3848705122e04bc0af802103ae11e4150867b02ae1044086415787ee4eca097c57306e2460c9bf871f08ea0832091c3e503f61d1c14591fe80e3009c038407d85161d6a020c027008201c60e39192808315cc38d812e804f553403885730016016c38587490e8e500c9d881f100fa055c0bd8041006a062c0e293630246009c04584f6824701f4385857302ae500c0bd8041006a07149b1818b0016016c045827c804f165403881ff15620c04b9f8123004d07fe2b98223268607e48ff41c581861c7c3998259051901f603887490e1607c43a380c300160c8c37e816100b61d040c58f790cae0a1403e84f704fa35cc1a2407d88ea16640e2807d03ab0524280407d8a7a12bc03e8131078e141413d933e838f06441b340718e362fec2b9873b076a533c9d8807121462ac41b340718ae61cec3a380c300160c8c3a48bfb076a533c0388087021a5cb40bd864902ae071a038cbfb0ae61cec1da94cf2806030c00583230e9253cc32881ff035e080448b8367040601047b9817b03aa01c2101c5730e761d1c3a494f301921922100c74701ae0f94324882f156d07fe2b9934306cd07de25084b083971c1c38682da837b0a949d28ff082bb05740de82c9057a3cb20decc831e81057663e8e1880cb0574032412981ae08fc0948c4a833b016c03980d882eb0d9c18481a682cb010432440a984622d7c5b284c91b3e27aa030d1e9077201841b993fd01520f6a07acf4f01ea3b420aed499056a313a094c3bf041d043e93d85b7276100067778eed1c1e3b8c336800081ab4b6c200819d060d024e2b98191071501fe1f2804d0016016c1e880d50dfa5ca40498b7908ba2a0c072871507d2288407887df0faa42d41c7816102d608bc15b807f032503561f2804d2e1a043c1af805b01aa2a1c5bc822516ce05ac9c7974f01e2017410f8d9f2cad03560bb805b01aa016c3b3926116e1043e0bb8b4306d2498459e409387ca1bf4b9481cb009a002c02d835f01e21d9c54380931e9e089410f807f869e367c377403b87ca18b400d83e505be0bacb94805b00c600ec03f80d58ece2a0a03fc0630dfa016c06a83d700fd03563b380e480ff016c3b394d10e2a2fd42e2403b80c60ef422b8b43203a3fdc4ae8f4f061e07fc755402b8a125af200dc91700760ef40b2801b009a5c34a0190f900b6018c03980f1161e49dc22b825923122d0c015972120aa2c84375807f1e3a0ce44fa403b809a006c3a6859b2e1a245c0b2816100b60f4401d927700c6064c3b387030aa21174a004069836a057201dc05b00e6) (ReplayFast.packedGroup 6 0x9c8868035122e00cc003824d24ee018c01d876728f200ba01dc033000e016c22e802fa03a3f241858ff6804f0044007860721f2009c33187490095009e87c800f0c0e002c2078011006a00cc003805b0cb2245c2358707079205fc01384f9005e00ec06f8298805f002c116840280230934b868035122e003c30382f70066001c005805b081e49dc3a690f907ce00bc35586df082a4624182836f046a1964008843b02a215d428b974300aa018c0c9802d13e1012e00785630cb22e4a01ac033001e035c003804b0252019400785250b9e0f948f38034809700cc00780d7000e012c62540358afa0dca019c00f05d60f9400782eb006614b40e680350e8e1ce41264035801e0bac003805b021e00841264033801e0bac005883b112e003c175852d000e0cf40024027800e002c0138325060500b603183d10ece0d6c8ae8b6e8057002c01281a0804f1ab4a83401b863e5b0a00bc05b12421b24247876b00c605ac9c78b5a801f005c007803300560184026801b1b3e245cb86817702e2009c01a8727005a1d6a01ac02b0315006e030802b002e02cc00d8033009a001c02d8e271c3e5c340bb940300d2063c32580951121005e0308917005630fc00b802d0eb61c9ca1f402d80c2003c6cf8033005601c200bc0610056005c11e8021003630fc0078033009a001c02d8e2701ea1d6cb22839f03c1005e0158c3f001e00cc030805b002e173c2ee9277015a4cf41b78011001200b439c92af29e215bc11480a31b3e21ec534826704de00d40a9806301f22c5a01ac26903a23dd2016c00f006600ac030801b014a22446cf8070802f49dc1b8400f806600ac030804d002e02cc00780a524ee245cb86918902ee01d405b400f80c200ac00b80b30036016c10e800e802f0184015815b004200cc0d380a5003630fc93b8035009a094444880c5000e002c02d89172e1a1d341b8836f0b1e173c2ee8011002e0024016836b29761b8c07e826f0222018c063921d1abe02a45b14035806600ac030804d000e013c61f81a724ee245c1b786130069013e030803300560134003970d2762428c01ac3591c4d00ce01580610066006c9318021009a001c00591ff0e3605cc61f815b047a371c18092771c4e5bf4143837f29ae065a019c02b00c21ce401982910dfe00c2019c02b0e720184026800700b600cc1bf8034806700ac39c805b01e200ac030804d000e002c37f86ef1c4e0a2437a803310e2013c06a8739001f1cbc031800e806b087c10e81b3036a021c03d8c3f01e20184026800700161bfc3778e2705121bd48248871060d00ae02d807d01e21d24030891700a2001c0268d9f1c4e033c03e801b0dde00d427697a50aba00ac068813f00161aa40bf937f00d61c9c066825528060622035c05100c201f400d804d000e00d42ae802b1b3e1bbca8a88910149014603c809900d6018403e801b00b603c4030804d0dfe1bbc37a828905221aac354863d00a2479c393875b03620cc417340798132018403e801b009a49dc01886ff00f10266035807d014a02e493b80b7018601d6030891724ee006c99e8891014206d403183d7013202bc03a40b980fa0294035805b043a02de030801b2e2e4db499e83932c42540c4148326814b016c32540999f363f34130907080d701f402d80f100b6018410f891700d601f400d804d000e1bfc71386ef02fe05dc309844e812b032429c87272c0d01ae04a860f0e8201f403580610016245c15b97290dee03a2035c05b069a192c1ac833700d5025603e80610036026404a40a1a97e02846e48dc0814309b4460409580c20134003805b043e3d747af8db51e5e3c547ac86c70be20254214409980c20134003805b2956026421e821f28363d7c70d8f2f03ba3d6203ac00700e901f603e806126aa1c6c01089170e9202e4052972903da028493b830102e9029603093550042001c15b8189060204c4050951500eb05e44aa831b00e901f60108061009a001c005805b1c4e47fc48b87050e121a9c05c840900fa53549d982b70d9a1b243b5818901be04fc20082e300c6027e25d851480fb5ca493b833480c30f9404f8007166602943a480611c3e167a030c061014a027c3a38c6301ea01f2052c57d014a02da07ac5390a8e545c9b340a585fa371c0ca8c3e80c3027c03080a4816f027c052c0072711018605284ab0e961d1c0528c3f047a056c2be8061024a217a052c0071666027e003809f182a0f9407a809f00b602dc10f80a4816f073405b410f84362e6207ac3e5016e15240e6883a816f016ca97809f014b001c5cc409f8016225c3a380310e7216e49aa40278422009c038820880d3001ca33816502f500ae1808290801f01cc5874007813e008405282df05b202dc003828911220bfc05282df000e0b6405b828900b622443b38152800f00ac2e5810f0b9e02dc052891701ea53ec00593f321b6003c003829d27620964a8180d50e4e055c1d5402b816e029448b80f529f619dc00580ad06ee436c007800701621c8c9d8802b2a0603540ab92da805700ac05282df02b201a4052891701ea436c1bb80b10e464ec433b80ad016e49dc0ab824e82b3029405b82df05b22242015c0a5122e03d486d809f00420b7c02682d90e9200ac0ac4157813e029416f82d905220a24044839f05cd043e07a8677014a013400581cb2e19)))) (q (q (ReplayFast.packedGroup 6 0x17402c810d0156009c03181531692131493b85ab166a2df44a18a7882a7018c3b385c52cbe0a3a086c05d004e018c897828e821704341ff85490eba0b748f3824881c3551c020405d80c6016402e80e100962de493b8275055a2fac5a186090cfa2a1c0bc810b13ea0854aa8918b25d62d9c5b7869d03d22dd2085c3bd067245f409540e1816a4a2400c85c480bb16d4031805901c201741de83ff00821d745b3869d0d561e9a02ec17f00b9025e8be800c80bb16d4020405980c601745a288e100b2058c12b8153055901760b1805d00b3061402c405d82f6018c5a9965f016a479c085802100ba2cdc04b833307e61c5412589e9041629ec8f5855f16ae0d2cbb9417b830a018c0bd8b5a830b1d9402e80b502c505ee427816382f61d9c020817f00b9054e44b816281cb017c0d5404f830a0104027837500c62c5c0c2815303e6192cb8f8b18809f06140a983a7001a1d9c17f80e525120f54027418580c606120c3c56909e2160a0c2c185016a2c820c2c185162e1f8458a83a704ea0ab407c832104f21bf418b8b1a830b1d9443e4181813601ec22080b882ff02d400580e501e30f7400640e590e61a9c00340e18b6a0062028c14900a100c626984d90061010607080f102fe1b24031800d0082002c07283d31699039638d856f2512479c58580e5031a022c5858b6b153e12f4ae5417f81e205fc944876900c60e5c006417f81c203c42b792af0ed2018c58687050ed2002c384840900c62db40f98b6482fb58c43ac914d063d05e644c83ff0ba603d20b9c1872b6d038600680e101e25e3c3b4806305e6123c0b98b5a81c3018c364876502f20384bc78b7882f31b2402084cf16b103860be817b01c2018c0208b71083205e20bec17b01c2056403180410e2e2dc20bdc06316b105e683a81d51eb105d627b8133096905ce1748389271d01b62a081da8003000403640ff800203fa0aec00102b905c6000890e829f00040a740478002011a0b6c0010379037600080dc82ab00040aa40a78002029a076c00101d905ae000817c808b000402240bb800202ea00fc001003d05a6000839c82cf00041d0416580020aa20b1c00104d5057e000823a82b700042ea415980020d220abc001046d04260008108812300040484151800250a2094c001053d030600080c0824b00040ec411b8002509a088c0011c01043e000837c821b000468141018002244a07ec001191503e600083a481eb000480940f380025a9a074c0011de5038600094b481bf000419740d7800252b206ac001279103460009132819f00041e640cd80023dda064c0011ce9031e0008750818b000473840c38002401a05cc001206502de0008752816700046ff40af80023b02056c0011f5502a60008dc2814b000482740a380023402050c0012121027e0009036813b0004833409b800240d204cc0011ce502560008d96812700046fc408780023a72041c0011e4901fe0008db680fb0004728407b8002377203cc0011d3101d6000900e80e70004804407180023a82035c0011ff101a60008dd280cb000481140618002398202dc21b00a1015600083c080a3000404e4025804a462a027c0631625013600082c68097018c47c4049acbe1f84156808300c6000433e89eb10fe27b41d28321033e040201dd30f2d8d00d628e93728067018c5b6402380020ab4011403180c62d4a016c00109ea008a015c0010a121d4c162810c804b00042d5827524960edc3a94021800211b200bc21f004a22b403189f10042005a012c0190155008604d806313e20f8c4f9971f13da07cc4f5401980020f4c01140178ece27d2008c0010966004489980a7052900463a284b30b3e0004744847c801f00041d482d105aa3422006c001004500260008c74800f1d3c000c063005600948ff83ff2f1e002404992770e3600641f380210e56003c17b80110066001c02d802d03fa087c082913d008200c45b9892100061b2400b854d0b3a05ac17d800d2f3e027c0004031801e08bc02d83d10ed20cec22e825d1506102c54d8048805b0084395803300b600b43b4833b04ba466c766402d80222dcc0c089208057004419a4025802200c200cc0350013003c02685030e8e142c00493e30066001c00c959d004a1d6a008c00f00160044026860d0056103a008c035122e00b401d8033001e004461d86ef0d3a1bd425b800b00b61aa435286ab24ee0dec02794b100c6068c0c9807f0096023c22b830502d24072027d277001e30ec00583a300c601fc0d1403b849a00b6008800f1876002c35387388023002c008971f26aa1a740318073005a06741218413012e046c0dc402d80c600449aa869d2e3e0084019800b00b649dc209978f0d4e03cc3a6854b0b3600b45b58b59078e2dc4541816b01c100b60b6802d16d22d545af93a114fd00b6016850514fa2d4c26082fa805b258408d8b5705f629ea008c24d0066004437786a500161aa41bd8035122e1aac34e86f5096e016c93b803b00c6064c0d183d7009600b45bc404b80c60f5c007822f00b60f443b3870316d6117407281f5071e039c3e99257103a5acc926403b8066004437786a500161aa41bd86ab0d3a1bd4279805b00c6064c01d8b7916de017408d8b668077018c02d876716d60f1c1498b58805f0ef4013c7670b890046007801104ee078a008c00f0022) (q (ReplayFast.packedGroup 6 0xa486f80d0805b00a406890df000100a60148673001a0d0c77a40298052002c0168047829a13943794041a4920032017c7e1001900a630086730016155c0a686e51de9002e01180170182002c2ab80d08017183400b802f0016003486f85ab04ea162405a80ba801700a400586e502da003427780592282009c2218113018900be00b8557018100a619f807a804f01ec03b809e8017002c013809b022a01f2013c11902260262005c07b0126045c04a4007808200341ee80071b3e00a41e9817f004208743b380ab0b89001e006804107ba009c0ac8047204a00a41e9800b00c605fc0038021267a013c3b38fc1048a2cfa013c00d00820f4c0bf91e7005d001e020806310e6001c01386fd0042064c3b38b3f078e171438a83ff043a03644d68271031a016407d8b6a805300a4006804107ba056479f86ff23ce043a014c00d00820f740ac80290dfe3cfa014c1591e7e01348a7800d00820f4c1ee86b305da367c17780291c363d7c7ac829b1e5d0136006804107ba056404b86ff0099025e7888387070a0de47a68ecd12a63cf2045c14b048e005a03bc44301710006233800100b1016e0158059027204b40a3814306020a140b4805b02ce18bc28e827d004212bc29b808a80df110c02c404981a2029c1624017802e0124019801b816a01ba00bc01700c621fc4f8804105961d9c01040158ac216a4284801900be0ab48de842303f207f48a68015003605f2037c765004100ce442802b80820ecc02f802b07fa16ac92480592eb2248404b80bf04ea1bf448e8063169e074c90681cf0f6200cc87684eb17ee4814247402b8b56025c1d9805f0056100a02fc2ad04ea1824037402b800616ac04b80bf2eb224840c1924900b209d437e80b50bfe247404e886d0f3220aca6596b923562fdc027816100be123c0158561240a1484180914100ed027600185ab012e02fc1fc80b50bfe1c54bac892103060ab413a86090766444c92b90c728a60e6c0e4803306ba05f427580cf0a76481485b817701d1025e3338018811f2214268891c80a73acc029406781ba055405482af00d1019622a84430089014e43985ab0589012e22a807b00d20c44059403b81fe035a014c35305ad0086010803b0052597c031804b150e00a4010803b0bfe01942d580c7002a1bf402c8019161e014c4fa84eb240a21ac11240538676041426e805280cb018c1f583ef01a5014e0f583f301c608641ab820500ce0162025c029004200ec46a809700c627d40148021007617fc02984b709c6016400c8b0f07e6038c02593a32eba034a025c0290b56031c05b86090dfa066403189f5004200ec02587b10f6a43b43c88bf72bae0894643811b00c9014e010803b00520274029970900320292029c08f013a00a41428053014b22dc014408f81aa17fc03189f5067200a42b6819909ae35847a38213161e038c75495bd011e01640528419044a16a492d95e5035e580a047c06313ea0ce42ff809d01aa18b40cc84d700523d1c1098b0f07e6023c02f80e31d5256f42b68021007610dc90295a6811f17ec6f0808f00b1035604e85ff00c627d419c8029004200ecb84805909ba41147a38213161e038c75495bd0332029420c8443044a03bc6f040a580b21374754811d207e5174094409d86b2013c2ff806313ea0ce401480210076066426b809d04262c3c1f980a509c640a2052c059036e491a04ec04f1e8e138c33281b71e91025e01480212cbe00ea014c041012e008401d806300522c3c04e80f7015502760318029161e008401d8949003100a636980210076018c02580f925a6037c35581992c4208942a1858f168615349168c2913e9008601086d3013a07cc0cc402180c602741f98029004217fc27784f500b206644fa8433039e58ec0e980a480430664031802113ea0274b0888270f720352010c02900c602742788059004205bc052c18d01a500a605280290d3a018c04e83f301d60664a0b88270f725b2c543963713ea0356329850701a70ef48f38b42814b481411280290d3a018c04e83f301d607ac24880d30bfe066423884bf097227d402c820b0ad22a1c0c185532d961ecc3da923517c2039424e843108ca569c2c5953d24e900a601485ff06761a7c04e83f301d60294069c4bd0331029684e8123208d00a604e80eb0332481423882250b461f8402c843309721d8420c854f103e208440a880d090e00a4223409d80c62c3c04e869f003217fc3f08063013a2c3c34e800d113245f204ec063161e012c05286d30032027425b82330bfe13cc1ad819901ce03e4a0c811f04490276052804100c62c3c05280190da6066425d92771686025c05583ff01ea4c5404e815b025d02960318b0f014a1f8400c40a5814a08549998018814b02942ff806313ea132c07394170331029603185ff0676209c3fc85ab2eee49dc1eb917d08150276046950d1c6e013a01dc06316dd008601d851880330064010804080bb0354b1f402180420ec493b8063003202d402e85ab2d2205441e9809d014a0d7c0694065864a032a00cc02100b249dc00c912f0092095c5f5806307aa0cfc03288d90256229a032c2ad112e0192013c00b01f1006600c802180b2018c02e802707fe042c07086550eba008416e869d0d56213c37e8b6b16e220c41e340e181c2009a085c76700b902ae0858910804f) (ReplayFast.packedGroup 6 0x1401a804918c6001401a804d001618040068091001e1a3437280090cb2190402c82db018e046c37b801126f6005c00081110592004a00bc4e701d10026026800f000e1f840048217001608548f586e5006a4bdc98680f28027399c73284411b29003e0058035000e492405a805c801b002409b802280170134004800d027e002c01f8039006a16c2005c009001a04dc000813f009a0014233805900160ac40078e891bae10fc2228dd4801f0004002800b0562119c02c8e89203240542208dd88017119c02c800b001e007c6f0400f887e11146ef400b88ce002c02c400d809a00140068035009100360038187000a016400380130002003c27a8047228200340b6400f8026013400294c5001e05b2009c007009a00140048035028a16f429a82c502c9003e000805922825314032400d808610fc022400ba08a378c22090408013009400340058012009c63180090016089c014800d000a225c0764005801a0024013835300160a043748004801b002401a800d0dd202da006c0090016009c014800d21be0d4c140801d04fe0004020802f00b20b54016400d805200240138353001609fc6f6828129da437c00b400b8012009c01480350016003c05b86e900a60064006400f8012009c631400b98c600ea004c83b0016003c0148009002603b2004c00b001e05040a48008801700c4285852d001600dc081800b2666001a005c0310c1a437c246852d27c614ec007800b0052016402184f709f605248c54031801e00a401a8007017a035c41d81490049005e00b8041005e01640838da4803b055c850400f806a01340078022803306b4058851d006a0074162400f8a3a06b40588e0d0ce653b41aa883b0456051c0a1827f011a02242df805b00da065a005c035107600c401e8019028e0004025867703b6015c005800e809720ec00c81350062147401a84b50a7a012a00cc83b006200f41aa8029006a013c098812d29da0064000810922820a0401782d51edd013e28e84af09621ab429e81da807b1474093814103ed00c60188035009e015c01e85b0809f00c441d8141027a00a402a403190760d54014803105020142018c83b006213ac0034031907600ac1aa802901ae09fc0188437281e001a018c03100b218bc010958f000d010e0008031005e0af46eb4031814239f415e90188053001c02180590052005c26284d109ba023cb2f83c480530134013804300b200d40158029068600c2014c0271dea19c41b284b7005600a426784c3078a12c425681312b31013601a80b680970b1405b4043800e12dc95f404186a609fc1408466805312dc0138365005600a49b9803180b200c426783c6806b16ac0034013827a004a017ce7b1b3639f4233806e8037006c003402d983e427a00ecd17059e0072013cd9f01e2367c925814300470f74000401fa07e110c822400babde031a000c001001604ec0064001803e00b401780230082012c03c8035008600043008027019a14ec194814e804f00b400f804b015a009c01a804301ae110402c80230002002c038918e8087012c016803500c2009c0208079020e005c021800a8097012c01ac023005e00d2025c061057201aa021c14901f90106011800b29da0184017802d107604c407e402f8046007c017800a805b007c0058023005a00be37486e7000100b6011801f001600bc016804b000100b6011802d004e007c06280670192110c0268058805b008c016800b0086013c140835300ce002c00f802d0046010c027806905020d4c02080718ade160c006404180820032034c2810c1a01ea027c01f00160004306883b026a021c9fb851b00e20c740574043804e008c306802d003e002c08380170086013c00081490a36020c194831b00e9013e0138107002e008c027806780161834140804d00f5013e011800b00970a04006958f09fd010e011860d27ee002a020c2810cca4bcc278856922f500b60058273226e0d4c016804102920492020c00b003e13a4000402d801609cc00f835509d21ba40004027805a01040af8171003e002c0138315000100b6020815f02e2007c0058353050200b2020c0230146013c162403580160034af78274805b0004374883a804f052403f401f8046437c30580271dea019c0258035005a00ac0208043084a4acc02c8081004218bc00f404180ce013c020938c80a3014406b4067804e00ba025c60b0016009c9fb40358c16109c013804f008200be41d800a804f002c013802f2c8d00b6aa08509007e013c2d8402782420032005c00b0046009c01f95412b66036a013c027001900a611883c7097a018c5b54027804e008c2d3802d0052002c09f8024805b000401380230b0615a42b5961a804f008c0058027007a0212013c00b001a00a427a8023005e0164744818100ce04040138441055e02b2014cc630015009e061844100e5006627280348017008c01480d1001645040058059005200640b6802700fa110c025400b805a01340054019805a002c00c804d89e2003200cc02d0052002c00c813302b90066014802d0dca0344306801901023bd200cc019011600b4372802901a21834005853b1dea19c405a817504360344281934e809702541598068805b00b42dc802902d6013403b80590302012c220807d818a0acc061407b8b4e198203bc00b0082013e2d5800c809b))) (q (ReplayFast.packedGroup 2 0x1d5c006865315aa1ed45b687912c3e0c9425193ab085a14342b68ed2801b001c1d9805f0806002e00385ab00c602fc00088eb04ea124c37e83b3005600cc45b891d23ce002425b80030d3a141c07187b10f6a43b45f0941716da587c192805902362fdc5b940098002032c05b400584ae0006026802307e2) (q (ReplayFast.packedGroup 1 0x2fac4904003816a00841d9800124ee0054001848f02e62472000c00b000e16ac03180bf00020ecc0158033116e2d3c156800900be12dc0e9891d0926) (ReplayFast.packedGroup 0 0x1b000e001400380010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39354 : (runProg 6 (evenMask 217) (s39354,get4 s39354 0) p39354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h23 h26 h28 h32 h64 h78 h87 h90 h92 h96 h102 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39354 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R (R Z7593 u28 28) u92 92),(R u1 Z4 1)⟩,⟨Z762,Z4777,Z762,Z762⟩,⟨(R u127 Z1617 127),(R Z5393 u102 102),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2549 113),Z6870,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z178,(R Z3980 u78 78),Z7770,Z178⟩,⟨Z1028,(R Z4915 u78 78),Z1028,Z1028⟩,⟨Z1956,Z5693,Z1956,Z1956⟩,⟨(R Z2755 u62 62),Z7041,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z351 u87 87),Z4196,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1143,(R Z5061 u78 78),Z1143,Z1143⟩,⟨(R Z2101 u102 102),Z5994,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u26 Z2950 26),(R (R Z7252 u28 28) u92 92),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u43 Z516 43),Z4535,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u26 Z1316 26),Z5202,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 Z2306 45),Z6594,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3359,Z7417,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,Z7640,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4805 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,Z5455,Z1756,Z1756⟩,⟨(R u113 Z2612 113),(R Z6926 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z205 1),Z4036,Z7833,(R u1 Z205 1)⟩,⟨Z1078,Z4945,Z1078,Z1078⟩,⟨Z2026,Z5732,Z2026,Z2026⟩,⟨(R u23 Z2803 23),Z7098,(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨(R Z379 u16 16),Z4238,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1163 23),(R Z5085 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2203,(R (R Z6130 u28 28) u92 92),Z2203,Z2203⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7309 u16 16),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z559,(R Z4636 u102 102),Z559,Z559⟩,⟨Z1398,Z5251,Z1398,Z1398⟩,⟨(R u45 Z2333 45),Z6736,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3439,(R (R Z7448 u28 28) u92 92),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,Z7668,(R u65 Z69 65)⟩,⟨(R Z934 u90 90),Z4853,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1850,(R Z5484 u102 102),Z1850,Z1850⟩,⟨Z2661,Z6962,Z2661,Z2661⟩⟩,⟨⟨Z262,Z4100,Z262,Z262⟩,⟨Z1105,Z4998,Z1105,Z1105⟩,⟨Z2054,Z5797,Z2054,Z2054⟩,⟨Z2847,Z7142,Z2847,Z2847⟩⟩,⟨⟨Z395,Z4336,Z395,Z395⟩,⟨(R u32 Z1216 32),(R Z5134 u78 78),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u107 Z2234 107),(R Z6278 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7334 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z614 u92 92),Z4694,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1498,(R Z5286 u102 102),Z1498,Z1498⟩,⟨(R (R Z2484 u111 111) u128 128),(R (R Z6783 u28 28) u92 92),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,⟨Z3496,(R (R Z7502 u28 28) u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z146,Z3813,(R (R Z7733 u28 28) u92 92),Z146⟩,⟨Z993,Z4884,Z993,Z993⟩,⟨Z1883,Z5658,Z1883,Z1883⟩,⟨Z2677,(R (R Z6992 u28 28) u92 92),Z2677,Z2677⟩⟩,⟨⟨Z304,(R Z4154 u78 78),Z304,Z304⟩,⟨Z1127,(R Z5030 u102 102),Z1127,Z1127⟩,⟨Z2072,(R Z5828 u102 102),Z2072,Z2072⟩,⟨Z2873,Z7206,Z2873,Z2873⟩⟩,⟨⟨Z459,Z4492,Z459,Z459⟩,⟨(R u26 Z1257 26),(R (R Z5166 u78 78) u102 102),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u107 Z2269 107),Z6470,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R (R Z7359 u16 16) u28 28) u92 92),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4752 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u32 Z1533 32),(R Z5319 u102 102),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u113 Z2517 113),Z6823,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3575,Z7535,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3652,Z7599,(R u65 Z21 65)⟩,⟨(R Z773 u111 111),Z4781,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u64 (R u32 Z1640 32) 64),Z5403,(R u64 (R u32 Z1640 32) 64),(R u64 (R u32 Z1640 32) 64)⟩,⟨(R u113 Z2553 113),Z6892,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z184,Z3984,Z7776,Z184⟩,⟨(R Z1037 u92 92),Z4922,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1965,Z5699,Z1965,Z1965⟩,⟨(R Z2759 u62 62),(R Z7056 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z356,Z4218,Z356,Z356⟩,⟨Z1147,(R Z5067 u78 78),Z1147,Z1147⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6042,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 Z2983 126),Z7270,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u43 Z525 43),Z4544,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u26 Z1326 26),Z5210,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u45 Z2311 45),Z6658,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3382,(R (R Z7424 u28 28) u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R (R Z7646 u28 28) u92 92),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4809,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1779 u102 102),Z5459,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2617 113),Z6934,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4052 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1093,Z4954,Z1093,Z1093⟩,⟨Z2038,Z5738,Z2038,Z2038⟩,⟨(R u127 Z2818 127),Z7112,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z383,Z4254,Z383,Z383⟩,⟨(R u23 Z1167 23),(R (R Z5094 u78 78) u102 102),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2213 43),(R (R Z6194 u28 28) u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3045 107),(R Z7313 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4652,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1408 u92 92),Z5255,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2356 109),(R (R Z6754 u28 28) u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3455,Z7453,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,Z7678,(R u1 Z91 1)⟩,⟨(R u23 Z953 23),(R Z4868 u102 102),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1859,Z5490,Z1859,Z1859⟩,⟨Z2665,Z6967,Z2665,Z2665⟩⟩,⟨⟨Z270,Z4110,Z270,Z270⟩,⟨Z1109,Z5005,Z1109,Z1109⟩,⟨Z2058,Z5803,Z2058,Z2058⟩,⟨Z2852,(R Z7173 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z399,Z4348,Z399,Z399⟩,⟨(R u32 Z1221 32),(R Z5141 u78 78),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z6310 u28 28) u92 92),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u126 Z3203 126),(R Z7338 u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z618,Z4710,Z618,Z618⟩,⟨(R Z1515 u125 125),Z5292,(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u49 Z2505 49),(R (R Z6796 u28 28) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3506,(R (R Z7512 u28 28) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z160,Z3830,(R (R Z7737 u28 28) u92 92),Z160⟩,⟨Z1001,Z4890,Z1001,Z1001⟩,⟨Z1887,Z5674,Z1887,Z1887⟩,⟨Z2681,(R (R Z6996 u28 28) u92 92),Z2681,Z2681⟩⟩,⟨⟨(R u23 Z314 23),(R Z4162 u78 78),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1131,Z5036,Z1131,Z1131⟩,⟨Z2083,Z5839,Z2083,Z2083⟩,⟨Z2882,(R (R Z7228 u28 28) u92 92),Z2882,Z2882⟩⟩,⟨⟨Z472,Z4498,Z472,Z472⟩,⟨Z1293,(R Z5172 u78 78),Z1293,Z1293⟩,⟨(R u107 Z2273 107),Z6506,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u64 (R u32 Z3284 32) 64),(R Z7365 u16 16),(R u64 (R u32 Z3284 32) 64),(R u64 (R u32 Z3284 32) 64)⟩⟩,⟨⟨(R Z697 u16 16),(R Z4759 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u32 Z1573 32),Z5323,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2521 113),(R (R Z6839 u28 28) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3591,(R (R Z7568 u28 28) u92 92),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3660,Z7603,(R u65 Z25 65)⟩,⟨Z808,(R Z4791 u102 102),Z808,Z808⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5412,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z6907 u28 28) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z188,Z4016,Z7782,Z188⟩,⟨(R Z1041 u92 92),Z4930,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1996,Z5720,Z1996,Z1996⟩,⟨(R u126 Z2769 126),(R Z7061 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z363,Z4226,Z363,Z363⟩,⟨(R u23 Z1152 23),(R Z5073 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2155,Z6065,Z2155,Z2155⟩,⟨Z2999,(R Z7295 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z545 107),Z4604,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u26 Z1330 26) u28 28),Z5215,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u109 Z2317 109),Z6718,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3395,Z7430,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,Z7652,(R u1 Z45 1)⟩,⟨(R u26 Z894 26),(R Z4841 u102 102),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1784,Z5474,Z1784,Z1784⟩,⟨Z2646,Z6941,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z237 65),Z4064,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1097,Z4959,Z1097,Z1097⟩,⟨(R Z2046 u111 111),Z5744,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R Z2836 u87 87),(R (R Z7129 u28 28) u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z387,Z4300,Z387,Z387⟩,⟨Z1201,(R Z5098 u78 78),Z1201,Z1201⟩,⟨(R u43 Z2224 43),(R Z6234 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3076 u28 28),(R Z7323 u16 16),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z593,Z4662,Z593,Z593⟩,⟨Z1466,Z5263,Z1466,Z1466⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6766 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3462,Z7457,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R (R Z7689 u28 28) u92 92),(R u65 Z118 65)⟩,⟨(R Z983 u87 87),Z4872,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1870,Z5496,Z1870,Z1870⟩,⟨Z2669,Z6973,Z2669,Z2669⟩⟩,⟨⟨Z285,(R Z4126 u78 78),Z285,Z285⟩,⟨Z1113,Z5009,Z1113,Z1113⟩,⟨Z2062,Z5811,Z2062,Z2062⟩,⟨(R u64 Z2857 64),(R (R (R Z7178 u16 16) u28 28) u92 92),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z405,Z4356,Z405,Z405⟩,⟨Z1246,(R Z5145 u78 78),Z1246,Z1246⟩,⟨(R u43 Z2245 43),Z6338,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R Z7344 u16 16),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u45 Z628 45),Z4739,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1519,Z5299,Z1519,Z1519⟩,⟨(R u113 Z2509 113),(R (R Z6808 u28 28) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3540,(R (R Z7526 u28 28) u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z164,Z3860,(R (R Z7743 u28 28) u92 92),Z164⟩,⟨(R Z1014 u28 28),Z4898,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u45 Z1892 45),(R Z5681 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2713 113),Z7002,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z330,(R Z4170 u78 78),Z330,Z330⟩,⟨Z1135,Z5042,Z1135,Z1135⟩,⟨Z2093,Z5847,Z2093,Z2093⟩,⟨(R Z2890 u128 128),Z7236,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z500,Z4504,Z500,Z500⟩,⟨(R Z1302 u90 90),(R Z5178 u78 78),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2277 107),(R (R Z6542 u28 28) u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3327,(R Z7385 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R Z748 u16 16),(R Z4763 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u32 Z1578 32),Z5360,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u49 Z2525 49),(R (R Z6844 u28 28) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3615,Z7573,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3677,Z7618,(R u65 Z29 65)⟩,⟨(R (R Z824 u78 78) u96 96),Z4796,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1742,Z5448,Z1742,Z1742⟩,⟨(R u113 Z2602 113),(R Z6920 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z192,Z4028,Z7788,Z192⟩,⟨(R u23 Z1046 23),Z4934,(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨Z2020,(R Z5726 u102 102),Z2020,Z2020⟩,⟨(R u126 Z2778 126),Z7073,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z372,Z4233,Z372,Z372⟩,⟨(R u23 Z1159 23),(R Z5081 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2178,Z6086,Z2178,Z2178⟩,⟨(R u107 Z3028 107),(R Z7301 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4626 u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1382 u28 28),Z5219,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6724,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨Z3432,(R (R Z7444 u28 28) u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,Z7656,(R u65 Z65 65)⟩,⟨(R Z930 u90 90),Z4845,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1819 107),Z5478,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2651,(R (R Z6949 u28 28) u92 92),Z2651,Z2651⟩⟩,⟨⟨Z249,Z4088,Z249,Z249⟩,⟨Z1101,Z4963,Z1101,Z1101⟩,⟨Z2050,(R Z5791 u102 102),Z2050,Z2050⟩,⟨Z2843,Z7138,Z2843,Z2843⟩⟩,⟨⟨Z391,Z4324,Z391,Z391⟩,⟨(R u32 (R u23 Z1209 23) 32),(R (R Z5130 u78 78) u102 102),(R u32 (R u23 Z1209 23) 32),(R u32 (R u23 Z1209 23) 32)⟩,⟨(R u107 Z2229 107),(R Z6258 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7328 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z606,Z4678,Z606,Z606⟩,⟨Z1493,Z5280,Z1493,Z1493⟩,⟨Z2474,(R Z6773 u16 16),Z2474,Z2474⟩,⟨Z3467,Z7489,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R (R Z7693 u28 28) u92 92),(R u65 Z128 65)⟩,⟨(R Z988 u87 87),(R Z4878 u102 102),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1877,Z5654,Z1877,Z1877⟩,⟨Z2673,Z6977,Z2673,Z2673⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4142 u78 78),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1123,Z5024,Z1123,Z1123⟩,⟨Z2066,(R Z5820 u102 102),Z2066,Z2066⟩,⟨Z2867,(R (R Z7192 u28 28) u92 92),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z440 65),Z4480,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1252 u87 87) u96 96),(R Z5160 u78 78),(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,⟨(R u43 Z2249 43),(R (R Z6410 u28 28) u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R (R Z7355 u16 16) u28 28) u92 92),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u109 Z660 109),Z4746,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u26 Z1525 26),Z5307,(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u113 Z2513 113),Z6813,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3569,Z7531,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z174,Z3875,(R (R Z7757 u28 28) u92 92),Z174⟩,⟨Z1021,(R Z4910 u78 78),Z1021,Z1021⟩,⟨(R u109 Z1936 109),Z5687,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2726 113),Z7006,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4178 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1139,Z5048,Z1139,Z1139⟩,⟨(R Z2097 u102 102),Z5863,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u113 Z2934 113),(R (R Z7248 u28 28) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z509 u90 90),Z4530,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1312 26),(R Z5184 u78 78),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u45 Z2299 45),(R (R Z6562 u28 28) u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3351,Z7406,Z3351,Z3351⟩⟩,⟨⟨Z753,Z4772,Z753,Z753⟩,⟨(R u23 Z1589 23),Z5368,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2529 49),Z6850,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3619,(R (R Z7588 u28 28) u92 92),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R (R Z7595 u28 28) u92 92),(R u1 Z18 1)⟩,⟨Z764,Z4778,Z764,Z764⟩,⟨(R (R Z1619 u87 87) u96 96),Z5397,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u113 Z2550 113),(R Z6885 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z179,Z3981,Z7771,Z179⟩,⟨Z1031,(R Z4916 u78 78),Z1031,Z1031⟩,⟨Z1959,Z5694,Z1959,Z1959⟩,⟨(R Z2756 u62 62),(R (R Z7043 u28 28) u92 92),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z352 u87 87),Z4206,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1144,(R Z5064 u78 78),Z1144,Z1144⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6018,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u26 Z2962 26),(R (R Z7253 u28 28) u92 92),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u43 Z519 43),Z4536,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1317 26),Z5203,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 Z2308 45),Z6630,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3375,Z7418,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3684,(R (R Z7643 u28 28) u92 92),Z35⟩,⟨(R u49 (R u1 Z846 1) 49),Z4806,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1771,(R Z5456 u102 102),Z1771,Z1771⟩,⟨(R u113 Z2613 113),(R Z6927 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4038,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1089 u87 87),Z4947,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2028,Z5733,Z2028,Z2028⟩,⟨(R u23 Z2806 23),(R (R Z7108 u28 28) u92 92),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨Z380,Z4240,Z380,Z380⟩,⟨(R u23 Z1164 23),(R Z5090 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2204,Z6134,Z2204,Z2204⟩,⟨(R u107 Z3041 107),(R (R (R Z7310 u16 16) u28 28) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z565,(R Z4638 u102 102),Z565,Z565⟩,⟨Z1403,Z5252,Z1403,Z1403⟩,⟨(R u45 Z2334 45),Z6739,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3451,(R (R Z7449 u28 28) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,Z7669,(R u65 Z70 65)⟩,⟨Z936,Z4854,Z936,Z936⟩,⟨Z1853,(R Z5485 u102 102),Z1853,Z1853⟩,⟨Z2662,Z6964,Z2662,Z2662⟩⟩,⟨⟨Z263,Z4102,Z263,Z263⟩,⟨Z1106,Z4999,Z1106,Z1106⟩,⟨Z2055,Z5798,Z2055,Z2055⟩,⟨(R u64 Z2848 64),Z7152,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z396,(R Z4338 u102 102),Z396,Z396⟩,⟨Z1217,(R Z5135 u78 78),Z1217,Z1217⟩,⟨(R u107 Z2238 107),(R Z6282 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3125 45),(R Z7335 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z615 u92 92),Z4696,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1500,(R Z5287 u102 102),Z1500,Z1500⟩,⟨(R (R Z2485 u111 111) u128 128),Z6784,(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,⟨Z3498,Z7503,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z152,Z3816,(R (R Z7734 u28 28) u92 92),Z152⟩,⟨Z995,Z4885,Z995,Z995⟩,⟨Z1884,Z5659,Z1884,Z1884⟩,⟨Z2678,(R (R Z6993 u28 28) u92 92),Z2678,Z2678⟩⟩,⟨⟨(R u23 Z308 23),(R Z4156 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1128,(R Z5031 u102 102),Z1128,Z1128⟩,⟨Z2080,(R Z5829 u102 102),Z2080,Z2080⟩,⟨Z2876,Z7215,Z2876,Z2876⟩⟩,⟨⟨Z463,Z4494,Z463,Z463⟩,⟨(R u26 Z1258 26),(R (R Z5167 u78 78) u102 102),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u107 Z2270 107),Z6478,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 Z3281 64),(R (R (R Z7360 u16 16) u28 28) u92 92),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4753 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u126 Z1554 126),Z5320,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u113 Z2518 113),Z6824,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3578,Z7536,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,Z7600,(R u65 Z22 65)⟩,⟨(R Z774 u111 111),Z4784,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u32 (R (R Z1646 u16 16) u28 28) 32),Z5404,(R u32 (R (R Z1646 u16 16) u28 28) 32),(R u32 (R (R Z1646 u16 16) u28 28) 32)⟩,⟨(R u113 Z2554 113),Z6895,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z185,Z3986,Z7777,Z185⟩,⟨Z1038,Z4926,Z1038,Z1038⟩,⟨Z1966,Z5702,Z1966,Z1966⟩,⟨(R Z2760 u62 62),(R (R (R Z7058 u16 16) u28 28) u92 92),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z357,Z4220,Z357,Z357⟩,⟨(R u23 Z1149 23),(R Z5068 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6054,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z2984 126),Z7272,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4592 u102 102),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u26 Z1327 26),Z5211,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 Z2312 45),Z6694,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3392,Z7425,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R (R Z7647 u28 28) u92 92),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4810,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1780 u102 102),Z5460,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2626,(R (R Z6936 u28 28) u92 92),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z231 65),Z4056,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1094 u87 87),Z4955,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2041,Z5739,Z2041,Z2041⟩,⟨(R u127 Z2821 127),(R (R Z7118 u28 28) u92 92),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z384,Z4256,Z384,Z384⟩,⟨(R u23 Z1168 23),(R Z5095 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u43 Z2214 43),Z6198,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3052,(R Z7314 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4656,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1409 u92 92),Z5259,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6759,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3456,Z7454,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,Z7679,(R u65 Z115 65)⟩,⟨(R u23 Z954 23),Z4869,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1862,Z5491,Z1862,Z1862⟩,⟨Z2666,Z6968,Z2666,Z2666⟩⟩,⟨⟨Z271,Z4112,Z271,Z271⟩,⟨Z1110,Z5006,Z1110,Z1110⟩,⟨Z2059,Z5804,Z2059,Z2059⟩,⟨(R u64 Z2854 64),(R Z7175 u16 16),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z400,Z4350,Z400,Z400⟩,⟨Z1239,(R Z5142 u78 78),Z1239,Z1239⟩,⟨Z2242,Z6314,Z2242,Z2242⟩,⟨(R u126 Z3204 126),(R Z7339 u16 16),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u45 Z622 45),Z4712,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1516 u125 125),Z5294,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u113 Z2506 113),Z6797,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3510,(R (R Z7522 u28 28) u92 92),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z161,Z3854,(R (R Z7738 u28 28) u92 92),Z161⟩,⟨Z1002,Z4891,Z1002,Z1002⟩,⟨Z1888,Z5675,Z1888,Z1888⟩,⟨(R u49 Z2682 49),(R (R Z6997 u28 28) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4164 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1132,Z5037,Z1132,Z1132⟩,⟨Z2084,Z5840,Z2084,Z2084⟩,⟨Z2885,Z7229,Z2885,Z2885⟩⟩,⟨⟨(R u26 Z475 26),Z4499,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1296,(R Z5173 u78 78),Z1296,Z1296⟩,⟨(R u107 Z2274 107),Z6518,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3317,(R Z7366 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z724,(R (R Z4760 u78 78) u102 102),Z724,Z724⟩,⟨(R u32 (R u23 Z1574 23) 32),Z5324,(R u32 (R u23 Z1574 23) 32),(R u32 (R u23 Z1574 23) 32)⟩,⟨Z2522,(R (R Z6841 u28 28) u92 92),Z2522,Z2522⟩,⟨Z3595,Z7569,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,Z7612,(R u65 Z26 65)⟩,⟨Z810,Z4792,Z810,Z810⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5445,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6917 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z189,(R Z4020 u102 102),Z7783,Z189⟩,⟨Z1042,Z4931,Z1042,Z1042⟩,⟨Z2006,Z5721,Z2006,Z2006⟩,⟨(R u126 Z2771 126),(R Z7062 u16 16),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z365,Z4228,Z365,Z365⟩,⟨(R u23 Z1154 23),(R Z5077 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2175,Z6066,Z2175,Z2175⟩,⟨(R u43 Z3002 43),(R Z7296 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u107 Z547 107),Z4608,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u26 Z1333 26) u28 28),Z5216,(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u109 Z2322 109),Z6719,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3397,(R (R Z7434 u28 28) u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,Z7653,(R u65 Z62 65)⟩,⟨Z906,Z4842,Z906,Z906⟩,⟨(R u43 Z1789 43),Z5475,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2647,Z6942,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z239 65),Z4076,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1098,Z4960,Z1098,Z1098⟩,⟨(R Z2047 u111 111),Z5747,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2840,(R (R Z7132 u28 28) u92 92),Z2840,Z2840⟩⟩,⟨⟨Z388,Z4302,Z388,Z388⟩,⟨(R u32 (R u23 Z1203 23) 32),(R Z5099 u78 78),(R u32 (R u23 Z1203 23) 32),(R u32 (R u23 Z1203 23) 32)⟩,⟨(R u43 Z2225 43),(R Z6238 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3080,(R Z7324 u16 16),Z3080,Z3080⟩⟩,⟨⟨Z596,Z4664,Z596,Z596⟩,⟨Z1487,Z5264,Z1487,Z1487⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6767 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3463,Z7458,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,(R (R Z7690 u28 28) u92 92),(R u65 Z125 65)⟩,⟨(R Z984 u87 87),Z4873,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1873,Z5499,Z1873,Z1873⟩,⟨Z2670,Z6974,Z2670,Z2670⟩⟩,⟨⟨(R Z294 u78 78),(R Z4128 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1114,(R Z5021 u102 102),Z1114,Z1114⟩,⟨Z2063,(R Z5817 u102 102),Z2063,Z2063⟩,⟨(R u64 Z2858 64),(R Z7179 u16 16),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z429,Z4358,Z429,Z429⟩,⟨(R (R Z1248 u87 87) u96 96),(R (R Z5157 u78 78) u102 102),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R u43 Z2246 43),(R (R Z6362 u28 28) u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z7345 u16 16),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u45 Z634 45),Z4740,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u32 (R u26 Z1520 26) 32),Z5300,(R u32 (R u26 Z1520 26) 32),(R u32 (R u26 Z1520 26) 32)⟩,⟨(R u113 Z2510 113),Z6809,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3563,(R (R Z7527 u28 28) u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z165,Z3861,(R (R Z7746 u28 28) u92 92),Z165⟩,⟨Z1016,(R Z4904 u78 78),Z1016,Z1016⟩,⟨(R u45 Z1905 45),(R Z5682 u102 102),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2714 113),Z7003,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z331,(R Z4172 u78 78),Z331,Z331⟩,⟨Z1136,Z5043,Z1136,Z1136⟩,⟨Z2094,Z5853,Z2094,Z2094⟩,⟨(R Z2891 u128 128),(R (R Z7238 u28 28) u92 92),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4520,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R Z1304 u90 90),(R Z5179 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2278 107),(R (R Z6546 u28 28) u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3328,Z7399,Z3328,Z3328⟩⟩,⟨⟨(R Z749 u16 16),(R Z4764 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u32 (R u23 Z1580 23) 32),Z5364,(R u32 (R u23 Z1580 23) 32),(R u32 (R u23 Z1580 23) 32)⟩,⟨(R u49 Z2526 49),(R (R Z6846 u28 28) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3616,Z7574,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3679,Z7619,(R u65 Z30 65)⟩,⟨(R (R Z826 u78 78) u96 96),Z4801,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1749,Z5449,Z1749,Z1749⟩,⟨(R u113 Z2603 113),(R (R (R Z6922 u16 16) u28 28) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z193,Z4030,Z7791,Z193⟩,⟨Z1067,Z4937,Z1067,Z1067⟩,⟨Z2021,(R Z5727 u102 102),Z2021,Z2021⟩,⟨(R Z2783 u102 102),(R (R Z7085 u28 28) u92 92),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z375 u16 16),Z4234,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1160 23),(R Z5082 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2180,Z6094,Z2180,Z2180⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z7302 u16 16),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4628 u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1383 u28 28),Z5247,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2329,Z6725,Z2329,Z2329⟩,⟨Z3433,(R (R Z7445 u28 28) u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3721,Z7657,(R u65 Z66 65)⟩,⟨(R Z931 u90 90),Z4846,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1833,(R Z5481 u102 102),Z1833,Z1833⟩,⟨Z2652,Z6950,Z2652,Z2652⟩⟩,⟨⟨Z251,(R Z4092 u102 102),Z251,Z251⟩,⟨Z1102,(R Z4994 u102 102),Z1102,Z1102⟩,⟨Z2051,(R Z5792 u102 102),Z2051,Z2051⟩,⟨Z2844,Z7139,Z2844,Z2844⟩⟩,⟨⟨Z392,Z4326,Z392,Z392⟩,⟨(R u32 (R u23 Z1210 23) 32),(R Z5131 u78 78),(R u32 (R u23 Z1210 23) 32),(R u32 (R u23 Z1210 23) 32)⟩,⟨(R u107 Z2230 107),(R Z6262 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7330 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z609,Z4680,Z609,Z609⟩,⟨Z1494,Z5281,Z1494,Z1494⟩,⟨Z2476,Z6779,Z2476,Z2476⟩,⟨Z3488,(R (R Z7491 u28 28) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R (R Z7694 u28 28) u92 92),(R u65 Z130 65)⟩,⟨Z989,(R Z4879 u102 102),Z989,Z989⟩,⟨Z1879,(R Z5655 u102 102),Z1879,Z1879⟩,⟨Z2674,Z6978,Z2674,Z2674⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4144 u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1124,Z5025,Z1124,Z1124⟩,⟨Z2067,(R Z5823 u102 102),Z2067,Z2067⟩,⟨Z2869,Z7193,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z446 65),(R Z4484 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1253 u96 96),(R Z5161 u78 78),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R u43 Z2250 43),(R (R Z6454 u28 28) u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R (R Z7356 u16 16) u28 28) u92 92),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u109 Z664 109),Z4747,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1527,Z5315,Z1527,Z1527⟩,⟨(R u113 Z2514 113),(R (R Z6819 u28 28) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3570,Z7532,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z175,Z3881,(R (R Z7759 u28 28) u92 92),Z175⟩,⟨Z1022,(R Z4912 u78 78),Z1022,Z1022⟩,⟨(R Z1939 u102 102),Z5688,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2731 u125 125),Z7016,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z348,(R Z4180 u78 78),Z348,Z348⟩,⟨Z1140,Z5051,Z1140,Z1140⟩,⟨(R Z2098 u102 102),(R Z5966 u16 16),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R Z2942 u125 125),(R (R Z7249 u28 28) u92 92),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4532,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1313 26),(R Z5187 u78 78),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u45 Z2300 45),Z6574,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3352,Z7411,Z3352,Z3352⟩⟩,⟨⟨Z755,Z4773,Z755,Z755⟩,⟨Z1610,Z5370,Z1610,Z1610⟩,⟨(R u49 Z2530 49),Z6851,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3620,(R (R Z7589 u28 28) u92 92),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3641,Z7597,(R u65 Z19 65)⟩,⟨Z767,Z4779,Z767,Z767⟩,⟨(R u64 (R u32 Z1629 32) 64),Z5399,(R u64 (R u32 Z1629 32) 64),(R u64 (R u32 Z1629 32) 64)⟩,⟨(R u113 Z2551 113),Z6889,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z180,Z3982,Z7772,Z180⟩,⟨Z1034,(R Z4917 u78 78),Z1034,Z1034⟩,⟨Z1962,Z5695,Z1962,Z1962⟩,⟨Z2757,(R Z7053 u16 16),Z2757,Z2757⟩⟩,⟨⟨Z353,Z4208,Z353,Z353⟩,⟨Z1145,(R (R Z5065 u78 78) u102 102),Z1145,Z1145⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6034,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u126 Z2973 126),(R (R Z7255 u28 28) u92 92),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u43 Z521 43),Z4540,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u26 Z1324 26),Z5204,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u45 Z2309 45),Z6638,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3378,Z7419,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,(R (R Z7644 u28 28) u92 92),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4807,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1772,Z5457,Z1772,Z1772⟩,⟨(R u113 Z2614 113),(R Z6928 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4040,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1090 u87 87),Z4948,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2029,Z5734,Z2029,Z2029⟩,⟨(R u127 Z2815 127),Z7109,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z381,Z4242,Z381,Z381⟩,⟨(R u23 Z1165 23),(R Z5091 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2206,Z6146,Z2206,Z2206⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7311 u16 16),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4640 u102 102),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1404,Z5253,Z1404,Z1404⟩,⟨(R u45 Z2336 45),Z6742,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3452,(R (R Z7450 u28 28) u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,Z7673,(R u65 Z71 65)⟩,⟨(R u23 Z941 23),Z4855,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1856,Z5488,Z1856,Z1856⟩,⟨Z2663,Z6965,Z2663,Z2663⟩⟩,⟨⟨Z267,Z4104,Z267,Z267⟩,⟨Z1107,Z5003,Z1107,Z1107⟩,⟨Z2056,Z5799,Z2056,Z2056⟩,⟨(R u64 Z2849 64),Z7158,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z397,(R Z4340 u102 102),Z397,Z397⟩,⟨(R u32 Z1218 32),(R Z5139 u78 78),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u107 Z2239 107),(R Z6286 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3201 126),(R Z7336 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z616 u92 92),Z4698,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1503,(R Z5288 u102 102),Z1503,Z1503⟩,⟨(R (R Z2486 u111 111) u128 128),Z6788,(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,⟨Z3500,Z7506,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z158,Z3817,(R (R Z7735 u28 28) u92 92),Z158⟩,⟨Z996,Z4886,Z996,Z996⟩,⟨Z1885,Z5660,Z1885,Z1885⟩,⟨Z2679,(R (R Z6994 u28 28) u92 92),Z2679,Z2679⟩⟩,⟨⟨Z309,(R (R Z4158 u78 78) u102 102),Z309,Z309⟩,⟨Z1129,(R Z5032 u102 102),Z1129,Z1129⟩,⟨Z2081,(R Z5832 u102 102),Z2081,Z2081⟩,⟨Z2878,(R (R Z7217 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u26 Z469 26),Z4496,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1270,(R (R Z5168 u78 78) u102 102),Z1270,Z1270⟩,⟨(R u107 Z2271 107),(R (R Z6493 u28 28) u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 (R u32 Z3282 32) 64),(R Z7363 u16 16),(R u64 (R u32 Z3282 32) 64),(R u64 (R u32 Z3282 32) 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4756 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),Z5321,(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨(R u113 Z2519 113),Z6825,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3579,Z7537,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,Z7601,(R u65 Z23 65)⟩,⟨(R Z775 u111 111),Z4787,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5408,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6901 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z186,Z4004,Z7778,Z186⟩,⟨(R Z1039 u92 92),Z4928,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1967,(R Z5717 u102 102),Z1967,Z1967⟩,⟨(R u126 Z2762 126),(R Z7059 u16 16),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z359,(R Z4222 u102 102),Z359,Z359⟩,⟨(R u23 Z1150 23),(R Z5069 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6058,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z2989 126),(R Z7293 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u43 Z531 43),Z4596,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R u26 Z1328 26) u28 28),Z5213,(R (R u26 Z1328 26) u28 28),(R (R u26 Z1328 26) u28 28)⟩,⟨(R u109 Z2314 109),Z6713,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3393,Z7428,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R (R Z7648 u28 28) u92 92),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4838,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1781,Z5461,Z1781,Z1781⟩,⟨Z2628,Z6937,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z4060,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1095,Z4957,Z1095,Z1095⟩,⟨(R Z2043 u111 111),Z5740,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u127 Z2827 127),Z7120,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z385,Z4294,Z385,Z385⟩,⟨(R u23 Z1172 23),(R Z5096 u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u43 Z2222 43),Z6206,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u64 Z3053 64),(R Z7320 u16 16),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4660,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1410 u92 92),(R Z5260 u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6764 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3458,Z7455,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,Z7682,(R u65 Z116 65)⟩,⟨Z960,Z4870,Z960,Z960⟩,⟨Z1866,Z5494,Z1866,Z1866⟩,⟨Z2667,Z6971,Z2667,Z2667⟩⟩,⟨⟨Z273,(R Z4122 u78 78),Z273,Z273⟩,⟨Z1111,Z5007,Z1111,Z1111⟩,⟨Z2060,Z5807,Z2060,Z2060⟩,⟨(R u64 Z2855 64),(R Z7176 u16 16),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z402,Z4352,Z402,Z402⟩,⟨Z1240,(R Z5143 u78 78),Z1240,Z1240⟩,⟨(R u43 Z2243 43),Z6326,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R Z7341 u16 16),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4733 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1517 u125 125),Z5295,(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨(R u113 Z2507 113),Z6801,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3517,(R (R Z7523 u28 28) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z162,Z3858,(R (R Z7739 u28 28) u92 92),Z162⟩,⟨Z1005,Z4894,Z1005,Z1005⟩,⟨Z1889,Z5676,Z1889,Z1889⟩,⟨(R u49 Z2688 49),(R (R Z6999 u28 28) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z322,(R Z4166 u78 78),Z322,Z322⟩,⟨Z1133,Z5038,Z1133,Z1133⟩,⟨Z2085,Z5843,Z2085,Z2085⟩,⟨(R Z2887 u128 128),Z7231,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u26 Z478 26),Z4500,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1299,(R Z5174 u78 78),Z1299,Z1299⟩,⟨(R u107 Z2275 107),(R (R Z6534 u28 28) u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3319,(R Z7367 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R Z746 u16 16),(R Z4761 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u32 Z1575 32),Z5358,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u49 Z2523 49),(R (R Z6842 u28 28) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3613,Z7571,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,Z7613,(R u65 Z27 65)⟩,⟨Z812,Z4794,Z812,Z812⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5446 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6918 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z190,Z4024,Z7784,Z190⟩,⟨(R u23 Z1044 23),Z4932,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z2017,Z5722,Z2017,Z2017⟩,⟨Z2773,(R Z7065 u16 16),Z2773,Z2773⟩⟩,⟨⟨Z366,Z4230,Z366,Z366⟩,⟨(R u23 Z1155 23),(R Z5079 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2176,Z6074,Z2176,Z2176⟩,⟨(R u43 Z3009 43),(R (R (R Z7297 u16 16) u28 28) u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z548 107),Z4612,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1360,Z5217,Z1360,Z1360⟩,⟨(R u109 Z2324 109),(R (R Z6721 u28 28) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3399,Z7435,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,Z7654,(R u65 Z63 65)⟩,⟨Z921,Z4843,Z921,Z921⟩,⟨Z1807,Z5476,Z1807,Z1807⟩,⟨Z2648,Z6943,Z2648,Z2648⟩⟩,⟨⟨Z244,Z4078,Z244,Z244⟩,⟨Z1099,Z4961,Z1099,Z1099⟩,⟨(R Z2048 u111 111),(R Z5789 u102 102),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2841,(R (R Z7134 u28 28) u92 92),Z2841,Z2841⟩⟩,⟨⟨Z389,Z4304,Z389,Z389⟩,⟨(R u32 (R u23 Z1206 23) 32),(R Z5127 u78 78),(R u32 (R u23 Z1206 23) 32),(R u32 (R u23 Z1206 23) 32)⟩,⟨(R u107 Z2226 107),(R Z6241 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3092,(R Z7325 u16 16),Z3092,Z3092⟩⟩,⟨⟨Z602,Z4674,Z602,Z602⟩,⟨Z1488,Z5265,Z1488,Z1488⟩,⟨Z2435,(R (R (R Z6769 u16 16) u28 28) u92 92),Z2435,Z2435⟩,⟨Z3464,Z7459,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R (R Z7691 u28 28) u92 92),(R u65 Z126 65)⟩,⟨(R Z985 u87 87),(R Z4876 u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1875,Z5500,Z1875,Z1875⟩,⟨Z2671,Z6975,Z2671,Z2671⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4130 u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1115,Z5022,Z1115,Z1115⟩,⟨Z2064,(R Z5818 u102 102),Z2064,Z2064⟩,⟨(R u64 Z2860 64),(R Z7181 u16 16),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4360,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1249 u87 87) u96 96),(R Z5158 u78 78),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨(R u43 Z2247 43),Z6366,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R (R Z7353 u16 16) u28 28) u92 92),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4743 u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u32 Z1521 32),Z5303,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 Z2511 113),Z6811,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3564,(R (R Z7528 u28 28) u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z172,Z3866,(R (R Z7748 u28 28) u92 92),Z172⟩,⟨Z1018,(R Z4906 u78 78),Z1018,Z1018⟩,⟨(R u109 Z1930 109),(R Z5683 u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),Z7004,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z333,(R Z4174 u78 78),Z333,Z333⟩,⟨Z1137,Z5044,Z1137,Z1137⟩,⟨Z2095,Z5854,Z2095,Z2095⟩,⟨(R Z2892 u128 128),Z7239,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4524 u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1305 u90 90),(R Z5180 u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2294,(R (R Z6550 u28 28) u92 92),Z2294,Z2294⟩,⟨Z3337,(R (R Z7401 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z750,(R Z4765 u78 78),Z750,Z750⟩,⟨Z1584,(R Z5365 u102 102),Z1584,Z1584⟩,⟨(R u49 Z2527 49),Z6848,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3617,Z7575,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3680,(R (R Z7633 u28 28) u92 92),(R u65 Z31 65)⟩,⟨(R (R Z827 u78 78) u96 96),Z4802,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1754,Z5450,Z1754,Z1754⟩,⟨(R u113 Z2604 113),(R Z6923 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4032,Z7805,(R u1 Z195 1)⟩,⟨Z1076,Z4943,Z1076,Z1076⟩,⟨Z2022,(R Z5728 u102 102),Z2022,Z2022⟩,⟨Z2787,Z7086,Z2787,Z2787⟩⟩,⟨⟨(R Z377 u16 16),Z4235,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1161 23),(R Z5083 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2201,Z6121,Z2201,Z2201⟩,⟨(R u107 Z3033 107),(R Z7303 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4632 u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1385 u28 28),Z5249,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2330 45),(R Z6732 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3434,(R (R Z7446 u28 28) u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3724,Z7658,(R u65 Z67 65)⟩,⟨Z932,Z4850,Z932,Z932⟩,⟨Z1837,(R Z5482 u102 102),Z1837,Z1837⟩,⟨Z2659,Z6959,Z2659,Z2659⟩⟩,⟨⟨Z258,Z4096,Z258,Z258⟩,⟨Z1103,Z4996,Z1103,Z1103⟩,⟨Z2052,(R Z5793 u102 102),Z2052,Z2052⟩,⟨(R u64 Z2845 64),Z7140,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z393,Z4328,Z393,Z393⟩,⟨(R u23 Z1211 23),(R Z5132 u78 78),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u107 Z2232 107),(R Z6266 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3102 u92 92),(R Z7332 u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z612 u92 92),Z4682,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1495,Z5282,Z1495,Z1495⟩,⟨(R (R Z2482 u111 111) u128 128),Z6780,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨Z3491,Z7492,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z139,Z3810,(R (R Z7695 u28 28) u92 92),Z139⟩,⟨Z990,(R Z4880 u102 102),Z990,Z990⟩,⟨Z1880,Z5656,Z1880,Z1880⟩,⟨Z2675,Z6980,Z2675,Z2675⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4146 u78 78),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1125,Z5026,Z1125,Z1125⟩,⟨Z2068,(R Z5824 u102 102),Z2068,Z2068⟩,⟨Z2870,Z7200,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z449 65),Z4488,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1254,(R Z5162 u78 78),Z1254,Z1254⟩,⟨(R u43 Z2251 43),Z6458,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R (R Z7357 u16 16) u28 28) u92 92),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z665 u78 78),Z4748,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u32 (R u26 Z1530 26) 32),Z5316,(R u32 (R u26 Z1530 26) 32),(R u32 (R u26 Z1530 26) 32)⟩,⟨(R u113 Z2515 113),Z6820,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,Z7533,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z176,Z3976,(R (R Z7764 u28 28) u92 92),Z176⟩,⟨Z1025,(R (R Z4913 u78 78) u102 102),Z1025,Z1025⟩,⟨Z1949,Z5689,Z1949,Z1949⟩,⟨Z2734,Z7022,Z2734,Z2734⟩⟩,⟨⟨(R Z349 u87 87),Z4192,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1141,(R Z5057 u78 78),Z1141,Z1141⟩,⟨(R Z2099 u102 102),Z5982,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2946,(R (R Z7250 u28 28) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4533,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1314 26),Z5193,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 Z2301 45),Z6582,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3353,(R (R Z7413 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z756,Z4775,Z756,Z756⟩,⟨(R u127 Z1611 127),Z5386,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2531 49),Z6852,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3632,(R (R Z7590 u28 28) u92 92),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3649,Z7598,(R u65 Z20 65)⟩,⟨(R Z772 u111 111),Z4780,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u64 (R u32 Z1634 32) 64),Z5400,(R u64 (R u32 Z1634 32) 64),(R u64 (R u32 Z1634 32) 64)⟩,⟨(R u113 Z2552 113),(R (R Z6891 u28 28) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z181,Z3983,Z7773,Z181⟩,⟨(R Z1036 u92 92),(R Z4918 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1964,Z5698,Z1964,Z1964⟩,⟨(R Z2758 u62 62),(R Z7054 u16 16),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z354,Z4212,Z354,Z354⟩,⟨Z1146,(R Z5066 u78 78),Z1146,Z1146⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6038 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u126 Z2978 126),Z7263,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4542,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1325 26),Z5205,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u45 Z2310 45),Z6646,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3380,Z7420,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3688,(R (R Z7645 u28 28) u92 92),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4808,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1778 u102 102),Z5458,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2616 113),Z6933,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4050 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1091 u87 87),Z4949,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2032,Z5735,Z2032,Z2032⟩,⟨Z2816,Z7110,Z2816,Z2816⟩⟩,⟨⟨Z382,Z4244,Z382,Z382⟩,⟨(R u23 Z1166 23),(R Z5093 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 Z2212 43),(R Z6170 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7312 u16 16),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R Z587 u16 16),Z4650,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1407 u92 92),Z5254,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2338 45),Z6743,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3454,(R (R Z7451 u28 28) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,Z7675,(R u1 Z89 1)⟩,⟨Z944,Z4856,Z944,Z944⟩,⟨Z1858,Z5489,Z1858,Z1858⟩,⟨Z2664,Z6966,Z2664,Z2664⟩⟩,⟨⟨Z269,Z4108,Z269,Z269⟩,⟨Z1108,(R Z5004 u102 102),Z1108,Z1108⟩,⟨Z2057,Z5802,Z2057,Z2057⟩,⟨(R u64 Z2851 64),Z7160,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z398,Z4346,Z398,Z398⟩,⟨(R u32 Z1219 32),(R (R Z5140 u78 78) u102 102),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u107 Z2240 107),Z6302,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3202 126),(R Z7337 u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z617 u92 92),Z4700,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1506,(R Z5289 u102 102),Z1506,Z1506⟩,⟨(R u49 Z2491 49),Z6794,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3505,Z7507,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z159,Z3829,(R (R Z7736 u28 28) u92 92),Z159⟩,⟨Z999,Z4889,Z999,Z999⟩,⟨Z1886,(R Z5672 u102 102),Z1886,Z1886⟩,⟨Z2680,(R (R Z6995 u28 28) u92 92),Z2680,Z2680⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4160 u78 78) u102 102),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1130,(R Z5033 u102 102),Z1130,Z1130⟩,⟨Z2082,Z5838,Z2082,Z2082⟩,⟨Z2879,Z7218,Z2879,Z2879⟩⟩,⟨⟨(R u26 Z471 26),Z4497,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1292,(R (R Z5169 u78 78) u102 102),Z1292,Z1292⟩,⟨(R u107 Z2272 107),(R (R Z6494 u28 28) u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 (R u32 Z3283 32) 64),(R Z7364 u16 16),(R u64 (R u32 Z3283 32) 64),(R u64 (R u32 Z3283 32) 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4757 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1572,Z5322,Z1572,Z1572⟩,⟨(R u113 Z2520 113),(R (R Z6829 u28 28) u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3589,Z7552,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,Z7602,(R u65 Z24 65)⟩,⟨(R Z776 u111 111),Z4790,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5409,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2556 113),Z6905,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z187,Z4008,Z7779,Z187⟩,⟨(R Z1040 u92 92),(R Z4929 u102 102),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1969,Z5719,Z1969,Z1969⟩,⟨Z2764,(R Z7060 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z360,(R Z4224 u102 102),Z360,Z360⟩,⟨(R u23 Z1151 23),(R Z5070 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6062 u28 28) u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2996 u90 90),(R Z7294 u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u107 Z542 107),Z4600,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R u26 Z1329 26) u28 28),(R Z5214 u102 102),(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨(R u109 Z2315 109),(R Z6715 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3394,Z7429,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R (R Z7650 u28 28) u92 92),(R u1 Z44 1)⟩,⟨Z883,Z4840,Z883,Z883⟩,⟨(R Z1782 u102 102),(R Z5473 u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2645,Z6940,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z233 65),Z4062,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1096,(R Z4958 u102 102),Z1096,Z1096⟩,⟨(R Z2044 u111 111),Z5743,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u127 Z2830 127),(R (R Z7128 u28 28) u92 92),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z386,Z4296,Z386,Z386⟩,⟨(R u23 Z1173 23),(R Z5097 u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u43 Z2223 43),Z6218,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 Z3063 64),(R (R (R Z7322 u16 16) u28 28) u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z592,Z4661,Z592,Z592⟩,⟨(R Z1411 u92 92),Z5262,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6765 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3460,Z7456,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R (R Z7688 u28 28) u92 92),(R u65 Z117 65)⟩,⟨Z971,Z4871,Z971,Z971⟩,⟨Z1869,Z5495,Z1869,Z1869⟩,⟨Z2668,(R (R Z6972 u28 28) u92 92),Z2668,Z2668⟩⟩,⟨⟨Z276,(R Z4124 u78 78),Z276,Z276⟩,⟨Z1112,Z5008,Z1112,Z1112⟩,⟨Z2061,Z5808,Z2061,Z2061⟩,⟨Z2856,(R Z7177 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z403,Z4354,Z403,Z403⟩,⟨Z1243,(R Z5144 u78 78),Z1243,Z1243⟩,⟨(R u43 Z2244 43),Z6334,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R (R Z7343 u16 16) u28 28) u92 92),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u45 Z627 45),Z4736,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1518 u125 125),Z5298,(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u113 Z2508 113),Z6806,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3536,(R (R Z7525 u28 28) u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z163,Z3859,(R (R Z7742 u28 28) u92 92),Z163⟩,⟨Z1008,Z4895,Z1008,Z1008⟩,⟨Z1890,Z5677,Z1890,Z1890⟩,⟨(R u113 Z2708 113),Z7001,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z328,(R Z4168 u78 78),Z328,Z328⟩,⟨Z1134,Z5039,Z1134,Z1134⟩,⟨Z2092,Z5844,Z2092,Z2092⟩,⟨(R Z2888 u128 128),Z7234,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z489,Z4502,Z489,Z489⟩,⟨(R Z1301 u90 90),(R Z5175 u78 78),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2276 107),(R (R Z6538 u28 28) u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3325,(R Z7384 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R Z747 u16 16),(R Z4762 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u32 (R u23 Z1577 23) 32),Z5359,(R u32 (R u23 Z1577 23) 32),(R u32 (R u23 Z1577 23) 32)⟩,⟨(R u49 Z2524 49),(R (R Z6843 u28 28) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3614,Z7572,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,Z7614,(R u65 Z28 65)⟩,⟨Z821,Z4795,Z821,Z821⟩,⟨Z1731,Z5447,Z1731,Z1731⟩,⟨(R u49 Z2579 49),(R Z6919 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z191,Z4026,Z7787,Z191⟩,⟨(R u23 Z1045 23),Z4933,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z2018,(R Z5725 u102 102),Z2018,Z2018⟩,⟨(R u126 Z2775 126),(R (R Z7072 u28 28) u92 92),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z369,Z4232,Z369,Z369⟩,⟨(R u23 Z1158 23),(R (R Z5080 u78 78) u102 102),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2177,Z6078,Z2177,Z2177⟩,⟨(R u43 Z3015 43),(R Z7298 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4624 u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1381 u28 28),Z5218,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2326 109),Z6722,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3401,Z7442,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,Z7655,(R u65 Z64 65)⟩,⟨Z922,Z4844,Z922,Z922⟩,⟨(R u107 Z1815 107),Z5477,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2650,Z6947,Z2650,Z2650⟩⟩,⟨⟨Z247,Z4080,Z247,Z247⟩,⟨Z1100,Z4962,Z1100,Z1100⟩,⟨Z2049,(R Z5790 u102 102),Z2049,Z2049⟩,⟨(R u64 Z2842 64),Z7137,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z390,Z4322,Z390,Z390⟩,⟨(R u23 Z1207 23),(R Z5129 u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u107 Z2228 107),(R (R (R Z6254 u16 16) u28 28) u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3099 u128 128),(R Z7326 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z604,Z4676,Z604,Z604⟩,⟨Z1489,Z5279,Z1489,Z1489⟩,⟨(R Z2457 u16 16),(R Z6770 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3465,Z7475,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R (R Z7692 u28 28) u92 92),(R u65 Z127 65)⟩,⟨Z986,(R Z4877 u102 102),Z986,Z986⟩,⟨Z1876,Z5503,Z1876,Z1876⟩,⟨Z2672,Z6976,Z2672,Z2672⟩⟩,⟨⟨(R Z296 u102 102),(R Z4132 u78 78),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1122,Z5023,Z1122,Z1122⟩,⟨Z2065,(R Z5819 u102 102),Z2065,Z2065⟩,⟨Z2863,Z7191,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z437 65),Z4472,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z5159 u78 78),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R u43 Z2248 43),Z6378,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u127 Z3255 127),(R (R (R Z7354 u16 16) u28 28) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u109 Z659 109),Z4745,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u32 Z1522 32),Z5304,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2512 113),Z6812,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3566,(R (R Z7529 u28 28) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z173,Z3868,(R (R Z7750 u28 28) u92 92),Z173⟩,⟨Z1019,(R Z4909 u78 78),Z1019,Z1019⟩,⟨(R u109 Z1931 109),(R Z5684 u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),Z7005,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z335,(R Z4176 u78 78),Z335,Z335⟩,⟨Z1138,Z5047,Z1138,Z1138⟩,⟨(R Z2096 u102 102),Z5857,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u113 Z2928 113),Z7246,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4528,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1306,(R Z5183 u78 78),Z1306,Z1306⟩,⟨(R u45 Z2298 45),(R (R Z6554 u28 28) u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3339,Z7402,Z3339,Z3339⟩⟩,⟨⟨Z752,Z4769,Z752,Z752⟩,⟨(R u23 Z1586 23),Z5366,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u49 Z2528 49),Z6849,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3618,(R (R Z7578 u28 28) u92 92),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3682,Z7639,(R u65 Z32 65)⟩,⟨(R (R Z829 u78 78) u96 96),Z4804,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1755,Z5451,Z1755,Z1755⟩,⟨(R u113 Z2605 113),(R Z6925 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4034,Z7819,(R u1 Z200 1)⟩,⟨Z1077,(R Z4944 u102 102),Z1077,Z1077⟩,⟨Z2025,(R Z5729 u102 102),Z2025,Z2025⟩,⟨(R u23 Z2797 23),(R (R Z7097 u28 28) u92 92),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R Z378 u16 16),Z4236,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1162 23),(R Z5084 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2202,Z6122,Z2202,Z2202⟩,⟨(R u107 Z3035 107),(R Z7308 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4634 u102 102),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1397,(R Z5250 u102 102),Z1397,Z1397⟩,⟨(R u45 Z2331 45),Z6734,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3436,(R (R Z7447 u28 28) u92 92),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,Z7667,(R u65 Z68 65)⟩,⟨(R Z933 u90 90),Z4852,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1849,(R Z5483 u102 102),Z1849,Z1849⟩,⟨Z2660,(R (R Z6961 u28 28) u92 92),Z2660,Z2660⟩⟩,⟨⟨Z261,Z4098,Z261,Z261⟩,⟨Z1104,Z4997,Z1104,Z1104⟩,⟨Z2053,Z5796,Z2053,Z2053⟩,⟨Z2846,Z7141,Z2846,Z2846⟩⟩,⟨⟨Z394,Z4334,Z394,Z394⟩,⟨(R u32 Z1215 32),(R Z5133 u78 78),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u107 Z2233 107),(R Z6270 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R (R Z7333 u16 16) u28 28) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z613,Z4684,Z613,Z613⟩,⟨Z1497,(R Z5285 u102 102),Z1497,Z1497⟩,⟨(R Z2483 u111 111),Z6781,(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨Z3495,Z7496,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3811,Z7703,Z141⟩,⟨Z992,Z4883,Z992,Z992⟩,⟨Z1882,Z5657,Z1882,Z1882⟩,⟨Z2676,(R (R Z6982 u28 28) u92 92),Z2676,Z2676⟩⟩,⟨⟨Z300,(R Z4148 u78 78),Z300,Z300⟩,⟨Z1126,(R Z5029 u102 102),Z1126,Z1126⟩,⟨Z2069,(R Z5825 u102 102),Z2069,Z2069⟩,⟨Z2872,(R (R Z7205 u28 28) u92 92),Z2872,Z2872⟩⟩,⟨⟨Z455,Z4490,Z455,Z455⟩,⟨(R u26 Z1255 26),(R (R Z5165 u78 78) u102 102),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2252 43),Z6466,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R (R Z7358 u16 16) u28 28) u92 92),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩,⟨⟨Z688,(R Z4751 u78 78),Z688,Z688⟩,⟨(R u32 (R u26 Z1531 26) 32),Z5318,(R u32 (R u26 Z1531 26) 32),(R u32 (R u26 Z1531 26) 32)⟩,⟨(R u113 Z2516 113),Z6822,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3574,Z7534,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z177,(R Z3978 u78 78),Z7769,Z177⟩,⟨Z1027,(R Z4914 u78 78),Z1027,Z1027⟩,⟨Z1955,Z5690,Z1955,Z1955⟩,⟨Z2750,Z7023,Z2750,Z2750⟩⟩,⟨⟨(R Z350 u87 87),Z4194,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1142,(R Z5058 u78 78),Z1142,Z1142⟩,⟨Z2100,(R (R Z5990 u28 28) u92 92),Z2100,Z2100⟩,⟨Z2949,(R (R Z7251 u28 28) u92 92),Z2949,Z2949⟩⟩,⟨⟨Z512,Z4534,Z512,Z512⟩,⟨(R u26 Z1315 26),Z5197,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 Z2305 45),Z6586,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3357,Z7414,Z3357,Z3357⟩⟩,⟨⟨Z758,(R Z4776 u102 102),Z758,Z758⟩,⟨(R u127 Z1614 127),Z5387,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2532 49),Z6853,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3633,(R (R Z7592 u28 28) u92 92),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39354 ok39354)
