import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s40526 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408159) (lf 882802289357127728) (lf 90117)) (node (lf 1302673) (lf 112163272884288) (lf 1302673) (lf 1302673)) (node (lf 833265998702641304) (lf 7379454321087469649950) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1925283) (lf 129749620514896) (lf 1925283) (lf 1925283))) (node (node (lf 92918464454791) (lf 3391821) (lf 1098986069003206724) (lf 92918464454791)) (node (lf 101716168335497) (lf 1144006673993547816) (lf 101716168335497) (lf 101716168335497)) (node (lf 175926223028272) (lf 7600959370658021179432) (lf 175926223028272) (lf 175926223028272)) (node (lf 16846282987) (lf 1062924286098538504) (lf 16846282987) (lf 16846282987))) (node (node (lf 5301854223) (lf 3473791) (lf 5301854223) (lf 5301854223)) (node (lf 130304812884109) (lf 6862900447727854010392) (lf 130304812884109) (lf 130304812884109)) (node (lf 15772278987) (lf 954873077803057216) (lf 15772278987) (lf 15772278987)) (node (lf 9224480056519836713138) (lf 1062952875682791438) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910023) (lf 107214866432028) (lf 1677910023) (lf 1677910023)) (node (lf 8929061901273685835922) (lf 954849988058529820) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 679959) (lf 950367284521107492) (lf 679959) (lf 679959)) (node (lf 1711436585663037532) (lf 9002776811174164250662) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1597579) (lf 3162411) (lf 1062952878098710578) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 1144026468625399884) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105015911276715) (lf 7822230222052832739358) (lf 105015911276715) (lf 105015911276715)) (node (lf 15638241477) (lf 666607517010395144) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454313395251101828) (lf 3424599) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118005452542083208) (lf 900819990696493110) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 125907840344261) (lf 1144008871808335916) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307900154029) (lf 6494019602851450667020) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 97316511015053) (lf 112163273441356) (lf 97316511015053) (lf 97316511015053)) (node (lf 7449485327) (lf 6715425574329711493144) (lf 7449485327) (lf 7449485327)) (node (lf 130305886871749) (lf 9298113889528636407886) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104664461525) (lf 882808890990297108) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1261021641035644936) (lf 138551552344092) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 134702322573477) (lf 927836086473162780) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973286937) (lf 1098994318696153126) (lf 5973286937) (lf 5973286937)) (node (lf 17114816759) (lf 103365233737766) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 10000343173) (lf 3506485) (lf 127555697705040) (lf 10000343173)) (node (lf 3691307015) (lf 900803498022076440) (lf 3691307015) (lf 3691307015)) (node (lf 138551150198956) (lf 9371783745845017919518) (lf 138551150198956) (lf 138551150198956)) (node (lf 15638257831) (lf 828753600028393480) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 3342701) (lf 13624500363) (lf 13624500363)) (node (lf 1053944578863022218) (lf 139647641436224) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15503794375) (lf 927840484519837748) (lf 15503794375) (lf 15503794375)) (node (lf 909391) (lf 103363488907276) (lf 909391) (lf 909391))) (node (node (lf 7748434236364146507923) (lf 83567178965016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 401449) (lf 7379535382582227583000) (lf 401449) (lf 401449)) (node (lf 131405532717255) (lf 116011094343692) (lf 131405532717255) (lf 131405532717255)) (node (lf 17114783987) (lf 8560036937906308562980) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269787) (lf 1144021518340046878) (lf 1269787) (lf 1269787)) (node (lf 9002857884217955877012) (lf 954863182198259740) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1663131) (lf 950367285460631602) (lf 1663131) (lf 1663131)) (node (lf 3285391) (lf 1044936280029069354) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 129754989428816) (lf 11208302727)) (node (lf 26940786663433) (lf 138548129792028) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216705591) (lf 6715389554328785485864) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474212521) (lf 8781442887394336833544) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112711552835723) (lf 3473785) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577771) (lf 756688302966538264) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147973) (lf 1135007169977516086) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726417) (lf 8781397854696597929998) (lf 7315726417) (lf 7315726417))) (node (node (lf 99516071190675) (lf 107212987154460) (lf 99516071190675) (lf 99516071190675)) (node (lf 92487031301390908245950482) (lf 9298077831044803428376) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728659) (lf 950352989795991572) (lf 1728659) (lf 1728659)) (node (lf 8389615675) (lf 1044936279626416164) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478164980977407000588) (lf 954870335600754742) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 135802102669479) (lf 927851479636181020) (lf 135802102669479) (lf 135802102669479)) (node (lf 942183) (lf 116011228954686) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 855785096081817648) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 1062946276331094064) (lf 77978150488493595035746308)) (node (lf 319523) (lf 116553870213155) (lf 319523) (lf 319523)) (node (lf 101716906541208) (lf 6862963501421172195358) (lf 101716906541208) (lf 101716906541208)) (node (lf 1876069) (lf 1062977069569114216) (lf 1876069) (lf 1876069))) (node (node (lf 110512261111943) (lf 3408207) (lf 1099005860212703312) (lf 110512261111943)) (node (lf 97318121808009) (lf 1144008873016803372) (lf 97318121808009) (lf 97318121808009)) (node (lf 175926223028272) (lf 7527082324569524437036) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772246187) (lf 846754804666581004) (lf 15772246187) (lf 15772246187))) (node (node (lf 113809185431687) (lf 10939924508) (lf 113809185431687) (lf 113809185431687)) (node (lf 8707709976289488486540) (lf 7600770210677578252312) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 1135019264605519936) (lf 1679437) (lf 1679437)) (node (lf 7852679221) (lf 1062927584633421838) (lf 7852679221) (lf 7852679221))) (node (node (lf 3691241495) (lf 109955995164700) (lf 3691241495) (lf 3691241495)) (node (lf 64324987412501) (lf 819747494782369820) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038938879508502) (lf 1071972720797663268) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139105067245805) (lf 792724799251415078) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1089541) (lf 3457325) (lf 12617973840) (lf 1089541)) (node (lf 99517145063557) (lf 1135023662652096547) (lf 99517145063557) (lf 99517145063557)) (node (lf 7010609527555859234970) (lf 819741997895434270) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906676901) (lf 6567779555349635563528) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 3391835) (lf 1006739467) (lf 1006739467)) (node (lf 3959791659) (lf 1144014370574942262) (lf 3959791659) (lf 3959791659)) (node (lf 125908377247941) (lf 9298113870836938735660) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104127393965) (lf 8707628891700623392780) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9731940489) (lf 116557896908867) (lf 9731940489) (lf 9731940489)) (node (lf 4228210703) (lf 7527082313574408159256) (lf 4228210703) (lf 4228210703)) (node (lf 129756131049668) (lf 950350789967396872) (lf 129756131049668) (lf 129756131049668)) (node (lf 1135041812513980628) (lf 1071960075340202004) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1261056275853262856) (lf 819744752982736926) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 134702859493557) (lf 819754091852234780) (lf 134702859493557) (lf 134702859493557)) (node (lf 778315) (lf 116011094589482) (lf 778315) (lf 778315)) (node (lf 17114783935) (lf 1098981674312433702) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 11074117765) (lf 3506487) (lf 1071984267011932264) (lf 11074117765)) (node (lf 127005875314855) (lf 1143997877900525592) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356244535) (lf 954849988058808350) (lf 35738356244535) (lf 35738356244535)) (node (lf 16577781927) (lf 8560036922513145774088) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143932939) (lf 3441009) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926672416811) (lf 1135017066924834888) (lf 59926672416811) (lf 59926672416811)) (node (lf 15503777927) (lf 9371846808334429126708) (lf 15503777927) (lf 15503777927)) (node (lf 1144045712696983758) (lf 1098981672567603212) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 46731190509587) (lf 900827138058944536) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362477609) (lf 9297996766251510611992) (lf 4362477609) (lf 4362477609)) (node (lf 130855776895174) (lf 950349690858405902) (lf 130855776895174) (lf 130855776895174)) (node (lf 16577781943) (lf 846770199440212004) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080595979) (lf 107213926957100) (lf 2080595979) (lf 2080595979)) (node (lf 11437512784544503578646) (lf 900822184887795740) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8389369941) (lf 1071972721737187378) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 103365502173226) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 1071984267280367720) (lf 13355835527)) (node (lf 57727649128485) (lf 819742003264143390) (lf 57727649128485) (lf 57727649128485)) (node (lf 4228309023) (lf 9297933724652820332584) (lf 4228309023) (lf 4228309023)) (node (lf 1049465172316979368) (lf 101164197216264) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552835717) (lf 3219847) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460059277) (lf 837753097467166744) (lf 103915460059277) (lf 103915460059277)) (node (lf 127556839325892) (lf 900822184887844922) (lf 127556839325892) (lf 127556839325892)) (node (lf 1657385143260479568) (lf 8781415869095107444750) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 117108257235077) (lf 94560953065500) (lf 117108257235077) (lf 117108257235077)) (node (lf 133602945179827) (lf 9298113859841822457880) (lf 133602945179827) (lf 133602945179827)) (node (lf 102762089264516544363790356) (lf 950363984912433172) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980599019) (lf 882808892064038948) (lf 16980599019) (lf 16980599019))) (node (node (lf 10551960982613777399830) (lf 102259078201402) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015642742935) (lf 954875276826345500) (lf 105015642742935) (lf 105015642742935)) (node (lf 106994141370981130044981282) (lf 127555966140499) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408153) (lf 1071957878195994672) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 8781713125362212110384) (lf 1335429)) (node (lf 1368227) (lf 138549404860480) (lf 1368227) (lf 1368227)) (node (lf 11585104751532957843482) (lf 9297933719155262193694) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852630117) (lf 1099008065611399276) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187370117) (lf 3375445) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447385737) (lf 900818891184865332) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630403) (lf 9297978762848117375020) (lf 1630403) (lf 1630403)) (node (lf 8389501029) (lf 6493992581253686394892) (lf 8389501029) (lf 8389501029))) (node (node (lf 711647915559436422) (lf 107214464483380) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4228259883) (lf 6346436649659320827928) (lf 4228259883) (lf 4228259883)) (node (lf 59928820162629) (lf 1144027563506122816) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852564565) (lf 846766899831537684) (lf 7852564565) (lf 7852564565))) (node (node (lf 12282175639) (lf 112155286855708) (lf 12282175639) (lf 12282175639)) (node (lf 103916265447603) (lf 1134999473395925020) (lf 103916265447603) (lf 103916265447603)) (node (lf 2023623) (lf 116010826121254) (lf 2023623) (lf 2023623)) (node (lf 139104664527037) (lf 9002803832771928522790) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 134153036562548) (lf 4630585349)) (node (lf 125906229436549) (lf 1144052856904466556) (lf 125906229436549) (lf 125906229436549)) (node (lf 9224218816401005428890) (lf 7822239229252087496734) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892455) (lf 7231862342004387381256) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3162467) (lf 9597722763) (lf 9597722763)) (node (lf 90068884532266470469812234) (lf 954865385248292922) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7822338331541218279556) (lf 9297978767246163886132) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1135037413930401964) (lf 8781442889593360089100) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 792713258540826760) (lf 139651064135806) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 7449403407) (lf 9371756720948718764056) (lf 7449403407) (lf 7449403407)) (node (lf 129756131000460) (lf 950363984107126792) (lf 129756131000460) (lf 129756131000460)) (node (lf 9298262528114529304756) (lf 8781695095570539806740) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10268893321) (lf 927848736225869854) (lf 10268893321) (lf 10268893321)) (node (lf 103915996881045) (lf 927840484519739420) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007691) (lf 1062965521945559082) (lf 1007691) (lf 1007691)) (node (lf 2089213) (lf 1071947978161913894) (lf 2089213) (lf 2089213)))) (node (node (node (lf 13221798021) (lf 3440955) (lf 1044939579771912254) (lf 13221798021)) (node (lf 1035927981128999074) (lf 98965710602268) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 4362592311) (lf 9371846796239801221150) (lf 4362592311) (lf 4362592311)) (node (lf 860263) (lf 765686708812726280) (lf 860263) (lf 860263))) (node (node (lf 9887652997285959254020) (lf 3178869) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 26941055082509) (lf 1135019265948090444) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874309) (lf 837769590544482358) (lf 57729796874309) (lf 57729796874309)) (node (lf 139654017630414) (lf 8781695091172493295628) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 46730922074117) (lf 1134990677302861848) (lf 46730922074117) (lf 46730922074117)) (node (lf 11879645328) (lf 927825091357048856) (lf 11879645328) (lf 11879645328)) (node (lf 44535523156041) (lf 116010825924622) (lf 44535523156041) (lf 44535523156041)) (node (lf 206716105818200) (lf 846773497975144484) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 12550660251) (lf 98960341893155) (lf 12550660251) (lf 12550660251)) (node (lf 105015777091763) (lf 1135009369000722460) (lf 105015777091763) (lf 105015777091763)) (node (lf 8389369885) (lf 116011631575108) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 1098981674580869162) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3293511) (lf 1099009163579523182) (lf 1122313)) (node (lf 10920940892388331929608) (lf 918821195066474526) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 105015911309471) (lf 837761893963087912) (lf 105015911309471) (lf 105015911309471)) (node (lf 7449976939) (lf 882808890184990728) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891648401546) (lf 3441021) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318390243469) (lf 927825091356753944) (lf 97318390243469) (lf 97318390243469)) (node (lf 127556839309448) (lf 1135009369000771642) (lf 127556839309448) (lf 127556839309448)) (node (lf 1657384043480219696) (lf 8707655914397899292686) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 954846693886673028) (lf 98959536447516) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 102816619585683) (lf 774706000279355420) (lf 102816619585683) (lf 102816619585683)) (node (lf 117112082825364) (lf 1071972719723921428) (lf 117112082825364) (lf 117112082825364)) (node (lf 17114816699) (lf 1071960076413943844) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671579287) (lf 954870335869190202) (lf 10671579287) (lf 10671579287)) (node (lf 9076653869361651925142) (lf 1135020364117164060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876163) (lf 134154580099188) (lf 1876163) (lf 1876163)) (node (lf 3522841) (lf 1044938479454978096) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 855785096216035378) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 954873085252239432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 138001528627387) (lf 810734798640676894) (lf 138001528627387) (lf 138001528627387)) (node (lf 7852564517) (lf 8559919828922833928200) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261177481) (lf 3490133) (lf 110512261177481) (lf 110512261177481)) (node (lf 128105521160329) (lf 1135006071808557108) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926681079912863791333380) (lf 918828887084367916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792233005) (lf 8707601870102859120652) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927828394321764486) (lf 10939924544) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288653839) (lf 9371702677753190219800) (lf 3288653839) (lf 3288653839)) (node (lf 100344827939109294114947140) (lf 7822338331533634011208) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 112434676543674628493180980) (lf 846774596413046804) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12282224791) (lf 113262784528412) (lf 12282224791) (lf 12282224791)) (node (lf 103915996995749) (lf 837764092583575580) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973385289) (lf 116009617457190) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544902398014) (lf 1044936279760633894) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483200005) (lf 3309875) (lf 1098982775032021054) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 810731505474502680) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139100906021037) (lf 7379535385880762466334) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563847118569510) (lf 8781388844198808289288) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10403045515) (lf 3424615) (lf 10403045515) (lf 10403045515)) (node (lf 837764100167843978) (lf 112159850332224) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1630279) (lf 7822257255745224917044) (lf 1630279) (lf 1630279)) (node (lf 909419) (lf 101164465651724) (lf 909419) (lf 909419))) (node (node (lf 12013707411) (lf 878288798956634136) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 7822239225953552613400) (lf 1450033) (lf 1450033)) (node (lf 100948774286038799349235726) (lf 1071972718918615048) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1040503) (lf 6567788577942053109796) (lf 1040503) (lf 1040503))) (node (node (lf 12416393365) (lf 1135014319085289502) (lf 12416393365) (lf 12416393365)) (node (lf 6936804533563976614036) (lf 837769590141796380) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728715) (lf 116010288545840) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 8707655929791062081578) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3408193) (lf 107764756643908) (lf 2617319431)) (node (lf 1384489) (lf 109960827043868) (lf 1384489) (lf 1384489)) (node (lf 8523358271) (lf 9371873817837565493278) (lf 8523358271) (lf 8523358271)) (node (lf 860201) (lf 7010555456314998652936) (lf 860201) (lf 860201))) (node (node (lf 81000834017453136196747268) (lf 3375481) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11068532859376786292748) (lf 1135023663994601556) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 99135754527527676485877828) (lf 900819985864589366) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449976881) (lf 8781388847497343172622) (lf 7449976881) (lf 7449976881))) (node (node (lf 46732801187861) (lf 1144003925751349272) (lf 46732801187861) (lf 46732801187861)) (node (lf 32439284424723) (lf 7822320290746845429784) (lf 32439284424723) (lf 32439284424723)) (node (lf 696403) (lf 1071972719321268238) (lf 696403) (lf 696403)) (node (lf 2056315) (lf 8781442902787499622436) (lf 2056315) (lf 2056315))) (node (node (lf 1279038238836817932) (lf 1144021519816441908) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015777091751) (lf 113254932676636) (lf 105015777091751) (lf 105015777091751)) (node (lf 843877) (lf 129756533555308) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 1071950177185169450) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40134926082057) (lf 3457353) (lf 1071961172301447230) (lf 40134926082057)) (node (lf 128104447402149) (lf 774711504548495400) (lf 128104447402149) (lf 128104447402149)) (node (lf 105015844192414) (lf 927833887450071080) (lf 105015844192414) (lf 105015844192414)) (node (lf 16040960235) (lf 1071960074534895624) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080497675) (lf 3359103) (lf 2080497675) (lf 2080497675)) (node (lf 130304007577741) (lf 6198817661073102192664) (lf 130304007577741) (lf 130304007577741)) (node (lf 99740291179273090748661770) (lf 9298086856935755857978) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846332147) (lf 1062950676659535886) (lf 16846332147) (lf 16846332147))) (node (node (lf 954862087250813060) (lf 107214597963804) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 6863008549520194945170) (lf 86865713807388) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 974937) (lf 950357388916310052) (lf 974937) (lf 974937)) (node (lf 14020088513050675347548) (lf 1044925280483409956) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12819095695) (lf 109964249595968) (lf 12819095695) (lf 12819095695)) (node (lf 101717107974313) (lf 1144052852273938460) (lf 101717107974313) (lf 101717107974313)) (node (lf 1892547) (lf 116011630723140) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 8560145030894435418160) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 8560172052492199690288) (lf 155653)) (node (lf 1253521) (lf 113260637044800) (lf 1253521) (lf 1253521)) (node (lf 101717040857256) (lf 7822176178857304195102) (lf 101717040857256) (lf 101717040857256)) (node (lf 1990851) (lf 129756532932688) (lf 1990851) (lf 1990851))) (node (node (lf 110510650499207) (lf 3440973) (lf 9003056050843736145988) (lf 110510650499207)) (node (lf 128105521160359) (lf 819749699845537836) (lf 128105521160359) (lf 128105521160359)) (node (lf 175926223028272) (lf 7822338313941447966760) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040943819) (lf 1071931485487497224) (lf 16040943819) (lf 16040943819))) (node (node (lf 87420906365067) (lf 3506559) (lf 87420906365067) (lf 87420906365067)) (node (lf 6936768500368374268044) (lf 711652308303462424) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893197963) (lf 1135017065582231616) (lf 13893197963) (lf 13893197963)) (node (lf 2007157) (lf 1071960074937548814) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 10939269148) (lf 3691192343) (lf 3691192343)) (node (lf 1482805) (lf 1134993975837704220) (lf 1482805) (lf 1482805)) (node (lf 974919) (lf 116009483239460) (lf 974919) (lf 974919)) (node (lf 16980599029) (lf 828759099599880230) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1335443) (lf 3244331) (lf 1098981675117740082) (lf 1335443)) (node (lf 99517413531813) (lf 954876383787122766) (lf 99517413531813) (lf 99517413531813)) (node (lf 105015911276699) (lf 9297969747952281223198) (lf 105015911276699) (lf 105015911276699)) (node (lf 15638241445) (lf 6125057697579801018376) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454317793297612932) (lf 3473751) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8560118009301034123400) (lf 918834389206007862) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 112713432342661) (lf 7527172396562072010796) (lf 112713432342661) (lf 112713432342661)) (node (lf 139104127590605) (lf 828755799320117260) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731956873) (lf 113262785069134) (lf 9731956873) (lf 9731956873)) (node (lf 4228210727) (lf 6862999526919656341528) (lf 4228210727) (lf 4228210727)) (node (lf 112713566560397) (lf 950337595827666952) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104664461493) (lf 103364025778196) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10330573011789929414664) (lf 139648916504604) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 134702322573461) (lf 954857684640038940) (lf 134702322573461) (lf 134702322573461)) (node (lf 729113) (lf 950356289807319082) (lf 729113) (lf 729113)) (node (lf 17114816751) (lf 1044938478783889446) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 129754720993360) (lf 11074084997)) (node (lf 6912663591) (lf 918817896531591192) (lf 6912663591) (lf 6912663591)) (node (lf 1135011022429913260) (lf 900806791725056030) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16577847527) (lf 846767998537875464) (lf 16577847527) (lf 16577847527))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417261) (lf 918844284810657864) (lf 1417261) (lf 1417261)) (node (lf 13490512007) (lf 954862082686713908) (lf 13490512007) (lf 13490512007)) (node (lf 8523735119) (lf 1044938477039058956) (lf 8523735119) (lf 8523735119))) (node (node (lf 1220629) (lf 89620398735384) (lf 1220629) (lf 1220629)) (node (lf 532529) (lf 7527109335172172431384) (lf 532529) (lf 532529)) (node (lf 113813078204559) (lf 1062965519932293132) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880247) (lf 8781397866791225835556) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080612379) (lf 774711505823563816) (lf 2080612379) (lf 2080612379)) (node (lf 9002857885867424645268) (lf 1135007169977434140) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056347) (lf 116010422763570) (lf 2056347) (lf 2056347)) (node (lf 3293443) (lf 1062950678538584106) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 130854501072976) (lf 13355786375)) (node (lf 57727649128487) (lf 139647641436188) (lf 57727649128487) (lf 57727649128487)) (node (lf 4228341791) (lf 6862963506918730334248) (lf 4228341791) (lf 4228341791)) (node (lf 128108541542600) (lf 801715505831755784) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95117487743109) (lf 3506553) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460059301) (lf 774702701744455704) (lf 103915460059301) (lf 103915460059301)) (node (lf 110514274869385) (lf 1144014369366474806) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315726385) (lf 846770197963816974) (lf 7315726385) (lf 7315726385))) (node (node (lf 117108257235091) (lf 92361661374492) (lf 117108257235091) (lf 117108257235091)) (node (lf 92487031319405306755432466) (lf 9371864807339775852568) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1744981) (lf 950357387842568212) (lf 1744981) (lf 1744981)) (node (lf 8523833403) (lf 1062950678135930916) (lf 8523833403) (lf 8523833403))) (node (node (lf 1279072873654419468) (lf 1144021519950659638) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 105015642841255) (lf 954873077803057180) (lf 105015642841255) (lf 105015642841255)) (node (lf 942187) (lf 104466221883454) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 101166881570864) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 1071953475720052784) (lf 1106053)) (node (lf 352291) (lf 116559171977280) (lf 352291) (lf 352291)) (node (lf 1531963) (lf 774706001621647390) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 1071984268823871592) (lf 7852597349) (lf 7852597349))) (node (node (lf 92918464454789) (lf 3440975) (lf 1071986461069115472) (lf 92918464454789)) (node (lf 128104984289445) (lf 819754097892048948) (lf 128104984289445) (lf 128104984289445)) (node (lf 21475369008) (lf 7822230229749414133804) (lf 21475369008) (lf 21475369008)) (node (lf 9224444023324234301610) (lf 8559928838321111941132) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113810124972175) (lf 9664225308) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709974640019669132) (lf 7822131139562495524888) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162635) (lf 1144026463994478656) (lf 59928820162635) (lf 59928820162635)) (node (lf 8389566565) (lf 1071934784022380558) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893331) (lf 109964249595932) (lf 10268893331) (lf 10268893331)) (node (lf 64324987297813) (lf 837761893560287260) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728711) (lf 1098994318561935396) (lf 1728711) (lf 1728711)) (node (lf 16980549869) (lf 8560081975002093977638) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 872488965) (lf 3359023) (lf 127555966795880) (lf 872488965)) (node (lf 125906229469349) (lf 1135023662652096579) (lf 125906229469349) (lf 125906229469349)) (node (lf 9224227824150620029098) (lf 7379517371482252951582) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443547845) (lf 828752500516749320) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885787659) (lf 3490139) (lf 2885787659) (lf 2885787659)) (node (lf 58827831877675) (lf 102264245583930) (lf 58827831877675) (lf 58827831877675)) (node (lf 117111747289221) (lf 9372080991117006307372) (lf 117111747289221) (lf 117111747289221)) (node (lf 1135037413930598604) (lf 846773496364531724) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 97316510998665) (lf 116561319952468) (lf 97316510998665) (lf 97316510998665)) (node (lf 7449436175) (lf 7600869289869380583448) (lf 7449436175) (lf 7449436175)) (node (lf 112713499443340) (lf 950352988990685192) (lf 112713499443340) (lf 112713499443340)) (node (lf 1135041812513980596) (lf 1098981673104474132) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1261056275853246472) (lf 89620801388574) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 101716973625493) (lf 837768490630152220) (lf 101716973625493) (lf 101716973625493)) (node (lf 680011) (lf 950367284923760682) (lf 680011) (lf 680011)) (node (lf 17114718399) (lf 8560145025396877279270) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 1071986466035187820) (lf 13221601413)) (node (lf 127004935774343) (lf 86871082516508) (lf 127004935774343) (lf 127004935774343)) (node (lf 4362592315) (lf 1134993975837982750) (lf 4362592315) (lf 4362592315)) (node (lf 15503777959) (lf 8707610875103090622472) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957888517) (lf 3457393) (lf 24740957888517) (lf 24740957888517)) (node (lf 24741897609229) (lf 1144024266179592264) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486430125394151096454) (lf 7822338320538517733428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139654017663206) (lf 855760900383555596) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 15944596496389) (lf 918841536568459288) (lf 15944596496389) (lf 15944596496389)) (node (lf 97318390276241) (lf 9371783742546483036184) (lf 97318390276241) (lf 97318390276241)) (node (lf 113813011087502) (lf 950350790370050062) (lf 113813011087502) (lf 113813011087502)) (node (lf 1144050111280365750) (lf 8560054952304818077732) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 3959676955) (lf 918828892922937388) (lf 3959676955) (lf 3959676955)) (node (lf 11437512780695877238806) (lf 918836583665713180) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241820701) (lf 1098994319501459506) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 1044938479052324906) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 1099005865044639848) (lf 11208417415)) (node (lf 57727112224777) (lf 837756401773658142) (lf 57727112224777) (lf 57727112224777)) (node (lf 8523341879) (lf 9371720700947792756776) (lf 8523341879) (lf 8523341879)) (node (lf 128108541313192) (lf 1044936277747367944) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 774698310208405636) (lf 3375485) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304812884139) (lf 83567178907672) (lf 130304812884139) (lf 130304812884139)) (node (lf 110514207752328) (lf 918836583665762362) (lf 110514207752328) (lf 110514207752328)) (node (lf 1657385143260479536) (lf 846773496498749454) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 117110136316053) (lf 94568939094044) (lf 117110136316053) (lf 117110136316053)) (node (lf 102816485367955) (lf 9371900836136794882072) (lf 102816485367955) (lf 102816485367955)) (node (lf 102762974726248130400632852) (lf 950367283447365652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980598971) (lf 103365099520036) (lf 16980598971) (lf 16980598971))) (node (node (lf 10551960982613777399822) (lf 107214866481210) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 135802505322663) (lf 1135019264605519900) (lf 135802505322663) (lf 135802505322663)) (node (lf 1892581) (lf 127557510332520) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 855787295105073200) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 9003074054247129382960) (lf 1597573)) (node (lf 1400995) (lf 138551552344128) (lf 1400995) (lf 1400995)) (node (lf 105016045559987) (lf 9371720695450234617886) (lf 105016045559987) (lf 105016045559987)) (node (lf 7315693637) (lf 846753704886501384) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261111941) (lf 3391829) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716705222793) (lf 918833289694380084) (lf 101716705222793) (lf 101716705222793)) (node (lf 1663171) (lf 837764092986343468) (lf 1663171) (lf 1663171)) (node (lf 8389501005) (lf 828752500785184780) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600770206283894702214) (lf 107214598701110) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288686607) (lf 756688304577249304) (lf 3288686607) (lf 3288686607)) (node (lf 44535388872717) (lf 1135023662652096576) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852433461) (lf 846767999343181844) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546515) (lf 112163272884252) (lf 10671546515) (lf 10671546515)) (node (lf 101716973740197) (lf 1144006672784883740) (lf 101716973740197) (lf 101716973740197)) (node (lf 1630359) (lf 116011094556710) (lf 1630359) (lf 1630359)) (node (lf 1139548161054703804) (lf 103366442401830) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1409392645) (lf 3195187) (lf 104465953325118) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 83572547616792) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9224227823600260169882) (lf 9297978755151535980574) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274535) (lf 738665111048454152) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403029131) (lf 3260771) (lf 10403029131) (lf 10403029131)) (node (lf 102815948431499) (lf 1135009370343440442) (lf 102815948431499) (lf 102815948431499)) (node (lf 8412634141899923931268) (lf 837768491032854580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9298226494919463764140) (lf 8707664920497642422284) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3422724115) (lf 89620398440472) (lf 3422724115) (lf 3422724115)) (node (lf 7449600015) (lf 819738699360550936) (lf 7449600015) (lf 7449600015)) (node (lf 1695823) (lf 950367282642059272) (lf 1695823) (lf 1695823)) (node (lf 1135041811574325428) (lf 9003074038853966594068) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12416393367) (lf 954849988058570782) (lf 12416393367) (lf 12416393367)) (node (lf 134702859460773) (lf 954862082686615580) (lf 134702859460773) (lf 134702859460773)) (node (lf 614427) (lf 1071972721200316458) (lf 614427) (lf 614427)) (node (lf 2081020) (lf 8781695105466144456742) (lf 2081020) (lf 2081020)))) (node (node (node (lf 7231862348606289805445) (lf 3506491) (lf 1062953978281427006) (lf 7231862348606289805445)) (node (lf 1035920284480454790) (lf 100065222246428) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 35738356211743) (lf 7822338308443889827870) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047274537) (lf 8560054936911655288840) (lf 7047274537) (lf 7047274537))) (node (node (lf 9887797112474035109892) (lf 3277173) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 59926672416805) (lf 1144026465202847820) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120437257) (lf 7822257256844736544822) (lf 44535120437257) (lf 44535120437257)) (node (lf 1144045712696983758) (lf 8781713105571002810380) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 46732801155093) (lf 1134990677303123992) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318323159184) (lf 954846689523925016) (lf 97318323159184) (lf 97318323159184)) (node (lf 5436465229) (lf 116011094360078) (lf 5436465229) (lf 5436465229)) (node (lf 1693418338862825560) (lf 7010555471708161441828) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 12550627475) (lf 98966985769012) (lf 12550627475) (lf 12550627475)) (node (lf 101717107957927) (lf 1144016568389681180) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 12348710992) (lf 778319) (lf 778319)) (node (lf 3227913) (lf 855777393057972266) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40133852209159) (lf 3375433) (lf 882809985938522174) (lf 40133852209159)) (node (lf 97318121824421) (lf 954849992085504030) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200551866551) (lf 9297996775047603634216) (lf 140200551866551) (lf 140200551866551)) (node (lf 7315742763) (lf 103363220471816) (lf 7315742763) (lf 7315742763))) (node (node (lf 918828891447050372) (lf 3473789) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577765) (lf 954846689523630104) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 1144016568389730362) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 103366442205198) (lf 1990771) (lf 1990771))) (node (node (lf 954862087250813074) (lf 98966985670684) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 133603213631667) (lf 810734797835190300) (lf 133603213631667) (lf 133603213631667)) (node (lf 134154714497172) (lf 1098994317488193556) (lf 134154714497172) (lf 134154714497172)) (node (lf 16846315707) (lf 1098981674178215972) (lf 16846315707) (lf 16846315707))) (node (node (lf 10671579279) (lf 1135014320964337722) (lf 10671579279) (lf 10671579279)) (node (lf 9076626847213796245654) (lf 1144027563506122780) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1876131) (lf 1062965523287736382) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 1062952877964492848) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 1062950679075455026) (lf 1597575)) (node (lf 88255274414894044227608610) (lf 1135017070347386952) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 103916399648939) (lf 7379508364282998194206) (lf 103916399648939) (lf 103916399648939)) (node (lf 6778560549) (lf 639585919246123016) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261243017) (lf 3539285) (lf 110512261243017) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 1144013271063314484) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 97926681115941660810297348) (lf 927836086473326636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 110016824868412175078228012) (lf 846767998806310924) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 927828394254614662) (lf 9664225344) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7449485351) (lf 774702703086764056) (lf 7449485351) (lf 7449485351)) (node (lf 100344237589254090412032012) (lf 9298113886230101524552) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104664576213) (lf 103366442254356) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159239) (lf 116559171977244) (lf 12282159239) (lf 12282159239)) (node (lf 103915996995733) (lf 94562295316508) (lf 103915996995733) (lf 103915996995733)) (node (lf 729173) (lf 1044951123167608870) (lf 729173) (lf 729173)) (node (lf 14093884496544365527102) (lf 1062950678270148646) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630683653) (lf 3326259) (lf 107764488208452) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 819738704729260056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100905971885) (lf 7527109338470707314718) (lf 139100905971885) (lf 139100905971885)) (node (lf 16040927463) (lf 6272640657369000624136) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3359083) (lf 11476787339) (lf 11476787339)) (node (lf 1053944578930204834) (lf 113259361976384) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5302198343) (lf 9297996781644673400884) (lf 5302198343) (lf 5302198343)) (node (lf 909415) (lf 1062950676525318156) (lf 909415) (lf 909415))) (node (node (lf 10403111059) (lf 819744752580083736) (lf 10403111059) (lf 10403111059)) (node (lf 4362477613) (lf 9297978751853001097240) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929465358) (lf 1098994316682887176) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974951) (lf 828753601907441700) (lf 974951) (lf 974951))) (node (node (lf 101715094446217) (lf 1144001175226703902) (lf 101715094446217) (lf 101715094446217)) (node (lf 9002857885867424759972) (lf 100059853537308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056403) (lf 1062965522348212272) (lf 2056403) (lf 2056403)) (node (lf 3227907) (lf 9002803834970951778346) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3440961) (lf 1044942878306795588) (lf 4764803079)) (node (lf 26940786663461) (lf 112159850332188) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823350956063) (lf 9298113863140357341214) (lf 69823350956063) (lf 69823350956063)) (node (lf 7047028777) (lf 7231916385199915925512) (lf 7047028777) (lf 7047028777))) (node (node (lf 9887797121271134789636) (lf 3408249) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 97318390292645) (lf 1144030863249358932) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135754527523827993837576) (lf 918834384642506806) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449944145) (lf 828753600431046670) (lf 7449944145) (lf 7449944145))) (node (node (lf 83418980732527781374738436) (lf 1143997876692082712) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 63225878470707) (lf 9298059816646293913624) (lf 63225878470707) (lf 63225878470707)) (node (lf 1745107) (lf 1098994317085540366) (lf 1745107) (lf 1745107)) (node (lf 8523849851) (lf 846774597486788644) (lf 8523849851) (lf 8523849851))) (node (node (lf 10478164980977407000588) (lf 100066497396790) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015777091735) (lf 116553870213148) (lf 105015777091735) (lf 105015777091735)) (node (lf 876645) (lf 130856045183086) (lf 876645) (lf 876645)) (node (lf 3195149) (lf 8781695107665167712298) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740061028098481635332) (lf 3490121) (lf 8781695118660283990078) (lf 9740061028098481635332)) (node (lf 101716705222823) (lf 92368640933928) (lf 101716705222823) (lf 101716705222823)) (node (lf 139650796044470) (lf 954855485616947240) (lf 139650796044470) (lf 139650796044470)) (node (lf 16846266603) (lf 855758701360300040) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301723147) (lf 3383707) (lf 5301723147) (lf 5301723147)) (node (lf 103915460010125) (lf 6346391613663047041048) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893214411) (lf 9298113878533520130106) (lf 13893214411) (lf 13893214411)) (node (lf 16443662515) (lf 855787292823371790) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 102258473984028) (lf 1237015) (lf 1237015)) (node (lf 8929061901273753084066) (lf 900806791724777500) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 729111) (lf 116010826104868) (lf 729111) (lf 729111)) (node (lf 1711436586065756268) (lf 8781695104366632828964) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 105014032031887) (lf 112155286831139) (lf 105014032031887) (lf 105014032031887)) (node (lf 101717107974297) (lf 6346436652957855711262) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892515) (lf 1062965523690389572) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 8707718983484380266544) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90119) (lf 3473695) (lf 8707746005082144538672) (lf 90119)) (node (lf 10604445840) (lf 113254932701248) (lf 10604445840) (lf 10604445840)) (node (lf 101717040857240) (lf 9297915704756752678942) (lf 101717040857240) (lf 101717040857240)) (node (lf 1990819) (lf 130849266360400) (lf 1990819) (lf 1990819))) (node (node (lf 92919001325703) (lf 3457357) (lf 1062977062656868432) (lf 92919001325703)) (node (lf 128104447402121) (lf 94567664189484) (lf 128104447402121) (lf 128104447402121)) (node (lf 21475369022) (lf 9298113868637915480104) (lf 21475369022) (lf 21475369022)) (node (lf 16040943787) (lf 1098953083654373384) (lf 16040943787) (lf 16040943787))) (node (node (lf 113809185431691) (lf 3539327) (lf 113809185431691) (lf 113809185431691)) (node (lf 8707709976289488486564) (lf 7379409281792660979736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772246155) (lf 1144024264971190336) (lf 15772246155) (lf 15772246155)) (node (lf 8389566579) (lf 1098981672701820942) (lf 8389566579) (lf 8389566579))) (node (node (lf 2080563219) (lf 13086752796) (lf 2080563219) (lf 2080563219)) (node (lf 29140480991253) (lf 1144001175226662940) (lf 29140480991253) (lf 29140480991253)) (node (lf 581655) (lf 1044951123033391140) (lf 581655) (lf 581655)) (node (lf 16980599021) (lf 846773498109362214) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1597587) (lf 3260715) (lf 104466222612542) (lf 1597587)) (node (lf 95119098552453) (lf 1135020368882270286) (lf 95119098552453) (lf 95119098552453)) (node (lf 105015911211163) (lf 9371756724247253647390) (lf 105015911211163) (lf 105015911211163)) (node (lf 16443613413) (lf 6272631650169745866760) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793767399558) (lf 3490135) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8560118009301034107016) (lf 954863186225037366) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 125908377215173) (lf 7822320301741961707564) (lf 125908377215173) (lf 125908377215173)) (node (lf 139104127590573) (lf 846770197829599244) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 97316511015049) (lf 116557896908835) (lf 97316511015049) (lf 97316511015049)) (node (lf 2886000655) (lf 810731500105793560) (lf 2886000655) (lf 2886000655)) (node (lf 130305886871693) (lf 950340894362599432) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104664330421) (lf 1044938477575929876) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1261056275853262868) (lf 139651063988252) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 103916265447589) (lf 1135001672419213340) (lf 103916265447589) (lf 103916265447589)) (node (lf 1007709) (lf 950357389318963242) (lf 1007709) (lf 1007709)) (node (lf 17114816703) (lf 1062952877293404198) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 130854232637520) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 954846693550620696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 138551150149804) (lf 918821190502973470) (lf 138551150149804) (lf 138551150149804)) (node (lf 16040911047) (lf 7010510420318724866056) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 927851484065415240) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503843527) (lf 1135006070465888308) (lf 15503843527) (lf 15503843527)) (node (lf 140203773485263) (lf 1062952875548573708) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 15944596496403) (lf 83567380529176) (lf 15944596496403) (lf 15944596496403)) (node (lf 3288703017) (lf 7600896311467144855576) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717199) (lf 1071972719187050508) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114783975) (lf 6494019616045590200356) (lf 17114783975) (lf 17114783975))) (node (node (lf 3959660571) (lf 92369916002344) (lf 3959660571) (lf 3959660571)) (node (lf 1499191) (lf 1144014369366392860) (lf 1499191) (lf 1499191)) (node (lf 137453047988378) (lf 1044951123972915250) (lf 137453047988378) (lf 137453047988378)) (node (lf 3318163) (lf 855787294702420010) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 134153036005456) (lf 10134610055)) (node (lf 57727112241161) (lf 774706006990356510) (lf 57727112241161) (lf 57727112241161)) (node (lf 8523341883) (lf 774711499179786280) (lf 8523341883) (lf 8523341883)) (node (lf 128108541542568) (lf 8707664918298619166728) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 112709673787525) (lf 3539321) (lf 112709673787525) (lf 112709673787525)) (node (lf 95119232770189) (lf 810731499300290584) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147913) (lf 9298077847537477845046) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315529777) (lf 765690007347609614) (lf 7315529777) (lf 7315529777))) (node (node (lf 117110136283283) (lf 92369915805724) (lf 117110136283283) (lf 117110136283283)) (node (lf 102816619602099) (lf 9298086838244058185752) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135043605) (lf 116010825973780) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114833147) (lf 1071957877390688292) (lf 17114833147) (lf 17114833147))) (node (node (lf 1302559) (lf 102258876825635) (lf 1302559) (lf 1302559)) (node (lf 105015642841239) (lf 1135017065582231580) (lf 105015642841239) (lf 105015642841239)) (node (lf 876611) (lf 116011631607876) (lf 876611) (lf 876611)) (node (lf 3293461) (lf 1044936280431722544) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 8707908134668730171440) (lf 1138821)) (node (lf 417827) (lf 116553870237760) (lf 417827) (lf 417827)) (node (lf 34638576115755) (lf 7379472335485979164702) (lf 34638576115755) (lf 34638576115755)) (node (lf 7047258181) (lf 1099005866588143720) (lf 7047258181) (lf 7047258181))) (node (node (lf 110510650499205) (lf 3457359) (lf 8781713156148537688168) (lf 110510650499205)) (node (lf 101716168319113) (lf 837768496401563700) (lf 101716168319113) (lf 101716168319113)) (node (lf 565315) (lf 9371756731943835041836) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 846758103201513484) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955787) (lf 13087408156) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707709976289488437388) (lf 9297870665461944008728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921869) (lf 954876376337989696) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389566549) (lf 9003056021156922195982) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671562903) (lf 112155286593564) (lf 10671562903) (lf 10671562903)) (node (lf 1387172460461703188) (lf 92363272028188) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 2023635) (lf 950352991003951142) (lf 2023635) (lf 2023635)) (node (lf 16980549821) (lf 8707655927592038826022) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1409359877) (lf 3440943) (lf 129754990051436) (lf 1409359877)) (node (lf 99517413499013) (lf 1135023667417153620) (lf 99517413499013) (lf 99517413499013)) (node (lf 9224227824150620029082) (lf 7527091324072197799966) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443547813) (lf 846766899026231304) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885804043) (lf 3318163) (lf 2885804043) (lf 2885804043)) (node (lf 3959775243) (lf 900822189719748666) (lf 3959775243) (lf 3959775243)) (node (lf 125907840311429) (lf 6863008549512073887796) (lf 125907840311429) (lf 125907840311429)) (node (lf 1135037413930598572) (lf 8560081960708442816524) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11879456909) (lf 138551552508028) (lf 11879456909) (lf 11879456909)) (node (lf 4228177935) (lf 7822230218754297856024) (lf 4228177935) (lf 4228177935)) (node (lf 129756131049612) (lf 116010825875464) (lf 129756131049612) (lf 129756131049612)) (node (lf 1135041812513849524) (lf 1044916484390387732) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10268893333) (lf 107212987432990) (lf 10268893333) (lf 10268893333)) (node (lf 134702591025317) (lf 98960341893148) (lf 134702591025317) (lf 134702591025317)) (node (lf 1007699) (lf 116009885892650) (lf 1007699) (lf 1007699)) (node (lf 140204578824383) (lf 1044926379995037734) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 882809993186279486) (lf 11074183301)) (node (lf 127005875298439) (lf 92368640737308) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738356244511) (lf 1144001175226941470) (lf 35738356244511) (lf 35738356244511)) (node (lf 9076870068535266164902) (lf 8781397851398063046664) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42333143932933) (lf 3482023) (lf 42333143932933) (lf 42333143932933)) (node (lf 59926403964965) (lf 927853683088670796) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 9371864822732938641460) (lf 1646665) (lf 1646665)) (node (lf 131407344877774) (lf 882782498147827724) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 29139004497941) (lf 927848735823216664) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879678120) (lf 900803493190172696) (lf 11879678120) (lf 11879678120)) (node (lf 130855776895118) (lf 950352989393338382) (lf 130855776895118) (lf 130855776895118)) (node (lf 1693418338862825560) (lf 8707628904894762926116) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10671579283) (lf 1135001675037114412) (lf 10671579283) (lf 10671579283)) (node (lf 11437512784544503480342) (lf 927843783054671900) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8389369933) (lf 14161510584) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 1062952877561839658) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 1071986466303623276) (lf 13356032135)) (node (lf 57727649128457) (lf 86871082795038) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823216672799) (lf 810740296198815784) (lf 69823216672799) (lf 69823216672799)) (node (lf 128108407095464) (lf 1071957875511640072) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 918813498284261508) (lf 3391869) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130303739125901) (lf 900803493189877784) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044945627757707400) (lf 927843783054721082) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1657385143260282928) (lf 792711605111881742) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 117110136283269) (lf 94562496643100) (lf 117110136283269) (lf 117110136283269)) (node (lf 133603213615283) (lf 9372080980121890029592) (lf 133603213615283) (lf 133603213615283)) (node (lf 134704470204565) (lf 1044951121959649300) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114816755) (lf 1044938478649671716) (lf 17114816755) (lf 17114816755))) (node (node (lf 10551960982613777367054) (lf 900827140340645946) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7010591510958326464662) (lf 1144026463994478620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925349) (lf 129756533588076) (lf 1925349) (lf 1925349)) (node (lf 3473689) (lf 882808892869345328) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 9003083061446384140336) (lf 1138823)) (node (lf 1466531) (lf 139648916504640) (lf 1466531) (lf 1466531)) (node (lf 105016045559979) (lf 6715425577628246376478) (lf 105016045559979) (lf 105016045559979)) (node (lf 7315693605) (lf 7231754255613330292744) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001391241) (lf 3424597) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521225897) (lf 927840488949137460) (lf 128105521225897) (lf 128105521225897)) (node (lf 1613893) (lf 9297996777246626889772) (lf 1613893) (lf 1613893)) (node (lf 8389500973) (lf 846766899294666764) (lf 8389500973) (lf 8389500973))) (node (node (lf 927820697673220230) (lf 107214867136570) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7449485355) (lf 7822176175558769311768) (lf 7449485355) (lf 7449485355)) (node (lf 59928820162573) (lf 1144030862041055296) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727329300565) (lf 846770198366470164) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12282159251) (lf 113260637044764) (lf 12282159251) (lf 12282159251)) (node (lf 101716973740181) (lf 810742494416699420) (lf 101716973740181) (lf 101716973740181)) (node (lf 2023575) (lf 950363986120392742) (lf 2023575) (lf 2023575)) (node (lf 2089087) (lf 855785095410728998) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3227955) (lf 1062953978012991550) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 711652313672171544) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 103916399665325) (lf 9371765731446508404766) (lf 103916399665325) (lf 103916399665325)) (node (lf 7449927719) (lf 8560027915313891016712) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 3309923) (lf 11476770955) (lf 11476770955)) (node (lf 129205167038635) (lf 1144016569598197818) (lf 129205167038635) (lf 129205167038635)) (node (lf 8412670170696942895236) (lf 7379535397975390371892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1135037413527748780) (lf 103366442188812) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10134659219) (lf 107212584484888) (lf 10134659219) (lf 10134659219)) (node (lf 11142328850567661961230) (lf 7527091320773662916632) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 61028331806735) (lf 1044951121154342920) (lf 61028331806735) (lf 61028331806735)) (node (lf 2023543) (lf 6272640672762163413028) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462601) (lf 954849988058832926) (lf 101715094462601) (lf 101715094462601)) (node (lf 134702859460757) (lf 1135006070465789980) (lf 134702859460757) (lf 134702859460757)) (node (lf 1007643) (lf 1098994318964588586) (lf 1007643) (lf 1007643)) (node (lf 3162371) (lf 9003083055948826001446) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3350935) (lf 1071961177536184382) (lf 1105927)) (node (lf 8486322021408760414342) (lf 102264245534748) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823350956087) (lf 9298077834343338311710) (lf 69823350956087) (lf 69823350956087)) (node (lf 860261) (lf 828759097586614280) (lf 860261) (lf 860261))) (node (node (lf 9887797121270128132100) (lf 3309941) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 59926672416781) (lf 954876380364570702) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259970569) (lf 9297996782744185028662) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976937) (lf 9003074034455920082956) (lf 7449976937) (lf 7449976937))) (node (node (lf 29139004465157) (lf 1135014318682636312) (lf 29139004465157) (lf 29139004465157)) (node (lf 1466419) (lf 1134990677303099416) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 950363984509779982) (lf 5436465225) (lf 5436465225)) (node (lf 206716105719896) (lf 8560081973902582349860) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 12550627467) (lf 98960543318068) (lf 12550627467) (lf 12550627467)) (node (lf 101717107957911) (lf 109955995140124) (lf 101717107957911) (lf 101717107957911)) (node (lf 1040479) (lf 14161477712) (lf 1040479) (lf 1040479)) (node (lf 3293449) (lf 1044928579018293290) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40134925950983) (lf 3408201) (lf 1044939574134571070) (lf 40134925950983)) (node (lf 101716168335525) (lf 1134993977180651550) (lf 101716168335525) (lf 101716168335525)) (node (lf 140200551866527) (lf 900812289283194920) (lf 140200551866527) (lf 140200551866527)) (node (lf 7181262891) (lf 1044938476770623496) (lf 7181262891) (lf 7181262891))) (node (node (lf 918828891648401540) (lf 3506557) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915728511117) (lf 1134990677302804504) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302231115) (lf 9298077849736501100602) (lf 5302231115) (lf 5302231115)) (node (lf 7852679219) (lf 855785093800116238) (lf 7852679219) (lf 7852679219))) (node (node (lf 7822230218758660702340) (lf 98960543219740) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 133602945163411) (lf 819741997224149020) (lf 133602945163411) (lf 133602945163411)) (node (lf 1098995421161226388) (lf 950350791846445092) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846250171) (lf 8560145024297365651492) (lf 16846250171) (lf 16846250171))) (node (node (lf 12819095707) (lf 1144021520219095098) (lf 12819095707) (lf 12819095707)) (node (lf 9076653869361651826838) (lf 1135023662652096540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925351) (lf 1071972722542493758) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 1071960077219250224) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204363) (lf 3424553) (lf 855787295239290930) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 1144024269602144328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916399583387) (lf 7527082316872943042590) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906709733) (lf 8781289765007005958152) (lf 15906709733) (lf 15906709733))) (node (node (lf 6198790635083801870468) (lf 3359063) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034123428) (lf 837769595913191478) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 97926681115943859833552900) (lf 954857684640202796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139104127639757) (lf 8560036924712169029644) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 79724190736521) (lf 13087408192) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228259855) (lf 9297933715856727310360) (lf 4228259855) (lf 4228259855)) (node (lf 100344827939109294114947084) (lf 9371900864724097204300) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104664576181) (lf 1062950677062189076) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6715326495144419672198) (lf 116561319460892) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702859460787) (lf 900814488306286620) (lf 134702859460787) (lf 134702859460787)) (node (lf 5973385241) (lf 1062965521677123622) (lf 5973385241) (lf 5973385241)) (node (lf 14093884494345342271550) (lf 1071957877524906022) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 1044942878038360132) (lf 4630814725)) (node (lf 1368103) (lf 837753103238774808) (lf 1368103) (lf 1368103)) (node (lf 103916332548268) (lf 7822257243650597011486) (lf 103916332548268) (lf 103916332548268)) (node (lf 16577798375) (lf 6494001586253917896712) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3195245) (lf 13624270987) (lf 13624270987)) (node (lf 1053936882281627786) (lf 116557896908864) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 98531217785703672605851654) (lf 900818886352961588) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523735119) (lf 855787292689154060) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013723795) (lf 878301993096364056) (lf 12013723795) (lf 12013723795)) (node (lf 401453) (lf 9371765728147973521432) (lf 401453) (lf 401453)) (node (lf 100949364644900102929432590) (lf 950352989259120652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 974903) (lf 846768000416923684) (lf 974903) (lf 974903))) (node (node (lf 12416393353) (lf 1144003926154002462) (lf 12416393353) (lf 12416393353)) (node (lf 9002857885867424759956) (lf 900819985864507420) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728667) (lf 116010826219570) (lf 1728667) (lf 1728667)) (node (lf 3252619) (lf 103366442434602) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 1062957276816310340) (lf 9597689991)) (node (lf 22542605918217) (lf 113259361976348) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228341815) (lf 9371900839435329765406) (lf 4228341815) (lf 4228341815)) (node (lf 7047028777) (lf 792708306576998408) (lf 7047028777) (lf 7047028777))) (node (node (lf 95117487743115) (lf 3424633) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915728511147) (lf 1144052853481914492) (lf 103915728511147) (lf 103915728511147)) (node (lf 99135754527527676485877768) (lf 927841584031465526) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944113) (lf 846767998940528654) (lf 7449944113) (lf 7449944113))) (node (node (lf 83418980840614172431630340) (lf 1144021517937393688) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 92484965266054652776169490) (lf 9371846792941266337816) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728707) (lf 950349691261059092) (lf 1728707) (lf 1728707)) (node (lf 8389615731) (lf 8707664933691781955620) (lf 8389615731) (lf 8389615731))) (node (node (lf 1279072873654468628) (lf 107214598045750) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 135802505339063) (lf 138546787123228) (lf 135802505339063) (lf 135802505339063)) (node (lf 942181) (lf 134154580066420) (lf 942181) (lf 942181)) (node (lf 3244301) (lf 9003083058147849257002) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205152082650513412) (lf 3342667) (lf 8781713133058793504830) (lf 9740205152082650513412)) (node (lf 97318121824393) (lf 954855489643642920) (lf 97318121824393) (lf 97318121824393)) (node (lf 139650796044446) (lf 1134999473396121640) (lf 139650796044446) (lf 139650796044446)) (node (lf 15906726091) (lf 882780299124572168) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080497671) (lf 3408255) (lf 2080497671) (lf 2080497671)) (node (lf 130304812884133) (lf 6641539518842936737816) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 918844280247222336) (lf 15772262603) (lf 15772262603)) (node (lf 16577880243) (lf 103363623125006) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910035) (lf 102265520603164) (lf 1677910035) (lf 1677910035)) (node (lf 8929043885775664726162) (lf 918821190502694940) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 680007) (lf 116011094540324) (lf 680007) (lf 680007)) (node (lf 1711436586065756252) (lf 846770199574429734) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 855771350710796430) (lf 112161125400640) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101717107875993) (lf 6862945487022662680606) (lf 101717107875993) (lf 101717107875993)) (node (lf 1990891) (lf 1071972722945146948) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 8781505959779352690736) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155659) (lf 3490079) (lf 1044931877553176624) (lf 155659)) (node (lf 303139) (lf 113262784528448) (lf 303139) (lf 303139)) (node (lf 101717040758936) (lf 9371702681051725103134) (lf 101717040758936) (lf 101717040758936)) (node (lf 8929278100447367282850) (lf 130856044576848) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370119) (lf 3359055) (lf 1071984262045827152) (lf 110511187370119)) (node (lf 101716705222821) (lf 1135001673762045996) (lf 101716705222821) (lf 101716705222821)) (node (lf 175926223028272) (lf 810742495222071340) (lf 175926223028272) (lf 175926223028272)) (node (lf 16846250155) (lf 8781695088973470040072) (lf 16846250155) (lf 16846250155))) (node (node (lf 87420906365063) (lf 107212585435160) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707655931444491223180) (lf 7526983234382605828120) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8634004080183119200394) (lf 954875276826345536) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679253) (lf 1044913185855504398) (lf 7852679253) (lf 7852679253))) (node (node (lf 2080563207) (lf 109955994902556) (lf 2080563207) (lf 2080563207)) (node (lf 64324987412517) (lf 774711497837576220) (lf 64324987412517) (lf 64324987412517)) (node (lf 974871) (lf 1062965521542905892) (lf 974871) (lf 974871)) (node (lf 16980598973) (lf 7010555472807673069606) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 7158066364012550996100) (lf 3326251) (lf 107764757495876) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 1144027568137027662) (lf 125905692598437) (lf 125905692598437)) (node (lf 138001528610987) (lf 6863008537417445982238) (lf 138001528610987) (lf 138001528610987)) (node (lf 15906676933) (lf 6493992579054663139336) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793767399556) (lf 3359067) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1400875) (lf 1135007171320184886) (lf 1400875) (lf 1400875)) (node (lf 117111478853765) (lf 7822338316140471222316) (lf 117111478853765) (lf 117111478853765)) (node (lf 130307497500845) (lf 8560054939110678544396) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11879456911) (lf 116559172468820) (lf 11879456911) (lf 11879456911)) (node (lf 7449436199) (lf 7379508360984463310872) (lf 7449436199) (lf 7449436199)) (node (lf 130305886822541) (lf 950349690455752712) (lf 130305886822541) (lf 130305886822541)) (node (lf 134705544077493) (lf 1062952876085444628) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10330573011789929414664) (lf 810737553727979550) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103916265447573) (lf 1144008871808172060) (lf 103916265447573) (lf 103916265447573)) (node (lf 761883) (lf 116010826154026) (lf 761883) (lf 761883)) (node (lf 17114783983) (lf 1071960076548161574) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 1062977067757174888) (lf 10000375941)) (node (lf 100616656707719) (lf 1134990678645768216) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564735) (lf 927828389891932190) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 747672310303211528) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957888523) (lf 3408241) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941055131661) (lf 954873081829687368) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893165191) (lf 1144013269854847028) (lf 13893165191) (lf 13893165191)) (node (lf 140203773452495) (lf 1071960074803331084) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 29139004465171) (lf 107212584779800) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362477613) (lf 7822257240352062128152) (lf 4362477613) (lf 4362477613)) (node (lf 131405532684431) (lf 950340894765252622) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114783927) (lf 828755800930730020) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080595987) (lf 94568939257900) (lf 2080595987) (lf 2080595987)) (node (lf 34638307680295) (lf 102258876825628) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241820749) (lf 1062965522482430002) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 882808892466692138) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 1062977068025610344) (lf 11208351879)) (node (lf 26940786647049) (lf 810734804009386014) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216705567) (lf 7822194198753371848744) (lf 69823216705567) (lf 69823216705567)) (node (lf 1049465172316979368) (lf 103366442156040) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552868493) (lf 3187075) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125925) (lf 819738698689249304) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 9298113876334496874550) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047094321) (lf 8560054940210190172174) (lf 7047094321) (lf 7047094321))) (node (node (lf 99516071190661) (lf 92363473354780) (lf 99516071190661) (lf 99516071190661)) (node (lf 100617462112403) (lf 9371873814539030609944) (lf 100617462112403) (lf 100617462112403)) (node (lf 102762974726248130400632900) (lf 116011094409236) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980599027) (lf 855787294299766820) (lf 16980599027) (lf 16980599027))) (node (node (lf 10551960965571011592206) (lf 102265520652346) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 135802505322675) (lf 1144024264971190300) (lf 135802505322675) (lf 135802505322675)) (node (lf 942147) (lf 14161510480) (lf 942147) (lf 942147)) (node (lf 3375385) (lf 1062950678941237296) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 8781695110963702595632) (lf 1204357)) (node (lf 1351843) (lf 116561319460928) (lf 1351843) (lf 1351843)) (node (lf 11585104751532957909018) (lf 7822194193255813709854) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7047258149) (lf 1071986467847127148) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001325701) (lf 3490127) (lf 92919001325701) (lf 92919001325701)) (node (lf 128105521160357) (lf 98965710700596) (lf 128105521160357) (lf 128105521160357)) (node (lf 1614019) (lf 819749694476828716) (lf 1614019) (lf 1614019)) (node (lf 8389501035) (lf 6272631652368769122316) (lf 8389501035) (lf 8389501035))) (node (node (lf 113810124955783) (lf 107212988088350) (lf 113810124955783) (lf 113810124955783)) (node (lf 3288686631) (lf 9371657641756916432920) (lf 3288686631) (lf 3288686631)) (node (lf 42336231399437) (lf 1135020364117164096) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389566517) (lf 9003083042754686468110) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893319) (lf 112161125400604) (lf 10268893319) (lf 10268893319)) (node (lf 1387172460461588500) (lf 954855485616750620) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1728663) (lf 950357389050527782) (lf 1728663) (lf 1728663)) (node (lf 16980484285) (lf 8781442903887011250214) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 130854501679214) (lf 2483101701)) (node (lf 125906229502117) (lf 1144030866671910996) (lf 125906229502117) (lf 125906229502117)) (node (lf 9224227824150619963546) (lf 7600878300367170224158) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15369543845) (lf 7010501413119470108680) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033287691) (lf 3514795) (lf 5033287691) (lf 5033287691)) (node (lf 7181131819) (lf 918836588229263418) (lf 7181131819) (lf 7181131819)) (node (lf 8412670172896167502018) (lf 819754092523339828) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1067481769849749676) (lf 8707655913298387664908) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11879456905) (lf 139648916652158) (lf 11879456905) (lf 11879456905)) (node (lf 7449600039) (lf 9297969744653746339864) (lf 7449600039) (lf 7449600039)) (node (lf 1062962225558880396) (lf 116011094310920) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1103514964915290292) (lf 1098959680724140052) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 84122774184073) (lf 900827138461597726) (lf 84122774184073) (lf 84122774184073)) (node (lf 134702591025301) (lf 918833285130780700) (lf 134702591025301) (lf 134702591025301)) (node (lf 679963) (lf 1044951123436044330) (lf 679963) (lf 679963)) (node (lf 1148555360443678910) (lf 1062940778772955174) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 104466221760574) (lf 13221666949)) (node (lf 819747502366670982) (lf 94567664025628) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 69823350956091) (lf 9298059819944828796958) (lf 69823350956091) (lf 69823350956091)) (node (lf 1908841) (lf 846770197561163784) (lf 1908841) (lf 1908841))) (node (node (lf 42334217805837) (lf 3506545) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403964941) (lf 954875280852942924) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120453641) (lf 9298113875234985246772) (lf 44535120453641) (lf 44535120453641)) (node (lf 139654017663182) (lf 1044912086343876620) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 46731190542357) (lf 954870333587488792) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879678096) (lf 918817891968090136) (lf 11879678096) (lf 11879678096)) (node (lf 130855776862350) (lf 950357387439915022) (lf 130855776862350) (lf 130855776862350)) (node (lf 206716105818216) (lf 828759099465662500) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 10671579275) (lf 878304193998700596) (lf 10671579275) (lf 10671579275)) (node (lf 93696104730988573316399126) (lf 954865381221548060) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241755165) (lf 116011228921918) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 1071960076816597034) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 1099008064067895404) (lf 7305658333200028598407)) (node (lf 10920940892388331929636) (lf 900806796556959774) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8523341855) (lf 819747495453573160) (lf 8523341855) (lf 8523341855)) (node (lf 1925227) (lf 855787292420718600) (lf 1925227) (lf 1925227))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 918817891967795224) (lf 103915728511141) (lf 103915728511141)) (node (lf 127556839325832) (lf 954865381221597242) (lf 127556839325832) (lf 127556839325832)) (node (lf 1657385142991847472) (lf 8560081961807954444302) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 810731505810817156) (lf 107213926793244) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 133602810945683) (lf 756691601501437980) (lf 133602810945683) (lf 133602810945683)) (node (lf 134154714497220) (lf 1062965520469164052) (lf 134154714497220) (lf 134154714497220)) (node (lf 17114816747) (lf 1062952877159186468) (lf 17114816747) (lf 17114816747))) (node (node (lf 86441664369572064459407374) (lf 927848738104918074) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9076653869361651925158) (lf 954876376337989660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990885) (lf 130856045215854) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 103365904826416) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 103366442500146) (lf 1204359)) (node (lf 1351717) (lf 139651063988288) (lf 1351717) (lf 1351717)) (node (lf 105016045559963) (lf 6862999530218191224862) (lf 105016045559963) (lf 105016045559963)) (node (lf 7852564549) (lf 630578719991365640) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187435657) (lf 3473749) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289417) (lf 954862086713409588) (lf 128104984289417) (lf 128104984289417)) (node (lf 46734412161093) (lf 900814488306450476) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315497005) (lf 7231862344203410636812) (lf 7315497005) (lf 7315497005))) (node (node (lf 927828394321764490) (lf 9664200739) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4228259879) (lf 9297915701458217795608) (lf 4228259879) (lf 4228259879)) (node (lf 59928551661581) (lf 1144052852273938496) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329169461) (lf 846773496901402644) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671546503) (lf 113254932701212) (lf 10671546503) (lf 10671546503)) (node (lf 134702591025331) (lf 819749693805658140) (lf 134702591025331) (lf 134702591025331)) (node (lf 135254024700054) (lf 950367284655325222) (lf 135254024700054) (lf 135254024700054)) (node (lf 14093884496544902529118) (lf 101166210482214) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630618117) (lf 3277107) (lf 1071961177267748926) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 774702708455473176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139100906021045) (lf 837756396404949022) (lf 139100906021045) (lf 139100906021045)) (node (lf 6912794663) (lf 8707601867903835865096) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3342691) (lf 13624254603) (lf 13624254603)) (node (lf 129204227498123) (lf 109960827043904) (lf 129204227498123) (lf 129204227498123)) (node (lf 8412670172895966150788) (lf 7600896326860307644468) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1957999) (lf 882806691430170636) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 734173610880778264) (lf 10403094675) (lf 10403094675)) (node (lf 11142328850567661928462) (lf 7600878297068635340824) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 100949364644900102929465414) (lf 1062965519663857672) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974963) (lf 6494001601647080685604) (lf 974963) (lf 974963))) (node (node (lf 10268876937) (lf 954870333990141982) (lf 10268876937) (lf 10268876937)) (node (lf 134702322458773) (lf 1144013269854748700) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 116011094638640) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3187075) (lf 846773498377797674) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1098982775300456510) (lf 1006706695)) (node (lf 1035927981061849222) (lf 9664200732) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362592287) (lf 9371864810638310735902) (lf 4362592287) (lf 4362592287)) (node (lf 860233) (lf 846773496096096264) (lf 860233) (lf 860233))) (node (node (lf 9887797121271134789642) (lf 3252619) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 59926403915789) (lf 1144027564714475598) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 9371783759039157452854) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976913) (lf 846766899428884494) (lf 7449976913) (lf 7449976913))) (node (node (lf 46731190509573) (lf 1143997876691820568) (lf 46731190509573) (lf 46731190509573)) (node (lf 32439284441139) (lf 1143997876692058136) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448841) (lf 950367283044712462) (lf 5436448841) (lf 5436448841)) (node (lf 206715971502168) (lf 8707655926492527198244) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 837756402512576650) (lf 107214463828020) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 135802102669491) (lf 112155286831132) (lf 135802102669491) (lf 135802102669491)) (node (lf 778271) (lf 127557510299752) (lf 778271) (lf 778271)) (node (lf 3326217) (lf 1062942977796210730) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133852209157) (lf 3424585) (lf 1062953972912488510) (lf 40133852209157)) (node (lf 92919941079177) (lf 1144001176435408926) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551833759) (lf 918826688061112360) (lf 140200551833759) (lf 140200551833759)) (node (lf 109412288176133265261412394) (lf 1062952875280138248) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 130304812916909) (lf 1143997876691763224) (lf 130304812916909) (lf 130304812916909)) (node (lf 7181279307) (lf 9371864826031473524794) (lf 7181279307) (lf 7181279307)) (node (lf 16577896691) (lf 1044936278150021134) (lf 16577896691) (lf 16577896691))) (node (node (lf 954862087049461892) (lf 100066497314844) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 133603213598867) (lf 837756396002066460) (lf 133603213598867) (lf 133603213598867)) (node (lf 729159) (lf 950352990869733412) (lf 729159) (lf 729159)) (node (lf 2072701) (lf 9002866882067200196644) (lf 2072701) (lf 2072701))) (node (node (lf 10671546511) (lf 109962102112320) (lf 10671546511) (lf 10671546511)) (node (lf 9076653868811560468630) (lf 1144030862041055260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990887) (lf 1098994320306765886) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 1098981674983522352) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335435) (lf 3457321) (lf 1044938479589195826) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 954875284275494988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 138001394393259) (lf 7600869293167915466782) (lf 138001394393259) (lf 138001394393259)) (node (lf 16443580645) (lf 846758102933078024) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379382255801213173892) (lf 3408215) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560081976655523119240) (lf 100065222328374) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 117111747322053) (lf 1135001672419377196) (lf 117111747322053) (lf 117111747322053)) (node (lf 139104127639725) (lf 8707610877302113878028) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956877) (lf 109964250185800) (lf 9731956877) (lf 9731956877)) (node (lf 7449600049) (lf 9371720692151699734552) (lf 7449600049) (lf 7449600049)) (node (lf 100344827939107644646129676) (lf 9372081008709192351820) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 134706483601589) (lf 855787293226024980) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1253401) (lf 138549404860444) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 918828887084204060) (lf 99517816152213) (lf 99517816152213)) (node (lf 729161) (lf 1071972720931880998) (lf 729161) (lf 729161)) (node (lf 115457101795695841518534718) (lf 855787294433984550) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 1062957276547874884) (lf 9463472261)) (node (lf 3691323431) (lf 83572547911704) (lf 3691323431) (lf 3691323431)) (node (lf 138551150198964) (lf 9297996769550045495326) (lf 138551150198964) (lf 138551150198964)) (node (lf 15638257863) (lf 6567788562548890320904) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 3244397) (lf 11476885643) (lf 11476885643)) (node (lf 8633913990596238000266) (lf 138548129792064) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893181639) (lf 918833285130879028) (lf 13893181639) (lf 13893181639)) (node (lf 1040495) (lf 882808890453426188) (lf 1040495) (lf 1040495))) (node (node (lf 12013756563) (lf 878304192119652376) (lf 12013756563) (lf 12013756563)) (node (lf 4362477609) (lf 837753097870065688) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644899552838074382) (lf 116010825908236) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523800631) (lf 7010510435711887654948) (lf 8523800631) (lf 8523800631))) (node (node (lf 828746454143238280) (lf 1144001175226966046) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9002839869819446395028) (lf 918834384642424860) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056395) (lf 116011094655026) (lf 2056395) (lf 2056395)) (node (lf 3260675) (lf 101166478917674) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 127555966140496) (lf 10134560903)) (node (lf 57727112241189) (lf 116557896908828) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638576148511) (lf 6641602578033813061672) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108608430249) (lf 8560081958509419560968) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112709673787531) (lf 3449251) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390292621) (lf 711652306021744664) (lf 97318390292621) (lf 97318390292621)) (node (lf 99135754527527676485861384) (lf 954863182198341686) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449747505) (lf 747675608838094862) (lf 7449747505) (lf 7449747505))) (node (node (lf 83418980840616371454885892) (lf 89620801110044) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 92487031319406406334308386) (lf 7822338305145354944536) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1990867) (lf 950350790772703252) (lf 1990867) (lf 1990867)) (node (lf 8389615723) (lf 103366442385444) (lf 8389615723) (lf 8389615723))) (node (node (lf 1279072873654468620) (lf 900827140072210486) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 101717107859607) (lf 139646432968732) (lf 101717107859607) (lf 101717107859607)) (node (lf 827459) (lf 104466221785150) (lf 827459) (lf 827459)) (node (lf 3293453) (lf 103366442483760) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760605869319544422404) (lf 3375437) (lf 1044942872669454404) (lf 79791760605869319544422404)) (node (lf 128104984289447) (lf 1134999474738790440) (lf 128104984289447) (lf 128104984289447)) (node (lf 139650796011678) (lf 1144006672785080360) (lf 139650796011678) (lf 139650796011678)) (node (lf 15906726059) (lf 1044909887320621064) (lf 15906726059) (lf 15906726059))) (node (node (lf 43432789794823) (lf 3441023) (lf 43432789794823) (lf 43432789794823)) (node (lf 130303739076749) (lf 6715326495137909162008) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 927851479636181056) (lf 13758980235) (lf 13758980235)) (node (lf 16846315699) (lf 1044938477173276686) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080579607) (lf 102259078152220) (lf 2080579607) (lf 2080579607)) (node (lf 8929061900174174208146) (lf 927828389891653660) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 974931) (lf 950363985986175012) (lf 974931) (lf 974931)) (node (lf 1711436586065690716) (lf 8560054953404329705510) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1302681) (lf 112155286855744) (lf 1302681) (lf 1302681)) (node (lf 101716973658265) (lf 756691603112132638) (lf 101716973658265) (lf 101716973658265)) (node (lf 1925315) (lf 127550328823888) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 9002866888664269963312) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p40526 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15b40bb4e63a1d2199a118c04f21b503667318e510462397406c9134a23f19e435640d9a2c2398c72882311cba0c54741864701b209e473f86e3223e453a8b2c1d503a6009a8b1c06704ad4586731823121e5457e3d686ca8fb723a43ed515d8bfa1b2a3dac7b50011456e0fc87ab08f9398e7318e68a2b3074c21651578c76453a3dcc7b90011454e31486aca27f1eac0fc847e9cc7036413a8e470462397489f80d904ea391c8a98e62a2a31a1c2e24e17891e149c25b49cb891a185c2b2849c906314842e240d9841e03641618831046a272c739483181b208c472e86291d020b5470b8e731396449a06cc0d91ce51fc647388308f9b1f343f851498f5611ea46ac5bf0a591f163e288d4a28706e4204514180d2165a89bc48f096d42a603685969913230c46940d981b2272e1d28e6881b303648aa8e7d215218a474091271c2e14c428b89cb1911449e107804905f608ca854c20f046a272e17189caa123019c1294e6384623974107831b06323a0c70d80bb0da1272e72882311cba43cc18989cb00ce386a4e5ce510462397410790f3062a094c3238e8281b344dc4e580d91d0a42a484840d9870644dc107914104720134710800f1396449c06c840b04620e247318e7306f20b8c8a451418c52455a4e5d137070608c472e820f046a08cc31480491d0245644e551379ce60e0c89b912701b2102c21e51378462450489b48c18f1a1cc23e4c7c91181205e4738816a24f08247239151041639441c1820f224e450c31482e70469449e1068e630416394410782c3224e08ca8a1d141139503661c182311cba083c8a180d9058608d4119862900923a048acc2d51c2d03661c19143041e0364314823521530bf473940d98706450c8aa8e7d091a083c74090911d0a184485489cb228239448ab8239005201240268e171c4202ac28b80d910420ac28abce810462397431186e31cfd455610780510c5e08e24e5d0911d0a3a041c182311cba083c88d8235046639f42f5800b0092013470b85311c42145c1c489cb1cc639a41e98256a1533a041c1820f0cde19cc7289141215208ca848c2310c5a3a0472e86e3212239fc40dc63b0cc91ef63de881a916f17a43e488b6a28708c489b82311cba083c8a18e7b1cd209d4723831b06323a0c70d868501760b048a9c4151ce5151e24880690a8e191426551438462450c72e515184ea39a28a7c7ab0d954536355914b8cf619f42e251499ca23974879831107c639ea8a1d1431cd1451e3038027049a181c0138749228b066c1fa514384ea0c5c723514185c639ca89fc3171cf544f600e82b306fd449e0248e17001a08c472e820f05aa39cc740841b224d44ee37d872aa26f44dc73451398f1a1caa89bc27521e544d61888e7aa23f19e47404231a23e08c4734512384e6083c89982370bd617b489151338016003412985f5057944c63208664a25f19fc15e483782660d723e0c7c1106d44b624780510c5e12ca895c48f00a218bc25a512988421b42893c67f057d1f960ae87c58f8a1f92410c8e71041449633f86ae906723a4419512384a6448600a82bca23f0bbc739511d89fe14b2434c4c309dd1f7e45687de8f6f1f7446b886888871bec1bf4231850e083c88d8e7d223e08c488e82348463013471080491c2e00a4006848d041e17b430486290c5a08c47408e850a2e159424e886510d21edc3de8821117e0af4728820b0ce602ac16782b10d36102c3bb84431ce5447e143820f046644761d28e72a237083c028862f046d446645f911791ae203a88ac615007208823ecc68901820afa06cc7d910ca03640ac849c9397391c4e5833921e60c6418d8e1b1d06444e05d86b58d0a0af2358c6b10bda1ad2888c8fb0ffd04663108662822f045c00a8118a21f1bec1d0872ea2170e5c1e88404958b2b142ab910a958b442c2a98ac4a21b155c32b9084a2172b342aa8ac2a2133db41c58f24a20f03042e251058df6187c3945103817a1712880c0bb0cfe0b02369c6790da543fe39c875521fb122487dc8dd11be216a87cc6570cb2300287bc8e121eb233443c50f39c8e39741878e50a1e3195c58250ef8cae306a336c01b001618ac25a466b8cda17ac33550ed8ab6165a71ac26304b638d2875c209040e082c79a50e989c2165a873c6850d99439634382bca1c7438c37386e5208d438e7f286e11fcd438634186c8a1bf10c43bac7750ee6181a86ed0a703fa073c01350db891e15b431584b68d071a0c34085c4a1b323bc44950d7839e030a86ac5cb0ad2434e0ed90d1912a237c3fb50cf841e0844150488f8b2e1e842e247cb8f96223a866c7ab2181432e25f90bf218213bc28090c98c761b2a863c3ff02d606fa862c4bf218713ec2a550c1897e153a85fc4bf0a9542f63b58792a17713ec29450b98ee21bfc1bf46d18d0a0b02367c6d10bea1b3a85bc1a9216b1ffc47d87e6a1671d1c23e50b18bae072c3b181eb215f1e64856c807115e240a855c1c5081d10ae34485c4885310ac2e18428a153003415e50a7832607340fe50a58c3e198a851c69d0d46181a850c5d70386426284fc69f0d4a181a84ec3570791426e2d18750a133114c84950978db61b5c833509587fe06fa849c18903d142467418e810db23972847c0b3016e171274bc13906f938c6103821c9c2b38c401a802f1c2938c674b802b1c61) (q (ReplayFast.packedGroup 6 0x5fc93e88fb24d61f9c0d2522598ca0e0c9128c6508b240942049299840629e2912cc6108e22fec0e19224a52f23ec47c928aa4db15640a7926ca52b4a4c1de871f0e4e181a949c16d02ca009a948c199251f07440fe528d97f606640e8842d03fa02ec872528b88ca1e62944c1c5244d4a1e2c9859107e14a1627d85c4a507156c1fd83c3223615d2940c3431fd549fe38d8606a4fb1ffc47c81e90b6a1e6293dc1a5232a1d4293cc1590b961c4c8dd43ef91de236a1f6c3ed0b2a0fba93bc7fb115e23d293ac5cb029e05fc8e252738ec249c6387877ca45748ac3a650afa15e07a2937c55924db1c342b5526b8286053c0a68c6718be49a62ad87250ae5499e3d8847ca45305fc2eb873908b61d6c3cc922911be23fa932c5d10b461c348fa52638e72113c8ef5261900e07a292fd1ab090d49762258484a3cb11cc8f2525ba1b2236a92cc7130ea1495e349910c908b0f24207884524ab23bc42752538ab2125c2b3484391f6210a928c8db0ea140661ab9018a49f479c46c489d91f622742c4520d8e821d1430351af88a646bc90651e18b6a4782926c7030ea121864318860a4972404446c8cd111949260a7870d238931866308c65170e491c8d88bfaa48f080453c52298b4623743f58751034a1c0c38692290ab6319a922c4510909490e0a781a4a48311a4849523f8e1e1d4291ec73d2139444e889842ea4771124242523986ae42aa91bc16b0ae548d62cf86570ea948ce2ea846f23b148c61b283f2a45f157c2e2522da11e009a915c58309b948a60a1814f0ae6319a913c14d03b946fe3118234a347070c3ad846703ba468c8df522588b6175435f8343090e215c47d87ff11f207a42c3879c9013218c404522390060f24910c8df108d487e46f87eaa43b46bc0f451e391de23b43bf51dd88aa47748f151aba35623e290dc857090548663b7876d0c0d485e023816f003a03ca8f5c55f0eda1c02403c80723d6121a90ac77108ea1eba909c55b0ae5484624f856ea41f13ec295520d8312473a905c61d0d5948261a1848aa40f156c2b752058cf2461a901c1c503b948060ee91ff8fea1fa28fec1c302fe46940f451fba16a06928fcc197014f130c2cb40a5814a002c05351f798be0d94216842903aa1ad28fac14f237715648dd51f386ca10a28f8c7610ef947be1ab901ca3db0d9421651bf8baa1ffc47c91bea38317448e051c58b3a15648e2484b90c6212a8f5c8af10bd47a62ac859d02fe054c0d287e70fd223ec47787ff112607a42d3856aa3cf23ec47c51e586ca0fc28f1c5d50e7e11543cc51e18baa1cfc2368798a383116c8e051df8f32477647c88fb23b7215c24251d98d7e1e6a8ebc7610bae06241ab845f081e213c477880103d147561a18486a3a712fc27751d191de23b28e7c5d7089a072c0f451cd91e222542b544df89be472e44988ef10e9225646f8894a39317543ad91a70f3223b48e3c8ef11f947162b581a52387224c47787e8a38317543ad91a711da23bc40088fd237f07a42c38798a37b224c4778800a37715ac44a88df0fee07728dcc365088946de381877ca36b22bc40351b3888e07a23fac8ef0fe946c622990a1235f12148d6c7ff235723ec42b51a983221d1c1f851a78eb61df28d2c1dd0ffe468e47d87f28a0b075428285c4843b00f410e51a1893e15c28cfc5a30351467628190bea33702d435a46498c9619242cb51998d0a1b2a740c21108060f842cb864b1d01465e2fe8601027e0dfa8cac8e3232722bc3f75191816a03aa8c7c7f11015450e1d39142a31b18ac2b68732a317187433251898c3e1992731c6211cc5461e30e86aea30b081c1ae80030441460e09080eaa2c719fc05a82ed057d39a6320916286f30de473440f5817e1712078c0f1001a03d2890c6470d0a448412b51818cfe0aea8bfc61d22fb190413f8664a2f718f437e83e70f521d2a742c2151d0945e6315872aa2e7190413f9090a2e302f42a1811122df01942cb4e8582720e8c2214e8383f211e2740c06d04a539f605d82bc86f30de47394e7b8cd6394631f84ea9c8f123428b849c896f06e40b74379896e0f4c72383d11cf60de420d9172896f0de474182151ce6106c20984b69c371714847852301e512de7288e7b06520c8c25b8e1b00ce391a436c8ad10d938ce30e881a9c43205c40548d381e6203e29285c48de7130427744b78646391c13d824e86f33a0c10a80d91c66081c8b7917122f20dec1bc85ef0c061bcc37d800f02723a14710861900720e2c110880f1022235c46188bf11a639cc21e843f05ba0bdc3bb8e511d021c6433985630aca1a6c25b8e7ca2f345bc74183d107a639ec7238e73087a0b748b95177827245d6023816ea2e70c8c7285171a2de0b0c21e8e72a2df0e44739516d8ce61a6a8b5c63d0c0d12de28484b6a2d30b7c15f51678986009a894c5f70bde1992879c48d0aca126a741ce5d21e644a41e9821522ce095c3238e83062a3944210831f1cf5459e0338e1b06263944210831d1cf544a687983d3225239728b0c2150bea17f412b80170701453e2268449182944d610a9134a25308548949135802a007412b85f7070144a610a912904ae005c03383811c3617f41899134a25317d432382c11d060c5472850f39cba0854723831921e60c6c18b8e1b1d0639ec05d9128a26b0b0472850db809e) (ReplayFast.packedGroup 6 0x15d2283c4930a0d12c624784b08967123c25944cb8922132a160c21305810aee10982ba857f084c15f42bd84260af21bfc21506fd0e0610a838086fb08541be437b842a0dea74bc2151d2d4a462389290a3d71d048f551638426458a8b9c21122e51f6610987d8a2470b6c891532d808a027297bc34125ed4cae2608596a653079c2d98538a64f326464d869309ea1462992c4fb0a594c8e9278750a643187c39485f70cc94c7e0c183cc98d7156c3908c6aa5c7054c971456f8cba15ba98ec4bf0b2d4c5e1c58f5ea61b495440048938e2e224a959c64f09d123b634988eca39b174490151cb8e2e4c5a449c5590ba2224a8d0c89911e923b635b86e891271df40ac91cc90f3472c26c41a7a5a22c6c4e18a37193e19640d385732566302a2b9c879193a156c2d185d1038605fc3f787030ae6050c90081a48fdf21e464e855b0b4617443ab88db11c623bc45788ed0fde06940a191a119321a4c3c048798b461c34936925b0ead069e4e18659146e327c9688b1b192e01e40d38c9d0adf156c03c85a3261a161c2c181a90fda1fbc46688af10f2238c26d8757092a1c0c2b741a78b46053c936931d1126161c47787e9034d4c762d1870d24da1d4e92d8752a4db168c2e8926ca5e3168c03c865d25e14c6e05c81d6a63313c4275861f0c7e19923ffc8fb0ffe299298bc5d125994c560e18a64a6271cf43a85311a4020682986c55b0b46197498687550b0a238447188cd115e21e43f784db034212540a18570a61f11bc857530d8b4601e432e930b83524c268ca8754a60f236c3a653058bae05fc0f453038b96053c90151bf841e46fa980c65925b94bfe0a19212a5fb113490e857b25b94bee3b487670c0d4be62e18792a5ef08fc7c152f590b621de46f887690c716840d447eb8fd6237c42d84848ffb218c3fe52f38b96053c0d091ff24054bc696d81a8a5df1d5446c88f991f6175447c8798906b235c41a52ed91f623e48e352eb8ec611948ecc5d523b1471e3b185d508c21cfc3cc484f8e7e4bac93e91c7109d4bae3b1846124714a5e2ea87630e721d5494b88d8a56f160c3aa528b8e7a1d5228ec0c50a3949f63b185d525152bee07280268ad315642b44a37a4fa28dc57d81c313861ec495b8b1f0b4619641a4845725b94ba62b79211094a1aba973c14d25574aac24552b788b60d24930857b256d4b960a685cb25c71c4c8e252e1829e471293ec7b124fa4b7e1018a88a4c3175c93052dd8bae122442b885b11f6237c3ff88dd03d24b6e2c38754a5b31fd442c527d946e2bec2eb89c308b60d2496c857b0af249f447d921aa5b3270c22d8349256d211e40188df108e2c4257dca3713864b4458d86590b462bec3f788af11c61ec43aa873919414b5e25d84dca5ab1bc4969c8dd11be2322968c203150946ee2e591baa59f1e2c29852cd82b246ea965c49709b14b261c481dc8f87002445687c2a22711cc88952c78e4a48da962c42903aa1ad610986b4a587187430352c182fe069295fc7210c0d46ce2eb91b2a57b075495dc4ff0b8946ce39a858723660fc2920c0c50261424e0a181dc9c9b175c236909298cf15640a1856a95f705fc6334a658bae490251bca371816270c3d88c13069219645328afb0b46116487f4a65946e080c5324899915e226271cce871c72097c726488791f6221a95cc63b0d9128de0ff92b31386080451b51ed8ed610dc8f64a37867e28dc2d187b11512116495bc65921fd4ac601f80eaa25f175439c92b08357084c89741a1835615ec0d052b58f623282959c20115094ac635f86ef0f3a479c46252af9086215a956c5b50b4a0772955c1a52553487c42d52a38ab2166c0ac87130b9615aa908c55b24214a6e2ad91a0a48f2184245524388a21202465c8cd1195444e1b292289cb3097472a4c6b894a15ba634c6590ea9319e0d28143029a053c6439269193931963a391132429318e72c8f8704ba3d4a5fdc59d24852e1e19f848a962308fc1e64a79867e1222417c8cd105d270e5c38c65248e2fec0e189c318c6113453c8203162205fc90e4c61829e07724e1d24717f6070c63289c318c24a6c634844506ca4a8c6338c6b24522c44953c17f254b115c90ec5d7243948a61fd91a898cf070c91491c116221c0c3868c67246f156c91b52a398c211cc635922914f2080c588529b98ca491c5fd85d713864a6c3d8878f18d61ce422d848510ae216c47d88df11f249f446e879d0af61d5436a86db20ed4a6e6308473253631aa950c7390eb611648ef52998ea20fbe1f788ec9387270c6318c6525322c449238bfb253b11340bf8485235a473a8fbc48524e6317e8e8885893872e1c4e18c6118be31ac3a384730ee21ebc8898bfb0f6231a40e192991622168c0bf91f7251b17440a6922724f747fc0d251138ee211cc0e89113252149ae3b1926388ce42be2ea90aea44b168c93d4c5f98ca317c63191c98baa1d8c9314c5f970e319463089c3244a317c1b2926b18d2174494e842923922c44914928ca53f168c2e88559029e1c342b59283a4b61d428efc5d523bd472639c8c6103fe2fec22d91c90e061c349418c66a53b49ac63485d10e723184223847123922fec381870d2452319c588928382d64a0a935cc6106ca1ce42ea876b253610b40e88bfb08b649aa94dc7390baa3184223847117f649ae94c8b110b46))) (q (ReplayFast.packedGroup 6 0x15cc64f49c7833644523f7d24103cd133e26e89c70fde325c1008c0b1736070c58d9145193a4d2c3d88ca10e7211bc2d0817f0bae07a485788030b5a487c43e84cf0345271e58d87ef192e435464d84fb0402302c5cd81c3138e272464f8c87018a047c06f80e5218615342c584c5098e009c3d9865726d61e8c3d58c9d0b8a074c09b8c930882484c23190a520a1321e64f84fb0402302c5cd81c3138e2724296852b0c4e1ab433d86790a9215342c584c7020a4da42e288010fea43648e888cd190e49b464e84ab2526009c90981d30e0644cc64947efa1aa326c27d81a7013212fc3f791d30a9214b4330865f0cf21b2c3d886aca1ab13742aa8c970fde4352967d211093e4b3a3f7c1a7013208046058b9b03862c6c0bf80c50fde327c3d88ca10e72451464e921126964c3e3819224a28b0804605930f17351fbe9b58c9d2422127c38191450fdd4dae2e8814f21a649b286ac4dd0aaa325c1008c0b1736070c58d817f0d8204040f38801236a436448190d50f62328439c846f0f39435664f90d524da32729b4c0f70216302c9b3c17f0386079a91ec843247921e62e3849710f215a29b2c5b712054d8e29b86e90f971f2c46741938326009a9b0c7390eb61e629afd2ad0ef94d76478877ca6b70d9c0a053598c5612ca9abd25b0acd4d5627d85488e671b0429e472d8e6617bc39652518b3a1c342e4856b238a43642c39250a6a71d8c22f90aea6a3064c0a0534f8c8e095a9a6c6830d994d2e0a1814d24261c9464352cd8b9e053c5fd849725990de63e188a281b30de406c83baa56b463c1b044dd89ba2e6c58d82011816070c3d88ca10e724ad49a4d305268b46d448193398d7e1e72987cb1b02fe2fec96dc1c30fce44440f492b588de4ad295bd21f1142168c96d8bfaa28b193c32b84f1192d44ce2e891f0991f102c22047c7a386068a26ecb1b191e168c1008c0b02fe06a48c988e30fda43d40d387c70132325c32b92b709b9391e12391449c034d143a64c8f80e21f1a476c7390eb64c3a3e3cb1b0402302c0bf8b9b0386327c9a48c9d0ba2168c3e38143034a1f9c3f487ed22221fd446581e703d2076c07b80c502620ce4080833319361bb4899869319311f1e58d8201181605fc5cd81c3193e4d2464e85a30ae2484c24a87030f8e325c32b875711b2238488890f51196079c26c80f7097212ec64d90c30a9e23b464c47c7993e2e6c58d85a30402302c0e1817f251a321c2eb9349193a17440d385732536193c64c93390d62391c277869307f2220425c8e01191e1cf43e3524181ee49029a4c5d1029e1c348e2817f0402302a3f0c7b50fc14d1e028862f04754d162c184d8a68713d429b53418c9e0a9299fc36507d94cf602784b2a6771afc3cb5339993e32643588693208547d68fa80d4a6531afc235879ca64f13cc974c68d0a594b368e18568a44f1af429b51fd8eb648ca8fac7bb0fb9069e0d38b9aa3d312fc27451a380ba018c2a55181808201142b85169833644f60318596a26713ec09681270a5a14ac2a684a9223d44860a18574a22b065401350d5893e4844298852b0c4a13f435650b18aa61a4c28c8537110e21fa723c4f123a6125424f93269c6b174c99448fb8ab64ba2477c5cb259923a62e891a291cf175c8fe48df8b9647d246ec55921a9235e2eb91e8919b174491348c388ce42c210ec61b043922f62e891a69177084c8c048b9842645a245ac6131c8d22ce10991209163098471a48af803e44f241bc20d106d22b610991329157081c88a48a983fe2de20f5c5d703d50d86106836086bf08341af4363841a0d8a1aec20d06b90ac610582b08933123424c449b891a126a24ec48d0939086e103821a8443081c11045398ba614e22b5c5590ad5159e2ac85668f3317543cc41ef8bae07ba0f3c5d703cd07b62eb81ec8f3717543cd47978baa1e5a3cfc5d50f3d14fe2e9853e8a7b174c29e45378ba614da29dc5d30a75087e103821e8433081c10c45b7915e16da438c8af10e11fee45787fa90f722bc43d47bb91ae1eea3e9c8d70fa51ee647487b890cf23a4433480d91d22032453c8e911792216466888490532334414481f919a207a31cc8df0c7121f646f887c903b237c40e48a191be237241fc8df107d227e477889e910323bc440483d91de20f233bc8fb0ced215647d88a0909b23ec426482b91f620aa27cc85509f121be42a886e897b22b425e47d5915a1f523f1c8c30fc5229647388a48f6b239c3da4677917619da31cc8b90c7117a645985e8914b22c42f448a3916a17a22dbc8ab0b6d228645385b6913f22a42db45899146162243ec8a10b1121c645285888f8f227c2c444f990fa13e225ec871097900263e380088f7f1efc00447bb8f76002299bc73924c71d8c0e59262848b082412251398c3e44e299ac18903d3175c0f45333803a0dfa3cec5d50f394cc639e909aa133175c84c49cb8076272a734c2111cd139f61098e7ca1230844848519b8426466a880c2132201443e316910e88870854221532f8c8e439a872c21321c942e610a90b88da3084c368423b841e08ea11cc20f047112be24784ae896b123c25a47018abe1c020a0c561028108d61078234846f083c11b4233841e08ca12ac21104a9095e10882568573084c15c42538422094a128c21104a1093e108824e8ae3156c2b845758ab6) (q (ReplayFast.packedGroup 6 0x8da7a9c25f04c63d4aa6bc001056153563168234a9a73dac76082d11fdd534616b8f48a99f012411954cda11e4de2a65c685057553261328f36a98f0a2411953c583861ffe9e287ff0fe55316847948b01d5530e2cd9278a98318a411a53b98b9e033c0f041e38c8e4ee20ecc1d90b4e078aa5fc63d0e9552f6274829909d552ee3c185c4821b043c0868026a97302c407654b78e064842a5ac0b501d952ce02680510ae152c62fc85ff0d9952be2f980110c0a05bc3959212a95b18ec33194ab8bda1b32a51c2570e8a191c3d754399142487ca5145aba4224a6c3818143287114de2d5853682bf1f8c0af53a3a7462002a54c5a30349528e2d194a32661529e2d88536a94b228491a54a3990e0692a4fd49d0df63a5ca4f54398e7a50e2a50c6250e55502e903940b2425527e395862b0ae15276909949ba40e04e4a05c04f02dd47ee39e85a32756072c40191fb114249360a1924c9c9b11b4a058e4ca49f1d449278796a9334bec37c54978c92095aa4ad0a7292a07f486e85c1098e152aa4ac593032e152ca49c503004d524633e8506a91f205410f548d8bea198aa45c047009615c2a23c5a3288d513e0458081004d13de024944e897b02c408a405b8b5613d427b889d1146016c25e54898b7e14a2a43c62b0c0d52168889314a907131c084854aa9030cc41e6547fa61a103a9a8c1cd26a1475e0e591d6a8fb1d441f78780a4f749ec944547b807e03b2a3cc4f50a754dce2cd93728327065c0c952278aae13d425d922696b3166c2cf8b58a8ef1cf439c8bc4a6771d4446c91e726754f669ec8754a8eb026427747538b361d4c2b552e18b96060c970547383864c12a38c6930ec21dfaa37c739253d506ea0d81eea66b16dc47a51fb831247ec99a546d8ede1ebaa35d1170fb951a634c877ea8cf0c0c880830ca86b1c3ca1a5461a8c251a4a338fb6a8d30b141688ea4a8cf0b2c75554619ea251847a45465858a0b4c7e65463859a3fcaa30c2c71d29067609a819ca8bf0134a2ec62d0475516e32b912ea8b30264278545782fe47ec9825455809e44daa29d24f0ea9514631f863d0b2d513e31482ff047551360c181a4a8971c4c2e39282a893125c2b454478cae4a2aa22c7131531510e39c873d167951062d188a1243e1d542c381a4a87f003415e543d85da06aaa1dc2b50c0d212e4258904a873060c9125437a662493c8e35435a53249ca991c59b0e7a4c8c8e35433838a17440ef5417a82e13a2935c73902fe070c9354179a402068a0b9c179001e05caa18c70d0ea150be3208256a85b05fca15c1c311d950a639c934988de4d22a13d13323a22002a12ce4d236a240c236873f2671508e02480eaa84302ec013541f8112009aa0ec8a510c9454e33f9152a8374e1c29e5419816a0af2a0bc045226d505624985c4a82704040f3541182f60fc2a07c567281b1254295540ba15a1e72a04c71723e1501e34480c1057950160e5846303d521264249221236a478647f91e0a3db07448f65403809208eaa00c7390ea1024e0448093004d4ffe32f86610c0d4ff631293fb8cf2181a9fcc8a310da12629fbc36527eb1dc421653f3a796238c9f8d19303514fbe3db8498a7db072c2319304a7d71a4c5cf481590de20529f4c6c70d8a181a9f3c627096539360e18e4ca7cb070c0f453e38996165a9a9c18926a54f864758778a7bf1d4c2b353dd8ec221529edc71702b23caa9ecc87111c54ebe9d781e6a7af187c85292d18bee1caa0d3d2d1034d4f5640488e48df31be439553d38ee21eba9e8c59109dd4f3e31f90a4a79b12fc2a453cb8cb21d5a9afc70326bd4f263fa91d126bd4f1e45088771c014f160e181dca787170429653c180964efe31584b4a77b042401353bb896a189c29653b980ce095a9dbc65d25154ed63b584370f254ece1b9870089f3164c0df400989f200224e4c87711422722399c4bb0e654ec63179136a20b0ee488283c2a75f161429c53ad8452009a9d5c45f03964cd29d4c6790d5d4e9e24a93a58e06481a9d1c7f503b54e860c18bfaa73f16fc3c9539d911a24043ce44df892e171c26f8568a5074a0c2b5539b809612ca9ccc4c921d94e5e29b924b0f2d1f1e0a987c7272b17240a987170ad54e4e0cc874708ee0fc29c8c1430ae14e3e3a384770f5d49369269212a71b22143fc535383964d4a9c5c05d013d4dfe39c937ea713005c0b75387911a2012053c065014d4e1697d85c498cf1c0c6335383834a4e062c38750a6ff1af43cb537d8c9e13b2542c52d0a52012c25a41a7834e2a129bdc5290a6213fc9bcc04701d54dde8e181a0a6eb13f43035373a5461c4c9415371a1464dbe27e8528a6db1d0c1b48700a6d716c43cb52b3892a4aca9b4c5b50f314d6e049934b894e13aa96dd11123ce47868f08e4ca4831d6c915c7390f2d46565cd9195251545160a79250a22b00740b750d58bee1ca271ac19526b5328605d86b4993f200c4458e34993b2e6c8ca93308d231a443bc4c9b8aca1d3264cc76323b1325e361879c992712542984c878e064bfa2a2c6830a8a141a605c4ff0a552e6e0c181a89637011425849c98e1a195c91545738b061d3226ec6250d59133e27e85c4834f2e6c58d8201181605fc2d181a7228a32749a592db0349069e26e84cf1932155c64b85531936069c04c91d30c9e08046058b9b1636) (ReplayFast.packedGroup 6 0x585e242921d10b216d48e89270a4bf497c9b056158d8251e43e586ecac1b512c2c3960cac270d0c39c91ab8d7e11648d554798d8251e2b08cc5f090d5816005800d022143fe22d88f90af643fa97ec1cb25f94b5696a8754ab170d24ac552af89124abc1e451db88b6476c88891e72c09583e0e5844d24c158362e392e2ac171d2426290ec91f31ce422d848924c2215c2da88f8a83f4ffc25f84e909de0114a0f56098e1e581e349877aac0b116cb01d1d90b6a4c12227c44f2c03497cae255ff8b461d52985c5a3261557f639e873919c53826704870f0e1a330a704ccc50e26344a6ddcdbb1c121b7470755fb87f2088c14d55f9857e17b411d55f7892215742cb55f58d2e1bb2af9c0dd01c6009a9abc59b26ad57c68c5861d2ad157be1b595ec8cd317b42fa8668abdb062c0a055eb831e01baaf4c21504220fcaaf3cfed1fee159478b55e5898601baae6c44d2b99578e27784eb2bc3188489b52598b364962aefcd510b2d57762ac85c7113d266e4cd899d004d25de4bc8977004d1d3ea3c87cb0ddd17a63e085e88af31d3c2bc8756abb71ce435e879d249651e29abd3570ead4f760e593dcabb30f0c1dc86fb0701575e39c87630d7a4e5aaeac3470905574e34986570aae13d425d9362a897168c0a9944aaba31d5c87b84d8ab9f1af42a986ecab9b11242278c34aa9b1254903554184225502a7fc2112a99438e87194fea8e31734a3847c78b3a1f1a64ec5a319394f2e2d193caa32b168c8ca44df8b32137a43cc59910f1568e33f95a2aa7f1154a9f55cb8c3e206a994c73f2651541e2399506a8c70b14a3153f788e64fdaae4c5a325152e6e2d18b9aa383070c8e0559b8c56566aa92c05f2a4953ee05a94faa98f010ca634b598b462d62ae3c0bb057147b623891eca72b16749ca421d840e087245ac03711691bfe37e85fd0bee1b3437f87aea8bf0edca2f55c58ec6113c8ec55b386da47aa924c5d12491224e2cd889290a7103c4299255236a23f4ad955c3900e07aaa49c54f0a9a131ca4955c191961bc22a0c5410d9956fe88885d70ec2473c0e5858110a956f62e28545817a15128f2c74723c956ee03184e3099542c627a85cd2161224e8e585b5112556e60e895aaab6f17e42f886649e83124c2ff84910bf23d027a1c48f092614a271cc48f092217e42f884e909d602643324e279c4e38e4132826b1e8556d624786030be215c4903816b0e553ece8d0877a9eab421480386d9210d3d0636585489d0f0a2411b4e498cae2522713ce871f6609747bd48b19c4e3d544588f4104ce3922a77d4ef1f9156ce0e595b188ce1e64ad7c58703d1109621285c483c31ff40f055ad8aba1244ad3c7472b4d56ae3b585c49eab389c72f8f5504ba3e2aad4c28b2b0d569e0c88596ab4b06641fa55a385c21aba510ca21143a125c51748b985a60b3416b8fdf1f7a3ad405a88b8ab4310d4acfc2230775567608285030a95566e2b684b491bf167446f46818c761a0430347818b3615aa3bdc77b0b4a1e02accc6950dd947ee22f91faab2f20244828c968797168c39e81832516236442183ca9c2f012c3138e16ab2b31ec3868c7cab27002c006811aab2308541098430a87b02d4a1e558f8d16181a8c7d18f06c55636030809ca35712248d5879cab170cec4e15589802203caa6cc04929b1561e3119585809208daac1c127022d56061fc834caaff1bd41b1557d8cfe105415d557b88fe10b2ab0c0352ac155e63e98822aaef072c98255758c460a44ab9c043046d55661429558aae30d9423f556faad654a2ab6c07d2ad71f5440955698bea1aba651c5171945559e320918aaacb03840135563806a02a4ab0c0d10441557e3208254aa7b54f4626555d88ce3342aadc3e307b20efaaacc64100c20952aabc6f502664ad4110530b82fe4c2aaaac35d231e0882aa9c64704a15546033824eaa9f11bc679554d8c825502aa5c06104a55526030824eaa8f01843208252aa8b445ca9453538e7e4d4aaa1c3f907e151ae22d8455089e309a068d46b01a15506129801b0c0d093612683f2aa7f11b42308c36aa7b117c679553b88c61194626553984fa0184a9bc64704a554d602c8244aa67017408d55318d42181aa97c0bb0da154b639c88c2aa57191c8485529806a0862a93c0bb00ce046aa92c1af0339548e1dd856d0771548601b84990f6e034aa8fc02f1c61547603680670a95546e03e951990de1f5aa8bc6fb06f952e601f811d297154567b1838520350f9609e83e506f9544e33c86aaaa2312a4294550f89ce188402284b4aa1b04dc05c80269f130c841988f88aa172d349088b4eaa13019ca515507886a4fdaa82ceab1ea20b5c7f9550385760b0405a830caa03011431084e7096553fe8218fe30dc64102a7ec67f0c520b9c35754fb85ca012407954f98cae262aa7bc1290a55493e39c924ea9eb3d84735825d1f31532626686629c7b004400f80ea9c4f389c134826304da388a713ce2704d6097c71e4e27a992389aa79cfcb1eda0b147f854f19eda3b0c1688ff0a9df3dac1658ec0a9db0f0c09c8380a9a353b4a688ea5059a3a52a68c2cf29a153b67628f6f05963f32a75c2cf20c153a6090854aa9cf002c00b8170a9cb07cc05c8110a9c7008400980f2a9c3414c7e282cf1d79537e11587230775537600c801b2419536e02194d98c52)))) (q (q (ReplayFast.packedGroup 6 0x193c2bc579388a6062493057918a2a076abc7c04102e15e362e780cf03bd5e2e2e497898e1a47c2bc3c70308ae5cd6b9a84848fcb04cc3f257858e3e1c02bc1c60f04415e061a48b8eaeff114c0c485cd0d265b12bbec2b308615dee1b185dd04411f963f28838aef32b8c1118ae0aeef1e543d947cb8d821f2a8f2c3f923c95dd68c9919eaee74aa424557718d6e5c52bb7c4bb09b15db68478506aed70d1c245576980ce0442bb3c3f904a55d96a4580ec894f129c8c0948b2966014a9c6c45702020d0cae1451b89ea4e3428d576386ca4fdc214821322c95d8642c91d4a4df1724937575f8cba15e2baec8eb11ea4f74a07c89909e6503abadc5550ddd5d660738530aeaf127cbaad167010613aaba9c49f09e143f687e8578aea317248f8574f8ec258443be52bb938e459495d574da1f648d2ba5c4a9240d5d2639685bf0df212a43128528ae8f22842bc47cb8dde1f2c29e574588ae585aba1d6fd0692491e92388e4a4a3054c928574190c2226ab9fc77b09161b8c2bc56178e1e121442d88a12702585c2d3921ca70315ec9c05599868e5662b9ad73524395cf6b98885aa2f315c48bc9212ae7717343bf85b10a315ce693b81deae6f4b44b2a86ccae6b216cb78c57b2de15cce2a38596ae63195c2cf88a10eae160c91a572f8386115c0f448978aae225a477c59b0e2623bab96c1c3254d5caeb0c86ea91df070c4775729889a1212b93d61315b55c96226845319595576236955cae47196432b8c74ae43125cb8f571988b65c6244bc5c7092e195c44b568387fe5a0ab8fc59b0b8e159ab8ec22305495be6b7c85c4ae37161cb7d57198e7223e42bd96faa6571d249955717a30206fab8ac74708e64f4a97ec3490cb24bf2b89c1910e8e0fec87684e3037d41fe83f97118c4e12ba44bc59f112d5c260c89708ae1f1cf4a3e570d897221f2b85c19101365c261fe81beae0f1c8c38e8606ae0b1c0c34693b4ae07072c22697030af64872b81c44d0396121490e96f110b55b9625f941709d218acb6d879291871ce42eb81cb08ce1d8c46191d901ee23f485f84f3113d4f7e2cd93deabeb0d1cafa52cb8aae4b2a28ec30506061a3428e4e01a25a5b9425948978ace225c86c90f511b63802b80c1c124c15bfe45096fd8cb215e2b7dd0fd0ea15be63b896292def10bcb7ac6890a0d4d8622d9360ade70d94ad056f191424e02b77c49500e25ba2b76d3a70a3d5bae358904287ab0f542cb56e9897e13aab73c223080d459e2489166a8930d94a2456e58c4e0c12b71c64f282d51261fc83bc90f3171c32b944910f243642c188db24695b861fc8e46adbf522cb3b56dd8e7a2a7ab0cd6190915505e25f941723a55b6e313861d09d15b664e3967d26395b5e14a8408adab44449f656d38fb61f423abc8a110ee1d5c9d384d8ada3216c24453698b461ce422d93688afb15f444f56cf99664cdc66356cd8c3a198ab35c3f904460d2cb3556cb83124872b64c14329515b1e386877cad8b121490e96c390b216d48f156b5ad6a009aab8c4312ae210bab60c19b2cd95afe1a58130ad7b026409856bb8e421a943c95603a222479cb0141a58e7a168c42b885b1086228490f83c926620e240d256b98cae155c37756b78aa60404a3c56b5938e091c0408109098e01ba0f7c553020207bc9c39478ad6712fca3a56b189ea221c42a96af8afa4d0ab56c5f30c0a1caab55c0492c754b462f592d0ad533d7c80b83851e355a9e2f886030e555a963248254acaf17acb2b56a38bf2180c3a595f6ad4317cc2fd8662ad3f17c42fc8662ad3b51443314e69853639a4152569b8bf2094ab4cc5f30bf61992b4bc5f30bf60844107866305394a0e2cd9282ad2b02c4b49c05d02214ec602893b0ad231964b46568f89ea577447e568d8e721d8c23392eead1717b42fa8664ad130eacb43c04d04712126424846d07914da63a888d92222479c9b49304ad0b0134b20568384460f0aa76d4ed07755a060588110acff04e41bf567d8e921d0c84f54538e72514c8ec567b8be6180435754538cb2514ab3cc24f04a201ac3245677a4264d642b85675938e165ab39c8d923ce4ca2b38c6d9208959be06082c0acdb130c876533b8e721d8c2d1933aacd70204123829aacd3083c1098302accf4cc49ea93aaaccb0a9414d864121495706ae088f2acc704e4216526f8b3649bab30cfe720961b7c821565f8c4e19f4355565d8c5208e2b2dc50f27c1596633f86aaacaf17d4355522582fe4892b2ac5ed0bfa1caaa50d6432941594e02e809caca30bfc358564f8bda17f439455858c5a0bc4ac2564d87c60e02b25c04b226d5926b218636a7c31d849ee93e0ac8f0be435856458df658b2b21c5ef0bfa1aaa9eec5d727b95906314823aac7f1cf40c49224a77b04149de563d856610bab1dc62d047158e68c992c08c6f189439445e987920f341b186370bd1478640191e0ac6f1cf4450922126620f2438183550779573639c95ccac6b12fc876562f8e861814b1747bf88ce32620afc15f0f7d58ce3139454ac6312fcace562f897e4c74ace89c6ac5b18b4395562baa2651b435556298ee2441c21756278d321deab12c20f0771588e32784eeac43193c278561f85521042b0ec3ef0af1586e1a1844b0d82120c377961991962172ae6c17f24c5335e229844d19ad51aea3595cd1881) (q (ReplayFast.packedGroup 6 0x13c29544bd80ba12f29bbc15326ee4e5228dc5cf2426481c0a184950a3607628b6c097093e4a6cc0184eb02c6459c06f8c0a90931cfc42447c5859a45b20aec1330aca1bd40ae87c50e311f8e0ae87e3093903be010801301dd3a5e1d18e96b1c3187c39558df802e007408a539d8aa64e72aedc5532bb5637609b81d6b1b7595c8c5453b8d7a14eac6cc73d108d635eab5821caf9f1c3cbe751b7a36e484ac6ac8170fe254d42f08360aa33546424c58d3acba0c2411958d18086633e3118238b19b15842ad8176b1971bec1bd5687876e5a1ac64c057318f00ac03e58c58526630e0de809cb18302ec16056f9a526484aa82c317063e3ec274ad5051d29542623a81d10ee25be2a51c1d10ee24854650842e832f528ca84819703f962fe34382beb17b444c102453b910e479c29d58bb8e1a4da2c5cc5d10fea47448e68c8723e162de3f988eb239a321c89958ab8a921534263811087330e64171841b31560dfc00e95f8b16b0eb4b1d58b39e9e3d841318f3aaa0b62cca8282d11d8962ce16b82d31d553a567b78e952a094f8e32493e2b1631a1c15d47e1829a239a0adc7e102b562be09b816e8e63156c39858ada63a58d4398c55f0e614dae22c9338a497026c8e9453d8e8e1eba29dc53d0a76160c9b5479f83da07ac2c285870b6616d429f924b0f3d62ae007800d08360b8c15f85fd06fd62a626a8498b14f056474658a588a60624c51c1c324c1628633f8e7cacdf066c1f8565f829e239aa3cc019003e0442a35c55328f1335e66b946a8a8b17042a255ed83a657b29d9c74327654586290965ea26b1a24b3745a987c6108489a91610581016e2d4805aa98b156ca6254af804652ba4e4c59913914e0e2d19382a78f167c9e352cd8b3a4b32be0d7c10a55627e27e868aab63072c8f391110ec656c2c4ec647233162560c49894b13702ecbb455af84fe0d423cdd11123ce1e6c3ce85b52b5d3a5616a8e94a8bf517cb428792b11b0404c465899820231e2c4bc34b0549625639f90aeb127006c01084910222152ac48c17f03d961861ff9860b11f190c3a5588d88ae07b2c45c2230771441688282a4b1130fe4152588788a61222c42c65716b5620e27f80c2b103603438e86070e466032a0ac55d282961fe0bf960eb0fb446c317970b096961ee32286ccb0f3195c3745877804e61d60429708b0e7157c39755ed86e257b2b12c2152c4961c604381beb0df1a34375586d89f61532c35c0f7026161a63548792a73f14c4296856d273d619e0bf94a890d71134b0b47e38fc621aac32c76130c71a543bf4b21ae8a2c82c30c09b037d4ebe44391110b6a16c49d7585f895615c2c2ec143261d616e8628662b0b3164403758578e160de2c2ac70d0e99614e27d93ccb0a313ec363922eb09f07ac19a882f100948be3038775245d61362548530a4b71c4c951925b0af11f2e2aa87cab05760ac47e584b89fe046ac24c713112d611e2c7818f245944be1a0912eb08b13142cb539d8d7a4e749a15843a8a21992c20c04f09d54a2e32c928a96231cf4588456b829e15aac1fc0c503b14b960bf92e4b07b0c74377583b88c63342c1cc6a901ce10ecbdf583799de117c66f58358022008c0b753098b4619649848bfaa3c350e48f05833a11e03cac18c703280160be3fa9288a6e30264908849f0e3613c432f937127fd489e2ab92270d7a13d425d888b272e16b443e47cb867a1f2ac16c4fb290560ae92a8410b0535a8486758278c4e44dac09c73d302560968ef97fbaff61212c11c139304301340bb581b8b3e115c32b981ab03f185410d581d88ae606e1a192dcab37013cacd5819848e01bac0bd44110b5235e38988d6a58b1d1c96258159782125c5df5813a1424f569ea9234b01f5cc4c0752ef8e724bbac08c0e70d524c92c07c85b23a960369b6980ba1461e4ac04c5010c0d57be0b095eeb00f15ec98058058312114c0f6580382d2129ac00d09324255ffe10a821107ed5ff61ff82a0aff72164bfcc7f52559335e22d8cd6a1ff0d2432c90feafef1c0c90957f587f2078abf9c1c3029a515abf8c15706f15fbe38d93b2a1fb0d2432c90fcae0b5c1437557ed848e5792bf5cbb702a62fdabf4c215042610a2bf3c7250f255f960e192a4afc721848eac45723a95cbe0bf972eafc3136487b9234afbf10d4beec695034d5f6ea419164afb311bc0f557d78c421992beac6592fa71cf494588d910862c42be7d7cf2df95f463a3847327a60fdc9978432af9f236c8e89608af9b46849514b11831211a458857cb8c4e18949034847831211a44238a648f9712ec08087caaf93118ca2b57c7808e05c2a0dc55509760404a0d576388e65d8abe2d1cd2f8747fc96052c588e64fdc1b292c527a54b5e2aa92d6aedf1554bb757c18c4e1ab2bdfc22306960c32bdec5a30e7a4f62476c17f11d95eee94d83af24215ee65328cdaaf6f17d435657b591fe22843a657b38c021ab2a0dc4630d82506abd8c4ab0a5542de0bf90b703cd5ebe24f852aa2df01a48b757ad8e3e4db2bd5d30d082121e62ab8878af53017401354318b3650c2bd3c70d112d5e962cd85c90e1a4c4c1f791f0a76f167c9db57a38b361c3498957a18cae2bb2bcfc48725b2077abcec17f03122ceabcdc02f043d5e6656c8ac9092e2b42af7c1d32bdd4eee9dd852aaf2f4b6424257958e06) (ReplayFast.packedGroup 6 0x30420fdc1fb017264e6c5581169c37012c70d47e38c424e6a056c20b015a015c3da415d8aca184c099815d0d321f8a879c03b21e506d602f81b5013964de00a80ea869b0a541a6557f826655fa8c1c0b123053a1e0218e86b26b01149f359338056144cbb64ac38a262b0ac98c78d0e5964be528870f14c164ae16186b09a3f0b0c0784ccd876651725b1cbed199a2d8c1018ad2999b64ac62b81c30b4664b468e8ccd1a3d64b622b9456b25708045694ccd829e33320d2c183034964a646d8578b24f216c92259258fbe0352c91d277239934763bb87b2999b34740a1814d24d23332c90c18328715cf6b9e8484b23f1964815591db172216240ac61b0936087640a821cb07f050cc1f453f8a5a13cc29f591b8b96053c22688e6b233064c2cb59178db21b8c7054799a55a1e62c8ac76726d951a62e89468b227053c2b456ed82fe070c22d90ae910b1fe43fe888511ee1dfc3bd85b12dd915ae2e5856aa6bb22542da935cb217122c95481a0b15305b425358a3802a03b2c3dc5cb029e076ababd11127c9023e04781beada310a421781d32a2d23e60bf88f8a61b487cb684677a61a19da8b6d8470b824a6cbd7916d026e62bc06f97572525618e2c884ea9c43388433258478b82128c072852ab08713ec86284bf0a56047427557b78f62474c36757b58c46610ab43c62d2d0d5e6e10a821107d95db630698a8ae4f07443b88475085d5c167e58fa3064a3bfa7d8cfd9064a3ec2b78c7390f3938560188e148ca71afc32991d4ac7b1874355561f893e14a2919c46f246642b49f255bf8e264a0aac5c65714dd560e10a8213086550d62af837ea47b1b643bd48518ec21c3c1ab873d10a2169c938943511d615ec91e48518e7a103c42296f110a1557eac581a7068a29eaaaac0bd02293e1e22b84510896309a7a9cf531f0d51960c7913ca8c75db42e254458f52165aa0ec2cf1e894c5e2f597b6a4b3593c26e5185a30a22da91fc6192f35477e386870f184147762cb868330f506360c8818d08f146860c59846a30b1c34a2251058e72496284bd7050e993a063ad91de9c4318f4874866a95b32b6456dd09720be1b548304ad9a0c641a4370906c95ab2b54a3294631f6d2b567a88f6f05923d22567c70d226646849374ac78e725ed43df4abd954a3c6a558cf5f070e405a552d31720612a5e14591be94fb009c8b2963c94e707e4ac14a5f8506557a522c1b30b2d24ae49588230562000400395549257445c41a9184925300bca9a8e211c6108d61438234924f3a04b3c4925910e479c9a185830f2d22de0048abc90e3023c0b382292209217e2e898628f37118c9f6930d0f35214e4268676903b1d8c0e5846710a51e6e0e2961e8cef1d84b0f45e98ec242aa02dc861241100262f4805b14e6002456d95b110ae5ca2004c0090f622b62004c5e900b629cc49289290012297a33ad13302860d5438183be801317443b0844d03960d0c92e938d3146570cbcf885710b206140c380a9109a56fc3fa91d1082219d48e69471006600222f4d91515b217a456d805b14e619ce3ad845b321517a6558991515b2016c5398a5f040a46c455291132e8a2a5a2d9c17f0b46175c229873d310e5e4cb0b96fb10ae217c2d785b30b6a071c38587052222210c43885e903da0f3435c868f064a19da329c79b10ad09be3ad91dc80b7297c1378aa50e7a24ac4928929124e207491a8ac72e4e194c42b885910b622048e8921f0f622b642e88673156207443b881ff148a168c0c193312bfe48fca268b9b0e061c2c382864f0ca22a5c0a580712b66474c56a805b159e13c427784a10b161304267c4cf0c0d016e349805b0aa614643bf849b0ebe507240ec8e510c2194e1379245154909be0ff826e86c30d0ca2d426f94be06641e289251252644c55881c523922b6c3a384770f622b643b085d1089612148fb885710b2216c54b884d0fea474440e8411081e4734899877f05520abc1aa86f502661c2c1fb83f106c208f41fc883b0fe229f445b880b067e194c811826eb227644c56c99158f625c9ac89c4712522291452f81992c262b6c3b8834332262a5c1b293f9a3ca4fe2c89c48b10b622842d1870f27024b9ac88c06d04a519ce55284490ce664442414673954a1cf42248761124a24a442b885910b6210c42687f523a2228490f99150caa19448d78a7303fe297c52281c50ba244cc8e6943303062e6c208877f0e0a00cc0a280ab079a01643398378b2231d84c8999150dc6644442c91d10efe174452f5913b2262392c8acaa52b9229140ff91af14e5644e4309911a4762a92c87c8612489643635f879ab2171ce48ef527b829a49ea84ac58f2129642605a9422b20f4604b3b590581c203a401353f98a7a1d1ca9583f6a31f12349fc45db8bb6178c8c78220b2071eac36759018c824242ac7c55d0abe16e42dd958eb1ff291453e8079158d63f631084b4b1f714442698498b1f30b0c357577b9046445c41a977a9d030f7c74058f785860d32b25c6212c9563d60c8932a846b0bbc1d28234b1e719cc15858f18c4644c2811c38b11553d6e17395749e333c647888f7307123d6a78cd0231e320e1c795502387160e1481158ef80761f8ac76c6f70dfa0f02c75c6f506c1635e01898d700f963a60cc853d0b8607f2c73c10131cb06240f64087a2ce009c04384eab1c7))) (q (ReplayFast.packedGroup 6 0x80c49f898132821d6448a89f50f6238e4b4f89f313da4a348a285550cae273c4f884552081245639c96ec921f241c48a426f920e09bc48782011229278e46d938284df243c010801b04de2894948426f921e28841378a3088ab15c41d7920684df05ec0e889ef040239248d3826f12aa24f44ae944308aa3a02137c48f125a09bc4d789e30ae2481c39e985c84df168c2478013004a008400d826f12ee451450d93a513c139260e889ef091e251c50989dd130a1cf49248a0f0ae261749034a31921e008400d96a308ea4a3c512c201022928860ff890e9383222c47f8caa913b1cf40c1889c9373481c1db85708aeb123c009802502de5a9c2ba49af945e28c44d2914512b9243e48789c12c2626b2487c90f0f6226e2487c923091e004c0128777121e15c490395b502de0ed41d79029040a38e42aa89ae94371ce494c88bc921f26dc4b09145121e24e248fcf43123e27624f7c4930aba56aa0f5c1c303d5277e08097d893b3123c249852a929f05fc0e194129297123c24884e909d6026cadb494982861c0c4ef49218ff6473248fc0e70d591546247894b129225544a785510e1a125c8404907923e38e448f8a251246123c24889d9121a07144908a1b120e4c0c0a792f30fee5104038937c9243174c49889ef0ec65714b478920943756b43d889132f4a24b24ecc90d116e27642478571240e050c381892d13bf648c89949d9944a004c2478571004a481c392816f23921ec40ff8a20923f5a7c5128923091e004c01289d913be286c2b8920702de0ebc1da8e49253a40a42aa891f040226ba724ce492055286e3d8969f0c0617c439494f914362524724894f12aa15547664a1ba112195c50d9145143142268448a2d26065d4695b87f6a11345148448a18a9f353e44d0899d0e1a5874ba857bd83065ef2cadc48f002600942b8920731d31c940b749df8f6256d44ef53358ec2174c27a933493bf12442ae95a70f62586c50d89df2f4a2862b0dc65721131554b0d4ecd8e1a42224ecca2513b24724510c9c1253a2574101893093b31ecc2ff85f90d925a7c49198e909261574b4f85ff0bf21b24cad85c50382287432b859f124615544d287772d3e123c00984930042417c3c7878d240e28bc100927913b210ec0758a890a5e642c5108eccb2b71e1c3c28ad8b1d3080435e891f0aaa195c843541b8e1a283a983c14f159d289e3b1937e944b289c49185ff0bf2289426685552d3e1b3436090869dbf072ca0d4a25944a2472513c91d0cae289671c89f8944711dcc744a078efa474498349ef891e004c24980210f6614ac29486a901d526c67728edf064e3c2a4ccc7f52405243e101890e924726645038a27124665824a6c5a324764aa4a26492392462534cad89b113de123c8e691450fee288c450921f240e1c0c9c149b1944a26c45038a27234f1dc4caf4a25924625342d191a7144a2664cad85d132cb070c90092c0a34f281c3d88a26940f248c4a68a070fce469c4d8986732b626628d3d1a7144a65ac4f78a070fe62364491894d091e1ce42d187510e06481ccb24a07a34e289450391e732d226c4cb595c513dd65ae3b5995eb2d34444491894d140e05fc22d93e51331469ecb58a23234e23c44509968a34f65ac51185c90e1a469acb5c48f240e1c0c491894d133222f439c85a3253165a639c9430a3b31d6c22c91d8b2cf218492e596594464c0c4cc49238406248acb1d4310e1a236c8e89750b2c31ec4512595f83a25052a58d4b12e2965763669714b1a30a44c6852eda5da1fcaafbc1992bed656e2478143029e15c4511593b8b76165a749ce931d460b3475d59158d823442946c5a325195f0ebe181d8b217033c56950f38c4a181a305c60b09aa43cac2ac1f92d25609616d8e86aa2b166432b9854a94f195c8ca4f1daa2a3c72a17c6ff06f94dae47f9328a5df0a6ca1782a4924b1af4492484b88c21cfc42591c6a5bf195c9774c13a61a06a2608d23511b2479c9b54a89939a30443d892df15112c7e0a6990a95132c7c54481a7174e5cb41008c12a87313bc27884a322cd14e63f987f7110e487c29c8585295149368b49181013932ae25d85550d7a529c9154ca9829a172cadf4c95829a3192648c71d3229319639c98249823584c0d34ba58b464934960436188b20d824e6c9cd034d2a1e0a19866939b2734b098caa939b32a464889cd0f2a069c5438c1132762c7464a8441089608041a1834f1fd52c7694881d12e2a1dc46324a87950e2c740d3972d174942762e085289097212c84e4ca9834e2e94c938a87163a060c90f8bfb287232a284ec183213965663a1837307e12a1e1018a86a3c305fc8f0521bab62486a8dcc1c3243931966328ca1237210ca99ad33528e115f6aeb857d11f9655e2cd870d2e1d6556ade93d2a853070ca1459538b5e21f2ca8c1532581653e22b965ea8bb52cca2e594db15e0034c6e4c0d8cae30329f1c14d0b9e47fe0ee91ff30cd31862e58c60a15342a49f1442b885610ca74bc6fb1d2d652e8ff81a29cab3954720825b1c5565268ff8bfab28f1d041bd576d80625db2ca2cf9904d23e0a431c07910c5650e1348f3eaaa70f64aa94175808205d23f0c5d10fc16506010802503ae505226fc079029e137ab2fc5cb2cbd47be22491eea51b070c0bf928cb27f47fca26593d8386515ac9dccab08ee) (q (ReplayFast.packedGroup 6 0x205c4168127104e0d42416d183173e13ec9dd4827824e07e4102800314e6209c088881900d211fc5df87ab26a9209e0fc812714e6000c10288172c0a02c405e93bb14b520661fe84272c0a5a4cbb497090542088c0bb4817a4960d423e9c5970b8a01a4a7247c98b7245c23dec5171bf107ee2a481fb0a210d7609387ab03f60d72398c6250e610d7653987a50a221eac09381f906ba152234dc5eb0bda1b2a31cc5151bf5185600d8021022117862cc92528bbb049c1a781f90616626c0938351069e000c1858f2d054117660e195c28a87134c56145118b16150c2e244198b72152220bc8a1243e4bc2122ceb90a223aea0c6cab12061000e093834f0006063420c8439082e09122bbc557154114462888eb6884f005c00e8110848b1ecc09381f914e64a6412285c4831b07e4539847d084e06342c59226831b07e4093917306a20a5c14a8003084e42cc23e8479040a06341f985972e1204e4034839b217253942e2442783f211f40938a7306bb16e4122c50302220194034944480ff187c3974003824e0d441458295052e0d3c53981f9040a000c0df858f00ca539408880b1017602f4185861d238226ba001d1f5024e07e41a8828b069e58145398003016202ec05c80bd061618748e089af0b764a64ab898cc8007049c0fc8205035a47d41a8829522e629cc9be816b0006163494c923108fd000e0fc8127022201a48fa8205033e29cc2cb94510e6a0e0c088806900aa006c00c840b06a20a2c14a829704b20d3c16191730c9e581419c844701ee1ea43d9917b08fe1ddcb3e94df276a32441e292f30cc6181c38184270a921334af1866f03821adc2848577000620ba003c02f043255ac03f4003848a1764001835d000e208c158800100fe1f3c3e88817101a54d410c8f38800f1ef43e9953500fe00bc79c40038006001c03f95790561176641c87c10faa2094a6b807e848b17642f08e371c9624ac12285dd103220cc1af45e1a2be20641228e230c2a24aa2ecce651c7e38a430a869b048a1ef445f45778bb217842bb882f0c723994714869b2232086a31cc92b06be38dc41d87c90d3515de41788270bb20ac44538337105a228431c85770e99209e2f085d91046209c88b88350f92547c1af8f5c914f0004003807f0f9e1f44c6a880d114e547c7aec69b1eb920bec278335105a20bc45089010f3a31742cd874ca6fb0444034801b0032005c1a88297069e58140bb98cd21da51449be87a90f6642f4b3e847ea6fb429486d96e8a5e7006c00c85bf0a02181c30f8792a53316e42c5922714e547d609381f9040a0d44145834f14e611e423e818d23ea162c2dc92278f5615228fac7472b4e4c74a2880692d9a044405880bb061526be8fa86a1135e1524c5585c50f4a131400f922f08f947d62e2914d0ed61d9423e51c18cf2455a8d3c4cd27cd42ce8598478a2bf20cc453835f0bba1a6a213d8ab0c761714341915e884b109c212516b8e8645aa8a9c13902e1451e0e893f48ca7116c32950898e1a5c82840c3431239126e26a849aa03711d4a514f418b465132796c0bb30a9205601e88149d9b1674c894e818c2663ea72ac12f318939261d484088f8b18543e2449d8c36127270ac2e722a5325e1c4957e974b19e49054a3180e23852517c11d2d2915ae2ce856a945b1bdcc7049af892626ba4cec773133925e60cd8978944b3d0400445458b721512510c2f12b51287e17f94d881830304b7a47578b3e1d5a50ec6c530a1286e0c1963694335e6c8a349f58baa489a4f9c55f2c5d27c62d1945693df1dc4be848798b3621e24f6c5d32d6127ae2a996148e9f154c3a749e180a261f2424c189109127760b59712939f0754b1449afb12600224d2c5c9281126763a197ee92f30224bf6495d88b6557224ec03d09392556a1393aa927f0a14aa5467788c619da49ec143236d24b63b993b292470a3cc5a4915809a0eac11949138096149c27793e6922300d428a80d4921f3d841328f3a920f098472a4673a0360f1c81a45518ce61544c594673b28a3cea2a8c25b04be3f92137c229077d03fe05480ff23e90026137890f127e070c004855114262554339994f145919ce4aa85a3091e15c40a1992c8aa309bc49f8009091e15444a386730ae2481c0a18703120e58fc4ee4907924609bc49f89070bfe17e44a78809120a47f4cae8a168ce7251c507870d24e91546137890f127e0024491890703ca46c448889130aa219cc4d74913927a45144f045518c0617c439482052e2a245448f86b70aa2451450c95d3143d2446137893f2362174400481c3120e123c2b8920702861c0c0ee91c10fee228490f9383127a52c44ae400984de243c49f89070406247410195b5001224b4477870d236224448e08913222624c24a5c3652b420af248fc5ff0be2247a49fc985121e09bc4d0894b134a1ce49b0893f11fd252e1378907121e248ca5889790e7a114c49f880331cd24fe4d088a1243e50c44ce95b5174a24d2487c7b1124609bc49f85ff0bf21b2448786bd134a07940098025122a5a7c50e85550cae24c4101995b12ba05c4517814f1e59243e0f2894b121e245450e494b8e72116c64b8903236a04043cf493f84de079449185ff0bf21ec450b86c90d7a243c4fc89159c72252c102490f899a155432b969f210d241e13781e5120e248c24789eb121e) (ReplayFast.packedGroup 6 0xa3cc6745e18466368c01c8d7709ee36c43718dae846b13348954233807235dc2f080391aee08cc11a94d5075a369a11ac0390f2235da119c0391aee36d411982350f230a1c6d34235807235dc48a8da6846700e46bb8da7046636bc31182351b5108ce6b080391aee369c143911b1b5615943c88d2b005a156c2c5864f09aa13b46528827033e20bc69e8049143e08cc6d88383072605746d2482f8ab632942dc80c5105e14ac68c482f819e2f8a413c58b0f22193c2768d2b1b5613542dc855b31fe04b469e8dad0a56144c68c47919b4e00e46bb8791298e0e946d44791807235dc2f0c2ef1b51081e29693b0807300e42f08d608073081c6d38039052600fe09783508073369c10381bd0f2235344178db50072085c6d188a7007e04a418c8d8d050256323c8c82f1b6a1e4410380391b4e085c2c5805d117e209c0de8a73114e00fc41a94bd271529ce6d38207042e00e445f829306a1209e6d3820700ba011472a8826917f049408e88a786061cc4183483b808a609a417c827105e04bc103482f840e369c41d8dab114e36344138293105d209e3c88daf104e368a417c82f1a9a0c641a88da2905f081c022882f1b4d229e10380451b4e0a0403098c29077156c41d4791840e369c2ad950f1b561e442f08d611b5220346da883b8aca22da406c3a9101917862f08206905f06f4b294791840e1e442ad950f1b56085c6d38039040e20bc6b08d3d007a0b0c09781231b5a0c1c1818d4d0a261cc40548db501aa1edc4e5482f8ab615840dd978e8f2304a4103c2071a56368c2dc855b1b5a1b9c6d78791099a134c6d5862131fa12bc025852d2d9a190431d88a71b191e466d3802f04ce1e4440987d5105e01f46a680591b1a0a0cc8042079a5600bc01c8da7040e096414a827b0f2236bc6c6881300b21f546d684d70dc2631c6d882f91a79081e10383508f2300e41618e310432186430783831b6a20346d7434d8c7620ea103c12d1a7a00e469582c31b4e16e42c58dad040608040938d4d0a96081c1a68daf09de135c640810118010d363358409099a0e0cab798c8840f34ac2c5834c8073162c01c8259040e34ac1a6c26b04ba36bc6c6866b0c825f5c2754207807209643c8812f06a500e66d38207005e00e46958d6102ea36a2103c791069e1e440968d3d1b4e22fc1a68daf1b5204bc09384451b5a34ac6a6838309ae63240548057040d26be31084ea917f1e443bb8a89117e34f4096834f0f2122fe16b8db10f1e36a245ec5650a2e329a0bac55b0ac20e9c0dd81749023102c64b473187521cc2406c55f0ab601fa3c8cda70ab636a43c88db5075264c23c8cda3117a0b441698d3d1b621e4412c826904b6099c6d78d8d2a8e34aa3c8c80d07060e2c3c88d60901b203430c8da91b4e087c40588110fe232244d78777088a0e441d38da5117e35824d7c55b1c2e36ac4d78391074e36946b086f50aca1c624d7c55b1c2e36ac3c88d610aca1e3c66748bd9b4622f4544492b87f2095a45ec6191b52369c2ad870f117a24ac1c883a704d2096c1338da51ac236bc6c68d2b0dea00e4099955904420f1495a492b8c32369c2ad821b10161fc445e892b07223692495cda70ab622f41d38d610eee22fe6478c96917b1c3464548a7863636ca41dc55f0aba18749fd480d8ab600f401a8dab1c2e34f22efc6790d99081e10387cf0fa2203410f923f0bbe36d43da839d076a36940998d60906b00fc2c584e9014520ce3718db0905f015c03e48278dce36b240cc27d2a8d1e4602398cc8e631e4439845e18ab6158402085e08c6f1e2c31b48178b72156c9dd84b08fa710d41a747c98f561eca3adc03f0aba158405897a88bc306dc0b845d99fe63aac1678fb68b8f171c16882d5058e3d322e3c5c71d320b1475445c785920b4c747435d85a20b546c3400383f2049c1ae847f078a000c0fdc2c3069d000e0fc835d08fa102c2e3855b03f20d7423f847d024e29cc0018205102e0d3c1a881fb09f61ecc3b584390d524a1485e852929ca566cc3a41fb83f20d7423f8127040a0d441fe800314e6205cb029677036e433c1a781912c16156c23e86150672111c07b87b30ed6267484f8439217a1c84303850103f61f4c2e286b70e6a07042ec84872b86215c8f3879d14ed17662238ab70bb22f5c5ef855728b517662238ac10f3a240448188cb236a07acb5c8c448b8f07e41ae812714e6000c10285c70bb21eca2eec22f0775176623e847f084e581422380f70eee1dac544835108720ff440c90bd017602e405e82f32ae207ec0bb86b7157a299c52881eb10122414b788a9a8b8f07e41ae847f08fa049c10280030b8e1ddc3b5878d0f162a241a883fd103202c405d80b90bba443c21845c783f2049c5398003040a205c1ae84470f921c0c19c80f70bb2298c45b8a610b8e1d6c2f08a588eb71d6c44a88f10d261de22ecc5cf104e2b042ec8c5118ba121cba085e0904f173c4138ab7105e178445b482f912244440f58a6c904f22dc41396111179209e41381eb14e9209e2e785091002436456497990b32159a3e4c1f9024e58145398003040a205c1ae847f067203dc413834f06a2206405880bd2776111c41784471066176462b435d824e07e453987a90f920d72419ccdb19d611cc685482f9572497c568482d96c6342a413ca7303f2049cb028003040a))))) (q (q (q (ReplayFast.packedGroup 6 0x106c6ba8da11a963674054902310261f7c4888d988837191c36880151256094a20ac2c30d0a084c1c1855f0aba37346be8d93061a191c1a686070bca37ac1588627078237c44098de507a621b43058251050234ba1ccc235054e093c01c85db0732373420d8d9287330e0c20a83910752106c6d08d8f1aea0b4430c83990441106e32386b511660054bb344159b22106c20a45db846a0a9c1278039067208f42ed8d7b1b9a0b4420d84ed106a0efa2edc213018a16e42ad85db04b609841318d7d1b0a349c1d4834d2a1e362c1ae8d870a5e22f46c045db8706176c1c883a9063235246a78d5b05a208641ccc80b0fe2325c20594ca846b093c01c86850426179c1cc8393075a0e9431c87c11b7e37c46b38deb1b26098c2ed803304261a142f38deb0aba156c2b080bb194254bc116840b004e325c02a805d1072230443687d50c1601f411a8de48f8309d4aa947bb8fbe20e231cc399074a0e4c12780390b7a16ec216952f0f7618e46a947bb8d0a084c2af855d0c8e181c11794ca8733093c01c855f1b9a0b8c1cc8ca1082a354418c8d908c730c646c945e78abe157431d86230c0d10562c6858f0829176e18c8d5289ef35bc28b8d6a882b22cc1f884152995106e20d94ca89db0a742a889c2881b10d40d342b1af06088430c8e0c854f00d40198d5c849f093c1538391061e0c446c882b11b9d0a9e15383639bce1b946f643078a2618e217dcdd90a2a3752153cde7049e085417d834d0dce37aa127c2fb049e358c6df82c7006602ac15388130fbe156c2c583071b86035428485151b8e609cb888011008a0d3427742a7854e36f2183c2c7060e35e401983831b82186c110881310da0d8c6e583a91b790d8e4e585131b850c1e1d28dbc85fb37742b28dd085f7093c17e84ed07220bea158c55f0ac2104cb2642a787060e941d48d791b961864110424f86c6093c18a8d71054e0c3c6af42a786be2082127c24f06c6359c158821708160d541538339018a0efc18a8d71061e357c108830686c70c54158824f0bb6103420583550b1a163c18983631b9e35441f98e8286c70e0c2f38363075213dc1878da089ef0b1c1c1952910161fc409998eb078a0c3c27b45e7826600d4163826904b6366c6c88d931b2a352c4068da10c32088440587f131d60f1474145db82660ac401a824f081a0b1c1c185e71b9e37841d48df70c32088440587f131d60f1418985da8bcf04cc1588035049e102c16383830bce1eeca94831310261f043ea87df058e02ac105855b07b2554c1af8281269e348c00580550f8601f406a848d099a14242588d568f83456c6a847bb8c8e096413395532a9634b22f3c40b1bb60f6474183131ab10c1e32383070bcb157c2ae93fc860f0c1c3c684408bc709dcaa545e183f211f22edcd5503c637d227bcd951d06352a158c2b109ee08442af855d062a0c4c2ed8ddb1aa2191ca95822b04f2181c6eb86790dc637622edc3a504ea37bca958d5289ef0ac4127840d1af635fc1ec8315062636240f18d4884ab098c6c2424f849e0954158c2b10bc20e941b1c30f1b250ac61878d7484ab0b1c0558383042e00d4158813304aa3592127c2c701560e0c12783631aca35ec019813305610d8e12782c701560e0c12a803302660ac41898d4906be0c546c4435f8c8e5fd484842b18bb65dec1584255858e02ac1c18d671aba0ea401a8d730c320884405835f09ed093e1278d65074a359a127c21706aa0b1c05582a704160314019813306c620e43e08825062a0ac42f283110f8601541278255074a0f646f04255862a229c6ed424f84aa093c13a8dda86c704cc01982c70156082c1c18c9706c620dc2f385e30562208c3dd8a5f04ea088c1148dcd199a377252fc3c500aa093a460cd2d074a34ba12ac2110b7a16e42ae85610c8e078c12a80c32759229e105858d0b1e20e43e0882531e60ac4189866f0bca0c3c18887c300aa229c1f98d95227e352a45fc7ab08fd229e2af855d0422191c129860704560efc3128d8690430c4c6a3435f90421fc415883130bc60c3c1af8363078a04cc6a381e31abd20d62af855b0c3e1e343944833899a199a398c0c5092a16e4297855b0e6120be06284950b7214bc2ad8d37117a3492398c8bd1bb117861878d9089ef0c546b844ed862a376a17ec3151b910bee18a8dee846712640bac4cd0cd500e601c8d771b5213b40ba84f731a105d601c8d7709da010c6d482331b4616e42af855b0ac236bc17d8dab05fa34f42f08db51b4e05d41d2828d1ac259742b28db10a5e145c6418ccb04c60e246c68da507a60df22f0c55f0ab618b41d988c085fb178401c8d7709ee36a217dc0391aee36a431782fd05f613dca0142fd8ab600e46bb93b11b5216e429682fd268e13de1d28da689db36a41198da3007235dc27680391aee36a46d383a51a5608cc6d185b90ab6188c406828f0f2236d489391bf22aa5a240058d3d05fa36ac2978d611b62145c2b28c83199609841c48d8d1b4a0f4c52f44ed9b5e20bc6d784f7007235dc6d48da7074a34ac2c593471b5613b426a88350e625a146da88331ac120d66d58d3d0466368c2dc8db10a5e0b5465148339a5600e46bb8da91b4e0e949a38dab09aa08cc6d1855b0aca329419d8d0089ef08cc6d180391aee36a46d383a509ee20ca417c2fd1065209e09196528f23) (q (ReplayFast.packedGroup 6 0x10441ecc3550c161eb41ec8731864a0cac7d344158b521dc43b2843f0ede16ec61f844b0f461e944939055082a3e7a338c99910b118e60dc9178860f16a41d287710eca10fc2dd8927081206e431c8671180a112c3d283068ce318e40e2876d0eca113433888ef22f23212338c3070f5a0cfcae186378c6e3e1231cc7650ee231cc61f8457067e070c18395c31f0a1eb431bc3311fe918461f8860b924e0fda2f3d7c10d6116a62d487710eca112c1008ab28b5316a423b85c3033207f43a397ff074a1dc43b2843f0eda1dbc0ff85e7217259fc0128f1f029a05645b4820121da15c490998df098a521a2f3c7650ee210fc2d481ff08ee06643a383f107ee10242f2c27b2501178e1fe89268bb7216424345a98f4a1dc43b2843f0b5207fc202844b204916a60ff87650ee2335421f840508a2409227bc2751e31106e4268856882b0cc419383c79df663047e243a58eca1dc45e8835d17064a7457a8399840629821aec20114c10d361358f3c860f3e7c7f5825b04c609847b390511cde010c3c842fd8ac250d2153c6932b8251c212ac357202d093e18387bd1c0508661fd81be840f08641038254846b16342c79542840f081c12780390cfe0bac73e824f0072081c11a8219054e0c741908df4854f356418f8d54846b0bacabe4207840e086412780390426157c2ae858b0b1a0a9c33f823505fa0d342d482e30c9a43cc1e1434d8abe156c31b83c085fb378410c831f1bdd0ac62af855b05f908d610c824f0072081c15382b10f160f0c1e082e3046a19041a683171b3e1b7c6cc434d9bea0c6c6ca42e38abe158417142b18c3a16ec2af85610b1a0ac41e183c10f661ebc171c42107a20e02158c55f0ab61ca2153c21904ab095436c86e51c0d095670786df1c0508362059100840f0ac41038219049e00e42c5858d05c6083416182a7068908361718207041a086412780390672270c17382551b750b8e103821905c60d3470586e31c1d0d36171820704320ce436c8dba868b0b546f642e3840e086412780390b16163417d864d04ea0b8a17ec78b0e510b8e6e682b1849e00e417183a504aa376433f82bb086e3852153c62905f608dc456864c84ab081c10c9916840f08641278039018a16e412a82070a5e0ac417183b3074a376416a82a71ba2156c28b82fd194d0ac612a82191bda1b646f74255849e00e470a82fb0c8208643c78d93063637ba106c24f00720964106826104aa0ac417382328563083412d82191b121b7c6c14255841a096c10c82551b121b646c342a78db235c212ac20d04c609841048219049e00e406288c104aa359c6e68ded1bde0e4c1d686710c6a081c6df8df11bca1bd43088565091a228c43688b484ab0b8c1d295751bad08cea6d88c0841b08341198d9d04321b646cf42338466083412c824f007219fc1738629046e003415f8e15086e364a119c20d04b2156c6ba82d104d2099c6cd8d292a1e365c11985131b3108ce1c18d751abe00cc30d8221102621b4119420d84b2086412780390706156c12a8033041a0a9c15899010c8208d41ae834504ce0d34aac950f078a0e6445586d9102635646fe87df0152145c06a4399870637646fd83910752186c6e395571c210d361a68d38868b0964c808d890642352211ac2130abe157411a42b1868a08341cc82a704aa00cc12c821907060f1c1348dd707220ea46e282b11c1a04cc40587f131d60f14aa443c7873209646c48d7b07525524aad831f1afd0a9e10682a70c8235f41348dea87330e6413482671a690e66693826d1b090a9e10682590432093c01c954b04a20e6415383d90b520ee21ccc399063e36221ccc267063e34e2153cd7f04ce34c2106c2a70bc6093c01c82a705f609641cc820d1a5e34dc69d82e305aa446c4178d32841b0e641278039054e0bec12a825904da083417183a5223637746ec8dd105aa1cc2106c033018a37b46f88dcd1bd60e4cc8082071b7e354c6f2820d026602a402b848d0aca1ed443288b487330ecc1d68dcc869b0c8469142078b72156c10342fb8426157c2ae867f0c52181a153c641054e09b46eb83a51bd50a9e4608259049e00e42f58043046e15742b0821300c2009c05d82e31aa6096412780390bd6010c11b82e304320c846f742558432093c01c8213070615742b08d7104aa0bec3208d6d04da34940218061004e02ec15342fb8706093c01c8255043235c412c85e31a4a09b46b69901054f0c846a3425584b2084c2af855d0ab60a9c6ae82d104d2099c6b68d2532021904a878d471ad602a430d822110261f7c06a84f7046b19fc9614219849e00e410c82351a8e16e42c583191abe152c9974235843235941af8d5f062e08d410c824f00720ce465080c52a5e10d41868d6908420f043d5878b0f65086611a82a7049e00e41098339018a0e0c17d8ca12a5e0b0c21a830d069a0e646c98d7d04aa086440587f1194254bc21a8d93194254bc21a8383078e0c5c6f043c7aa5e102c21081f91b7e20dc1e288be84ab096c12a43998c8e0d7c2f283c285f708d4153839905f610541e383191a910f1e161838304b6086440587f10632354c21a83910752353c6ad813331d60f141e391491aa9105618c8d5085f70e641618235054e093c01c8339018a0e0c20a82eb086a106c6bd8d511bb202a445588130fbe0bec06a441b8752) (ReplayFast.packedGroup 6 0xe940a1967f0fd207747a087fd195e23dc89994710e0632fca05974b032a181c305c64907ed0f661ec818c89ef083c317912b2656181a20ac35704aa1744113876d0eca1dc43ac8cb30e1e1df447a88f10ff6464c44c88a1254633bc20a8c370ee21db43b29179028607fc9c18b3e882b17440e1909322f1095612a8357044e1dc45e38bad15d610545dd91d71151105611383570ee22f1c5d684150f4a1c3c12a8aeb0eda1d948d483fd171a5bf446d91d1134a18e45ed44158f4a1e841138bad06ae1c3c3b88bc704aa2bac3b2843f0eda0decb3f91790c161cb45ed89a511e222840c896fd171a0ff4b848aa504ee0fd21ecc1b91e3109561138bad033e089c3b687650ee210fc5e385a309ee45e40a1967f04aa0f645bc81cb2f91095612a8bba87b31dc43b6876522f259fc23b83d9082913de0cf81730c16117e0a98bda87b311dc0cc8747044e26143b28771087e1db48bc90ed0f4613da1abc3570eca089c5ee43578c2207fc3088765044e0f643ef8771087e1db42dd87a10f4a0d5c0c8845f2cfe46a42f1c5e307ed1f7e3b28c4a8f7b188430f92068c231ef41ec8611029a089c3b2877119e2312c2d187c188c664f23dec6110f460f64113876d0eca1dc42dd843f19e2284c0e287bd0e8e11dc0cc85970b4649e468991792cfe13dc20a47bd8eca1dc4678876d06f6338412ac40504a91846113876516a9117e8bc8d1302b2182a1abccf106f633841ab845f2039182e396860a89bb5ebcb0f921101ce1372305c43f1c123caa1ecc765198a089e11383d90eca2a64100822707b21d9454c87711976308c101929d165d1796b08877e87b3182c1ec8771044e1d9421f86110ba21dc42f287a30eb212140ff885908f2474482a877f0dae413a305c3d90ee2089c3b2843f080a182c2f2c44b08a232b22d4d14f2e4a305a1ecc3d908ee1dc43b2843f0eda08042d485e52cfe45e4396918520ad17960cc84770e8e1d943b8843f082a0fc42f283f68b530f6410082270ee2112c54643d9844e0f642d48b73253a1c5e5728611840629422d4c3d90ba216a41e282270eb218443fa925523a217a4bc4877d0e2e067c90194330f5b04cc01987e531d51c5e2e891d12f121c5cc5c8c208e2f17448e89789253a62e459646118b525d821ecc5a90ee2089c3ac8bab182e070c1ec8801260a2c8c1018a8c8b531dc4113830687b317443fa91d103ba1df40a187030e1a484c65c430788ae112c60b42278eca1dc421f8307044e121442c91d10e1e1dec42d88a10f461e9438785790daa41521a6c34d1f450f1e387927111ea23c48c988a12705089e1ec861103320f1c2d48747088e1d943b8843f0eda170c2df85bb04021e8c44795f709ee45e438b822689ef1d1cbff876d0ee259fc0b983f707e2192c14192192f962b62113c77107b218440cc84470b8607f41e38765087e0c1c3d187472bee16fc2dd888f04025ffc3b691790e5a13dc85c98df098a4864113870f1fed089e1a78227157a0a542458ad910b21a348e8870f0ef513de1fb84f707e11c5e396918520e21b7c83246118eca1dc421f876d0f46184439597492942187c56c46118b521e8c1e383070eca1dc4102843f0e1e40c483290710c221b7c7fb461184f6049c7d4832d1e090f1e2d483070eca1dc41e385630e2e10fc204872d206110562dd81990c210f1e3b68771078e1eb4b3f85a907b21d1c22387650ee21db43b78173087e10241f8819502de502c020870308291eb62d487650ee210fc2048f1a8c231d1c30843c7828616a418387650ee210fc3b6840922f21cb41e345a987b21d1c22383070eca1dc421f876d0b52115c38791790e5a3cac81883fd0f5a07fc2258c3c8f5b0564ba181ff16dd16a60c8967f03720fc220ace6720624634395962d0c3e18948138f5f205640b426a826b117220521ecc44b08a21dc422b8c270ee21d9421f83d90eda1d9439586250c3e1e8c56c43d98ee21d9421f830703fe10141e3c70f20610e962e887590fea474449e81dc860f1e943b887650b521db41d283d908020c1c61f81c311de100c67d863916910c1e3b887650b521db421f83a507b20c1c1bd91ef080a30cc477863919cd0c1e1d281c50b520f6418383fd0ee21d9421f83a508020f1c586814d0f46413c242905510b61b6ca2043c78ee21d94200876f243a1e8c827857b20aa0f1c36d92dc880705344f843d98ee21d942d4843f07b20e92200c457089630fa1e3d055062a0c841e343d98ede1dc41ec87bd0f4640ba1ecc7650ee216fc20081c308ae570c20a83d888031d943b88759187e07142258402860f16a41d287710eca10fc3ac8307080230fc60281c508960cfc201d0250f5a40bc7ef844b204a1204001885708063bca200c1c30801182e3d2902488031004226876f0ee2182c81287ad205e1ef618a83211f7a6304779460b880210562268759204a570c24087ad10ae40bc201c84d06561042200c7650ee216fc6398457067e570c1ecd02501ee04043d6854d19f10c1e1d287710eca0c1c19c841508060f645a48457100e51ca1ecc40308021d1c1d2841503860c1c19c87710eca10fc3ac85bb089a570c2408857222221348e790ab082205ec1ec44038ee21d9420182031565100e20181910e8e0e9420a81c3060e0ce43b88765087e1d642dd844d2b86120442b884d2156))) (q (ReplayFast.packedGroup 6 0x5674b5a944f1b320b640d3843506965684b248ff285b3070c067978d1b521fe4400882928e64d9c19482d89b3308a419c833d054a069cb1e843501c60c325a3d6b7270e253a29fcd152e2a1adc2e88b530b46283c5058c5303861eec1b28b471b8e31ec32c8d990a7e34326cccc7b2e2a1d1c2398771141e282c27d94830d8e094c1fb858f0b264a14861916501ee611c6cc90b68a7f070c2d18101129e200440188050fea228444688cb03be1d5437580c50b061a3429f4dc786ca5c54239877123ca0fe411a8593032a066c1f682491b2213ecace90c3250a5ad4a278127023e611c114852d1b835b341524d91a65e1b3452f84fd0cf236425a3c36508e6283c1a0833d18f6069cb3583f9044610d40739763077236acc7147ad968e22dc3d68dc1040237145b4929d18b53716a388dc3b2ce23da6e0cd1328e223ac88888b718a64fb45a947ad8f5a2d1e5a388b7040233bc6d692a718791eb63d68d1316d24a746c28c5a8f5b1eb445b8c53078a17440e2844b0fca0d0c3b0820124ba47dcbcf974f1616215c42c884d0fea17a420891cd1b3704ccc7582ad0296366a629c20118911eb63d687bb089a4a74b0b8b2c8f772d4c9468cc28f5b17443b081c5078a0e0c23187e50f5a2d4c62993ed11ce04cc400814b0fea49548e881df082244cc15687ba8f5b118c94e87ad24b936f6280868a9b771d0c1f84db58cb244ba6d9d4b50609369e3fa8da6819b03341bc4db18016628a6d7c8fd1202227c44696ae93db23ac36089ec9b5b070c0e28c3c9b5716fc2e0842c9b5347443fa978d0b6a51a26d3c1c52f193696a3896d511d5368e0e193489b431b6c7f84d9f8aaa61e23d6c8570f5a21626cec5bf0a55366ec9288388f5b21343fa91d10f59366603c8d008e6704043994c838872320a6cbc34b2e3936561b2877127f1364e1fc933e9b234594072852c95f7037c57d4d8f84464d026c6d90f11c9362e22883c89a0f11bcc864c538396118ca3f93ec96bf2d7c6c28c5297d311d43b881d10b2616442c59955251d2d7e6838d8916be5cb45f44d89840622da6c3c657252d1eb60e285e90ba244cc8e6943325921eb26c2c201116d360e8338f6d05ae3b0a6c0c25f1c8135ee1868d7b06052ac65588e6a9af75f2cb2c43eb818210921f4c3e907d642a24dcd12d137135e69eb87bd117d35de06085c48afb289c27a857c9aeb5284be588be9ae71b04ae94d7180d2162c2e285112aa9087610e849c896f008c00884b686fb0df478c4d6fa8c20c0c4e1445f842a083c78c4415882a117c5754d6d9d1a3c9c1678f148a2b14541224d63a90613ec6b14d6b9dee3f941898fc0924f249c7e18e9305963d8a6b4cff7058a3f426b2c55b291660ca6afcd5f1ed51bde37b874a9ac7002c00a80f29ac31dac2184d5f9f920b147f74d5d8922124c2a480089ab70a3cac34d599fbe3ad416a902c9aaf0dac8ac4d558ed662c26a8c0b5057d353e24a96209a9b50fc11b4d4b8ed60db438e98ed0e0135262d197f29a8f3df41628f849a7b0074a054d3b8022008c0b896249a73070c0bf994930f534de00f95889a6b3fdc76482c71fa117662ec8d351a6e0b1c7624d379f9a34d616a82c91d4934ce7a283271e6d34b62ad85c49a5738bc1308f3e86eb18143a1802706ea1c02694c159254643449dc4d27a1a64a8a50dc45d2031171e2e38a1a8553071439c876305521194c15927c9a4b4d1ca2e92069a4704fc0eb4d198cf2432250dca1b1a320b5ca0e4d199d220b3475048d3801e04fc4694cfb803a003c0754cf9836e3356020816e999f4ccc15f4ccd83965eac9d54ccb8c5a500a65cc58f0b1a0fc2656c0bf31b9329e0a685a32f8532962f590d499470eb4a6a4c8f8c461992494c6310c3224a2639d33f2e2a0d943238c7299171db437b87ae99131924aa54c858bee4572641c76b30d132062e081d321b614ba639c25104a61d1cb374c57831e61c2600c36d0e012b0e354853095633f941338f608837112491c841b090918ce02c863306f12a962d2924e9543050c4604a738ba24804a544a5f8ee210ca50dc5c71eae3ee41658eae9397114495749afa43e286c0a18f40934b491c3aa499982e6454c1dd42bb857a501c15d81d50b8924ae7c3892b08ba11a461b492bb07630a2493ce93059e0b5c7a3408f87fe023a488d293253523062e893c8917f481c99e9212917b513490f992691734c0c3fa88b590b24822459d773035122b623a9146822b02ec08a48ab88b2115c62848a98c520bcc74382f32256446c14584ee914f183c1358e30911f0b2c6be486d8bd655a21b7c36f0e01214e1ed85968ccf188c1458666906f188c1458664906b1c9c909482f8b7e54423ddc0d50f7663aa412c1c50ba25ce48994823a53643c2410c9af0cd5205690f8f409027002c9c4480d81ce14b2403c1c529851fc6b0e91328fcb619442988ea8c73311499a8c46869b0d34721461184920fd220ac159029a2d4a1abd7cb0d5509560069114844f1d943b8843f04aa0d5c20a82270c2218e43efc203151d18e63d285d10eda1d940ff870f24e6224c47a87fb239a050c8bc872d1892118c82b46118c2209541ab8415044e1db43b285d124e6224c47a87fb251247345a9814322f118463d287a104aa0d5c20a81c50ba2089c3b6876f0eca1dc42dd8b2513ae274c9328cc322f2) (q (ReplayFast.packedGroup 6 0x657c73e8193004e4a3c03490ed29ba3a4e393974a9d230e7c9094dad8e0636b2747c36b26a139961d38e649d071ef43314e7d82da617a737c55b093e600c967908f010d39ae94d983f259d39961d492129c9b2bec0984e4b82c657b2721c7f523a20774643877a910b174406788852f19176e22698b90bb539066b890ec9c7f4444c5b4e37a50a131c8b24e2f8ee2388c239855b1c52066c6c88c7308aa12ac95d4d9186ca5c5423983f9267e09246c84e2986ca11cc3a391e5162a0fda711c55b09f64a14a4181d315f65ec48b24cef8d2617443768cef118d384622b8e0f868617442f284870b6a21643fa91d103ba321cb034c318ed628ac6184e0d8e926112701c5cf019e0cecbcf4dfd8322178e2f183f09bf710ec84f97e69bf340bc7de832b1de5106e0a6841a9bef1a4c44091d10a324e9cb034df58336091c1f94de78eea10ac3034ddda426502ca4e813507e5376e9de90c09bb346c459e4dd782d2617a6ead165004e0acc52f4dd18d825d6a2d8c6e926c6231c2d891e29b9f156c9264dcbb23a49726e4c355250d371ec6f90a69b5f1314861441b88925fec20d44cf8eea133a6d6c1c13001366e2ad8d99af9645326c2c05109e133be3fa888123a233ba690cda910b25daa677d6070e061a4c677877e9a37152c00446738ce63e6a677d73b255a12548904949a53625249084ce7a422502c2a390a6849b452c356408583220d941fd84352bde088c047824d2ae247cc8b28085048e0a6c1f980030b2257aa669c0f70a9d19d627d92850d5214b42c580e901c219d42a5494b87f2252a666c3f92de52cb659683ba99730d948f983ed19720ad43249540849b0ad41598607004e1d2412645dd8e46177264bc2b50609319e22d921a98bb14340ef4b39886a2ce262dc23f1f29314e39f8e4c987b2c541f94c31a656427a610c08b25dd303e21d959e980712e426d4b6b941a14c429684a126e92da627d951d04a6131432393549673088cad08b2d98ce0ee258ac5970c92644246fc5cb11bd2c2e98693a091bf237c9ae856a9457066c4e391652ef928a685184ad0a5117a63fa92550bd128363539530811f059c0474a0b8fea282642c925c936f11dc4db47338aaa1cca4f6c62709e126de0cc8d95252126d62e58bfb23863b321c8c39107ed26ce3a384772b49269631d94ab103518de31b8eea929b11d40e884328fcb17dc3f248d1a7d2045a2f4d1d10bd119c633892088f8b44643e2433781ee0cda467c0ff275d22f693b877a9147053c2ce8845a89a487c42d92428fd7491457f47e58bfa1b323eac59d029e22f23ddc7eb289917961a186930bc91c6634986ea8ceb043c01345e98bd219d48e643c78ba205341e346b989ea154c2e786bf0baa071497587631b5d18ce0e1844d2f3d0d6e083806e855f27b4a3840fb9b120abc07d835b0f62584c5b5435b9b0a0abc1ad80fa8afb5dac96c978c86b71ec4b0988ce86b3193c1fc971c866b07cc2e242d98d9e418a157c0fb116e1ec468a873916a608046d18c48855b1f9c3f491e70fea4ab49bf42438ec617542be40fb86b20b6407d8b392362361458540fb86b20b641218ce704821cf40c18a2b1452168c224923b129a069442b885b0296051441588431142487c1e683c9262648d4ae48b9b00b20d6c68d864f0ca21954038871923a6234469088a50f6a0abc35c80fb06860cd2121c35905b222dc121840b055a090639e81830b4649141a1845110ae216c4d296fb1086487c32c8657079a0f247a08b9b0482325c0a58632855b0d0c245885722225cbc1008c3084871eec10091b10e7a060c2e885a31b5a30f449589b3136a29cc3b0923b04860d0c42296fb0296051442b877f134a0d6c3858843109a1a3c32883cd0822228c12082ad0f851eee2e88cd3038a1d8422587e5068649748fb979f2e9e215c42c884d0fea47442f48411240651c46cd43599b0a0b641ac840b19be1cf45a981830b4631240e18469262a211ca2b88030296228490f9221246a4cc45cd83cd0792090464b863390721f5403e4537904219921acc35916a511762e9873d0cae155491a84bb11b25ef4443853686b3361431942438e7a07143b0818308ba21141ad83590ba223ac47a88f1108621343fd88a1079a10440ee93310482090c15782ad0296615a319cd1319de1d8466f873d030617445068a09189260dcabb88e72cce3334401814b028a1c2c38282af055a228490f92212b922e6c31983cc85b35ddc16c88b68f5b35c42cb42d985b21eb43dd8b6b0402233eb968c5c8ff3611c8b247bb84021eec5b4972d18b51eee10097150d6e174446787bb16be1a4c1a1848b10b221743fa91d11b52232cb03877f181e1bac38191df255a10d432c81432892300a3ddc201119e2c2c1a1848b10b2217446587bb1842477c0a688c08f7708044db97150d6e1eec60187f90cb2541c07386eb0b824ba2467c8cf2e5a5d1459648cf8386233cb968b150686115cc0392a4919f47940bd97e4905310d4c4547f99806303c32c86950dd51eee23983f92f36371a16cc7ad05b222da29fc1e504090b6668a8d130a7e314c6898b530f762d7c5a38d0d06ca344c34997150d6e11cc5078a0b0ff231ec32c83410dd60b6446288cf1192069c8889193114210d49b392f11b5603dc85f8d008ff35c5436283650d2647941fc8593032a) (ReplayFast.packedGroup 6 0x32ec67a8c3f029a173c0e191fe843b08140cb821d1b960e94b9685d10b4630ec61386930e7a6484a3e87f711e230ba1d2c2eb2e5a1d1c61d8bfd0d2634841a18e0f07f23024223834b1fce5f2cb1542eb8cb22e1c3f5885a843b372c1e3972d182d00f60cb803d040208745238dcb147908760cb803d0402087455982eb2412216cc9087eb154e195c32c8477159229fc94d921107f2112c75242eb9566168c1138a990836208c3a3847703324e3c876834319ce4b9c22587032e3508760cb803d04020bac10e85771b962ab2175c3c71b962a3201ec19705d600f45868b49089a5ca4b8191b910b61c0c2c388a1242248d45ad403d840a065c1d285db12520e0c2848563253a313c94d849f2422050c1db8455076a30747af90270c36127401e948e92535cb461f45db8cae1fac18343a5874a176c94e8c4f1846127c0a68c1d180a0264278886b8c9e1fac42d925c8bb732ec61f814d13e10e9632b87eb10b6100424242eb832e0bac4358205074a24a44a485db160924a65808b410386127c9c6984316890e9632b859f1b9617442ad8b0103860d0c9c697e508ae121c5a2858710b2216c3fa83a511424a146d6874c90d708742bb886a843b14242b1929b093e48440a183b708aa1c0c1da8c1d1182409c7af88592ed60872435d72d1b9630e22bbc5d10cae15dc3f5885b0fee23c424586e50efe30ac3bd47eb914216a6a208c870af115deb98830790b64822175c5d10ab6089c21f82eb0fd616a432b8307080a40a4815855527ae15dc909994d2509176e1a185da860f0f1417587eb0b52167c32b82270ba2156c18385550aee4a140e0886b303a2bf2435c70f0fe25d145804307860e5cf23f5d29b1292050c5918b010ce7070c60a45a996822c144358b268aef2c245958b45089a47da183c43f2052102412c87eb1682113458242eb887e0f1c17584050b5211e481242eb878e19cc2bb856f0cae168c21f82270ab60f143f5855505d64a140e083070686121c96e88593172305a3f5c65720525cc482f840910b61ef4147828305324f5cbb586631ed63e84739892920c919ce1e3929b242225240a18703182e619c46087e88aef32d494e8c1a85d732dc94e8c1e832f1ecc2ad87710fd608140e885c509e6065c4db82eb17d2366c2bb86731276291a339c93b1352290a2bbcaa715460d0c2e88d210d26122c5418859086a37dc8168ff30aee101c14a829309dd0bae23a81d10ee2156c75092851b8d065e3f5820508ea07443b8840b0ab60bac6cd87ad080a527c41181970ce629cc1208a4694e729cc1e38693148529ce3498a928f5b07443b892912b7a5c52175c20508ea1dc40e895830ab61714caf928509fa1eb4a4f88ad129a371c22282e905d6502c96886cd242a6134906482394762a2c1e38aa68f5b1dc40e8855b25221d1c0cc87ac8fd708044118b35040229cc3f58b35927646c458647eb923e0f143b891b1127624dc7118b090fd6216442d8b29181a2c12539d1b112762c1c4d4c4511c1d24eec909926904708044118a73127626a45398201185a2bfc7088b34985b5cb42e88c2d0d260d0c245885919631fd48e89607185f1dfc615c70325fe4ab259bd7cb2a2524ee3b8891f127626a66e88c32927726a457f893b0386388c9c68b3693535cb44d48e23068630bc245885910b62ca46158c0da53648440a1870311812ca62aa973096435dac5444a738402156c714817b2fca156c5908e290336164c0bd8473163e1dc41b287472f0a5c5435b8a7318aa2c341a185a309164aac42d885d0286228490f88cb2426467cb5c870300e2313cb11857894e71adc5398939160e0d0c677855316124fa4ace9293106929ce3b88b29028629cc0e094151d6e56749494b298ee215c49098835091e1c0c9f48eb703aa459408d91812916129c09883390916216442d91d111421dec2bc90f906961a546064b2188e62c7c48f8e2e963f5e6c73297e89047208c0e18b1f16522c846728b3b27c632c2594c1c30e8e2ca4b96845706864e349528b6502f615ecb1a988525b92ca6b9697451c222ca260ac70f0ba2077446087fd10b2236c47b973e963f208c60a8b1f1ba35e74bf24b1fa95e15d43b88e2303862c7c0a189f1271a2d924f8c1c308ae27c260acc1516435cb45904c158ba252bc2ba87711c46070c58f814303ba1fdc90f98672e8a4e345954b1fae2a1dc471197372425208e100855b1046305462a8b0d184630cc2e785a3029a5c543a3834309162c7c973885910b601c40bd85870fea2284a20859703ba48d432786450382313c8e9934c983b1964c0b8b86982b080460a8201183a2bf4583960900b623da60ed7150d6e1d1c1e38c1d0686122c67788590aae154c8e88c1b183e581cb1a8703032a502a411c823161a308c2d1834309164b9c42d858711424e0491a87032422313a411d4af0aea1dc47118822982b30541e38afe9047374457e870f0686122c42c885b118222840a188230af137462e883c7183e0d0c2458dd110b24a6c90887f523a2050c9af4dd1a1de306c2aa9731119237421e3c70f078e05342da88c114e6236c9c04f058312488c8504ef78e4e12949034eb9b27e480a75bc55b0b8a0304219839d085d3aa63b5855b0e4a10dcbf38831240d0e761cd839d24253a961da90249d43156c0e887710b8a13f427f84752b06)))) (q (q (ReplayFast.packedGroup 6 0xf4201886b04821ec41db85390192584c066417d8e720ab2066c14d0b462d8c2e799650b9e0bac0a685a31882301c901927b01321fcc3fb87f50b0a221c3f588590c9e122c8e986e70dba4d0c62c40c9ac26100c1db814d0b4600f412087b118d621accad855b060e2d8c450921f0fd664849c192c1034252a432786510caa30d43818709137a26ec4df807102f605f40c0899d23a64cac62c86070aa6146c33780c9019914e6b0983b7029a168c01e82410f620c1c90f92c114ed0ede01e82410f6221ac29c8ac30b9e176c1db91c91601176e587841b169514e6b09803d0ed6100c43582410f62656c3bb8b0f16c6070c6ec857d151210e44ac8457271a4a94b9a8b6702f61c0cb1a967d0f250906b098240855b13d435e8553055a52a42c29343272e5fe44444241848222ac2018201007a14e43d885cf029a168c55a81c5240649ec98887f30fee1fd42c28071110e1fac42c864f0916474c37386dd26862b5a29cc86b007a1ec45b142419156100c01e886b32b6584c2ad803d0ed607442e284f30f6205341008c6b0eee2d8c49782411552066499584712522267407b86070d1214042178ad70872154c29c8a8932160762120c40b0481100eb0985db0806290401e87b11645100eb09803d0f62176c2018a40951b168c90f87eb2582195c62845db8402290454696130bb62b2a546c7b100792906b09803d0f6222ac4358b0f16c62d742ab980e9157080445549a7911a4d0a455c03d0f62584c524486b807a656c2ad886b18d64a6c908849f259e095440998350e361e2c294948b004e13f409a8b1e90d700f452087b132b62a344558b1d152a2c8c8e4886b182e43bc4d3876b0fd6388c4e08c1e96475cb46124a9594ce21ac54d48ab951a00f452087b1152a32544558739029a168c01e87770cae48d43f588e111c6216c3fb88ff21ea464cbb5848b03b24ab4a548a89018a1e5c2c286a90dbe324c26c4a95951a00f452087b10807176c62881c31156100a546ca4115192a46b098b30951b00f43d88a8d15222d741db8b049523584c01e87b10cae167ccad8777161e25640e18a9116ce6044544834725ba22d43b58e229523070c9c64a8d946a0edc5244a41807a1ec401e82011482156c5918a911536195c8e487eb151a27040e8876b250a2a52591c2011646584c5654b23807a0804520814d0cae51041834a4194822c8c593c7b114912c8e39c8c10963f181c260945109d12c7660d886b19912c2627d8e0d27092b463a486491bb92b0e5b191c91685121624290fb21352abe56991c9155d27ce30189f2955b3574a4945dd88761772551c4371a952a760738ac28937183424d494d8ee22532453c02f114d1dce3b98c00856318941584a9387425912545c5cb1d992a0e0188e808b674a742d94a7388e22c72438c3ff10e129c62e49956913b168c44e4a6f82a656fa428c44910a1290e4789470885710ac15d4a1da2ce13ba505c6fb22f122168479764876b4a6c1da92108d331a644424a0984920fb2123c36507f20fb4124824722ca133a4f8c749273126a60e8855b06ca06642388b1f0c1624a63b997ac916b2d2c2268b0e90d7168c0e1936908b61c0c97f94569047066472092908ce7156ca4e940b125a5d2c0e981950c1518ce7c9902f06623bca305cde70e92182a2a0c1d509fe48ba10cc19104310ede22d8c65090a46e40a1885b0af6484c4509830843b3634989403d8f6600f41db821d03fe080c53a91b1154d087601e821d076e07fc1018ab314ea1134b949703083646e442d87030b9e161c450920715a248d424f8ac8876f372c1db44db8cae167c26d43b7876e00f40ff82030a8229ac8d88a9c8a8300f42a0816b0ae212541db81ff0406156cad383fb13ba12e427c807114d62ab432b859f0686115c26d92f5090d15061db803d03fe080c2a04577a11e14aa2a0ca6b2e8a2a321dbc03d043a07fc10183b70aee383c55191b114e10ede01e821d03fe080c1db816b253617442a0857788a2115c53443b7807a08740ff8203076e4a6c24f9211028606dc38184f1118212a63279928876f375c3b885d12b6a156c1db81430ae2484c8bc84a92d5a4b44b2a87410a82111c64586cd143a38dc8b2818f0b2d15069098703090a216442d91d1114246dc9c085790b6a4874ac543b78ba20edc39e91b114ce29bc3878c150cae167c2da8a06876f29a43398a8a874b195c2cf85552ba108763b881ff040656d42ad98bd2e2a11cc3a395a703221914bff8dfd06e645e40b481b907ea01b48b285c50d0615020cbc7bd2d3900f63d9803d032e08741db82011486291c51e83a514110ede0cb821d007a156c10283b716c22c345a485cf03864bf422691b1162e2cec3a38343271a380c92e863324c2570c5b289cd10b203140bd80f7263a0d2c3fa81312406050cc83441bae525c0c42c87030fea484c0a19202876f087401e8dcb032e2d0c7088b00843b00f40cb821d04020bac20d8ad1156629fc2e783b7153215dc24e8aa68aef1d1c23b819907f20fc4225839d20490ede1db8ab28837065c01e821d0402372c55788b5074b1a4c2e88cb0843b065c102821d074a24a40e2929d05d63154602857d0bb627346278099083630cc24ed92110b648ea20dc2eb253a3014111834b07f221ac15243a5874a4a7462a8c230b9e0ede5059288874b) (q (ReplayFast.packedGroup 6 0x1bc437584470aa61adc6d593cd18b11f3e39e93a103061f344da930911ca1254603886b2b911c26064803d01f6053c07c877715125dac60e885910b6301c86c94410132353c545465588361c0c0a780f90eee195c43c92b716c6216c6418b20860f0804064c0f90f620c1c064803d01f62ad445c8a488837172c20d40c9868603e406487b100b62a6c8f68a768a7310b46b883d70b2d0d663d8847e819303e429c80c8860f07fc53b41a18e7a5bea064c0c90b3603e418381a1029e21141ac41a188a20682200c7b116610c1e07c80c9164e2c2c1ac421d8aca3fb20d0c7b1167903e6bbb80f9040608740d0830708ae070c07c80c90b96016c54c8ab306864bf492e98a524c229fc42c885b154e05ec2c285870fea228443b920302865c24c308071108e2b22183c70901f303240d0821d08021f540e185cb0caa115c18387472cbe2d244a989510686497497e938d24c2570c42c885b162e2d940bd85850b0e06140c380f701f21fd445088772406055c3da87cf00f6211c5ad8099219a34c498e48478b36195c64d84da860f0c1c20047d5948e646c55944018faa08740d080c904022c3461f930308025e5a3eac21d0342032452388b91565087610e8203034208743ea88a3038603242e5859b00b62a648898457154e1cf48508f05108e2004888835514fe436442b83ff2baa2ce454448a384062b723eac21d0e1306840ff820314e9087610e81c30342032402d83070caa653c2cd8b2f08ae0d0c93092dd02f619648f28b168cab653c5b643078386068406484572f3a07a44019111243e215c183924516750c1e2cd814f258108763d981a10192166c02d821d060e08045868c23029e0d0c9558c1d02f647946024307953226dc53a421d8342032410e83070caa080461946558faa0322183c20116190876523834311462a9a0d0c1a10192115c0e1870d2e69068618382030192087418381ff14d6370c0d04307819208748a2865504020c1c5804655a28a28f4183cdc32f1508763d980c9228a172c02d821d0caa07fc88983068cab5c5435b870d0b361c241008afd068619545839607112e23d447888f3160a226445088cb0ace5bf438c849515f221ae32794588cab08041a18365126e24e423987470ee2195457c83f923ca391c11a933f250e06546c88afb250a0924ace90c32d6a4c943fc944f024e08a46e04709947226dc51a421da28a1c2410191450e1207fc386859b043a29a2384c70d0b361c24100821d15fd1c2610e8a3a8ce313fc9dd4391872226ca049d3ff012650e220dc14f0835195692396fc8bb71a34992457d8e7a0baa20dd1c50b0e4a0a175d2470ea1016e01e80fb2546016c44d41a194d65e2c53a40c981f600f6b09803d0f6203241758203034215f455a841b2e06173c3819211155d15f606482eb040606845658ab5089a5ca48dc885b0b0e529229cc1ff0f6229da28dc1910ab638344ce876b1bae4a1427d90a322ca14a429698752b36320ca624403868646aa156c48f1e861e2c90342418d7a1bbc462888723ce32aa0d0d613019209040c8803d133a1ec40d087770ab60ab40e18203125e24c42018b630afa2a2421c851b15964cac84f97872179146e01e87770192068412082ad03861ec42018b630afa2a2421c82030aae5cc4814885b07fa2e1c5404403807a09043d880c903420ab41018931125e070c725876b1cde606c56542ad8f620ab2120c2410ca600f40648241040646c41acc7b115510c1e1018a6685d700f43d880c903420ab61018a76848300f406481a104061ec4b098a76834307fc064d6130191033697d8dfa819303342d1803d019249a40a18777060e1ec40d08b630b9e081412081c51d724a7490182eb262215f461a87f7180e01c454487eb06960d62120c03d019a0ab418380c90f62168c9348143048231020d0c03d01920c1c3d880cd24d2050c392877724222a3442d976b151210ec35481a104090c1e100803d01921ec41838b630b9e0ab493481430ce22ad21dbc7eb0fed0c1e01e80c90f6203342d1926902861c943bb921104020c1c54483472ed64aac42d8587114248d45654307807a03243d887252422080418381991d26656c2ad843b0d525f9c2e187670ed224bc56586071612195ca288ad70d9e1b04834430795520ab4066849d15690ab6064803d24d205b439292070eee156c9da87b1060e2d8c9f382ad151223ec2be81c122950ab61db80c9007a49a40b68725276a481c18393e7055a1ec421b80cd0b46050ccad855b080632441b28c31048226f2201d72d18690ede49d80cc860f0ab401e80c90f62033493481430e4a1ddc9088c83151a2a2442d976a855b00f406487b1019a47b4100893b1551090622b993c8343039c9cf40cdac2600f4064926902861ec41208b630b9e03343388b4a819b032401e926902da09043929207276a4f9c21b81a10f622d8c58781c312b2656c3bb855b0afa2a248d880cd1679090601e80c903421ec458781c312b21c94cad877724222d742cf865730262cf412082ad116a2d2c97e8b1930722a241a392dc855b3244934816d0e4a156c9da8ea9214607548b28749099259d2120c205034300f43d8820114910336648836518610326b0980cd007a06843d880c9164506860649613007a1ec41008a9a830350ec21740cd819200f43d88a908193) (ReplayFast.packedGroup 6 0x27d446c8b512222334c0f348498872039cc0892cf16a21afc3678b4d0aaa418a236c03d10f21f7c43c846d12611cfe47780fa88db080c0e1803d102a11b439f92db18a6625442488d90fe6169496485792dfa1af491a864f14f62aec9258ab690f324c40f2803d10f22ccc202843908da11fc8124931807a24c45ab453998d614e44514931807a080c56048a39cde058c94d484b912622da40acb33100f080c54f47eb85ee0bd49924539a6564bea0bec03d02fa3064286c201076f00f4547417d91361ecc0a6803d034e20541db850d189a24bc49b803d135626b40cf84090a7231ac9b88099188a173c0be8c47097e474c9ad864f0cbe27cc3f5860725f61fdc28081dd038234b229cc7390ab6310c2d08657246a361c47188a1186e464c4e08439188e6044622855720be52a43de817b1c1a198a286c3b7007a069c40a814d033e0664425850d02e6359c403876b03a20804238853925211436100803d034e212c0cf88151146656c2ad8199007a24c4635932b12722ae456089191556173c2d192fb0a1a1c0ca00982f11b524e6635995b0d524a6c9088939306a49fa49cc49f26dd24c60cf88a3007a2b045558ab70b46361a425c03d034e10e44258806909f29ec03c8ab6900f03ec479803d100e33ca425c03d034e10e43c68787040214360cf940b039a34b4279855b007a213c2ea850d0ec6212c94289571571212e0e2803d1576289c47f8b29156e484455c85cf0487154c121450d807a2aaa1dbc03d034e20540a6819f12620edc62685d50b4623cc4978f1b189209544258c3731ba1d8c4a89811188a40a42e785571272310c279850d217e047c75a4951807a37346268c470d7a40bc92790e10e061d243238ddc909700f44098dcd135631344d6876b0d7e40bc367869b302231148148557188612fc425809921964d6c8b295bc90972ffc40d991e876f067c0a683b702e63c6a1dbc03d034e067c0a6884b11463c6c12a82010baa00f40d38aab0ec600f40a69029076e2ae4bb285cf1d6a143449c43b7a0523c6c354939f205a031437083b703b1228ecad81990ed607444ce820108e24a44ac888a29263205401e843912a2313461b8931126f23cc62449318ec6175401e819f135626b43c68787240e502c909804f002e00740ca813706ea24c469684f3126e31144abc5cf1271254621c8815109625444a9c8f301f52546100884b033e656c2ea8199007a1e343c392072816484c0278017003a008c0e683751a5a13cc498893715722aac2e78763127307140a692890fe61fdc42a921f0b0252a249bd74b26e924c62ad8ad0909f00f45604815829a067c01e8815189a213c6148439080a067c78d817320523d04c9087cd0fee23fc47292ad24561b6cae4492f833e081240ac19f080a08040a688151096067c01e8f1b02e622d645a8a9e909700f41008ac0902b080421c892f007a20544258a9e902b00f4668846b029a00f4668873f102a1e62497c19f007a338c679878d10d6527423d8a1a83031dd40c048fb8016089461048f38e7232a245cc135281522ae45591c6916b64849b548abb24223fa3ccc7f711fe1e6244dc8ab1135065e32b819720bd22ae01e81ff040629b244dc03d160600f444d48a39ae210bc21690ed056a52743a492be9137080451f484f807a30a461b8c4d109e306243cc03d167e2c94599884f16ad21ae01e95fd198e4dcc68a46118e921842423c365192210ecbf398a918611f564e396348f9f193caff4391833211dc3a383908f7351043fb47098e061c3491b80fa8cab13eca418e4c88030d9459c41e1994204c20c2c5872ead0576225961081f300ec0ae40c9a98603ea063d3e7061902163de866480f70164003405b8e065bf201ec03d019203ecca7961300b603e43bb81e115120d1c04280c9007a080c07d85cb0b36070c0f287b1116a255c4ad8b4b2baa4c04ae192612f3e216442d80f70b0a161c0c281870196031c06787f5114221dc3dc8b6324061f4403d884716ba43149c68b6680b703e43d8805b01f2032404282032362100421b8b3d06ca032407c8085040607848d88b3d00b610043bb8a89068e00f407d85cb0b36070c22b8e032baa4e3498095c32f3e2d8c42c8b67163203dc06290d9218a483c1fc912b1659078607c87b101f2195421d81e10192021410181e516964bf458c834b116a11f494041e18192115c1a180f90f6210e432a803d0192021410180fb0b96166c0e198a526022cf458c8365044633341fc834b10521e2c596830d0286226c06281e08cab03e4042820300b61002042d6130109106e04d90ca811f172c2e78b5e810b03e43d8803d01f60214064805b15362ad4226991b25fa2924540834323622aa42e581c3090e498442c885b0b0a161c3fa88a110ee07740a182192e1601c44238aca810b03e420d805b0f622a6c6488365086e24c4497803d01f6166c3b580c9038607943bb834308ae597c524819107f64c0454094df011e0214544834f1c064e34ae18db715a62b5c07b8e372185106e07c87b1019246c455440c9ac260322120c55504810c1e45089c08483195c12040c98192080c18387b101f10c1e183803d01f62c3c20d88b91881106e01e80fb08361c0c02d8c25019203e421b93b50d1a1954628870919062d8c3e78c3506ca333460383430cb24adc42d88c914f2))) (q (ReplayFast.packedGroup 6 0x168c4e989d70586484c3818783076e3594100929b183232f40bf96cf0cae388c3a6830719810ede1618d25007a3a5419c83b7197e033c34b8ec4876f4c949678cc1048232f20bec3b70197032404782d90f66032c0be41d982de62bcb3140cb833e0b0c065817304aa146c21e886b018a485c100814d03b21fdc90f88a1007a329ca2093830cae1c0c41e443d825a0b0c0cf81731a4a095421e82c329a21ad47638ec5033e1cfc75a443d833e05cc1618d250402033c161825529a21ad421e82d71ebe3dc439fc409052a1b546c1443d82e6156c12a803d0572501c87290bd1a5a109464090531a1611bc62240cb829a032c78b843d01f621041618f2705a60b541648f11314e3c540248ccb016a42f4afc443d858634949098f110f160b4c79340cb829a1cfc07d812d10820b0cc53843d1ada032c0679347152e531c8918f211e4a387c78984d52eda0164132951a8e7f0b0c692812d0e7d05f604787b305b205f4064486b8586176474a945f0ed662fa3ccceb51ebe0b2c7de417d829a067c0be817301f607ec78b87991e4e21063c587131e551e6616182d305aa0b2478898a732123c520bec14d033e0b0c692817d0e7e146c0fd8e948a37156c3c2878b2f96481ca0581371062146a39fd2130f1610f229cc33d1e2d1436298852b0b82093221ecf111e4e0b5c74642d9811e00f416c8cc7007a1ce42868da318310e360678eba85b3023c064873f10d6254c16184450f1a481c2ad843d0ed6484c0cf940b026e386c011838d0402656c692803d0f32329c16c86970a7219cc6224799858611143c6843d0ed6484c0cf940b026e34b4a4e838d0402033c44d85398e72053401e84470a721e6462288a1246a20f69088c42871b24bc1618445087a254c0e8876b08e2560c0cc995f029a067c161855b133a34b445187030e42182c1aa838d108220f48c989e291470744238949d1137501c219486b8586111421e814d033e00f450a8a170b462b041008c4d25ca329cc9e8d15019e111c685878d0ce51cfe064808f10d60b0c222878f0f1a067c202843d0ed623cc07d855b1a4a1cfa435c19f080a21ac1618d250ab6111421e876b033e1e343c7873fa426481ca0581371a5a386ca0389268d5f0b0c47742ad89f65f6c942419788de565c4ef408f9262032444d87b30386065c156808f01f61abc101803d0fbe24e40e181591a4d1abe01e8b251a522d3a156c2ad04060b0c692855b038600f45928b4f0d2e173c06781df0fe656c459f876b1aca0b64762878b2f961abc8a581d328150b663c6878f293a3b5474c83871d650ab649c82c301e200f41568ec115721a5c2ab85531d8a2adc55d97cb27521abc33e93cc855b24e43c6921302860b640ec4197832e03ec01e82ad0e7e1f7a156c1c3007a530c59241978f660b0c01e8d251146080c476895701ca037c1568b3f0ed6065a156c739007a56c446c87f3246a39ac5a64197807a080c4a182ad0ab6388c5a886bd18a62ccc4ce89c7032e2d34635916d2656133a0cbc555032d255e1018943055a4b3c5a6859f0cae5a3459f876b1c462d4412085551d820b447b548ed807a080c4a182ad058634942ad8509087a1e1c3c6878f1c46484ca05974b2422542c5a881352d3a195c12085551ef20b4c84248a383ca00f410287df0f66079410288a3058623b40f2803d040a228c1618d2512b60644156855b259e255c55b878b0d46195c909969d037240aa4adc03d0e72205496d88d9259e48d455b49579bae0b0ca688e950a5a4e7c109835309fe1f64af6987691470b0c01e843d0ed653144ab82ad12322aec4518ab70b3e195c2aa89c1097621dc26c878d2a9925663c6921292af1e3c99249518d2a1a5c6844939807a033c55c49379ee23b1c1658fce91df3a54a3097cb224923b66928cfb298a1d9c3b5878306fe0f6228dd14b0d5d05f667d94c50f06502a064c17d0192146c47781c311da2a22477cc8d251a2a22473d1a526cd2216549949c8a3705f406494290a3521262d288e6906f11bc29cc17f0386239c2d28739215d146e064817d007a331c0a6817f038600f41e38ca72952345c06287e70fd244443fa81dd0b9e342c3549325129e3442236ca0b24250b6668387f2819305f43d98777151211b4498803d109203243ef82d911de362216cc2d9038600f41018aab15721efc3b184670b9e23f492a840f0f7e23fc45088fd0fea070c99b92c927010b662ad8191007a080c3548f4312322aac39c87bf11fe228491a8539156d032601e87df0eee2a240e180c90a36267421c876b032200f41018919123a2ae443c82d92c16427c3c987210c0e0ad41858309296608e441b924b156e155c0cb42d9840610e455d85530d7a0b620cbc55b099a065a28dc99d08721dac0c8803d04061aa47a18c8312321c0c390873911462adc2cf86570e9a22844e0851b157521e62ad88848a374c94b05851b2d56181c1a88c96909324c40e1803d164a1ce451f94c316a6212459f93372b6215ec46c87f32d1a48d43278659169a2c4c7358099169e474c2e7824316a1212601e81c3164a24c451f94c316a61ce44a1894708da10e44ce8849169e21e45a68c6b08de4ce44808903111a46d4b5b81e903d62d440bd80f72c16602485f4879969e156c39c84cd0b3e195c2ab905f0f7a198c45f94510c7e18ec381817b0e9a) (q (ReplayFast.packedGroup 6 0x2facb068bf50b460bac1a1803d255640240a1855322f2129c4f98bf085d75c5435b8343007a2ed4b068bf50b464aac24582eb0286215c42d858322f2129c44388a113e615e45f886e126850b762ad84350ee25274a0581d314be56f416e82e90261214e01e929d17a205fc1a3848b10ae217488888431196214c35b971517861cf422994813009214e34b8347007a57d437596b90aa6193c5f291d317e11d5e1ee885282a7054c3c687b116da1d5c21b843b151200f41008be9068e300401e88f923922dda3abc03d04022d845fe843915120d1c245885b243e09bc90892130286619c4ab944084df487c450803d0eae09bc5b9910517012ff601e8bfd18032e1494e8bd297fb00f48e491db16ed2db60a98b6d086e1ec45b24be9807a2bdc5748347089d2db60a987b1040a2d8c2d1878f1e861e3401e8b6d170e484c0a1983516ca10e4544834709164aac422885b0b0e228491a8bbd08e219ca5c3c03d16ca10e454483470916216c4508b670ead2db601e8b6d068e293c21c8b6496db4844245885b2c261d5a5b3ca51220a22da3abd21f114200f45db875717ed2d9601e8a63239229525b1c7b116c300f4594d61315ed09be01e88f92fd6619a0a9c03d15ea054c5ad826f0ce308045c1426f8b4600f44d0899f0f6605fc94e8bd10ee210d4544834709164aac42b885b0286228490f826f076a388c5f28b2917e109be01e929d17a226844cf8bf50ab22d845f2865725e2511c2bc8b9117861c0c8f283f906ca066c0ca826f15f619c44e34b61a22200f494e8bd102fe175c4d0899f0f9e22745e1847316c258c486298431b2a128c4e34b61807a62345f84b5b807a29820a9c03d06ba054a3abc71316b5054e222843f0f66089c01e8af51342267c5c1817f040a039c0a98e2317e22d845f286570ade155425d8b910eae327c1a5986a96c326844cf9211093e16ac8b684f109d62f0c89c859306e627ba0a9c03d15ea05fc5da85a317ea05cc396871332a2054c3e68f2f2556239437385788f9f12e42c187cf09dd2d76942811a96b7054c9c14b4b91e224f25a4d6d5316d2d160a182189687119c5554b418b9a2d7a59ecbd721122f5259dca57228a28fa59cd887235a601259ac03d0a7e2b7a598c0fb17b52cbe2e496c69657168c459c17f1165229e017826b06fb135cab688a6808f18749d4863b30b6177a007c00f008e0df254cca9916550f861ef83e0965b19fc17386291a992c8e0b29268897b3b8c1658ed689372c8c70940318062126a08ec11d09792cae82f8e7309aa4162593d2fb0e02427a591ce4f059638b2590c30f062e3f1258fc2c71d812c7624884931a352c5e33f8b1711752c666be8db705a2350258bc76b0575299e5338db6961f3a3475f85651d912c361638ee2911f00e44478d4096173db476182cb1f952c267b38fc505963af2583c27931e12c0608f8b00960b01ac9774b0180ce07e4b4040db8086018406d98f501412bfe005993695fb0b0c15e4af98b2a616256ec12928f5046624f811895af02d4172942295a73f24a758ec095a3017c89e41b5836a5142075c2c301d52b2e02c98c69593455439293b09567501c367919919422aca561c41516492ad67278e77059e384a166cfbd205a0b347af4ab38c8a152a557c3251f992a9ea76837a953713eca8e4a999536416c26b8e7086470c8c54c4a9b89a2134c73a40a582560292191ca9b1dba0c8c7714a9b865a0ca47be4a999df63e7c1928fc495032a048304a919ebe40ac1358e66869b2a441a64a959e023a2416b8ed695232a4412f82651c592a467b68e7504ba3e8a546d0611ed60b5c7604a819f920b347b54a7f8362165a53cc63b23310cfe19f8a4c94eb23b45ee4a6b8c46206a524c19303f9036e021958c81af271c1f9400181ae000406d4113822629248a04a67840e3502524c0650225291e6f88de50aca359a520c4cd096528f626684d30fc6417251dc2db0d0a353251cc685146b0b7ca0c493f8c7624fa513c2e52335034e01580a931925b4c0694a1b805e034445343e187c2165a50bc62905e63a1a4fac0a913e9282e01b851327de036a4fac4d10a261834a9049ed8c4e4e6a4f1c6ab2c7a27b24efc2c306a523be47789d7889611645e949bf8686295a4a9c6bf12a51a1e34398c0937b2f1c57595cd17bd26ee0b59906935b29b40808aba92b7040452e49578cae2dea4a9c6c117e524c633f913501ea0b02479d1970b8923be5e3846517bd23b63868bda91471c34b0e489b889a1d84435c5cd0bc921066228693189520f641e8d0b089a33da41ec45b08ce33aa39fc73f15121a5c5f5473f8d2a4faa2dbd13522a114e61d983b12425146e2f785fd0d5910f601e85cf0ba234221dbc03d185257346684307807a2d3c59f820116061efc0f0cda711f905f62ea852d264a13cc5a885b712064dfa065c70d16a5032601e8a6c811f1ecc16c808f0192032c0be803d198e07840a18201106e30620f0c03d060e1e143c592131986053c0f0812d0a7107860a782c3007a3a340678cbf0d3a3c8c1db8f170dce0b4416386df1e4a3c4478a8f2931a207821dbc14f1ace0b0c15d8f1505963c44a6082871e350c1e01e8cc70e72274c4eb83071986172c0a78d671e4e1a5c65f8f230dc21b5c3a98f251e521c0c31d92f90f264bec870862121750c1e01e8cc70e72) (ReplayFast.packedGroup 6 0x4944339cb811c465cdc339426f8eee247c101803d0f9e27bc21a826f10ba12141a38ae290bb10d40bf803d0686288c5948b9684df10d43b8803d2e2a11cc35b826f15c60d1c34a848b10b221748e888cb0ef61bac386864f2f425d4c579426f86ca05fc21a8777007a115c9528b610b4e07044b58ba10866466c13749ef84061ddc01e844113de302494e897b12fe2ee41a185b293df039c1618203007a27bc57481cb089a4bf4b9a977915c21c0c386834b2bf62bccc448ae58492046490349ef93de0d2c09880f708ae226e8ea91ad31211f3e01e87cf086a2dc41a3869511361adcb8a8a2316e9226e01e848b10b221748e888cb0ef61bac386864f12ae5d4c5c047cf807a080c56f803d16ee16a692e803d10b2216c8e888a12f162e041da89570b510bae0a987770f660bd449782eb007a1f3c5d7889b040617945728c0715cd226e34985cd007a2dcc5ba870f0e7a51f42d18c108f9f054c3bb87b305ea24bc175843f007a5c5435b87cf0406226c2f28b63ae8a2b9244dc03d16c51f3e01e8b7316fa1c3cb0488f11142080c2bc8adf0c9e255c8e984f10f9e2dfc24a90b085d7226c3bb8435007a1cfc1758c1504062e7c5778ae70b9a114c0c496c4982b10d401e8b7d16ea2dc42e68a71068e2e044228c1184062b7a422c73d0b4651f4381921302862112175d71508e61adc17587770d6200f439f834308ae40d4ac08ffa973f00f40bf85e516522e7a175c03d16fa2dc41a39619068e00f4b5c95990e322dec2a9864f05d5226e101889a93df00f494e8b8b2e863074381870d0286484c5e7489b807a30044f78aef11362ba24f7c03d253a17945e5492f84020bd60a982f5180a054c3bb87b3125e0bd421f8475044e0744ac1995f03fe00f4c978a5114665d0c2d18a4d24a222dc2ad85c5250a13fc4e68a53137e15f24e6c55b03a21d1cb8a9291033243b4341854713de0dc41b9809285eb24bc0a987770f6600f417a89cd086a297c102911314a6288e01e873d0916216c4509235286230442298a22982300f460a83b5173a30445bd4c15807a2e8c5c08c118312169a4e6c2f502a600f44e68a4b181b29548d78a5294472e041da8b7a939b00f45258a55089a4bf429f8a4d0322431c4df88b70b921c34ba742f5925e054c3bb87b3007a07fc17a8435136e297c24287bb8b46293c52986950afa211453889cc890b00f45738ae30e7a1a542458a7114450bd60a9892f03fe00f417a8c090893168c52a8a530e7a11243dd9963090a27360a189cc981300f45738ae90e7a48eccb18a2390b62bcc45083b5246a2bb2415cbbd076a2f0219bc73d263d0bd60a9877708821ecc497803d0e8e0e440cc8477047a0e6c25686b714aa26fc5b6844b10ae0bd4415833685eb1d1c0cc847707220e6c25687a31446191c1088b1d03fa283417a44ad842235742564a23a6da0da41d483f085eb16f49e18b1505ea1dbe1fc8fe0895b06649c78a230b7616fc2e1876d0ede019c3248e35141a181c46a8529095a5592497c153125e275e4eb8c04975f00f45be8bbf175e301e2299616980b00f45258be9ae8a29425b1d745175d275e3bb803d03fe2d8cc978a5b14a628cc2e6869313ad2d8e3bb843f03a21ecc0ff8227007a5c5494895bd0ab62d8c5198a512c1a22da5b1c03d16be2bbc9288bae93e700f45778ae913e62bb2497c1530eee1ecc01e892f16c62e1c21a873f14be2fa442c848a97d300f48e8877b17d217343bf8a4b14a616d422996ca97d31c34381803d16fa2d7c91b853e970f00f45c3803d10ae216488891d117d230145dc977f1795301601e93ab28e22efa5b1c92f0eee00f40ff8b6308ea10d439f86b114be00f41a78ffb08a2294a5b1c03d16c62b9c5778ae928e2317c91d4b63807a2d8c5c3ca55007a48ec5294b63807a295442c91d110b600f4a388bbf2f1664845af492f807a1d1c5c3892f166a064410c814302d60e6c22389bf090e216486c91d1222600f45b1926f179d300601e8b7d1b8a2dda497cb87125d2fa65be947116ed2e1e4db8b6596ca2db601e89bf09152d9601e8a5510b247445b1c03d28e2296a1cdc3a707360fc25b0d1d5235a6232594c4570b4f1a541a395d524c2169cb614a5f807a0d1c527433f807a0cfa2f2c17f0686173422b85e50b6a498247cc8f914a127ce32b8557054d275e2d1970e883f107c6bb49cdafee22da47cd395116d214e3878c9c85bb13149aa415382a607fc16e4755807a275a253c03d14950b7616e87b102a600f425382031495129e101803d0ca6298a1ccc03d21fe47245c542dd82a600f41cc426f89f64c94295851b262e179c31384cf0cf2162c9aa415382a609bc16e84a70f1a1ec4429843915120d1c21b803d0402122c42d8755170e484c0a194410cae29623aac34709162174465885b1142168c01e88f914c61a5c39c95cf0eaa193c8e98a5c91f3584c416485384de129c3d8820116c9129e01e835c85bb00f457a87b1165109be0a982dd0f1a1ec45b18bfd086e10e45448347007a122c42d885d243e09bc46592130286619ca208b7d170a193c4ab86972b9e0bae8e98b7e85bb1ecc01e8af517064a745e8815317d6214c4e68435176a58345fa893b17865c54239817f040a0b7438184a729420baa253c03d17d62f946bc86570aae115c83a42eb807a2ed4ba18b910696)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ec1d981530ad32d543e784618402312a1c6c1530afe10dc55581530afe1ec40be83a9074e484c07d85cb038a0e340ff8a3f029e077498887f7243e225495b93a11516193c32b849509e2213c1fc8cd8871b166c10283fb07fe0e34560968d26a61964637438d989a30a45ff876308c2514a0bec1530ad205f41018201071a1ec421b8cf3186e50a459f438d8ad20ecc0be82010406054c3d98cf118962d543b884350f9e069c07d87d5076a342435889511aca0e323eac435034e340c32b87d51a1225442ab96ea8fab340c21a81a71422284c71186998f96343a0bec56902a6102c10182010d321e3c3c387b10876069c0be80fb24d20ec43ea83b51aca249c3ec8cad1a591f5621d81a710ba1f542d1926902861f0242ecb57169a2c0c3b184670b3e4b7a0bec20102fa1f3c3eac2a9189905f62e5859b0ab2080410181c508162d5c5818763060e5a340be864f025a438a34cc5690402080c20583b302a6284c50887b30882312c5aa87cf01f647ec67087470d320ed4c548d090fa62d1c68747d3ac621f5234ccd030ade31f41a5822331120a6c1248e828ad30ecc0a985690d322afa2b4c56902a6102c2bf878f0f0e10ec93494c5034e0ec449387d91a5a02fc15c456982a615a42bf8699886e2aaa2bfc3b30afd15a607d85cb0766054c0e2857f0f1e1ec421d8569147e053c0ee87f7256e193c1a790e28ad307fc53681a7038a172c2cd8699028615a40ee80f112721fcc75d95b10d2e20b234cc1bf043205ecafe9263158115a62e5814326f6077424a87f7112a15a22bfc153157d0ece0a987d307660ea41d392130afe0ea41d3921301f61c341019145125e10d40d3869514e21dec40a88f107f22284b7e8b128bb73ecc93643b38fa61ddc3d98153076615fc2ad820304022bac5bc85db178e1dc421a81a710ba14e46b2869890bb10d40d3855b130626141da8e7d055a1ee65ea8bd90cae1f2a2edc777081647ec2208bbb0bb61d466d28bd68bb70ed45ea856f171a0d2c11195fb2cca2b94152457f82a624f21d9cacf01f60e742ad87d30eee1ecc0a9820304020ecc2bf8539081a176c3b884351aca069c34cc6b1124e18e620e8b9e8bb7168c2e88777088230dc67581c332ca1a4c0a192130e061deca3e88eb11e21cf488888a119a246cc2bc85930c9e13bc594440d96062d3c59f81c30d3210322bfc3b30ab617443bb83b51cfa3a4c48f857f0b46176c21a81a70d2a18e40a192130e061c7c3bd947d11e21cf445085790cae5c8c4fb8cd908e6091a31cc5a30ba26594621865728821fdc47892ad10bd176e1da844119d215bc638834b04465994152829b240e190408c457f8eee247c284894316062cfc5dc8771086a195c71181a70f962d421d9c39d0ba21ddc2058761038a62dc22091110bb61ee42d1885d0286484c8db8703076623c43f888a10c9e1d4427791d3167615fc2c991b30c712176be291cd188a1ff447b94708f7321745a7870328e2484c47a81431241176e3bb840b08820ed42ed83b32426050c1d891cd16521ee21d9c70307662ca43f845db8eee102c22080e7076a1d842e8885d169a1c0c9098143239a1fdc3fe973111ee15543bf85db16a12ceec5b911116762c0c3f58c289677071420593ab102a24ac9824b298c9e625cb914acf8e1a166c2e887d302a6080c8a2885d167e10d40d386950ef623d447888991142159c2bc84950c9e195c2788b4c90bb1ddc20587f10882193c32c8d9716251f4e3bb87b302a61f4c1d483a72426217449ecbdb11da172449e91f10ef65f7c5e3493d8b3624f242ec3a9074e484c07d914510ba2b3c4978205086a26dc0d38b330d2a29c2567c3fb15562a7c21a97dd14e12176205892f07f60ffc42e47d382a61f4c52b493d91ea23c444c88a10ace15e424a864f0cae13c45ea47ebb24223c42e88761127a1faa3e9c7770f66054c5948acf01f60e7459d820527261f4c2e88761169628fa5dccb4f076a2d3259dcacf01f607fc91b816b0e0613e410c8b3b0fa71f4c5554b3b8fe2193c32b84ef19b225546214acf869e10d45558b3b0e1a2b3c89987f1028623c4327865709f2086445084ef28621cf466c4b298ba21ddc3d98153165210d45dc80fb073a2aac3b08bfb147e08149c98b4b953e64845a587ea97f748dc0b58703076613e43f8864f0cb2195c15284ef18e92ee60a987770f662ca421a8aab16762b3c5a2870d0fe2363c42e4b298eee069c22086950ee227bc2ad839d16522ebe10281d1129a2e7ea0385c4965307fc889923714da2a7c381877b290a23aa4f7c1a70d2a03ec8a28a71147e444c54f492f8e1a2cfc89987f111e219644508b1328620fe439e8b3290bb1c3489987f111e2196445097a318dd1176360845c8fd764843fb91cc8f9f05fc0e185cb029e48045fd42f58552069a175d53f185109be1a98eae82a70bd41758203125e1f3c0a987770f6609bc01e8b6302a61ddc3d982f5125e0bac13787cf0686122c42b911102fe1ddc22280e7007a115cba2988d31222ec407b87eb02611f3e17582f502a61ddc3d9892f04de11140738227087e247c101803d12be2dcc56f870f0b461f3c5ba931311b643648e893950ef62e043468e230a622dfc24f857d16f648f422e47cf82a61ddc3d982f5125e0bac137843f08e65c5401e8b7304062b7c4af8227123e) (q (ReplayFast.packedGroup 6 0x32421a87770f66444c0ff826f0afa297c01e8071116e48dc0b585710e0612542878a231055143e52f859f0cae143c34a877b11ea23c443d88a10ae515f652f803d0b361c3428786950ef623c4450931314a5143e01e857d172d09be3bb87b30192444c21a8147034e1a5432580f10a1e295c07d918102d659dc266826e8a1f03c40d386950b361c343bd88f511e22264450850f04de2eec42f8b3c84df1ddc35881a712722adc04d955f04dd192e0648435034e1ddc3d981470c96295c34a814700e21c2407d877b02d60ed42b888f511e2125443d88a1156e167c32b85738ae6136a325c1a70d2a444c2cd870d0ef623c4450850f0c962f545dd885f81364a2c5c6464b8ac627ba287c8a12dba5452064c1ff01921ddc3d981470c96129c01e81b1036e2e1c3a3850f10d62f3c3b0844d10bd21ae2b8990709c643b242fc86b16bd143e01e85c90e1a143cba18bcb17165e9c42f464b894e225491b83a9076a1ddcada839d019200f422087b3028e06c43258c0c912b22dc253870d01921724287883690bf026c5e4450f807a11344df974e8193032452b43018ec223b45ed85590b36172459788eb11ea4f7444c84f30602159a064c1ff0eee1ecc0a38895019203ec0b58571320e277442f40c981921c342cd85590ba220dc899882511d623d49ee88990ace143c55c48958eee11043d98147037a06c444a80fb073a56d41da885f0c9748dc38f855b0e8e569c91495e907e6192c3d590a9141a61b45809324912b1c2441b84a70b3615642e887d5a266209447580c527ba4c9c3ea485f906e129c20a8a9e8603125418044cba8a2139426543018a520c04295485d807a264a427c9fd007a263a424cc49007a2e0241fc03d16ed20de555803d14a9129e2538a6c9047310c01e8b7a8fdf2adc01e8a588fab1d842ac85c90e1a2cbc9f0940f11e91e6e07d9269028620dc679846310921e6a3e7c0fb1c1249d2206c40d169e032c45e978c8efb174407d80cb0ab25c7c28793dc8c17070c0f581e7088e50422d2c7610ba203ec06585590b365d74b63457fa81a2a2a2a0c1c3186d10569d5895522221c34c5b80fa876f463c2b343b391462cba1d3c5ed29190e9635f991485d71f5459f418f8ec660aa0a9c1532a7a338a0aac155158105f645b8713151d05565a18a6c82a72574175414782a605f40a38bad02aa2bac0c787b1044e111421f8bdd0e1e168c9288bdb14ae08045bc838f17aa0e945eb85cd0d265824a3e88f511e2160c39e919311422eec96085792e2a050c32786b70ae2474c24a90b117b10e962d183a72536238c0a19638871f1c3c4c189850cae15e446d88e123a243d4b04877b17ae1a340738e230a622f6424a976e831f054c0a38bdf02aa2bac0be8bad130626143d985a30e721e343c783a5031e156ca059213293a074c09a814314ae08045bc91e125822eec3f387cd125a580c4728447246a182c6358bd4831f1ce42d18b31031e0e3a1d2c9bd16f2080452b438f966205cc20a87131e663cbc36b924e831f1694537415582a6051c1018a56828f05f40a982d90f62089c21f818f0406051c6628a1314222d542d1814d02aa08046259965258210f43f38e2322220bde4a78d0e82ab15a407d414782a605f416c87b1031e080c21f8445044e0e34a578201028e2c0c0a5c3c71831051e2e881c3028e052c38783c7169e5f3cb048b1311d623d4478834b22221fec45081df27021fba0a5c1c30ba22c9465f85a30d2665940a192130e061dec47588f511e244443fd88a126ce077c9e580f7018a5afc63641478aea174416185091c46039c07f870f078e25044a28b51028a2d341d3929b1542236a0a2c70f0386174432b85550af25cc446c88db0fee23c446081df0efa05540a388ce81ff14244e889d5164a33042d1817f32ca050c0a2814b242615c494d870325a2125408c8cbd0cae155425d93c71d9e03fc64f418f82fa0b643d8843f02a6063c17b8405157e1d1c11387b1040a0e340e88822871b382407d88df11262c9217bc17d05b21ec40a98abf02fa0b643d8843f03fe063c1138153151e29b438781b9112603ec2ad91790e82291417b8ab92f9e582453d88eb07fa444498a8a9e85ef12e42b884950ab6246448e8dd7253638dc55b83a515750bbe8e88b2e831f05f416c87b102a6063c55f8217951e0f1c51f418f82fa0b643d88153157e054c0be82d90f6210fc0ff8445042e0bdc1778a8f123a24645368893038603ec1c78143242615c423681bf1e3a5954968862b031e062c349838d15710e3e38785d11182077446d87fd0af223dc32b9609156e0e9c55c421783fe2a3c48e891914da1c3c44981c301f6085c0a192130ae206fcb2a92d10c56063c0c5838d15725284b0490e311e2193cba342178e1e174446081dd11b61fdc2bc96fd107e193c53d838f042e0a921c6c4ab07190e9e90897952ea50e362a0802682fb054c1d9817d17ba1ec421b8a57040626f41008b7882fb0ecc0a9817d07520e9c90980fb071a0edc10182010afe10dc59f87cf186d15fe5aa87cf18950ede1c6817d07520e9c90980fb02a6080c2bf87b1040207142e5859b109e0edc1fc885d0f9e053c5ff81dd0cb25d4242ecb032d222c4a427cb570f9e31321dbc1c50816172c3ea814f076e4bb40ee47d596064d4c599457f871a05f41d483a72426) (ReplayFast.packedGroup 6 0x3fc3d880cb03ca2cd40a3803d024604bc0948af5028a10d457183470d2a055457786b120123abc2ab85130aa62bb48028af1013242fc88d94070b8d055601e843515c61a541a38771126a24cc242971508e60d9435b815515c2022c04091e5046a4aea0aac6592e55051606480ff0f62032c0f28b35028e00f40918af515d21d8422681cb25fa5b2c5708ae701320fe41a1925d271a27cc42b8af1109a61b4861840f0f92372207fc0cb03ca051c03887b30eee03fc5958bfd068e10e454440ff819600f4064865315ed032e0f280c9028e01c40658aeb0b4605fc07f87b117ba0514222843f044e2eb438782050f8e06a459887cd071e23945ea96fd01322e320a2c0cb01fe1ec45ee80c915d6051c183812f0252051421a8771034e1a540aa8bd70d62055c2ad85390c72171a0abc8ed17b61decbd388f117aa228404c93cb1719055606580ff0f622f740a28435034e1a543b8830701922bac0bf89851306051c0aa8e23076a1ee20aac5a300e223b43bd93f111e9051606580ff0f622f740648aeb178e1d440658bc701fe1ec42208307028e04a40918bdd01922bac0bf898513060c041da839d230247ec7498bd5177615bc5c684110f5661b476f8bd881ff03240658aeb03ca051c0388bdf0e72081498586590cae2e3404c8bd481970794064814700e2070c17587b10196111421f82c3028a168c3e7817f040a04bc07f843d02f2050cc8392130ae2026427394a11c92438a07fc1470192079417587b1019610fc22282c3028a168c3e7817f040a04a4a578575044e01c471181a90fce444417b87cf0ba24a3407f414583862d5459285d1071a460429f8145169e5f3cb048b1311ea02643fd90932ced05165aa838d0a7e2c943878943128225144a382270a12388c5a88145169a026494d8b1302865bf446088da81970bac3d881c30192051c03883a9086a1dc40d38307025e048c0948b1d0196168c0bf815501f6156c0ab843d0d6214e40bc85c70286084c20e8835320e484c20f871f27d243020abc14702fe048c58e8435034e1dc43d881c300e20ed40ab83991422340c71186570d310e6634a839882af168c3f481a8819710d40d3840b038607942eb8b550d2a103421a81a716aa1a544a1814702462c74038850901960e647118bb910ea2d442cf865725ad032e28481a716aa1a542e88941025201c406580fb0ef615642cd88eb11ea23c48dd88991142055c2b3849529ee16e427984fb0a1a21545a886090eba1d7c1d8918f0ca21cec3a643b18aaa27221d4c2eb0f62070c064814700e2110418383a90b4605fc0aa80fb076210f40bc8143320e484c04c870307d24fcc63e43e983862d246758c710d264f2c1cc88da8763051c03883a9038605fc0aa80fb23020e740918b1d02521ec41da8e93076228446788d0323f615bc6708c7d08221eac76f986d1a1d0ec603881c302fe055407d8e932302156c0918b1d025204bc1d8874722d2028c1fc96970822111c3d5947330da20041f4839901ae1a3488e441187f21d1c1f683f10492271c90c84ff2f0a283429643b1876233a4a538cd087630794c5b9111125651ca1d4c14702462c743d881c316aa250c59f85d1082a20543a383a9169e51c447588f50ff62264a1991cd0efa050c8c099070ae202643e984e716262d4432c85531bfe4cd21d4c7b116aa105440a87470ec2051c09481c30a1216942ad839d23022ee4c5b83b522d2195c888884d0146088c1fc860b08c604042f4841116a2231c195831330de4c92183c1e501920812175c1c303ca03240a380710f66023c3c78787086e10ecca081a7075204bc09482eb0b4605fc0aa80fb24d2050c1d881a30b8e1f9c3f487d922221fd429694732f1a20f2175c147025204bc3d9808f0876069c21b878f03ca01c45ab8b3f05d60c1cad8933719221424296853110e605ec2c285b90fb213f424a84db0b8e2ee427b43a98f66023c21d81a7086e070c064814700e228fc0bf81550f350e662e88e4282ab1674630814f329503260aa803d07521ec4064839903fe2e121ccd61302a903261d487b10f1a055401e80c9028e080c1cc843914be298c22d848310b622845b3921302c633e21ccc20307521ec40aa803d028e298c52a873907321efc04d88ff294a1fba1dfc9570af10ea60aa803d0406298410181ff094e03240aa8203007a2fa20f0c70d2e8506c601e89be82ab080c0aa87b101920b6452b41558192051c0aa8abf14ae1ecc0f080fb036206dc8bc874110d5078655c8a8f2f9a58220aac0c9087e1ecc0ff8227028e07846628bdd1426312c0e194c301f646040db815483c3295c06487b3044e10fc0a381b7123a2a3c44988b7230205560aa855b22f24a14302874128ca45920aac1b70ab645e42b885f70e8256ec53f40c9840605540648437087607fc52f87b1007a298c52a8c67149503260aa803d019229820aac20314ae03240aa81df8f622afa0aac1470f661e3421b843b03fe069c0ef815515722b0441b81e11931077e3d981bd036e2b0496380fb0ab2172c2ea8155106e29b464c8763038a4d4cad8881d11fa2a7c3f98355113e077c1df84f3018a278429540c984060322137c82310925e9c5be40c98eee1ecc0a380c9086a444c137803d14be15f428786b10e7e15cc04d8353116e48dc1d48fe68ae726ec45b450f828e))) (q (ReplayFast.packedGroup 6 0x117eb56845e8fd3170429582ff0a511f6668388d880ff44a403f47cf8a96153426291988f8f013c06347bb8756484a3dcd2c1216a4d9a065c6bf01951e865f6869317f11e6e2378a688f1f01040ec478780420054006801d0e811df67b3838520391dbea4e915928151d7e035966c8ebb19645584741afd229f20d4c17f0351107e38f95b282db0d941f6816d00365a6a0b6c437056a0acc1b28929083e0ee41dd816d02ca1c9c50c441f886e0acc04f97e9045a08bc4e3841e8e2b14a4a1e852a8e270b547f746b18e7a545234cc09f1aad1a461898fd28cef1c54348467387460e5c62b467188e25fa2175c2eb19c105260a497f08ca3085410783ba8c9736cc18646398daa402a305c74122f10dfe853837e8bd3156c94245db9b8e50ba2e3c4f30a5516c6a5b80fa8b53162c94245a587825b9c1de4599813e5efa063d12d018d161e1b48dba8afb1c0c1aa83bc8aeb050c1e145738aa6249229cc5992595143e04f905e81f30e2407c450d813e576227bc09f2ec512b604f9028890b2c74a4a40d9813e03620cdc19b3031120e04f968288c3027c69d445b9ac62bfa1ccc3390731112604f92c4888b027ca914441813e537a21fd2c71a4910ee04f97e6886f027c8f94435813e4fda1e0c09f07810ef604f83bc8787027c1e143bb813e0eea1dcc09f077110ce29389ec8857027cb12441f886a32e220ec09f252910562f58a2888230074469440d813e26ba1f7c09f31010fa604f980c877f027cab84233846653021dac09f10e10ec604f96e48753027c82743758c060dd21cecd471e790e6e04f8fee873308f448341538202054a1c8cb85007a31321c7c03d17a50e3668b803d17f10c1e35f922a860311cc63942f78d2a0cf437542f5839619dc9f642eb8e7a4dca0b3c6570aae41fc886409187f606440b38091037d0ba60e188e685b3158c01e814f15850abe0db990684df1ce40cb424783962f1a10bcbf1007a343a0aacc4b007a2e0a0a9c733270e50120a3ccd702a504562e48b4081e3017c03190ec8197168c39c8a6f0e262a92064c03d1766585c424409f8196027c01e80f10f620454338809f02aa045407887b1019603240a38217087e080401e8b730e1e091c5be96092f9e23c45b788a101320efa123c03d16e625844af822700e2214c5ba971508e619cc01e925116e5085e08a820104de10d40788771022a027c01e80cb028e257c4b08b71055e2dd43a3847306ca091c10b8b810ab646048b49165085610ca10bc03d16fa1c3410b83ef2c4d091e078826f013e00f406582af16ea11cc3a3843516e21a544b0895f02aa03240a3807105b22e042ad918112520ed47499169048e028a16cc5a30b921c34a3e877b0b0e5dd447a42af84de10d404f803d01962dc434a834702aa29c45c08a2316fa1734422426f822a080404f8155007a032c5bb85a91801085e01e85630e1a09bcb7e809916dd055608a809f007a032c064820115bd045607887b1013e00f453080f1042e1ec4157843f08e61d1c04f8155007a03240a38071040a0664bff89d72bee04545289377116d0abe04f80f10f6200f4530821701e2032415789b704090abe078809f0f6203242208205106e2d9404f803d042e03c43a3847703320e6c1c88147095a54e432389bf2a96112c3b7421782aa03c43d8809f007a032c0648147094e2d6c10b843f044e11d40e89583121a64bc5288a532662236c86c91d111f2582408a8a5a842f027c07887b102aa2d6c01e8217086a297c3dd4217813e055401e844883474aa45cd4155813e00f40648a3281e303c4100809f029700f4b098a6281e3027c01e80cb2c262e1204fc0cb013e2de41008a57013f027c06580f105b21ec4625820103bd03c6078820102961ec40658c4d086e30dc21d82f48297032c04f846101e303c421d81a7086e1ec4560814585522aaa078cabf013f032c04f8b790402295c04fc0cb0192027c10b8201029603c208ac55b03a211d41139181250a171427f8a4900ba209c08a89cd293e253204fc7770f66032c04f8155028a068c21a8771034e1ac434a815701f635941008695028e3114067812f067a3aba0d1c14502aa027c065814704021ddc4208c37188a055ca3880fb11ea23c43fd88a1239a050cc83921301321c0c9e58bfe82f3154c2e88761038a0aba0aac09f0ba21ddc3d980cb028e01c448f814502aa10d43b88201034e26ac34a815701f60ed47118823188e195c25d8555232a16c4bb88c2882ab027c100809f0eee110407381450b46247c3d980cb028e01c44d58c37260e03ec1ce9181076a3a4c41181230ade195c3f58bff1852088c20883f9088e1eac2f4986d10ea4b5c6234145813e032c06480f184022c0a04fc7770f6603240a284350ee2069c34a809f0d6224e40788d43147e055c07d839d175d027e0a28435034e1a543bb87b30192051c0aa815701f646041da938b013e017c03190ed0f524a3c10241578e1a176a0aac0c9147d05163bb87b3019603240a38145147e451407d839d14da05543a3839127260a046e7415595562a7c55c9921148505163bb84410f6603240a38a3f228a03ec8c083b51d26027c00c801b00be018c87687a10f4e1d143a094dd141a13f4c4f82e90a5903fe2ce814f0345032e0a38071019603fc1a18b2a81ff03fc3d880cb007a032457a8b630192) (q (ReplayFast.packedGroup 6 0x320c039401b8bd652aa009c00904265082004ca250f6200242ff85f90be21aac2338e390cc6004c4fc8a1324ae2802009c03d0be217e42338e390cc600242ff86ab1342264c349910d1315002600995b50012124c2ae849126aa430c48f87b3040a1e8c19a4013802603bc3c6803d013e180c2f886150e5200242ff84910d561e7c48f89d926aa176417682f90f565c9c3c489bf1ffe112c4c0401381de027c004848f00263d0c00d969f2b6e38e4b748291052e192a00dc78d1e8600f42f88009282e262c7a182bd0f1a00f400980250042006c3c4889713350af642e878c81df17fc3e3802101de0af4a718b1d0be218542ff87c70d66027c093830881df18543e385f10bfe1acc04f80ef069d1e3630a878d14251f1e30a85ff0be21ab47a1478da8361e323cfc0090bfe12442fc86cb26a91e3604f86030be2185439485ff0f1a247c7a189d90d5a420417c8ff68f1b28042f886150a1217fc35586030e520024247878d0d2638e4b749417210256dc14b90128f1b283cbd389f88f13185400980250042006c4d0870d133518563d88a248bb3002430184910be24d5430a90c288cf243401e891c869f2c746ae834f19420c262ec830900e5114e3c5872c861700f422b8b72834f0c2ca688072834313f48a5852880ef01dc22b954e80ef310422c8c3680e701dc039418f88ce063c64c407380e6069c0d0845716e106861008a4e80e7293c1008b711512069c03982032c2e2b8c5ca98bb253a05fc5d38b9906864a940d081c1086a2e5a0d0ca890b4601cc38681a0866f42b43cf407380e608040d3803d149d01ce0398b7100ef00f40d34073834e2a2401e8a4f04062b8c3c6803d0f122a243e38ba7253a2e640bf896d12d20e0c2298b9d066e619c8cf844900ee01cc5cb9921100642640e481c702bd114e2298703007a168c0bf896f149e25acc54834308ae2d8449d96fb17422e5c39a87d288a7484c0a19867066f487c42d87e71086444401e8a890f8e2e9c94e8b9908922e5c2299887300a0c6419b47c7a6c24da447f8703243e2a1c909478dae8a2e523c4c1a7007a2e8a2f1c339124a249a27ccd71017201a408844ed8e8e06442ad85e289b700f44be844f134510fe21f803d132a1af44d1443f942a1af4501443393a600f44b94353938a00f44b242a1842650ea04ac0950ab663d2061d2fd07210256061820306a20252061c095087e0ff43a4819104920fcc30882030ab638342fd85f90bee0d4c96390ed0c8a132415082db05e20a240ff84f90006058cb3f80270f62108c06184ff158a26c44d6803d12a63ec2150c3530bd6156c0c8843f08661d2487684c928a2027c1fe82490c220a84157892f07fa1d240c8824907e618442fd85f91c961084c82830a887f080c1a7809488671e2c35484b3240d104e06f911c87eb2ffc01e8b6e812b02543c683f507fa02548a1921287eb06442ad8649012a1d240c883f50bee4b1c1f984132cfe256204ac7490bee17d41a98191258e156c04a843f09b619241fa83f3265651442cb84ed099210cc2108cce886717ec2fc855b28c22b5421992070ae21e240b1922c89b706442ad864907fa025421f874906a606442ad932b28a2165c25c84c90f8e1c0c45788e71d2a28dc4e188b100e206ec2b88495173a5d7c87b84da91cf0d4c04a83fd0ab6064499594510e92165c26487c70f0622bc1a980950ab606443a48597099210fc2fd85f90bea1ddc84780271c960afc56a8a88915f0d4c04a83fd0ab6064499594510e92165c264878b0f8f10fc2f5855b2426481c0b181bb267a22c44e187c70a4e2c5c6b747c78bf617e474a8afb11cd02563a485fb0bf217dc2f58191258e156c3e38095217a484c903879302c659fcc9d932b0c92132499e83f3320a0ff4b44830c812b0d4c2ad81910e92165c26487c70bf617e42fa8095061a0c1405a80271c96540a04ac55b03221d242cb84c90c9251442fd85f90bee4b1c42f83fd07e60a8c04a88af126a058cb3f99050ed621e249ac1910ab61d242cb84c9265617ec2fc83530ae259dc2919905027e52ea497c1ff24cd22be0c8855b0c920ff43a483f30c221f1c2fb85f5258e0c2421088af058124a631c9007201a1b5c80746398c721b8436d90108c7318e480449279eaa1b7c372908c924b1b74373908a8f8f1aa41a981910ab61f1c176878b240e4cac70047c78f161aa40c8855b2426481c99587c686a705a4909892506a6249c3c58854924f064446983fd04060d421a9c9250322234c1fe94b32916375c3bb8a8904060d4c357492582d22562490c5f51c1a141a483cbdf08de2de247cc0bb280e43942e248e79d2a464456a48df87423a42469c1692e2d23460ea82b31ac1233e0e193a328e523062a985730d7a231437444df8aae196c26f48bd9a0e224207fc0ff28e5228e6ae8dda912b1db4bd648759e1241dc18e900890e3013c2759664908b16eca2892fa81db007c00880ed2cd111ae235884490d31afc2328ffc90bf4554a59963b240d2156a59948b0619214e2d18c688c2b51e430a88d08f7305342d187b88b6f16dc160484d8dc23fc23cdcdab0e2a10a21bbc08910d106063ba9165004e10b41bb818088d711ac3cd4845955211a453b483d878604e41dd457d8afa44ca415c9b32e2a54ac94840ff82fe200c90f80fe904f16ec97d86453231) (ReplayFast.packedGroup 6 0x4c259ac26332852ca67c0831b1fb9028e26680a2964f22dc55b849715712c767dd9015064e3e42505c4d10c1a282a58bcaab08ca2b0203bc077089654ea068c0d11c612c3e31f895895ff1d1c1fb4afb807a2f1257bc163004d2b9601e8af695c72eac01e8cb295ab027c456435b83260d6c0134acf86862f62562c62915112b0e07385989567358421784712a2d2ac6298852b0c5213f43564929874a00f44a949279d1e38d423d45e39252178c3718926955317d427e88f2954b0fe423d4aa186263f3254ecfeb1d7a0b1c7e246b3af961aca161c2c3194525f61618d5080e725f403944b7858612da54bc2c31aa92a26161911e8be30b0c2f84a878586533a468c8d100e523e616188f894ff5aec039480d901a01ca42ac85500e523ee47d807285430a84039497792ee01ca076c0ed00e506060c0807294fb5d6403947e98fd201ca53bd46700e525ce4b980728c97192c03947878f0e01ca3a0c74100e505b60b680728b4b169403940c7818e01ca2ccc59900e529ce1619316808f0b0c0234a7185864ac2537c2c3156525b64b6807294d30b0c71e4a5f85862bfa52cc2c3162d29561619572949f0b0c902451b8586146a525c2c326f11cfe161873e94930b0c6b24a4385865312423c84700e5100620080728907120c039496592ca01ca414c82900e525864b08072819b0334039495992b201ca51bcccd00e5255e4ab8072849b0b0c12645dd8bba01ca515cc0f00e519d633a807283570b0c0d54a29858634da22dc2c308b528961618d5a90db0b0c4364a238586533250cc2c328450aee16182ba942760440394a0f953a01ca506c2c319f51046161841094030b0c9054233858608ca2f3c2c30bcd27f6161955e922b0b0c48a49f9858662824f9c2c3230d27be1618ba493db0b0c8c149e185864ea24eec2c31d0d2766161934693af0b0c539451d8a3a01ca4eac2c3152d274e161925893a30b0c80d49cd858662c24e4c2c3280d11261618448926724cc03949c7acd601ca4e2c2c32c81270e161968491770b0c45d49bd858659ea492c92500e5247e48f807293770b0caf849b3ab4201ca4d8c2c32ae926be16194ca93530b0c65046b585861ad24d1c2c32981268616195c693370b0c8cd48e98586446a301c60300e51a8635080728d3f1a7c03942ff85fe01ca179c2f300e508961128072845b08b4039423b858608ea21cc43900e50b96172807285e30bc403942ed85da01ca074c0e900e50b9e173807285b70b6c03942e185c201ca16fc2df00e50ad615a8072856f0adc03940e181c201ca111c22300e508de161823685730b0c15c46b385861aca079c2c301e50afe16182be861b0c3403946a78d4e01ca352c6a500e508be117807286070c0c03946ad85861ab21a5c34b00e5037606e807281c7038c03942b3856601ca2bec8e92b6220740a188eb0af92656c3480728d531aa4039499383324caa357c6af1af601ca2bfd0d90afd039e0738072931f1eac77d498b807236dc1628d7c930b0d941dd45659a6a579c58782c71e2a15947e349818b26164461e421f805e087a4bec22307f20ee20c7c1cb031d087eab6821e908b1a142ff400980122112150c009054125de0048b6a830300240c048278012209a4b9c009320925be004980a821b0024086474180121d023e9c0090fa525b60048b26855b002415640d78012035a4b5c009323125a60048a488cab002432a48478012211a267c009099d25960048dd492c300246fd40cd80120332049c0090125257e0048e2292bb00244d44415801210524acc0091419255e0048a2a8ceb002433a47f980121fe24aac00915f524460048910929b00248b549478012513a4a2c00927792506004916c927b0024b8341938012064a49dc0092341021e004808692730024b7c43ef80120fba49ac009245d0fa600483e889ef002427b493380125b62497c0092d692496004967c923f0024af9491d8012507a486c009138d1a06004868091e700249c248e780125432457c00922c9217600494988f8f00249ff479f80124fa23c6c00925f51e260049292883b002420e477580124832394c009243119c60048a188c9300243ba461580124372303c00921bd181600490a28c07002484f45ff8012181a013c009004d17e673986db1ce917c62f997b28bb31eac34d455d8706023a25bc6b5034d124e670869319b51246622803d16f9123e004858f00ca4594881802688cf19241f9445f8012165cc8c81f721ad10ce17e88f287b30bc488d434f813e3f2a19ac04130810af6109821505790c1601e895e85f31d1c108821508ee06641fb401f813e18141078023002217cc10a843305f205bc78c872b0f62007a17cc433013e007c10782150f625ab41ec401f803e023c4c142bd83a2358200fc30505f20af401e801f12be0cd48ed8932866b00f44af84330672027c10782152e321c0c1ec401f886600f404f83390046004400f8019066a25dc338960112f90cd61e2809f041e008c008821503fe05bc20296a885f30be4182ca15007a268a17cc213042a027c223842908b211944f342bd857a084c10782150866027c01282f9096e1e2c78c42f9896e027c22f8432857b10cc15e8215041e027cb56818c857b10cc04f820f042a063410782130f160092077c213041e59a4a308072804b0c1456a80728043)))) (q (q (ReplayFast.packedGroup 6 0x20d412181651576043485f4145a426295c04f8ab7028a42f4555883502d6056c2b78a7b0552090241ac795011d090604f87930ed216fc85e89192426481c027879502ca088c5d1833904822aec0868b7c828b484c903804f0ab64f9c29086a92b7205123dfc7f5260515de52b947111e2228447a88990ff623ac8f39111038a17343498509286607740a18577033e07fc53687bf27562b0440a8747106a22dc2ac870d2cb65c7a41ac191242621ac38197092dfa29ea2bbca5728e223d43fd81c511e223ac8f3891902b6081498388cd116e2a3c2ad9213106a648438f8a9f033205e49758abb158238343cf8729271d058e357878b0619021ec01855b003e4a6c24f921102c606dc0d684f1010e2e7430f84ff10ba15da48ac0431b09242e1fd83ba91533f0c825832b1df117b61328f348a5f14bc7bf825d1ca514be135825f1c750b3e29785ed059e219604f8fbc8bdb3a8c04f89748a5f027c81643d981365ff21c2cf4f1cb23e0a1b1c6850cf2009213bc99f007a2842127cdbf1afa0e146b34233935a00f44ad420ba93a1bec742917882b728fc01e8a3281f3072c3b193650f7d02b648d803d121502964018a6480eb0a2cc7b403b825a07ea018c12703f500a604f8dcd00520a1c04f82f10092287c4f68ded00520bc41438049046e17b404f8a87072601d44be8039122a5614510855b007e44ac5238df11b7e359c6f58d530266379407c8031033e02946974031891a00ec01880ad10c901d62de85bb146a10c2014c09f0052156c2b0815b304201d20adc55f0ab62fa203ac2870052093c4d182f280530a1c2ad803f22560e0c04f83ab07260eb412782f3165a00e4014803d1be237945238d411b7e359c119861718f6033c0998d0100f263ba014c629046e00a42ad803f2256082c6f28a471a8236fc6b38233091a2f8c5c780ab026601d403c815a849f156c01f912b0b7214bc127403f84ee00fc14383d8807f00fc04f855b1152385c1b18db6915327744548a6693bb00fc02882770b1645543c889dc915300fc02882770ab615841d5817687b300fc2ad93b10b72162c45483d90a59285e2c5858d17e1277614684ee8eb7156c01c8b971c2e2f121a2d47504090bee01e8bea807f2f3c01f83ab04ef027c6e642079a820d146db403f97a6081c50b862d013e00fc4ee8db6807f2f3c04f8207044600fc6db4207979e285c1d68bd304ee00e4103820f0eb6162c2c6858f0626577a103cbcf142e081c1d68d3e84ef2f4c5e78207142e18b45dc858b0b1a2fd45fc8d4305f60b9c7ad8a5504ee27843264bf98abe162c27488450db235125f6c09f1be1285e50b809f148e2fe410785610b1613ac27489b117d92fe62ad88b697eb2ee4a7d4bf18c9a563a5f6c083123d285e2c584eb179e2fb450b8a67813e299a5f6cbb9013e093e2ad8bed16be2fc41278d4297e3350428b8de497db027c5234be98c5a1cba5f0c0fb2f022f6a5e9c58b09d52f3e2c584eb0b1663442744bcb80722f166a082c71b6d2ee62dc858b0a5214ac27584e913620bfa5a9cb53007a2bca5dbc55b30e52ed61108b24869f0d3c1638ff0963f3f2458f8fee976704fc09b83bc96b722bc05c88e716b6075a5d8c16b0ae12ebe37386db1fe92eae8a5824d31f21e14407474b87ce1d2a5d4c04f12892e9e86289cd21812df62a5854d098a1b2a5b9cee91dce1b6c7724a51992219c24e6c69b13c125d681682cf1d6925c62c7858b0ac22df225ec4bd1d11226e3c2824c8f6b18a402682368573156c07ac9c9139a03d415c471794e65b322d7c22117590306060949100490c2e33f98f8844300f45288ba5007a08843d88bb4844300f45d38b7312e225d41a18221175216cc38b4221807a0d0c5d3830b0eee16bc5d2822716e625c44ba801f013e080c38b817f30fe168c2d38bab23aa2d849308c1308e6215c42d8bb10382071c0e49111243e10b4c48986706e603f40a1802d0f3e45e43da860917661cb4405870d207208847ff8409050e3dda2d7c5af01ee00f45d3830b16e6226c38b45af807a0d0c5d3830b174a2dcc2eb871702fe61fc5d591d516c24984b8a8857176216bc5d4889d0972153a5d2c03d17492e9e01e820114a12e96b098bb6955317b455449218b72248247dc34b11f5241e5b389068cef172433b400f8092003a4ebd8d317410be617c89d69747540c01244158bde105242ec01f10b92116109884491a3027c3c9443988722342230c461003d2e86a3083028ca3194400f442b8856007a5cfc2150df617fa423c55b108d059e266816688030fe4200400f8706003a4b6c6a512d906d614c81b481b7092406d44118ac2104220ac01108290c3674a830c973b51443794855813e15c4b6f9677225a3a5442a4b9b8e4e24e25ccccff007a2f822d4c5a921852e5e01c8db7059237b25cac17107812e1e07d8bce970b03a41124b8386d60dc420246c397ca00f4681433788de1b0c19b879c9703193c9ef4b7d80de009a4e1c39f13852dee8478a1896ef027c55e818d293605ca5b8cd7d1bda0b4c6db40c9807a03245fa4b6b82fe168cca99304844b08941864b6788ae11641c8446d8372484c1cb846c96cb10241b2840696c739dc72b82d31c592d6e09f83bc96971aa42984b43915e10c25a0c9c90b89211631d8844967b11241b280729677272429649f993f2) (q (ReplayFast.packedGroup 6 0x3ed217cc47705f111063ba87ae878b1ebc29e994686ff4a441bf42f983322bfa175c0fb17810896071822485570aac10b8cc517ba11045aa8abf0402055408087b885572f741758cf108820aaa175ccc517ba0f1468982eb198a2f741e28d132546436446d8e090e5a089c13b809f08e61d1c29e892d0d8a5bf463e82f90f0e119436184bf123a15840ca859688cb195c92d43c5844e11941e2815508e614f435b8cc517ba09dc04f82f9082a2d543b7814d0b461c0c1028d4925821ee44af87ed0f9a0c7468488cb11ca5ae4b7e85790d8631f432796b2878b156c0e885e90f590be65ee82f9078911962328cc517ba111c23a81551a9211045aa4465998a338439e8bdd044e027c2208b550ede05340c1930e8883080c55f44158ab6027c0c884731c96569c2768787098e11b44698026878b00f4662808f044e0f14101803d157d0f1601e8b55029a055413b85a325ca6594689843d12be0812155c03d16aa33140a685a305561f040aa42ab807a0aa610080ca84df2cfc2328b568487243457f41dd817e441a04ac7210e3602542ff41db921a0fda008c2150022008c5ca41b38ad64344c3d4197860624c4186418f8c32186c8414187868e02420bec20f042600920b3d6f70b8905667e883271f5105262e49356828b2f5c2a98bd882332d442a98b4e821f254401e873e821b085c2aa86c281f364ac83040af953e032c536818914ae070c0568abf0ba21cf405781430ffd02be55f8a570122032c53681c3298622dc2ad928d02b6027c2eb838322f215c4909860b0bee03e494d8119156e02bc2cf8657148a37a425c93d881f302441c18abf14ae032c536928d02b6070ca6188b722f217bc30592130e1e027c2e88ab92c861a4ca3e902d20c2167c0d98553156e62b455d40af956e4f5c32b902a815b1ec4048c7b30122051445b409194ae024454f80cb01f229b2048c10d1582032c5368a57015a024454788bd254502b656087390ac6295c55b865702b23244056409187f6295c0658a6d0386043c55d8145116e166c3d980af01224c9486290bb018a28bc24a8b4511b902463d983fb015e051445b810f157612fc52b80cb14da070c0488ac11572578c04d8a7b0cb2166c39c85d508de341c35f93391b6a0d0446c88c511fa1bac3a6850b0e0657743ac88d0821f295c0658a6d038609bc56040af8f162b04057810d0e724b1c52b80cb14da070c07c8a9f0122609c0a48abb097e5ba408796db09d2026c40d4149832e2b02087c191097e43049e696e92db613a405e89210136199207cd425158102be0658a6d14ae0434560869d0f0a02bc54f8c530d6e1af4c298aba815f2b0448c819107de4cac01f898512162aac1aa881c815b04341fd8a57019629b40e188b70b96166c2ac8ac10baa246448b80ad156e195c0878aab158e03e499b952d2b621c0c383871109e602bc2c2818710e61fcc29c8ab902ce2a1435486050c6207740c782ab0291059e3518415277614a4062912b0aea076a087c10d14ae2b0439c815907f6027c1b2810f0e46177422090bd130a1ed41de410f958204340c88a570e7205641fd8365021e1d2423383f30c82191c35f8e0a821f032c5368663021d056645b85cb151e05f40ac8752821f1dac55b8657116e166c5608739013e2464087874d0e0642f44b7868d15722c9c0b34145821a295c3d992c7011d043e3ec8ac0821b032c0ad8a6d15821ce46d18a56819707fc0658aab021e15f2065c10f1582043445b814504862a7c0ff91ed02b6032c5474243821e2b042ea810d116e156452b81ff02b6060c9d089b50fce1f3424a889d11ca12e4ae494470c9e13a43f74145821e2b0452b810d116e2afc0ff946f02b5043e08688b70f26295a086c10f15820434120410f8f2a295c0a2808e821b156c04f8a571232043c54f874708ee1ec40cc8abf078e2a3c4db8aab0aee2ae474989491cfa5a7455b856f0cae29ec82f83f91c8e15549c9861515760d9c086410f8b8e11d404f88ad03a21dc41e2855b021e090c94285da8487043c2ad809f12323a4c73e81451582171c20f877103a211d42679285139e1d140c991dd242905163ca81450f65043e1e281ff013e24642ad82431582171ca8488ad08ea1ec4a4f89cf055224e4005810f0909171e3d8886a8afb056c5608a57106a102c3d98145116e1efc47e8b17193105163928144843321ac54f8a57157e174455585c703fe29b410c8a8f24e61c3c47588f122222284231938127c908662bb8ab90ab6295c2e8816b07f62ec43848219253615f424a91f100e22adc56088f50cae167cad3887b1805171e52b8abf155622dc386859b0ab21d842e88577165e2ae447588f50ff622642b381ff092a29b4a1993dd018a171a435caab157e1d8445a886b116e2cbc47581ff22224eac53648b5957e1cf452b815b116a4a7c45b48b582b62afc3f58a5690d72aac55f8a5703fe29b471f93aa8f271ec40ff8abf228a056a154c73d0e06295c55c85cf0f6207fc55f815b0d26168ca3e414594ae051441a4243a65223fcc90824183fe056a0a2ca57028a31ac909816b02b6090441b895d11690906909816b02b6059412092111572173c48c9207009e156c3ca81c5048622ac55d8a9f021a32444c990c10f0a27344b04241a4222ae42e789192426481c027809f217a1e4c55585bf038a) (ReplayFast.packedGroup 6 0x9440174265813e2b6a128c003065e414a099cfa5064e3f32075c09f06720c340178169013e0c7c5809052805f027c780802f01ab0c847f9402f813e00bc780802b01aa277c1988fa504f640b206ac09f05be0c5a01ac02b03f500be04f802f061900ce0158350805f027c35b8ad9013e00bc73b8f01103209b2017c09f1e02418429a86b70db6419c017809f1d8a4184015905d0a62150c28990c1159900be310809f1e020cc48be8fa48057027c0198ad9013e099473b80350066419c0158f6f01d63c0402b9061005e0ed40d389c91bda12dc4d78a6f017e1dc42e24035813e00cc833802b1ede099c13581328067027c1338ded006617ac01a8fa504fe0944129806d07c240b201ac09f01d63c041da8ec500563dbc01a80330c12188482e80d51cee0974830820989a6144ca8c98c881ab027c0758f0104ce20647d282d3013e03ac780826710323e94019832d0bb2414a019c09f076a00ac0d3826701d63c048be8fa5006641b453c87ab065a414a019c09f01d60cc4780402b813e00ac3118b0701aa3e92015c09f00663c9c1339067005603547d282732d1240b2015c09f01d63c041328e7700560ed4762862f20ba1354c6487d110ce64cc83040d584ce082404f80331e4e01341338269046d00ce04f8267057e09ccc7880332a722b62019c09f04ce0afc139912331e2419c7e683b51d8a00cc01580eb1e0202a473b98f720c20cac26b906d319254dc3e8806b00da1f6c43380d53266142418d905c857f027c7d28267057e08261a58208857f027c13398f704d30a1c8164265825e099a104c09f04ce03ac78098f705b62aba015c09f04ce00ac099c12f1ced00ae04f825901d63c041da8ec50152099c02b802b04ca419c31182691f9a0b6c8918a3b11d2275411b8fa520da4174006804d041218d42468f27205a0b0c1c9906f2042185c09986f506f21f0c337883910220afa134c09f04ca419c0758f0104b263c41928fa484cb027c12c80eb1e02099c132902d1f4a448c1348fcc876b04b4133426d86623e92134c09f06560c94194906d1f4a554c8294267813e03ac7808ff304da027c13383b51f4a3fcc0758f0104d20c24c4e87ab063a414a134c09f01d63c045138aa084cf027c7f98f6f004a0c344cd826720ce09a404f80eb1e0204a473b906100ae00ba133c09f076a3e94012830d1336038c073932f313a0d8c7b78ff302fa03ac780893f1cee015c133906109f2635c82e8621226e1f8c3ba91312c6a1f4c1418b0489f3027c51e446d8f1a23421dac09f01d63c0418c8ff281d7027c830811f1d8a11b482e85130a62049c18480bb061a3fcc0be86df0afa0cf41a0834320da419c63b952f01d618ec3618623044a0ed2075c09f024e047c1848ff332064cbc075905288db027c093811f061202ec18690611fe605f4028862f0dbe15f483690670c7626a4342952f21ce455c1dac10903010c6e89693b127a243b218bc32b1f990b4e198906c84db0c84836421d813e09841368fa53202419a0b4c31b1f4903ae18b8fa4801f027c01e87710f62163c00781fb01d605a41868b190cfe0aea0b4c03d0f62163c00781fb01d6385419e809f007a3fcc34a8abe81d71dc404f8ba1061203ac08b89ad1d122c3477540ebb2562b149aa84f930d901260b49178801f07ec04f87710f62163452180fb0092003c075943d16e103ae04f87710b1a1ec400780b501d6012c5258a4301f6012401e943d043a0b4cb2782ba843b027c70483b513fa087478b400f813e290c68f80fb009229a452f803d004a262c28d8a230a4e203c4e9887b115e29c42369709076a003c547446d813e27f4af34049813e29a452f846d15ae28640248b43211e176c549875b148d163e0ff858d813e1dc410281d12e4e2d0404f84750b1e16344e8928e917b027cb9381d10ee2156c5a048b583060d0c4e548ad813e534a44cc09f1316288a43dc09f016a02cc4c5880e90e7027c2af898b042619fc2ff486b83f6262a426d93909f6045a41ac09f0c0e10a40e8847e903b05fc971430f861e2c72213c427022e075c942439984ce0e6479d47ffa9ea1ffc6c08e2a8fff09ac48747fb9062609a3f9c34b0549034601a80d08bdf1e7c997437d8bee17bc3c68994805f00bc1be47d980ea0bca3e0cfef1b423fd22f9c5f30c021aac0be47bfab7208123dac67f0d591e4e4e487148e2308843ef424d8e22027cbe5855b0e4253bc12685f132562a244a089370e2e1b6c585473f813e1cfa390d7cb013e1ec43c59213240e013c3908ba1024e1cfc5d384b30a421a745be473f8d9e24a449b47218a4e2922388c09f14861c1e0fd8ba084b7099c12d8e448aeb15d47ba46e386d6009a36ac25f1f191b4638d87210bfd1b0e34291568d7b1af4372884c8d7b417c3718fee8c633fcc83386dd20d9182e04f8fde89db1e143c583bd16b613b43c4434f869e3b0a2eec3c1003d176e1cf98228b8f14844188d2d007e4eea2bec6e10dce3fca2bbc0b518150b4e169906e87170e2c78b42d39ee60b4c7fb42c185821b44a3645759f56096c7fc45418a82412436b90408a831b8436a90448a2b09142898515207d14e63d397328a17112c87e44ed89fe34b2242c1b922ed11b60148b7a88cf195c2cf97e0848f091c0e28540848f091c5bc416982d22bda232c25d1cd90c3e5948315061e))) (q (ReplayFast.packedGroup 6 0xa541498205214e02544b48973143a044204ac095142a276c4a1943713cd03ae04f80a10d5202c40018009000e069c073821501d61c941cb820501d20384853896912e614344bc81118cda4272075c6fb31960dfc10240a1813e1aa405887830006002400381a701d2028410a893b01d60bf4c6584432e160ff409f8611250a42943678ad881d7027c35481a701d21e0c01280070012000c05880a1042a24ec392839730c24f0485d86cf037e0a5c56c40a181420ffc1dc40a183fe02841fe892b023a036e04f877d1e3d028604f96a90239008637d802080d731c401e8b8a80430e042218723072e2942001c7b1013e01ac00486a9034e039c01280db013e02843548025034e001c004806b03ea000c21583b907861c8c3c180e70d520d4423d892707c60f9c33a8973320625e401093cf052e066a06dcaa506a10286004926680d70024933809f0d52009400181a701c203a400f81930012001c07381ff019a028420484052dae0a4c13d83dd07a225c44b5935112e6131c03540a1813e07fc0fa801f16ee5aa405082fd28a2187c5548b9e819b088454740a1813e07fc0fa8b772d521e0c17e928500d7640c56c4021b13e00641f78a1700d5002604f86a9034e0024050809f00421c943b580e901ce1aa434c84290e8210bc2de85c10f7e19cc9df909c8143027c01080090e461c940038aa30e061dac35480250672069c07480e101ce111c00180a1042a0dac2118973019a081433a819332060d44c4f8093173e4efc264824b0a5201bc2dc8ad10e6a032c5ac96fa819b07fc00480a10ed6108c3d883be8143027c00480070d52069c0738025077235842de85c10f7e0ffc1a8406b8992165c035864c8013027c35481a70012074c3b5842f003e03a400b8b4306e20d640ff809f0ed600240e9842f003e1aa40d380e9002e2d0c01086fb0ac24a1400380e7221608143df81f90f62148c36785710e5e187c2a088a88013027c01086a9034e039c0048205013e1aa40d3801f12e6001c07380250142027c01080090ed60d64b6840a1b0ea0d42004c09f0ed607445594007813e00243548007034e02840ff91748013027c00380a10d52069c07480e101ce1ec4075819312e6036c1d7899500420df40ff81711d26033400484c921da1d24c47935508f6024401e875512a641f483c86e120f5036e4b980e101d2064c0ff809f01b605c401083bb06fa3a4c06689f1154d03ae04f86a9000e02840d380e9004a03ac32881ff01b503ae04f82bd0f6203a40738095142a027c15e89e706a20ffc1fc8171128622ac4ed40958f620ce426d407b813e111c214892a800f027c05086a9034e03a407380250f62001c01080db033e025486d959b07060ebc1d184cd035a06dc6b084290b7a000c5ce90c50222084403d83d901d501ee30086c90422462412c843f02c23b6470e807b1dc105864d682330609044607080e712e650e4ad795e4812b027c35481a701d20284003802101b61dac294909d09fa3584ac88e97074602540bb40eb8ffe0d4a058c09f00ab1aa40d380e706a20092003c09f0d521ec405081a701ce009400386cf040a06e4075803d074a40ba003c09f01ce0d4412c86a90f6211f407098dd01d213ec85d98ab040a321434d819f037206dc0588995250a436cacd8e85046a0e0c26690bf028e04446988d7f00aa001a058c09f0ed21e0c3388aa70776063438840a1813e1aa40d380e901c2039c01280170046158409b81391ac21ec455480a109f64a143c180b102222df2058c09f0f6207fc1a88767067204cc9aa84c50bfe20bc0b9899907f2614c05888ef106e0244244885b114251dc227923517cd04ce34d86cb0c86209a08ec08f0b5d028604f811d026e008c2b08aa90d521ec409c81a701ce00941a886cf0142023c075829515b1028604f86a90f62069c073802506a203a407083f9014228aa08ec09f0d521ec409b81391ac2069c073847b1b8e08140b081b9011e03ae04f86cf12a640ba06dd8e902e1035609a8171127606bcc1440a18e4a02840c88461121902861a880a107e61d2449e8909016300f404840a18422092449e405d89ce19aa019c09f164100be3b886868057027c015805d20a602843d980b10056032c253803308c611a45558a9f013e00ac52b800f157e2464065802f20da1e8c10298bd082a212c54740b1813e00bc836802b00ba414c05087b30f4e37b401e89bf1fe6112c22b8451106e129c52981d12e4e06643d68a39264a4772050c7b1012200f422c8a6280bb00ac017844700ba1ec4048803d14c65bc44828861090e00ac0d8809080bb027c01787c920d900ce04f802b0196045c4d68f00805f01740158035013e00cc7f9802f0d6e028404f8630814309e40b4403594f600f45264033805e00cc01a82da8067027c0178fcd006609cc075405d813e028401780b100ba0b6c7e6405d813e0172058c2590056277a02ec05d06563c02050c09f00ba0354780405d813e096402e8e7704a208747f9405d805e036c35b802b0162096402e804301420474c29947a81b7027c12c802f005637b406d809f005e04cc04f802b04b2010cb29805d1bda3fcc1848013031632247d2826320ce40b40da8c8e81b7424406d95508267096401589df05b604ca128c259006503ae1938fa4805f027c01780eb1fe609948b98fa5013e) (q (ReplayFast.packedGroup 6 0xd8a308c09f1615182604f8b848c0f027c54a40c1813e030224dc09f0935180604f8b628bf7027c54045f9813e2d0a2f5c09f1315177604f898e8acb027c2b245db813e2a72076c09f01d9176604f8994896f027c25b458f813e2a422c6c09f151915f604f85f881df027c077455d813e29fa0c0c09f0301150e04f879a8a83027c53b4529813e1e3a292c09f0edd148e04f864a8a3b027cb68451b813e1e1a063c09f018d0c8e04f83228a1b027c6fc41d9813e076227cc09f12ad136e04f8daa8993027c6c1448d813e3582243c09f0d5d120e04f899888d7027c4eb4461813e1cc222dc09f27b50c2604f830888b3027c6af444f813e1472221c09f2e4d10fe04f97048863027c78c442f813e2af2216c09f21790c3604f830c8857027cabd4429813e5fa2213c09f139d108e04f94f0882b027ca7743f3813e53821f3c09f17450f8e04f8ba087bb027c88443d1813e181a1dac09f1d350e7604f8f3c8717027c7614381813e37aa1bfc09f1f450df604f8f6c86f7027c8324379813e41421acc09f1d790cbe04f8f9e8643027c75f431f813e413218dc09f1f8d0c5e04f8fec860f027c77e4305813e37ba181c09f20c50bf604f8ff485ab027c73c42d3813e41a2166c09f1d8d0b2604f90548587027c81742bf813e3ca215ec09f1af909be04f8f7084db027c7a4426b813e3da20d3c09f034d09a604f8e2c804b027c0124267813e407a132c09f1fd5094604f8d2e8497027c6f04249813e377a11ac09f060508ce04f842e843b027c2164215813e3fc2108c09f20d5081e04f902a839b027c7fb41bf813e40c20dac09f1f0906ce04f8fa08363027c70941af813e3e4a0d6c09f1d55066e04f8e56831b027c6f1418b813e3bfa0c3c09f1dad05de04f8e8882d3027c2184161813e10a209fc09f1f9d04ce04f8fc88243027c7db4111813e393a074c09f1de5038604f8e6681b7027c81240d5813e3baa069c2d50055033604f8fbd05923f7a04ac09f0e263b02037c6950055008e04f82068023027c6ac400b867a182a003c09f01a6008c066852700161e143c586a3012a001c10187b1240e0044096811f0252262c6af94f3175e2eac06d86550d9d008e04f80cd01a61a740038ba10f621cfc27d812716f9002e066878b01a602540038023001618ec71996cd052a177c023883d0ca20f0c27d84bf29d22ea4907400b813e008c066878b01a60254003800b2d9a462c14a865100de1e62005c0070046002cc7b406fa2fe1a8c07280df0256048407089711755002e31f85fb0bee0334011917f0f0a1e2c069869d012a0a543e38297107a0f0c037852700162552037c63f26aa001c3d8873e8017002c090806f240e0352011c09f019a1e143c580d3012a001c5d0898b10f60394407802301b6255422d80e10cd65b344a3824b0c7618fc31e829b073a0d6c1ff81d701d21c840b840e9813e2e841e0842327a6047c07483a51f9e0c94075c09f1e0503a604f834716ce3faa070c78b01ca008c3c280db12aa149cbaa40db826e10441e0402380465a64b5080090ca25eec1ff817081a7027c00387070f62001c066878501a6061c29280db101e56e40fd80e1007a032a070c09f03ea23bc7f540db813e21aa069c09f0f6203343c2878b012a001c0fd8ba11316226443d8a0d101e0f0404f81fb03ae0d94211818708d63faa066c09f004a069c01d8006814313f40494095813e025405087b1000e080c2ae80cd059a1e2c5bb40cd813e02541018007014203345d08025131603943c58785101e62bc19e80da819b001c04a820301421ec4096809f080a069c3c58785049a08040b989071e320f44584409581421ec400380cd0f161e1404a80d3030e036e04f8f51071635a2069c09f11322e82066c09f012a0092058c09f111d02863d8811c812b07ec0034055813e12f424d80d306623a6a010c47332b1001e3d88006801308542ee4007813e015404f8003132a1d9c3548009000e069c0738021040a027c35481a701ce001c0018995004a1da407480e1012a0f0c1e08295042a04cc56c4095813e1aa44ca8769003e03340998abd052a00e604f8ad88043120c0108ba5151d008604f8abd1e320ff41bd4003813e002400386a9034e038407387830162025400181ff109a5a4c213869b212a2eda001c09f01421c941c180950d5202c412c87030012001c0d380c500722cc4010800300e6036c59f8b5726462cca06dc0db178e2f7ca1b8bba81b706cc97081c519a1000e10a8002804323bc137856b036622442da81c523ce0c1c6794003813e1e0c00180090d52069c07480e101ce14243bb80208073027c0508725070602543548025016209643c18703000600240038339034e03a407080e70a121ddc3aa80db08560ee4010c03901d600843e2981e804337cc010820481d735fc0754039807203ae213802183e64a145548dc70041036e01e83f90912216c450947721365bec2cd8af28143027c04a86a90f061c0c0018009000e069c07080e7019a02843aa80db05fa110c21398df039a4a12050c0a1011e2baa050c08f178e4cec5ef4095813e1aa401280b10006001c0d380e901c2039c05080eb012a0444b5480cc8223007c13d8293080a076c4868591033618541024095813e03ac05086a9004a02c438180030012001c0d380e901c2039c39280730772) (ReplayFast.packedGroup 6 0x8b445789348337066c13482c502210a7e458829f00691cfe1b685f88e67136c10e9483115d1cc609b97c6862b066c088831505a91cbe41887218ab600fc8954715812e0ba2389c4f105d11bd65e6803d19d916a63a381992639125e24b82e88aa312fc2a387470fa5151e046934a88e31dc44af44678ee21ea43d386991145105e0e8847106ca0872207c4fb07134f3417443538aa200d216ec2e9042e043425d8466832f295c174820315d6065c5eb855705ba2f1c3d88bdd0d265e9c5ed82f517765c5435b95d317b21b1c7418b3722190bd617486570b3e1cf4a2392d511c60ce48c98f41028615c4b6f912d090d0b762a3819705522de4101875115d5065e1548b7904062bac4c186f517b213ec0cb87710eca1db45e38bdd05ea203435389590f3e0b720cbc6f517b213ec1548b7904062bac1748353048e2f1c9f68803082e00d42a38bc727da200c90f880123a24954231817f05ea1d84073880d06961a342d4855b032e088c5d6840f0ef60e24a5445a997b623b42e4877886a70ba41548b790dea2f641a9865713061ec44af8a750af10d4e2d48bbb04062bac0bf86571306236446d88e111c6444486c88cb23264fb44318bc7006a1ec4b8a895f17ba1adc5ed82f706a649445d645a984062bac234944711b244449f68a6531222f1c0e080f70ee216a237ac2a916f20ba426cc5550976195c2cf87330f961b04445888710ee231426c8d9f092a1a3453e42a986ba0aa229cc63f0c764d521aec6f5007a0d741008a5286bb14e4174961b040211dc0cc853906ba1d8401e82e90cae0ecc52e88b70896582c74183788e23195c2aa850e86bb00f43d8835c8deb0ba439e974d247614e22eec5dd01d51b2632b82e88a731ec4154803d0a720d722a3c7b117b914e6100883704020ba456a835503fe032c01e853914a6056c39e8183288e23644218d8a8a731ddc0cc8747252226dcb8a8547044214e4876870f0e5a2fb2361c22d06191abe18483e30c521aaa2cec3410069159e38188d0867f1a4c01542e98fde0cfc174803d17ce159c3d88be48acf080441182e9007a159c1018aec8acf0ba401e84572c2e16bc1a1833f17ce261c4c4987f02fe16cc5e492a5177a070421a43538b3a1724200433fac260ba63f782e904062d32174c7ef067e05fc5ea82e919fa0d4c68187ef13ee2d1c5cc85671a022d24a158ce91a0a4a3465e841f0d8651cc401992119b20d9421a84732e2a136c0ea86ae8d87107c2ad87ef13ee111c234842719b20d94b8a84db0d5f1e7ca418b9a8acf2f540bf83532492340a174cbd506a6340c2e887ef0ace208c0e186c31a0216740a786af2396125465e82e90a561c5406280e7119e0bd4223846919d210dc66c42e9829e174427d8b9902020ba2361c567104605fc5ea83531a062d24674942b1a0a1b0c73e928d19791b0e2b3882317aa0d4c681928d197a1fbc2ad89f70ee24af44af8b99129e200cc908cd90e8e0d94486847321522bfa357c567104605fc4da8bd48acf08043f743f58f26283a1a9c7ef17aa1ec468287391b460cfe1008c42866f13d4227426582020cda0abc9b724a216ba035c58b130100d6132803d14f6099401e803504022ffa01ac03504ca00f439c82031b462c4a01ac265007a055c63b803518ea5c8c33585570a1d00d6132803d18fe01ac6368035007a080c1008b1317fe4a3419f406b84ca00f463f806b067f1ec463e406b84ca00f419f8265007a055c63b83530d261ddc58983f500d662dc015911114f65f2c35582012a2619f45ff93cd31324d9a1fac265007a31fc1a998a907ea1d1cb6084f687eb099401e8b1318de6484401931517fe080453d435384ca00f463d83f504ca00f419fc20314f5055e132803d18fe055c3d88c7d0ba20cfc1a980fb2b2a15642cd86af03fe2ffc2b387d500d5159e2eb859b0ab200f48898c6f0e7a062498a880110064364450887d0ace1d3425c92b28d5f00f463e83f5a28a2c4a1a9c265007a1ec463e833f06a6156c94d849f242225240b583a3263231c456a8771257a08140418910867f00f463683c711262c4c0438c7a82af099401e8c7f0cd6099401e972318ea055cc7b835101ce143c2aa8c7916d24c941708127087d055e132803d2e4619ac3d88c7d18ea0d4c53d82031626143c10a86550aaa1b7c0ab8c7905a62f8410087ab0f46257c5ff837908c601aa132c2650f622e4cb098b8c84cb2e34361806b0f661abc13283f5253a1bd2132c20108ee0d4419f844b04c91b0e3d986c316de1c4435746c38d92079436182048e2307fc383cad516ca20aa361cb8d06861abc5c8820107ea115c101974515c208840bf970108691abe5c886af0d862e344b18967068616cc37aca4d04062b82364c20314991b0e5b7820114991af61cd819b09a60c5a140c281080d1abe5c4803d18dd025604a802a8d47083c1098006848b40ec821851704891a1e87381a68ceb083c56286cf190a36bc30246378d9e178a04fc09f0c6d19c604f87c08cdb027c54c4655813e1af22f9c09f0be5089604f82248c67027c319464d813e2ad225ec09f0979192e04f8bca8c87027c49b40f9813e03e21a7c09f069d05f604f817c849f027c1274197813e065a1a6c09f069918d604f8b188c63027c5694159813e056230bc09f163d059e04f816682c7027c0b14363813e))))) (q (q (q (ReplayFast.packedGroup 6 0x5ba410184eb0f162eac08f84c3240e1cc400480d5000e1fe48b140d580ce1cc40668a4f0432116415f80d505f90afe1a386df028a2cc408c814f057d002e0338197144a002a0cdc78b0c0a0ef41b68d2282671af40cd84590266134c162826a819b019c015865503fe266c0338025144a033401541338636134c09942ad85f62542033c067061200ac0078131135207fa090c659006904468b7811a80cf0b3c007813100ce0ab408881210e2e0f8c474828f058e08041f1912b13b2014407788df09d90b1e1f186290c960194b4e412180ce0b3c1f1811111d20a3c156852113b2014400781310c52192c077865f02421a74479878d0c0a1e2c0f983ef07b2029c18586fd29ba20d2090c111059e019c1f188e904f227bc0904111859e0ab41f18ab1001e0ab4167811105d2367403383e30c5203bc34e878b259e39442ff820304021ec427585910e02270c2b2884916a62cc407d91db17ed0ab616783e30c5264ac156867b31f1044630b86bd07fa134c0d882c702210ab60338a4f059e185c156832b05d21af418a84d307fb0c84163831a8657019c4dd832b055a019c527800f059e185c09883e30c52192c077828f31f219f49e685c503e61e2c1ec804d0aca484c5af80fb0aa62fba1eccb5b04750cae156800f026201a427542ad80ce293c16783e311d209e4090c33d0241019e0078131059e0f8c314864b01de065c02889d900ce44b49d893d10de6029c156832b24d20f3e4738789017a34b2195c06732550ab633d878d0d65019e16783e30c52192c03382a38b86226a033c2cf07c60d3c30b8067158a1b9c3384067801e04c40cb82cf07c61cbc0f989d900a223a407782ad0546019c13a878b16b50a8e007813103e60f8c0cb89d911d20a8c1fc830b925611e42ed42ad832e0b3c1f1872f13b20144474834f0c2e003c098864b01de0ab445780670dce0a8c338839332060582167c9f9001d06d63b288d0824306d4090832705f90ade1d687ba84f7069c14382ce84c70c3431280ae848311e485980d68433187418540d581aa0cac09041ff84321b940ff421987361b6418141ff8dae0bf20efc2070c16098c0d741cb873608542688316832f13c433682e880b7016c908416ba79645142d8415d832e057435b86c130a62f620aec351006a1ec41008bdd024e04bc5bc90c50cb22f64080815d242229d478689a51e1d057601a86590e064c6424a849f02922f6a0adc32b1d15055e1f1863514b1052e20382230809032e27782e8815f0c34b2c83e2815b474c174409185e614c2024c4bf05d100864d082c1056e6302007c0af029602440568abf019629b452b8157151e4a340ad82192e2a1c3c0078a7b06a219641a082152b960732007c14b0122055c1138a57015a2afc0658a6d151e4a340ad8219001e02bc239851b03221d1c48c83fd1c8e0084024884a82af052c0658205015a02bc0a5809122260862056c14b015902be0a580910f62052c54f80af02b6032c39e8a6d14ae070c55f929f014a22da057c14b153e032c5368a570386055c05798d914f5055e0a580910f620862057c14b015e2a3c1ff8a9f0122295c0658a6d001e4c5440090d902ae26cc4148703028605ac45b85cb0f01055e0a5809103be052c04880af151e295c0078223153e032c53684690e7a062498a880324420d541e7823d02ae0db445095ef0ee22464384874d0b36167c45b82e90ab648dc1ec87c70a0a600c339802682af193c32b83d905d1052e0a58837007a1e1c0a58837007a055c0ad827b116e1ec4530978b137e05720abc03d029620dc0ff84a70396113497e8035137e583cae1857b12b60d7496e414b829600f40ab873914c5055e0a5803d0e7a294c3d88a610482056c29f827b094e055c45b4241807a1ec453081ff222630120a5c03d08860904529840314c61ec45309431116e052c25382052e8a444c1104241888600f4120815b0806298c13d88b728621ec45304241807a100c53181ff0482129a221c8e510c22db21e4c74d0d1a159a1aec64f0cae492c174424188ae00f44df87710e7a49140c4885710b62d84bc991111086228452e81c131ca0f2491a80f706aa0ba4866821c833328dc01a414b829620dc0cc824082970d743d8814a86bb00f41ae8a5b03a229846cd833e86bb074401e89090ab6052c3b8835d03fe11d456a85c50bd24af4908849f2536371c37f84fd074614a4049931884f7066441b803d1212067c2ad8771040a0d7423a844315aa22f428d82b5137e122c42d992114a61eb4383837306e2024a0ccc78f081600f4484819f0ab64a74253835d0f6209ecc54853d0e4e12745298747033211dc2d4899323f2165c30a87291b8e009c05c8d708a7b00f43c7929d094e1ec4530835d240e48442528a5b28e21a4c478802b2a261aac33d938f3242294a13dc03d14c20d7441b855b0442089cc97820b10a2294c3a384770b52264c29e82f9272647e43669537137e595413d81cc8f1f00f43c3d1c914c51df62ab83888edf311c01e8b7e8eb710dcb8a841f0eb617bc6c98034814b6484052476da62a1da6c9088028eb7107cb8a8365086e17bc2b7824331520ba23aac7472e2a11cc21a8365086e17040ea87f9308e076c3a8d51d265d1d26577803d169d14565f9803d1a21091628a82448e830a6420343e788160f9a117c20f045e) (q (ReplayFast.packedGroup 6 0x33e05282a902aa032401e800f04062d540bf82e9019e3384a2388e323264e84a54939101f5033e3a380c9007a003c1018b55014a0aa40aa82e9055609dc0678d13023a14ac0628d38823b003c05282a902aa0ba427d810d89b2085a067c56f08aa15c4903803502ca0e8c6fa895518161e22052c00f019200f41558277014a080c067810d01f6156c24f8e93128239f444a81a10bfe137499584ff12190436064803d001e080c2b440cf819200f45aa810d19c1029600782010192003c0aa803d04062d540678d3901f6070c08e80a519c10476064800f02aa00f41018b55019e342469c80fb04ee154408e40ff83864c1440090d901fe5bbc54540cf8192055401e8b550386033c9828803114205fc684800f055609dc0f78217097e04cc670840d2b92101c0acc64f068904ce01e85512cbe344a067c0c9007a2d5468480cf018a055400782ab04ee111c2348ce108c62d1c67882170ee210dc21a8365097e0ad42e087330a960234116812713c60c3208ecb47042d04360c180c9007a16ac6898559274226d43f387cd092a2394ae4864f23d213a410b84b90ba62272079c5d3134e1622064c0c901d3080c00740c997ba0d0c0648bc30e7a2bd42d180e917ba11440c188b5248a0694b7d835510b616bc381921f2d921692074cbdd067603245e1845115ea001c240807103450326064815501cb080400740c995ea2f74064929d17a103265ee81e50686115c57a817f0ca60e34239877124c212240e0885b086a087490f85af06e652a446b814322f2032206bc071165503562ba8b351ea503362ff86490e7d02fe214818081670a943ae8034816318fc31d854e80fb2dd401e8c2880f700f456f4075853a0d4a033c30d004a019c30080b5025229c2033c071000d015e1cc838480ab0dac1dc4047860e0c0c19881b2806304bc0034009a00213548034007801207ec003812d0011001e0338031008e061c02a826d000e0c941ce4007800e015c0cb861d22fa002202ac0570cfe019c02382bd000e065c52c8a00808f001c0cb804700ae272433f80070a5627ca023c00900ea011c02a803100ce12f416580070636186c5188209082900c60188008808f0024023803102ed011e00380570012065c30e80f722fa0ed402383310599015e02a800700ce28c4004802b00f6065c2c68a8309a621bc3eb80b10166181c02b807500f902ce8b998f7076a096402c807c816300ac541886f0fae134c16b80b10c0e45ccc7b839d04b22b2a058c61300ea082203dc32105ae09aa033c00700ce065a03ac25931ed019e03a800880ab015424d864d000e00243ec819680ab015433f807b00ce280203dc007032d019e1288a5880ab06c40158007032e002416b807504d1001e00380d48017002c32f87290f1a1eca005c6f30f1a1ecc3798728800f0024096800b000e019c00488d10ed6015447480510c5e0a2c46a80392f6e12ca02ac1a7135e0152033c00700561a5434b82ad00124c9429693c30b7227240d3863111d20a2c08680390de64d32005c007005618ac03d81a70166002c03386fb108a1324370858c80cf001c03d81a70056019c34a8697055a02cc00580b1096d02ce36b858c80f7001c01586950d2e019c156800913b223a414583a100f600e435a80b1817e26bc46a8a6f0f56087203dc8e90012001c13d40678c56001c0048067041e2764474805104e60a1c14583a10e4a4efc89b93250a5a00e49e884133206272410080d700f60fca033c7b1000e069c53780558056163436b800b859a0b5c1374007800e0154033800b016202cc4de886d0c4e1e3412640b38c4e001c00489e1016223a4139828701c9001e03380d5016201543138009093e12ac00382e9046e09cc143828b0cae049c05987b10cea0b4a05bc9450a9902ce32b80f301d1019e02a992b0956189c54480b100160024033849b05aa08dc145857c80cf0154c95849f05d2189c3568a8922c229cc06a80b10016002405b80b30cce019a059c009016609cc093865705a60dfc198818a816f0ba447486690167105426b86108163015431387b50ab6296202ac00b0c4e015489584b5095e003429081ab00cf0ba420a80070936135c2f383a70c210156004806700aa63dc0058627016e02c405b82130cfe2bf445d80b32579015600481fb019a16f43138067016e015434e82bb000d015600580090c4e019c0668127218a142426687b51512105425e86430a6a1b6c10b8611023a096413f89d302b2015438680fa823b63dc00440cd8c4e019c05b84a3046e08ec06687b5001209cc1438ac501c903ce198837e81cb21940d7832705850336004828b27a20a1c139820f0f162ecc379860507d21c043b989c3019a009c0e7847901bf24ac06d40d583f60022066c78b17660054261819b06b607ea05bc5bb054502c639780b1106102ce2c5855f0f8e13ba033c00b0c4e00244f0992b10da568cb1993b10c8610543c586db0c221ec48c58295085e0f0c08e400980ce0334004800b8096149c3138e17145203cc05980b7325621b43c68d2c8013003c06680670016065c30e800932561ed435685f101ca037c10185eb026619ec0d082e912821cc410084eb22ce10444e983c108622ed41108e090b5e306493a8b308013002c0668067001221b4a1e8006801303340cb861d0016003c03388732d9a) (ReplayFast.packedGroup 6 0x4ec489680510c5e1c8410780190022035432784e1017a2b2438d87250cbe09e430185ff10ba031c17280d90b2e044c0a385c1232e1a2c3d394bf07da025c85941478032083c028912d01aa02f456482790cbe00449d8871b0c0618bc2ff872510ba031c172864f09c2036439085970226423c11886831b7a051c0aa83c510f208044948077206d05561f687b10ded051e89684e10e42165c028820f0f521d2c0a080272bca07e48594113822612348bd82328227170445781d30d1636c4af287a7128a1b3a06cc7210c5e217484782e5041e17fc381805102f6064c48680d90a3a111c1f283d1038217042bc868b11b21adc3d5911123ce07a4b78839081b31c848478051041e24340c9859501b21a0c6de8147023e044a0a3c479125640dc77a83311f290366028820f032604ec0eb40c7a76202f489680d5159218bc10780110cbe1c9442e871b0c06031c028872100320c2407681dd054216dc06c80650276009a06cd3b1017a44b406a8ac90c5e083c008865f0e4a217438d80c70c060c2415085ff0d1210cc390801901da09e427085970f6252fc2f083ec817b035406380e900a218bc89693b1041e0064008921301b2455432f82790f1a234434f82ff05ce180c0768155129a1dd437e80bd315e34b205ec545017a3e5c7df8327208902f6008869f017a141c2e0848d0a8a003c0858241028e3f8436f903682ab44b49d880e90e42060487440d9a762014490980d5018e1c8400c801101b2234417f80ed0022088c10797b500ca0f3a06cc011044600d406a80c70c5e083c00c87670f1a1e1434086412cc20364099c6e50dae3fa206cc0d91f2e09847f140d5a25a031c00c80d50f165edc2f1412f82aa0c2206ad12d00324f449d8862f242644b4074801901aa004410786f312da0e7ca4e40ed8262003a06ac20f01a9031e00882db05e20bcc89680510c5e1c841078019018e2b24468842d0b7e1d943c684c10de629ac31e93cd08be24a403b847d206d035646886f30f19031e008809b8696003a04bc13303e65792044c7450b2d006600c8089276244b4963809b10bd022600c8045012e4d643c580110111025e00c8097107606dc90940978032011400880c70113025c29180970111031e00c82af1635022604d83508033031c094815700320224063c0c70032055c022801106a2148a063c00f008a004404c834b0252031a04ec3d707a90226097830c8033055ca80804500221a7c352883b326a138c0c3926903160e5404e80d50032101c04482930f1210e407690ed033a073c2ad80110d3e07dc8ce878528c607741f140ed8eea08142ca8011039e11ec0fe94b90a81006600c80ed05264cb206ac09d0132101a04ed269072a156c0088c9107f20f8401a809d0106066c49286030f1243b44c9843907b6068c06a87b100ed068e0418e548337020c72a8213025208d204ec0111b9e027400c8924831720ecc9a818702ae00443928651164649a42ad8785001e020c48f878903ba04bc1f14187b26a138c022883b02ae54043c5818b003e00440c384048317062c007855b0132020c0c096a5025e01d20c5c01f0022061e49290ed1a7a24320abc157001d060645c921282af00440ab82e705fe0bcc89693b1008a540404c846b056e00d432c81231ad5055e0ab8177825e003a0abd12d276201143179501001e026411c82b721c5055634285e28023004400740cd8f0a235204ad48911a100fe02888af0ff5004601f817d002100c6457914b0199004600881810062055a01fc181007d002627882e9012a05540048e5c82ab134426b8e5a812b13c404a82e8823b0c8413582d1062d00fe018803f02ae004201fc11d007e0044314803101de080448a87850f16271411b809906ee13c49e881310de605542e3860501720dbc3fc81d682ab271431493b131f20adc5ad914a823b0ba432b811c826707c40bb411d802200c41a7811d00a2205c52c411d802200c41a783f529f9034e76886df1d9d033e7c58eef0662403a04ad0071cbe134c8014011802205540188181012a0c343168309122a178c11b89a92d7900460aa80310302025418681331362047498c828f002102560188181061a04cc174912d01a60254067817d9362001a0aac03103020554184409589a20252099c18102662354468413380620c24186817d0a5a1a24298813313b223a438e893d0132060e3e386f2830304a4003417783e607d430a4031806207ea0aaca9711a104ce895872513b1047610788e927622764317800b0875034e19080d3062d033e10a80d30715032623f836508f902960a785cb28e6233c40080c50afd01ce3d980c9007a003c05282e9055205540398d0904062d540bf80cf259a344a067c0c9007a003c052820316aa0ba40398d090aae0aac13b89b90ade00d40678ce1021a64ac22482b90bf504364dc89c70696121c48f81652dbd033e064803d001e0294154815504061db45aa4073819e125405282a902aa032401e800f04062d540bf8073136a344a039c00f014a0aa4064803d023a080c5aa815505d2195c15582770ade00d4086801d87f2225473e8e930ab660b427d879f26aa02dcc368593098a00741b38165024e047cb4e841d00e614b433f834e823b033c24a80a505520554064803d001e080c5aa817f04ee338439e89b501f60b748fd847119e1))) (q (ReplayFast.packedGroup 6 0x39c02d936703ce250c59f817b2e2a1d5400d87e5164a25dc395870f17da4caa02dc20501ce1ec4039800b007a200440190d91142029c08b803502d6016c4a1809301f5045e1a596bc814f08140058747024e03bc04980fb0ab65ebc053984a812700f4049926f0ad60b643aa8b3e81b7040400b87b100e61b04299876108c6177408b84d905d207ac4a4880105de03ea00bc01700e61ec401e8d0b01ca03542484017802e003c100849104061d2493691bd129d005e29980fb1a3a003c427800b007a080424882030e9203145a48ceb2e2a10d4239801b03aa1d6a005c03d002e039400580fb0e7a15642cd800f01b601cc8a2870d01d22c0c2eb8189262a5f544018035114221f4358874d0972056417440db840600f43d8813b243e04bc06d8b0282330d7401a4113af4e00c206dd42516ad002e074800b05d2039400b803d01b6044c98a8b03072259cca234113900620244508905288e4ca45ab40db80160ba400b873d01d203943d880db27aa4c5206dc2e9007a2c0c22e876f001e00f44d5807305d21fac61b877112be1244420855705e903062ad93d70f7a198c0c09450810f574c018c7b100e5002e005849f00622ec404340318016127c07282050226002c072801700e6174494d8143007a16ac9e28b028017156c0ab8073030e002c060800f040602643d58007069600c420288fb018a1a4cb30964322f262bc6cc40c5807a1d241e38cbe8063055c00780c10132001c1a585f3030e002c3d4820301ca11e4223843d0ab6005c01e8ef73152107c1118183090e17d415a80c5023e0094866868d229a00c40e084c32cda13ac0bd849501b61244bdc87690e91036e01e80db3242200c44193150a3e13d43b740db82c62c0a060c1870016005c0ab855b006a59e411f8659001e080c3d584071f3a3e5c7cc86d731b63e6a005c18702ae10f4039855b01ca005c01e800b125611a4248800f040603045818035080e59e40c59921068208fc32c812711923b6c1998718818310a43b8803d04060264581800732420f1c1a5888318323bdc20f8699028e088c0c1876f056a154c19b400b830e055c2ad801702aa003c06080db0232026400b855b030e055400781570182036c08c8007069617cc0054119806a59e462d400b82ae001c0c38155001e030406d855b002e062c111800b05364bbc3d3875e8017061c0aa800f01820594c5488a302ae001c01e80db04063bdc00b822300161fcc14d87af0c9e08f4c31844506aa0f2c08c903281b7059410198a91dee101c15b8395075e02648f58007069617cc243800b0306047c06e891f06c628743d7828315f10306072818702aa003c101803d31523bdc0ab80730ab6005c90987030e3e052c06d8407056e0264003834b0be604c400580c501ba20940c1836321821ebc060859527a2171432782830af2579446c88af22224c5461b4183830617fa0b1c1ef16a1052e2ad80170246047c093800702c6052c111818b806a59e497b415582ae01cc0728017007a062c98a8c19078e05520c5c03d1002200c8e888a103161f7c387857907521b843bd418b880a036a0c3c7b302af039400b87b1007a04ecc908157262a2024482932901d22d5a0abc03d02ab03a4581413b900623fc98a9329072104be01e93a11661044e0088a0e814b0044354834b01ce0c32050c5df0d0d024e381870d00e6004435481b4802f024c3d880168127039403e803d19c6070c40a95fd2691005e0728073014a028403e81c3007a276c0898b3302fe4c143f0942b1002200c8888caf19c64364450926d19be156cc5b8cd10ee2107c102801702d64a6c24f92bd128200d40b281a10125005e039807d007a05fca158ce301421f8465781c3260a200486c926d19be4444c5b8cd1083e029477b98a9100622844ed8cdb03de36a466e84bf2c62051c3cf846721da005c09d90c11272366c08f87030b324f2c01a4113807a201a052c2e9001e01f4039803d014a044c66e40a5801e028403e80a5007a01cc1748cdb0aae070c40a97a7260a337c07cd73110050296050807d038601cc01e89db040613ec59980a5260a337c8888809120a47f4c5b8ce308e23342050c07d007a111c237892b19c6028400782e900e61dc401e89db102a044c66e80f912be055207cc771007a01cc1e38caf0d320ba44ed8cdb09265e9c2ab80fb01f2107c2b789b9006a0d2c24380e3023e2ab443a97cb0f3d044e36095d309b2336a050c073007a01f42378ce3022624ac3b8844713b604bc0cf83c7195e1a640ab8205030e3374360894f1002200c40290d91142232c936816b05ee03ec01a851b01ce107c05097ae830f4314c2184a31289055e223803d00fa11bc671892b0ee201cc09783c7195e1a644ed8cdb168e3374007814702ab451466f4147883e62a477b879f114504be01e8814822700f4403803d0c9e195c1748659006a044c66e807d16662d1c4a78cdb10024364102926d01325d4c07d4113a496036625f834481ab1ce413240c780221e3406a4097812e0044074814b2762014415b9155050e1e448968721041e031c06c9213022613044c9834482271c6c00886d10c0604ba06cd3b100a218bc04b82b701d244b4390820f002208c412a881303024cac3c6837501ab180c46840c7a762014404b82b70f224554143801105fe02f632a802a812f) (q (ReplayFast.packedGroup 6 0x74072803d2a76102c23e87b30022023c005819107f6161cbcd824b01823834301802b0dae0ea2060c9290d9e0b2205bc003007a1ec403980b701ea007407280030ede118c01e965f1692343205bc7b100e600743b085d101ca00f407480c50c9e02dc07d93070e1a166c5978b03140e23ac2318184816f03940748205018a1ec4039801d0ec2174400580b70e06484c0a191cd0ffa23dcc32877f28e21a340608949109e1542060c7bd0cd622fc56180c0816f031432780b6818b03a43d88073003a039406287610ba20814063870d01f6484c0a191cd0fee1ff447b98650efe51c43468655069604b401a93250cb251043a440c78422196432b80352d660ba2062c70301d2039405b86590cae00d406c82e8816f1ec403987f10039029632c8118803b00743d8801d0022002c01e80a5016e031c0868a1519e61dac1b2800f1426080c68580c516ae345408b82e901fe0ec4223843709b629e49e64117912e137c3818198821b003c00e80a508de002c05b87392672240c8da8901119623fc45088fd21b2368c35f80c7002200f45098203167e1d244a193e5018a173c2bd80fb080200d41a08659212d031e00180a5007a145439c800f1b46045a05bc0a5003a00f405b8cc719e6031c68a800f0b9600f440e820316ad031e001803d1a221dac663801f0022002c0078a130406342c5ab817f029a1ee46a494a906660c7422387ed0a4a232c38196b9244a0ba439a84bf0a8e1f4a05bc01f014a0074005846f016e1ce40868da3267223fc48188a1236a003c008803d04062cfc0f593e50ed6267407b817b0af61574b0580c70bfe1c0c280874d217e1b22086c0a508de000c01e8cc11a9203d60748b50816f0294007803d01f6341c39c82031122368c9518b24814b0074072803d186e0e440528c19001e1ce405b80e500061dbc0088a130922173c01e8c190d7e26ac00582031606053407a803502420d04a2087f711fe232491586ef0dd616d4bc840f580221dac2ae82030e72284c1a580f505d222fc2ab97310f1623fc11288550f3a111c0ec40f58ab61dac00884bf2c62151c04c892f121a24ccb74837103a605042b688d0816f4dcc42440a5801e039401e80a501ca002c01e89ab0022000c3b78a13018a0e4439c86bf016d03163b5801124d21c94903855d108e4cf205bc0e50022000c3b78a130922173c005876b1092053c05b88d1146e1a3401a812106824adc46486ea816f1c0c39188970ea65b8c174401d81ca00f400780c501ea007461b87b30256002a00ec00f01ea0314039800b007a080c3d9812b167e279c00e83f9016d007601e800b001e031407a87b300e604ac4f38203167e007405bc035228a03ec2a8856f05d10076039800f01ea1ecc00580c5040600f40958b3f02fe279c05b844727ca200486c926d01f615441748657003a33ac6d4810c816f002c3a396e1025e0d9c1b48131001a140cace80b70b161b143d1879f03ba423c11583e3034e179c1a541318582009c4a38229000e247c1a583e2825f4a1c1f88a092b3a065448689470452001c3f983bb07720cd4852412b8e8e0d9421a84732e2a17040e981d5085210dc36286c70d6a520c013822f02560fe459e894712960d2c9438870825754dc1fb85930a96049c0918537053d03d6062800f000600f437a80f5022f080c5a840f5800600f45018073001603d4688843508e65c540ea801b0eb6451468640f581ca000ca16876e818b01cc001803d022e03a40628cc1251a2d42062c0e9022e003c039800b011e03d406281730e5a04ac22d80fa825704ac062c073044e007c4af85511aea35e4062925705d104ae5da8073007a45146614117801e0394101803d183201cc1e38b0281eb00f4571928d167d029e072820480ef16a4154400380ee1ecc072807700e6000c0538d7305d1029e007807700e6000c2e780a709ea1b042a9869328d627ac44488870682220446280350a321ba404c8d4e814f002c3a3807700e6000c2848533007a04042a98179186e5c544208473003658ac83b8329065a3f5c9978fae80ef1ec40728077006a000c299803d1252154c1a086590dde1d3c46489ad020222841c8873910a602961018b0280ef1ec403b800f000600f4101820116ae2d1c1c840778a661b3c00185530d820044284803d0d72003c100834b2016381c06a8c3700ee576c83c831307d63f6203bc31d0622541478595271fb1016e39c84bb0cae167c4e0939726c622843ac83c88007003c001805b0f65005e7ce84651ec9000e00b820301ca14cc02d86cf007a0e9400580110d52283c35180e7082620349e188d50b7213f42ec862b00ee000c04980a5006a196407a84a3121a029a07ac2e90cd6036e2aa9086814f00442ec86a3093e4cac07d918907de0b640b98f308127014416d890d0bc65a744a690e8800700442ec80e70d52000c18483bf00a20d2cb1d407780ee11f4164405b81d214cc3d886c10126039402d409380e6002c19e8695000e00ac53985df2e2a0c1417e80f503f663dc144812b0c85016e00b87b100e61b04299803d00b62c0c0498c37260e03ec4a482e90aaa1c44a568302812700f402d8b031356005c3d880730016024c10283c70eaa3062049c00b0a665c5417494ad0e21016e00b85330202036c02d82e909b2003a02dc1c30f6201cc005803d040a) (ReplayFast.packedGroup 6 0x88c028862f092a004c01680610112040a030c013005a088c24a806102aa040e07280c9806a023e32c808f00e6032497e81e11091023e32c81790f62064404781d90e0615e446c91e72b6257140fd40c980e62cc4115814880c3088c0ba80c9044618bc0288165006a196c07480e700c20bcc99290410ade155407d4061806a03b4051806103bd032611180350cb616740938fe481770c2405d80ec80bb196c803401380260172044d8b500cb5a24909405d81ce019402e80ec80cb039c11d822305e60b6c9e1816906ca0e4c119806501ca0efa032c7212cf21eac319401381ce08ec028862f0e42083c00985c103a622bc9e1848f032201a4350859700c71dd43d9401384760144390820f1062018c0328013046617e41b581030191004e15980130d3207e45ae4065844618bc390810700ca04241df82db1c4218da031c0e7047618bc390820f00c601940348089056a1dd42cb40898e4220c404440638e4208ec41880e700a2018c044c1270611018e159801306d62b545ae405d82461c8411d823f0446039c120883100ba0144317820f00c60224c1282b30bc6009c3d58698811317e4c4186e280c71c84028862f041e020c02f806302ca107c04484ce8483039c028862f041e22bc9e1808300be018c35081650eea43b211fc24104460174107872100a208ec11f883102ee18da120c5c103221eca11fd28509f6468c457423b8ed61dc43d9423988e600b210cc219005a3ff4494804926aa21a441640038006558211bc0032ac50576001815c846b000cc0a40d1800603420a2c003028908c60018a0a845f000c567422b800629d2047c003011d08a600187a0844b000c50d4221800623b210ec00313e9086600188ee842f000c4c140018006000210ac00317b108260018bee840b000c5dd420380062fda100c00315d507fe0018bde83f7000c5bc41f7830e16320c4c627031104ce338850f0dba0c0a05bc06f00e5024e370802a80ff598409996711fc5007e05b81790322076431584ff09fa16e400880e7264a007c3d889290d9e03a403f809b03f6182418685e301260394491847f021a40da03fc03508121964824807f02ea05520c9d1350b7245bc08d8ad5032607da0fec0030b5e633412741fb82f20044073809b061107de2e085b9084247749e9419d88ea1ea4239819d0b2d02560bc94511cc6462404a41f583fe00aa0f9c0e30d8507c600888ad1c2a185a0f5c4fb264a1a9c295804502c907a602481b083cf16fc3d1854c83b316fc468412b8256032a0ebc62903420b9a0eac5391065073e0ba94c9030a026a0e4c09b0069071e012852707c5070e0018bd68377000c2d7419bae2a00b20afcad10145054609c81bb072a3352086c003120d03fe024815681fb056400c80ca818f1e7c2a440c389f6023205bc01101ce066a016c1c3005a584c063402d82a2158c08685a3016e030c07280ff02fe000c5e38457068647549528c130f62215c42d81c7039201cc888921f2e8a6244c3380fd005a057a0e2cfe50dbe41020a8c0e5021a2e1c07f87b100e617243868003178e05fc2d180c3238a054422b834323aa4a94b7d885910b616d439d873721b2474445086770ef215e4349868f0cae0eda086c0e90219064600880e70321070e0018bc68207040c01341b7809205620dac12b02b106ce024854e8363032caf08156811b01242a5400f811a003a04cc099001d020e041800e835f1c5400740e781ce003a096c12d001d047e08f800e824f049c007408b8116003a040c081001d041e083800e82130424007410b8216003a081c103001d037606e800e81c7038c00741298252003a082c105001d048e091800e824b049400741ab87062dda0d2c01112d9068e10985ee821f004408741a180221ed20cfc3950909063e307818e833700445a5419980222b120cac011151106460bc852c831b0044500418b8022180a0c4c0110d59061e008992a830b00445394183802227ba0c0c0110d3d05e600886a882d700443524165899a12d20b1c4cd0961056627482e882af13ac1744155893e0ba20a7c4a305d1023604682e881330264174414d8cbe0ba20a5c4a505d1051e25082e882771984174413789ca0ba2098c4e705d1020e04182e8825f130c174412b89820ba208cc01f0bfd00f666d803d177d045e599803d15cd01ee03d8b02821b2cfc01e8ae881ff20fc61b40fb96a200f457840f595ca2d5a06ccafb19c5031e1c78cf2818b27ec01e898c8187279401e897a818327fc01e8990816f27a401e897e814f281401e8996811f030c5ef401d8bae2daa005c42912c9000e0728003007a007405b800b014e023c3b7851524d62d42053c0b70f65023e05b801d0816039423e803d2a76071400880a714260ea40c68249011e0e44248876325d6173c47e87f518ba227a047c0b7014e030404740a78016029a060c01114260394005801d007a02dca9d80c11a162d5c9f6880121b2031407d8a8b01fe125a062c5a324d2050cc9e40c18bae004450980e5001602dc00e840b08fa00f4a9d81c50ec61afc97592332a5a56c4ae688fd0b0203dc46287490b9e227c46184f305d21f3c2ab86912d7102961b186ca8017002c0c880b7003a102c072847d007a54ec047824b018202947068379018a0b2434d86cb10365a74341841b30c204dc98d40c5816e)))) (q (q (ReplayFast.packedGroup 6 0x4f4c010854300361fa4173823280370f8c00d829f01664cbc54d83d3269d00863b8851b01de02e435386a10eea4f4c00983e300360a7c059932f0c8e2a6c0d1934f06be02fc49684ab08a5006e31d94c8802b03bc05c86a70d421dd420580210a82004c35e8197068600cc58381fb08c60cba006c0e701de00fc05c86a70d42008c00b800d07c6004c3f48d9d046611040168119002a07ec231835906f20ea4118831e802b004c1a181ca801b039c01f80b90d4e005c07481230036005400682b30aee028c01681650ab607743d181e7005e041c1428343013d00be0fd81530429006e0738017004600fc05c86a701de1a843ba81d7024603a4160877127a6014c2ef801b265e191403a805500ca01140178169013a150a032c0e701de005c0b281690a86037c5c1802680ab156c87680f123022434a9288af106215c2029c01701ce13ec6d780bb03d614ac25580be807f039c00b8007007e014c1f189b10cae0d3a029c67f03ae06340c481028047039c02187ab0045010e00881790171008e3d280170cae039c01f802309f64d54295858b098a189c04a94c907c60d3c009403f86122cec05c402381d2005c0738023067a07c42aa82150ede03ec06b8006804703a43d480170cae039c01183e3002605a429584ff007e014c021815e80a70a4414680c6807f039c08880ec80471a9c07487a90f4a039c07780170a12075c01181690a5615dc4989715005e00fc0c980ec807f5c5401787a90cae03bca99815f01be0964013803f05021d0420280cf01a60e0c117807f0aaa3de201fc7a9007e014ca92819d292e132c14e40538ae20154396402f823a014c045954902ea101c03a4023802e039c29080950ab60594022959301d9005e0738023002e03bc05c81790d421a9c032808f002605540e3814f0a4203a401787b3088202542b082b102e2058417183c103f900be0738023002e02e40bc87b301ca008c0738017011e004c0e38155092a00bc3b8807d019200b204ac4251261023e04780e702d23674032840f0046005c05c86a70d4205e4077850901d214ac072806309fe037c08d80ed00fa003c09b859d004e165c4868135027a15c404a84790bf2075c990840702c102563d784db0431023e0328017020d019601180e700ca05a429585c109f64d3400d81b480cb0394074802301ce005c05c8495002605540e3814f00ca177c367801b265e04ac03a80830132101c01a8409011e024627b802c80cb039c0118017017214840a780130d4e1a8407780c3009204240918541019622bc31d8934802f05dc011809b01ce005c29881690e26055c8c5859328a1005e050840f002e24a4011809b006a01ac07480e501ce024419c849502aa053c047802d2e2a0194203848902c2216c38196fe802f039407480a101ce008c048809b006a04cc09896992d1644a40b68495028e053c047811729fe00b400b8b65080e5c543d98191019a16e427c809482db14c458781568123004c0484133819604ac713812f04a504c60aa853102ae18fc8c540a18046039c09380c300361c4c09580130141006e00d87e50c7621142ef81330a61008e01198f70132001a011c0e70046041c0738023026206142ef81990cf2030c1f1810515f904c60738531061a0c242f188e9135201f2011c16d0a624f0c1848023026223e4076416d8c3a06840be83e281cf039c094800682d316e429540419cf6323a01fc03f035601040dd816101e224e20b0c483007d02e605c8530829305dc38941338026069a08ed593008203b208cc63b052220ca08bc63d0cc9040e456811d09a2108a06fcad122de03b2063c1c5209102ee26381090a9502e6009830c80ff0004aa287dc80fb0264076406b8d820852034d11102f607b2032c45708a201f2028c52f1c4a17b47a5403f885e0f0c0dd401f8d7e07fa009c013003e01cc0dd80510e1e01fc396806b00264554317805100fe059404c8089003e4ec43d9822701ce026c076872d01ca1c8410780cb00d201240328959106200fc8f580b91a4502260a6812a80ff004c07480e522aa026c028801f041e022417f82e501ba221405e82790f221ecc03f87ab0486058406f40898026455404d862f00a203a400f80c704ea0a341478405011202ec1b9820a81771d0c2fb80ed041e040c37c87b3022e090c3d780bb020a177a08bc7ab020f04cc33886e70dbe0b4a081d1eb0f65022600991550136031c14680ed01d210143908051003e18bc04480e522f20464409816f026a0954706811a818f031c00991550136182c25686e7040d031e009801f22aa026c03981bb0e1e193c2bc88db23a2182c3bd86e50959022603981bb0e1e17f4b2a9179315e1a0c8a585e300d71e440df40658612439c2f1401f803e025a009c0e9002501863a387b28027083c390862f00a2088c00993b1012e29040308065006a237c072806b044619641a482070c1629ac16d81270a1901ae01681c3040207ec123817f23f6573410281ff112a1d1c0358c3d08c624340f782150a06031a032c22300ca05b423987b280cb088c07288df006a0194223859d0cb20224244885710b6210c45096fd0e0616940a1944100f62c4408b4089840207ec10285a32fa5019611187b3041e1dc42138699004e04bc04180cb010a29ac31e93d280c3004c9d88051044662d431780648027) (q (ReplayFast.packedGroup 6 0xf8c025804300e600ec036862701be041a036c06d0aae01fe903870d019d01b6094871280c3155c0db813c80b3016406f8627008600ec030807280b30f8c021813300e600ec07180590176018202cc073019217340258059071201248b0815880b30324099868d042a04f427a844f10fe22044218887118e51ac9a186ed063a16142c1859d06320fe41e682048097010c088868d00e6193c08c861d0cf219f408b94c90e1e0e240dd83f907fe012c09e806b040a080437492d32b91012e08c86790096039c070813300e6044430e867f0cfa5324021870f0e16045c12c829905060e24382866f00da01fc1a18e6100b23e3a03fc3431eb101b6875806d04360d0c699406d90161b0435d80a71149016602c821e80c3481c110404b823219fc08b828f052a0f8a021c043009600d4030861d051e0a540574061809600d402181330076026c0308001029e0f8c33c8275061d018601d8210809700ec02586590421012e12c81168087038401d8043039a0844373837a808712a48e8868d0ef601ca01dc7030076193c039857911b64744021868d0ef5010e030803b00960a3c05b81530c3e038c02194c902be329422a92d08087018401d804b051e054c01280b50506051430f80e3008628b4b2a913b01d21ecc20281db07ce08e2021c0610076012c147815301c6009405a8299028a1c0c32780730af2236c8e883af072e187c38180670e3e04540ab91f10b2604bc01380430281019e42281f4809701840a2803b0c3e045c99086650ab64b4431e863f075a019c2cb815303e60374486804a80c31c0c01d864f00e615e446d91d1052a00d43d9806128e2142c064406180760a5430f881b0336012e074840680770184059809300c20eb41fc803b0136037402580f10222115409b8913053e01b412b404b875a0184039809307f200ec04d85e306c6051407180dd072e0ebc38180bd0096195c22a8579194a045446d91d123e21b2c366802f00fe020401387ab011d01fe2f1829f269e1eac03f951c817b026414f80bf019500ee099803b00cd024e03080bd075a054c04d81330992024c0ae40bd80c202ce08180b70153026c05e408380e60cfc064406181d2020c01a8409075a0d3401a8659080e01841ef83811629020e04181bd00c2101a041c1bd080e10241cb80710e0601cc01a86590af2236c47088e323a2207c8c987b301061a4c2e6877900561d843128239021d020e32c80c9019a0d242d18271047a0be40d48134806f02a406840018002193c0cb813305da0b84076867f0c9e189c0698037020d000632b80990b3a04cc1708001073500163c5815280031b9c000809302660b8433f800502ce0c5a002c09302660bb40eb867f05c21b9c36d864f0012189c06980ed006e3ac47ac8e61044a0014453403783ae04cc1708213053e02ccc4e864703c61e9c3c583d30349000637386e1006e0004041863913523bc410e899b1d5d020e327849509a21c4c000809931ed000601b864f092a1344389860d0db61b84000808305be0b6c7698e992a723a7c12f81c8810700dc37086e70c1a13440008eaf05ca3d5c31c864f092a1c4c0418099006a54dc36a403782660bb437382e10c1a13440d680018a2600dc24c87b7000105a63d58111036e1b4a0b3c0190c4e034a0b2c62722c2037c1c44163809203f208dd6130235001e003964a82c3001c1ab415f800e29020aec00703ed030600380c0818b001c06240fd800e03f20abc0070361025e00380968033001c00c4155800e07a201ec0070079054e0038262815f001c057414f800e1aba0a3c0070469051600385f28143001c050413d800e051209bc00715b904d600384908267001c0c34131800e08a208ac007022904ae0038d9a823b001c243411b800e20b208cc0072c79045e00398da8223001cb2b410f800e58aa081c007294103c6003964881cf001cb2840e1800e591a06fc0072a25036e003945481af001c2a240d3800e1aaa067c00716bd033600387488193001c0e1406f800e061c03740c7800e061c087802a8187003403f40bf80da4d3a025c0070096058c520862b242502ee00391a68173318c12d8d2a80af015c070402d882e00b2050c1670059027e5b2802c813b17e4016400b801600b204ac41f0059023e34c802c8117146c016407f89b600b203ac9b700590196180802c80ab24b40164053885600b2023c429005901169e9802c808722bc016403fa52200b2019c76b005900be3b8802c80430744016401b86da00b200bc421005900361b2802c800f005c0068021000e18740e740078042006c0068017000e01ac10a802f0aaa026c0c285df0605001e010817900e6006c0068339002e001c2aa80e901ca03ec3b785a108ae05fc2d3809b006a01e460940078042006c00680170046026c0c280070bbe049413e8046804700d432d850e8043005c006801b0042008c01780350cb60ce4287855501d2039407d876f0b4201e4459402f806a196c0ae806b042a1b3c06d40238136004405b4021801a008404d8297000d00860ba80168037039c992801b001a005c30e81d50136060c093986c803713ec05d800d01ce4c94295862702ee049cc3681950026026c01a95370699005621b802c801b039c02187b301ca039c00b8023007e0034076801b002a00b200dc0ef01721a9c35087750ee2) (ReplayFast.packedGroup 6 0x2643118013903606ca008c58b0831002e003907320ee145c765400380121ddc00583430022000c7f14011800e0024072855301d200443b785e501f500460038777002204442ab816501fe06dc04c918a80230cfc003400b825a004c037809b0016004401a8007001205d42ab83430d261ddc32e86f1054e231c46491d11142000cb0496fd276e06ec381903d00ca481c0a34011800e01bc04d80130eee000c12281170291002e003800900de026c009834301ca1a4c0088035002a0e44005851502ee03fa00ac009000e0d0c8ec86bf1202232c32c87188023001c037809b00261ddc0018015048a04440084015800e01bc2ab809b0045004e03780130eee026c0bb80350006001c34987770056045c2c740118c3a20ca007c3430011002e003810113d50026003800903fe002c007855701d2080400887b1033601ccbd38b310ab635cc10a807703f603e49f64011800e00240ff800f0d6e00440438214802300240ff86c50d8e001c00481ff001e004400387b102c201cc349910d0f7a5322008c1131661003e003800f00e61a4c0088015013203fc0b2802a802b001c10b800903fe003c00a80730006004400b8693006a167432c801d00c20594823401d822e44a47f3812702ee153c410879e802f001c03986930006005c01a86592086045c8204017800e01cc3498003013203fc0b29042802b003c03980490021002e072800a8023001c09e877700060042005c00f002a001c102800b001e07ec00184b90bae01242ab865701d208046e997bc8017002c0078015800e04f4001807300231a4c8218111027a01ac2ef90448017001c0fd800f00e617343498003001207fc10282170022156c074820123f66484017880311e229940e085b50b8a04ac3bc800b0a06410c38181bb0aae481c49c8095029604243cf854e8023001c00780730b9a0814598822b2f4e1cf40088071035e3274100401181fe02b424a8b80801f00243d881fe8017001c34985cd0e1e1de2004c00901d20802004c0070f2a002400583a5042a13d400784b90b164d0c4468901002a00442d187392bae48ac9ce80330b5a111c079808b02fe028401081fa802b4904039400f800e168c005821509ea1e541d28009042e1ecc02d80fd001e00540c092b9060500563ac864f0e722344381874d11b223848f3853b119660f43ce400f800e193c39c85a30ae6230446c868d10a61d3401a8703029a04ec236400b801e00243ca801f1c0a039408681fb02fe17542d187392672002c47f970d0a9d003e00487950e725ddc00788ff120646d407281fb021a05fc00e9891001612e42a585010d9618ec0b1865728b60c643238fac801f001c39c86b70f2a1e5c99492eb26721d64102810d005a00fc01081bb01ae34b4a258b308013001c3ca8557027a039402481fb02fe5ddc0b1873900121404005854f001b02c4365400b83f61e5407b810d268a07b2004c0070aae1df4046863b024e047c8cc8d190611001e064811b006203240728135000e03a494e80cc800f039409a80c5018203241a18007007a03a42d980cc800f032408d82390192039409a845706861ddc001806f2c2e3f840dd809b00c9000e001800d004a03a4b6b4003807200340128295006a193c00180730076001c3b0833f0766033c9099237028630740664007804a003414a96990f660054001803b005e002c0038009045a0e4c01482db2f6a010402f809c801305d4b4580090372101ca73819b012218ec366800f01fd002600483c0800f5a2cb4c87b30c42004c00380631036036c0d38045002e0f02005c00d004a0a5400a803b240e48dc009800b080d009600a800d000600ec021920724261884009811d004a067c3d991eb00cd010e01c80730076010c34980cf0e1a0d0c0e64043800600aa01cc0030105003600680030152005600180b6801b000c01c802a801700ec00687b3078200bc0cd8239009e022c023808f018600540058751048500e6021800300e600ec34986e10192084401c92a102621eac1bc870f08a2112c22b81bb007a01d409a40438242143a004c0e9013d000e001813305e6012c02c81bb044600d400982ff008601cc01d870d0cb2481c5988be100fe401a001c04b00860444099807300121adc049806d0c4e034c33f808106fa041c070870f006a1adc30c80031d4e056c09290911c32097474e4003846e000c0558b73024a424402840818012012c040406d812601b403980430e1e06ec1ff83f90e1a00ec903822105d62d4c6c695c880db00d4021804b0076481c039806d0e1a033c2ab855302b20124104406d808600ec903822b0692024c0258043026600ec80382e101c201b2049c0090096196401a80818d6e04cc04d81068013010c039870f014e189c06f800901c204cc170804b008601cc385809b006a19647ed8f7b01023b42036c06d1ef2063c049406180c20322053c0090266026c01a804b0266026c1708111032e0494aa58323087e19740b4813f08c203aa049cfd51d9e3de4040c0ab000500260258043026601cc01d800905da02bc3138001010201fc1a1900680ff01fc2ab8713013200d41a48ead0a26400a040c0c900c2143a036c3dd032e0df40a8838704cd0026004805980e61c3c021400987c6012c0dd805900da04a41a1800880db01b40dd80590c4e037c1a1900a80db))) (q (q (ReplayFast.packedGroup 4 0x4a000c00300020014063807301c6005c0b18129023e05540588084800b001c00480050aae000432b811f00160d0c77690071fc6402c1418f888017002c007c0030061002e0038009000200142ab811f0cae1a6c1a18015200d00160018001013201cc3d880ff0112025c08f80a503650006001800b061a01cc0b5800102c600140d9807d10350016001800900160c3403980010f0a00143d881e501d2058c1f180ef01ee08340918d1916ce0e2400885c1001e00d42ce918b2ace43fc59c94510172015c1ed80d8801f05340c5805500a639a400d84048003000c039800b002e096400780070aae0c340b583e3000204cc0768019002a3de47678f07000a063c01b401581625322007c003000e00242ab807300160c340b583e300021a340f280f7001e36e480386f10f6253244628b6700d25142005c0030016025c039400b8006001c004800b018e01cc2b880e9002a005c11181bb30922d4c8ed87b10405005e01a8175000e00242ab834900b9002e00380150aae013406380ef01d2195c00b80ed020a042447380270ac204e40058223075601042ce8fe48017000c004800700e607940b992070f621c0c3c5878316ce5c0c122851100161d5c0294017800e195c2ab801705220a348204017809a5a1c051920729cd005607f81b70246) (ReplayFast.packedGroup 2 0xe42001c003000a023428081b300e6058c3d8800c800b000c0048001021601cc3d896130721000600180070002031c039809b006a00142ab865d0016004491a87390f6203a40bb80f500f239fa008c0092fc62392005c0050002031c04d8174800b000c0248001018e026c03980fd009200040bb81271042)) (q (ReplayFast.packedGroup 1 0x26001800f01ca0e42003c0e9000e039403d4007801e000407480f501aa03ea002cb610011000eb0980088003039400480070006155c000800f06c2) (ReplayFast.packedGroup 0 0x8009000a00240bf80068003000c00780010a29)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40526 : (runProg 6 (evenMask 217) (s40526,get4 s40526 0) p40526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6571 := (m.poolC false [29, 30] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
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
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h23 h28 h30 h56 h60 h64 h78 h80 h87 h96 h112 h120 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u110 := (R u128 (R u112 (R u80 Z2477 80) 112) 128)
  have u108 := (R u128 (R u112 (R u80 Z2480 80) 112) 128)
  have u104 := (R u128 (R u112 (R u80 Z2481 80) 112) 128)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40526 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,(R Z7667 u104 104),(R u1 Z4 1)⟩,⟨(R u112 (R u80 Z812 80) 112),(R Z4560 u96 96),(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,⟨(R Z1460 u96 96),Z5199,(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u113 Z2517 113),(R Z6657 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z173,Z3672,(R Z7821 u104 104),Z173⟩,⟨Z1023,(R Z4798 u8 8),Z1023,Z1023⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5383,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2718 113),(R Z6870 u104 104),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3884,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1141,Z4926,Z1141,Z1141⟩,⟨(R u109 Z1930 109),(R Z5755 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2942,(R Z7141 u30 30),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z521 43),(R Z4148 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1306,(R Z5067 u78 78),Z1306,Z1306⟩,⟨(R u43 Z2218 43),Z6322,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7499,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,(R Z7701 u30 30),(R u65 Z30 65)⟩,⟨Z908,Z4648,Z908,Z908⟩,⟨Z1503,Z5241,Z1503,Z1503⟩,⟨(R u113 Z2551 113),(R Z6758 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z190,Z3719,Z190,Z190⟩,⟨Z1039,(R Z4840 u8 8),Z1039,Z1039⟩,⟨Z1769,(R Z5472 u96 96),Z1769,Z1769⟩,⟨Z2770,Z6959,Z2770,Z2770⟩⟩,⟨⟨Z382,(R Z4020 u8 8),Z382,Z382⟩,⟨(R u23 Z1158 23),Z4979,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1975,Z5841,Z1975,Z1975⟩,⟨Z2989,(R Z7258 u30 30),Z2989,Z2989⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4184 u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1342,(R Z5095 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2251 43),Z6394,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 Z3238 128),(R (R Z7533 u30 30) u104 104),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,(R (R Z7754 u28 28) u104 104),(R u65 Z63 65)⟩,⟨(R u23 Z953 23),(R Z4742 u8 8),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R (R Z1569 u78 78) u96 96),Z5267,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u113 Z2605 113),(R Z6796 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3817,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1094 u87 87),(R (R Z4867 u8 8) u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u107 Z1818 107),(R Z5610 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 (R u23 Z2797 23) 56),(R (R Z7003 u30 30) u104 104),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨Z455,(R Z4081 u96 96),Z455,Z455⟩,⟨(R u56 (R u23 Z1208 23) 56),Z5003,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z2034,(R Z6066 u30 30),Z2034,Z2034⟩,⟨(R u107 Z3037 107),Z7406,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z618,Z4252,Z618,Z618⟩,⟨Z1358,(R Z5132 u78 78),Z1358,Z1358⟩,⟨(R u109 Z2326 109),Z6506,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3324,(R Z7592 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R (R Z7783 u30 30) u104 104),(R u65 Z117 65)⟩,⟨Z995,(R (R Z4766 u8 8) u78 78),Z995,Z995⟩,⟨Z1585,Z5315,Z1585,Z1585⟩,⟨Z2670,Z6826,Z2670,Z2670⟩⟩,⟨⟨Z283,Z3862,Z283,Z283⟩,⟨Z1125,(R Z4905 u78 78),Z1125,Z1125⟩,⟨Z1866,(R Z5670 u96 96),Z1866,Z1866⟩,⟨(R u56 Z2852 56),Z7092,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z488,(R Z4124 u78 78),Z488,Z488⟩,⟨Z1278,Z5034,Z1278,Z1278⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6182,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u45 Z3115 45),(R Z7448 u28 28),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z696 u30 30),Z4492,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1395,(R Z5158 u78 78),Z1395,Z1395⟩,⟨(R u49 Z2496 49),(R Z6570 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3412,(R Z7644 u28 28),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R Z7674 u104 104),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4565 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1465 u96 96) u124 124),Z5211,(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨Z2522,Z6674,Z2522,Z2522⟩⟩,⟨⟨Z177,Z3682,(R Z7835 u104 104),Z177⟩,⟨Z1027,(R Z4812 u8 8),Z1027,Z1027⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5435,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2726 113),(R Z6892 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z333,(R (R Z3978 u8 8) u78 78),Z333,Z333⟩,⟨Z1145,Z4930,Z1145,Z1145⟩,⟨Z1943,(R Z5766 u96 96),Z1943,Z1943⟩,⟨(R u60 Z2950 60),(R Z7159 u104 104),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4155 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1317,(R Z5076 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2225 43),Z6338,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3189,(R Z7506 u104 104),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z35,Z3531,(R (R (R Z7735 u28 28) u30 30) u104 104),Z35⟩,⟨Z923,Z4685,Z923,Z923⟩,⟨Z1513,(R Z5248 u96 96),Z1513,Z1513⟩,⟨(R u113 Z2555 113),Z6782,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3735,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1044 23),(R Z4848 u8 8),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1774,Z5497,Z1774,Z1774⟩,⟨Z2780,Z6967,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z390 80),(R Z4027 u8 8),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u23 Z1162 23),Z4983,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R (R Z1990 u104 104) u110 110),Z5974,(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,⟨(R Z2993 u124 124),(R Z7262 u30 30),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4206,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1346,(R Z5115 u78 78),Z1346,Z1346⟩,⟨(R u45 Z2303 45),(R Z6414 u30 30),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u128 Z3244 128),(R Z7537 u30 30),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,(R Z7760 u28 28),(R u65 Z67 65)⟩,⟨Z971,(R Z4750 u8 8),Z971,Z971⟩,⟨Z1573,(R Z5271 u96 96),Z1573,Z1573⟩,⟨(R u113 Z2616 113),Z6801,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z256,Z3828,Z256,Z256⟩,⟨Z1099,(R Z4874 u8 8),Z1099,Z1099⟩,⟨(R u107 Z1830 107),Z5624,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2834 u120 120),(R Z7007 u30 30),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z466,Z4088,Z466,Z466⟩,⟨(R u56 Z1219 56),Z5010,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R (R Z2043 u104 104) u111 111),Z6110,(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,⟨(R u107 Z3045 107),(R Z7414 u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4332 u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1383 u28 28),(R Z5139 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2335 45),Z6522,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3328,(R (R Z7599 u30 30) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R Z7788 u30 30),(R u65 Z127 65)⟩,⟨Z1002,(R Z4772 u8 8),Z1002,Z1002⟩,⟨(R u23 Z1589 23),Z5325,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R Z2678 u124 124),(R (R Z6842 u28 28) u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z292,Z3868,Z292,Z292⟩,⟨Z1129,(R Z4910 u78 78),Z1129,Z1129⟩,⟨(R (R Z1884 u104 104) u108 108),(R Z5708 u96 96),(R (R Z1884 u104 104) u108 108),(R (R Z1884 u104 104) u108 108)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7104,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z500,(R Z4129 u78 78),Z500,Z500⟩,⟨Z1284,Z5045,Z1284,Z1284⟩,⟨Z2177,Z6202,Z2177,Z2177⟩,⟨(R u109 Z3139 109),(R Z7454 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4515 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1403,(R Z5166 u78 78),Z1403,Z1403⟩,⟨(R u49 Z2505 49),(R Z6581 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3433,(R Z7649 u28 28),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,Z7682,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4582 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1490 u30 30),Z5220,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u49 Z2527 49),Z6694,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z182,Z3707,Z182,Z182⟩,⟨Z1031,(R Z4829 u8 8),Z1031,Z1031⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5452,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u56 Z2745 56),Z6934,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4000 u8 8),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1150 23),Z4937,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1955,(R Z5773 u96 96),Z1955,Z1955⟩,⟨(R u60 Z2960 60),(R Z7193 u30 30),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4159 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1334,(R Z5086 u78 78),Z1334,Z1334⟩,⟨(R u107 Z2238 107),(R Z6362 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3202,Z7510,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,(R (R Z7739 u28 28) u30 30),(R u1 Z39 1)⟩,⟨Z929,Z4732,Z929,Z929⟩,⟨Z1517,Z5252,Z1517,Z1517⟩,⟨Z2575,Z6786,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1067,(R Z4853 u8 8),Z1067,Z1067⟩,⟨Z1779,Z5596,Z1779,Z1779⟩,⟨(R Z2784 u120 120),Z6979,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z402 u104 104),(R Z4048 u8 8),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u23 Z1167 23),Z4990,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R (R Z1995 u104 104) u110 110),Z5998,(R (R Z1995 u104 104) u110 110),(R (R Z1995 u104 104) u110 110)⟩,⟨Z2997,Z7284,Z2997,Z2997⟩⟩,⟨⟨(R u80 Z596 80),Z4228,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1350,(R Z5120 u78 78),Z1350,Z1350⟩,⟨(R u45 Z2309 45),Z6434,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 (R u112 Z3293 112) 128),(R Z7554 u104 104),(R u128 (R u112 Z3293 112) 128),(R u128 (R u112 Z3293 112) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3593,(R Z7771 u30 30),(R u65 Z71 65)⟩,⟨(R Z984 u87 87),(R (R Z4755 u8 8) u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u23 Z1577 23),Z5284,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z6812 u104 104),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z268 u8 8),Z3842,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1107,(R Z4881 u8 8),Z1107,Z1107⟩,⟨Z1849,(R Z5653 u96 96),Z1849,Z1849⟩,⟨(R (R Z2838 u87 87) u120 120),Z7028,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z474,Z4113,Z474,Z474⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(R Z5014 u96 96),(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨Z2050,(R Z6130 u28 28),Z2050,Z2050⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7425 u30 30),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4429 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1387,(R Z5146 u78 78),Z1387,Z1387⟩,⟨(R u45 Z2339 45),(R Z6542 u28 28),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3352,(R Z7603 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3649,(R Z7794 u30 30),Z141⟩,⟨(R Z1014 u28 28),(R Z4776 u8 8),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1610,(R Z5363 u96 96),Z1610,Z1610⟩,⟨(R u49 Z2682 49),(R Z6849 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3876,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1133,(R Z4914 u78 78),Z1133,Z1133⟩,⟨(R (R Z1889 u104 104) u108 108),(R Z5715 u96 96),(R (R Z1889 u104 104) u108 108),(R (R Z1889 u104 104) u108 108)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7114,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4137 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1292,(R Z5058 u78 78),Z1292,Z1292⟩,⟨(R (R Z2203 u108 108) u110 110),Z6222,(R (R Z2203 u108 108) u110 110),(R (R Z2203 u108 108) u110 110)⟩,⟨(R u109 Z3147 109),(R Z7458 u30 30),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u80 Z751 80),Z4532,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1409,(R Z5176 u78 78),Z1409,Z1409⟩,⟨(R u113 Z2509 113),(R Z6594 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3439,(R Z7655 u30 30),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R Z7689 u28 28),(R u65 Z26 65)⟩,⟨Z904,Z4600,Z904,Z904⟩,⟨Z1496,(R Z5237 u96 96),Z1496,Z1496⟩,⟨(R u49 Z2531 49),Z6726,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z186,Z3713,Z186,Z186⟩,⟨Z1035,(R Z4836 u8 8),Z1035,Z1035⟩,⟨Z1754,(R Z5465 u96 96),Z1754,Z1754⟩,⟨Z2754,Z6942,Z2754,Z2754⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4010 u8 8) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1154 23),Z4951,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1964,Z5790,Z1964,Z1964⟩,⟨Z2971,(R Z7239 u30 30),Z2971,Z2971⟩⟩,⟨⟨(R u107 Z557 107),(R Z4164 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1338,(R Z5091 u78 78),Z1338,Z1338⟩,⟨(R u43 Z2244 43),(R Z6378 u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3234 u64 64),(R Z7526 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3560,(R Z7746 u28 28),(R u1 Z43 1)⟩,⟨Z933,(R Z4738 u8 8),Z933,Z933⟩,⟨Z1554,Z5259,Z1554,Z1554⟩,⟨Z2600,Z6790,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z231 65),Z3787,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1089 u87 87),(R (R Z4860 u8 8) u96 96),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1784,Z5602,Z1784,Z1784⟩,⟨(R u56 (R u23 Z2791 23) 56),(R (R Z6995 u28 28) u104 104),(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4056,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1201,Z4996,Z1201,Z1201⟩,⟨Z2018,Z6018,Z2018,Z2018⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7400,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u80 Z603 80),Z4248,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1354,(R Z5127 u78 78),Z1354,Z1354⟩,⟨(R u109 Z2322 109),(R Z6470 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,Z7574,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R (R Z7776 u30 30) u104 104),(R u1 Z91 1)⟩,⟨Z989,(R (R Z4759 u8 8) u78 78),Z989,Z989⟩,⟨(R u23 Z1581 23),Z5297,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6821,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z272,Z3858,Z272,Z272⟩,⟨(R Z1119 u30 30),(R Z4892 u8 8),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1858,(R Z5663 u96 96),Z1858,Z1858⟩,⟨(R u56 Z2844 56),Z7079,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z478,Z4118,Z478,Z478⟩,⟨Z1266,Z5023,Z1266,Z1266⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6158,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3105,Z7431,Z3105,Z3105⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4468,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1391,(R (R Z5150 u78 78) u96 96),Z1391,Z1391⟩,⟨(R u49 Z2490 49),(R Z6554 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3372,(R Z7620 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z161,Z3656,(R Z7805 u104 104),Z161⟩,⟨Z1019,(R Z4784 u8 8),Z1019,Z1019⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5375 u96 96),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u113 Z2708 113),(R Z6853 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u23 Z314 23),Z3880,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1137,Z4921,Z1137,Z1137⟩,⟨Z1913,Z5736,Z1913,Z1913⟩,⟨(R u113 Z2924 113),(R Z7133 u28 28),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4144 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1301,(R (R Z5063 u78 78) u96 96),Z1301,Z1301⟩,⟨(R u43 Z2213 43),Z6306,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3179 u64 64),(R Z7474 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4556 u96 96),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1441,(R Z5192 u78 78),Z1441,Z1441⟩,⟨(R u113 Z2513 113),(R Z6630 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3455,Z7662,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,Z7668,(R u1 Z5 1)⟩,⟨(R u112 (R u80 Z821 80) 112),(R Z4562 u96 96),(R u112 (R u80 Z821 80) 112),(R u112 (R u80 Z821 80) 112)⟩,⟨(R (R Z1461 u96 96) u124 124),Z5202,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u113 Z2518 113),(R Z6658 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z174,Z3674,Z7825,Z174⟩,⟨Z1024,(R Z4801 u8 8),Z1024,Z1024⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5391,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2719 113),(R Z6871 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z328,Z3885,Z328,Z328⟩,⟨Z1142,(R Z4927 u96 96),Z1142,Z1142⟩,⟨(R u109 Z1931 109),(R Z5759 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2946,(R Z7142 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4150 u78 78) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1307,(R Z5071 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2222 43),(R Z6326 u104 104),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 Z3185 128),(R Z7502 u28 28),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,(R Z7703 u30 30),(R u65 Z31 65)⟩,⟨Z920,Z4652,Z920,Z920⟩,⟨Z1504,Z5245,Z1504,Z1504⟩,⟨(R u113 Z2552 113),Z6779,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z191,Z3721,Z191,Z191⟩,⟨Z1040,(R Z4841 u8 8),Z1040,Z1040⟩,⟨Z1770,Z5473,Z1770,Z1770⟩,⟨Z2777,(R Z6961 u28 28),Z2777,Z2777⟩⟩,⟨⟨(R u80 Z384 80),(R Z4024 u8 8),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u23 Z1159 23),Z4980,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1976,Z5958,Z1976,Z1976⟩,⟨Z2990,(R (R Z7259 u30 30) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R Z587 u16 16),(R Z4186 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1343,(R Z5096 u78 78),Z1343,Z1343⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6402,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u128 Z3239 128),(R Z7534 u30 30),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R (R Z7755 u28 28) u104 104),(R u65 Z64 65)⟩,⟨(R u23 Z954 23),(R Z4743 u8 8),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R Z1570 u78 78),(R Z5268 u96 96),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u113 Z2612 113),(R Z6797 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z244,Z3823,Z244,Z244⟩,⟨Z1095,(R Z4868 u8 8),Z1095,Z1095⟩,⟨(R u107 Z1819 107),(R Z5611 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u23 Z2807 23),(R Z7004 u30 30),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z459,(R Z4082 u96 96),Z459,Z459⟩,⟨(R u56 (R u23 Z1210 23) 56),Z5004,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z2035,Z6086,Z2035,Z2035⟩,⟨(R u107 Z3041 107),Z7408,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z622 45),Z4254,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1359,(R Z5136 u78 78),Z1359,Z1359⟩,⟨(R u109 Z2327 109),(R Z6510 u104 104),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3325,(R Z7593 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R (R Z7784 u30 30) u104 104),(R u65 Z118 65)⟩,⟨Z996,(R (R Z4767 u8 8) u78 78),Z996,Z996⟩,⟨(R u23 Z1586 23),Z5316,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6833 u104 104),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z285,Z3863,Z285,Z285⟩,⟨Z1126,(R Z4906 u78 78),Z1126,Z1126⟩,⟨Z1867,(R Z5671 u96 96),Z1867,Z1867⟩,⟨(R u56 Z2853 56),(R Z7098 u30 30),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z489,(R Z4125 u78 78),Z489,Z489⟩,⟨Z1279,Z5035,Z1279,Z1279⟩,⟨Z2155,Z6190,Z2155,Z2155⟩,⟨(R u45 Z3121 45),(R Z7449 u28 28),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4512,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1397,(R Z5159 u78 78),Z1397,Z1397⟩,⟨(R u49 Z2499 49),(R Z6571 u30 30),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3417,(R (R Z7646 u28 28) u104 104),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R Z7675 u104 104),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4566 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1466,(R Z5212 u96 96),Z1466,Z1466⟩,⟨(R u49 Z2524 49),Z6678,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z179,Z3683,(R Z7837 u104 104),Z179⟩,⟨Z1028,(R Z4826 u8 8),Z1028,Z1028⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5437,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2731,Z6896,Z2731,Z2731⟩⟩,⟨⟨Z335,(R (R Z3979 u8 8) u78 78),Z335,Z335⟩,⟨Z1146,Z4931,Z1146,Z1146⟩,⟨Z1946,(R Z5767 u96 96),Z1946,Z1946⟩,⟨(R u60 Z2957 60),(R Z7160 u104 104),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4156 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1327,(R Z5077 u78 78),Z1327,Z1327⟩,⟨(R u107 Z2232 107),Z6342,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u128 Z3195 128),Z7507,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3536,(R (R Z7736 u28 28) u30 30),(R u1 Z36 1)⟩,⟨Z924,Z4687,Z924,Z924⟩,⟨Z1514,Z5249,Z1514,Z1514⟩,⟨(R u113 Z2556 113),(R Z6783 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3739,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1051,(R (R Z4849 u8 8) u96 96),Z1051,Z1051⟩,⟨Z1775,Z5508,Z1775,Z1775⟩,⟨(R Z2781 u120 120),(R Z6973 u30 30),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z391,(R Z4028 u8 8),Z391,Z391⟩,⟨(R u23 Z1164 23),Z4984,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R (R Z1991 u104 104) u110 110),Z5978,(R (R Z1991 u104 104) u110 110),(R (R Z1991 u104 104) u110 110)⟩,⟨(R Z2994 u124 124),(R Z7263 u30 30),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4214 u96 96),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1347,(R Z5116 u78 78),Z1347,Z1347⟩,⟨(R u45 Z2306 45),Z6422,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 Z3246 128),Z7541,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R Z7763 u28 28),(R u65 Z68 65)⟩,⟨Z972,(R (R Z4751 u8 8) u78 78),Z972,Z972⟩,⟨(R u23 Z1574 23),(R Z5275 u96 96),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u113 Z2617 113),Z6802,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z264,Z3829,Z264,Z264⟩,⟨Z1101,(R Z4875 u8 8),Z1101,Z1101⟩,⟨Z1833,Z5626,Z1833,Z1833⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7010 u104 104),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z470,Z4092,Z470,Z470⟩,⟨Z1239,Z5011,Z1239,Z1239⟩,⟨(R (R Z2044 u104 104) u111 111),Z6114,(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,⟨(R Z3047 u124 124),Z7418,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4338,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1384 u28 28),(R Z5140 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2336 45),Z6526,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3337,(R Z7600 u30 30),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R Z7789 u30 30),(R u65 Z128 65)⟩,⟨Z1005,(R Z4773 u8 8),Z1005,Z1005⟩,⟨(R u23 Z1590 23),Z5326,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6843 u28 28),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z294 u78 78),Z3873,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1130,(R (R Z4911 u78 78) u96 96),Z1130,Z1130⟩,⟨(R (R Z1885 u104 104) u108 108),(R Z5709 u96 96),(R (R Z1885 u104 104) u108 108),(R (R Z1885 u104 104) u108 108)⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7109 u30 30),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z501,(R Z4130 u78 78),Z501,Z501⟩,⟨Z1286,Z5046,Z1286,Z1286⟩,⟨Z2178,Z6206,Z2178,Z2178⟩,⟨(R u109 Z3141 109),(R (R Z7455 u30 30) u104 104),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4516 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1404,(R Z5170 u78 78),Z1404,Z1404⟩,⟨(R u113 Z2506 113),(R Z6582 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3434,(R Z7652 u30 30),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,Z7683,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4584 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1493,Z5221,Z1493,Z1493⟩,⟨(R u49 Z2528 49),(R Z6722 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z183,Z3708,Z183,Z183⟩,⟨Z1032,(R Z4830 u8 8),Z1032,Z1032⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5454 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u56 Z2748 56),(R Z6936 u28 28),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z348,(R Z4004 u8 8),Z348,Z348⟩,⟨(R u23 Z1151 23),(R Z4942 u96 96),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1956,(R Z5777 u96 96),Z1956,Z1956⟩,⟨(R u60 Z2962 60),(R Z7206 u30 30),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4160 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1335,(R Z5087 u78 78),Z1335,Z1335⟩,⟨(R u107 Z2239 107),(R Z6366 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3209 u110 110),(R (R Z7522 u28 28) u30 30),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3555,(R (R Z7742 u28 28) u104 104),(R u1 Z40 1)⟩,⟨Z930,(R (R Z4733 u8 8) u78 78),Z930,Z930⟩,⟨Z1518,Z5256,Z1518,Z1518⟩,⟨(R u49 Z2579 49),(R Z6787 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3771,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1076,(R Z4857 u8 8),Z1076,Z1076⟩,⟨Z1780,(R Z5598 u96 96),Z1780,Z1780⟩,⟨Z2785,Z6988,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z414 1),(R Z4050 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u23 Z1168 23),(R Z4992 u96 96),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1996,Z6002,Z1996,Z1996⟩,⟨(R Z2998 u124 124),Z7288,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 Z597 80),Z4229,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1351,(R Z5121 u78 78),Z1351,Z1351⟩,⟨(R u45 Z2310 45),Z6438,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 (R (R (R Z3312 u96 96) u120 120) u124 124) 128),Z7558,(R u128 (R (R (R Z3312 u96 96) u120 120) u124 124) 128),(R u128 (R (R (R Z3312 u96 96) u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨Z87,Z3595,(R Z7772 u30 30),Z87⟩,⟨(R Z985 u87 87),(R (R Z4756 u8 8) u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1578,Z5286,Z1578,Z1578⟩,⟨(R u60 Z2637 60),Z6813,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z269 u8 8),Z3847,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1108,(R Z4882 u8 8),Z1108,Z1108⟩,⟨Z1850,Z5657,Z1850,Z1850⟩,⟨(R Z2839 u87 87),Z7031,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z475,Z4115,Z475,Z475⟩,⟨(R (R Z1253 u96 96) u120 120),(R Z5015 u96 96),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨(R u56 Z2052 56),(R Z6134 u30 30),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u60 (R Z3076 u28 28) 60),Z7426,(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4430 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1388,(R Z5147 u78 78),Z1388,Z1388⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6545 u28 28) u104 104),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3353,(R Z7606 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z150,Z3652,(R Z7797 u104 104),Z150⟩,⟨Z1016,(R Z4778 u8 8),Z1016,Z1016⟩,⟨Z1611,Z5371,Z1611,Z1611⟩,⟨(R u49 Z2688 49),(R (R Z6850 u30 30) u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3877,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1134,(R Z4915 u78 78),Z1134,Z1134⟩,⟨Z1890,(R Z5716 u96 96),Z1890,Z1890⟩,⟨Z2893,(R (R Z7128 u28 28) u30 30),Z2893,Z2893⟩⟩,⟨⟨(R Z508 u78 78),(R Z4138 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1293,(R Z5060 u78 78),Z1293,Z1293⟩,⟨(R (R Z2204 u108 108) u110 110),Z6226,(R (R Z2204 u108 108) u110 110),(R (R Z2204 u108 108) u110 110)⟩,⟨(R u109 Z3150 109),(R Z7459 u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u80 Z752 80),Z4548,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1410,(R Z5177 u78 78),Z1410,Z1410⟩,⟨(R u113 Z2510 113),Z6614,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3451,(R Z7656 u30 30),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R Z7693 u28 28),(R u65 Z27 65)⟩,⟨Z905,Z4616,Z905,Z905⟩,⟨Z1497,Z5238,Z1497,Z1497⟩,⟨(R u49 Z2532 49),(R Z6742 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z187,Z3715,Z187,Z187⟩,⟨Z1036,(R Z4837 u8 8),Z1036,Z1036⟩,⟨Z1755,(R Z5466 u96 96),Z1755,Z1755⟩,⟨Z2759,(R Z6950 u30 30),Z2759,Z2759⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4011 u8 8) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1155 23),(R Z4956 u96 96),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1965,Z5805,Z1965,Z1965⟩,⟨Z2978,(R (R Z7248 u28 28) u30 30),Z2978,Z2978⟩⟩,⟨⟨(R u107 Z558 107),(R Z4166 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1339,(R (R Z5092 u78 78) u96 96),Z1339,Z1339⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6382,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R Z3235 u64 64),(R Z7527 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3561,(R (R Z7748 u28 28) u104 104),(R u1 Z44 1)⟩,⟨Z934,(R Z4739 u8 8),Z934,Z934⟩,⟨Z1563,Z5260,Z1563,Z1563⟩,⟨(R u113 Z2602 113),Z6793,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3801,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1090 u87 87),(R (R Z4861 u8 8) u96 96),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u43 Z1789 43),Z5606,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 (R u23 Z2794 23) 56),(R Z6997 u28 28),(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨(R u65 Z443 65),Z4074,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u23 Z1203 23),Z5000,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2020,Z6022,Z2020,Z2020⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7401 u28 28),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z605,Z4249,Z605,Z605⟩,⟨Z1355,(R (R Z5128 u78 78) u96 96),Z1355,Z1355⟩,⟨(R u109 Z2323 109),Z6478,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3321,Z7576,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,(R Z7777 u30 30),(R u1 Z92 1)⟩,⟨Z990,(R (R Z4760 u8 8) u78 78),Z990,Z990⟩,⟨Z1582,Z5301,Z1582,Z1582⟩,⟨(R u56 Z2647 56),Z6822,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z273 u8 8),Z3859,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1122,(R Z4893 u8 8),Z1122,Z1122⟩,⟨Z1861,(R Z5664 u96 96),Z1861,Z1861⟩,⟨(R u56 Z2846 56),(R Z7085 u28 28),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z481,Z4119,Z481,Z481⟩,⟨Z1267,Z5027,Z1267,Z1267⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6162,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u45 Z3108 45),(R Z7435 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4474 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1392,(R (R Z5151 u78 78) u96 96),Z1392,Z1392⟩,⟨(R u49 Z2491 49),(R Z6558 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3373,Z7624,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3658,Z7809,(R Z162 u8 8)⟩,⟨Z1020,(R (R Z4789 u8 8) u96 96),Z1020,Z1020⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z5376 u96 96),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u113 Z2712 113),(R Z6857 u104 104),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u23 Z316 23),Z3881,(R u23 Z316 23),(R u23 Z316 23)⟩,⟨Z1138,Z4922,Z1138,Z1138⟩,⟨(R u109 Z1918 109),Z5741,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2928 113),(R Z7137 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,(R Z4145 u78 78),Z512,Z512⟩,⟨Z1302,(R Z5064 u78 78),Z1302,Z1302⟩,⟨(R u43 Z2214 43),(R Z6310 u28 28),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7480,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z764,(R Z4557 u96 96),Z764,Z764⟩,⟨Z1442,Z5193,Z1442,Z1442⟩,⟨(R u113 Z2514 113),Z6638,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3456,Z7663,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3464,Z7669,(R u1 Z8 1)⟩,⟨(R (R u80 (R Z824 u78 78) 80) u96 96),(R Z4563 u96 96),(R (R u80 (R Z824 u78 78) 80) u96 96),(R (R u80 (R Z824 u78 78) 80) u96 96)⟩,⟨(R (R Z1462 u96 96) u124 124),Z5206,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u113 Z2519 113),(R Z6661 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z175,Z3675,(R Z7833 u104 104),Z175⟩,⟨Z1025,(R (R Z4803 u8 8) u96 96),Z1025,Z1025⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5406,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2720 113),(R Z6872 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z330,Z3886,Z330,Z330⟩,⟨Z1143,Z4928,Z1143,Z1143⟩,⟨(R u109 Z1936 109),(R Z5760 u96 96),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u60 Z2947 60),(R Z7143 u30 30),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4152 u78 78) u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1315,(R Z5072 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2223 43),Z6330,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u128 Z3186 128),(R Z7503 u30 30),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3522,(R (R Z7733 u28 28) u30 30),(R u65 Z32 65)⟩,⟨Z921,Z4668,Z921,Z921⟩,⟨Z1506,Z5246,Z1506,Z1506⟩,⟨(R u113 Z2553 113),Z6780,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z192,Z3722,Z192,Z192⟩,⟨Z1041,(R Z4843 u8 8),Z1041,Z1041⟩,⟨Z1771,Z5475,Z1771,Z1771⟩,⟨Z2778,(R Z6962 u30 30),Z2778,Z2778⟩⟩,⟨⟨Z385,(R Z4025 u8 8),Z385,Z385⟩,⟨(R u23 Z1160 23),(R Z4981 u96 96),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1979,Z5962,Z1979,Z1979⟩,⟨Z2991,(R Z7260 u30 30),Z2991,Z2991⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4188 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1344,(R Z5100 u78 78),Z1344,Z1344⟩,⟨(R u45 Z2300 45),Z6406,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 Z3241 128),(R Z7535 u30 30),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R (R Z7756 u28 28) u104 104),(R u65 Z65 65)⟩,⟨Z960,(R Z4745 u8 8),Z960,Z960⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z5269 u96 96),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u113 Z2613 113),Z6798,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z247,Z3826,Z247,Z247⟩,⟨Z1096,(R Z4869 u8 8),Z1096,Z1096⟩,⟨(R u107 Z1827 107),(R Z5615 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2827,(R Z7005 u30 30),Z2827,Z2827⟩⟩,⟨⟨Z460,(R Z4083 u96 96),Z460,Z460⟩,⟨(R u56 Z1214 56),Z5005,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2038,Z6090,Z2038,Z2038⟩,⟨(R u107 Z3042 107),Z7411,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4274 u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1360,(R Z5137 u78 78),Z1360,Z1360⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6514,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3326,(R Z7597 u30 30),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R (R Z7785 u30 30) u104 104),(R u65 Z125 65)⟩,⟨Z999,(R Z4769 u8 8),Z999,Z999⟩,⟨(R u23 Z1587 23),(R Z5317 u96 96),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6835,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z286,Z3864,Z286,Z286⟩,⟨Z1127,(R Z4908 u78 78),Z1127,Z1127⟩,⟨Z1873,Z5685,Z1873,Z1873⟩,⟨(R u56 Z2856 56),(R Z7101 u104 104),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z495,(R Z4126 u78 78),Z495,Z495⟩,⟨Z1281,Z5040,Z1281,Z1281⟩,⟨Z2175,(R Z6194 u28 28),Z2175,Z2175⟩,⟨(R u109 Z3134 109),(R Z7450 u28 28),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z724,(R Z4513 u96 96),Z724,Z724⟩,⟨Z1398,(R Z5163 u78 78),Z1398,Z1398⟩,⟨(R u49 Z2500 49),(R Z6574 u30 30),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3418,(R Z7647 u28 28),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,Z7678,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4567 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1477,Z5213,Z1477,Z1477⟩,⟨(R u49 Z2525 49),Z6682,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z180,Z3684,Z7843,Z180⟩,⟨Z1029,(R Z4827 u8 8),Z1029,Z1029⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5442,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2734,(R Z6908 u30 30),Z2734,Z2734⟩⟩,⟨⟨Z341,(R (R Z3980 u8 8) u78 78),Z341,Z341⟩,⟨Z1147,Z4935,Z1147,Z1147⟩,⟨Z1947,(R Z5768 u96 96),Z1947,Z1947⟩,⟨(R u60 Z2958 60),Z7165,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4157 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R Z5078 u78 78) u96 96),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u107 Z2233 107),Z6350,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 Z3197 128),Z7508,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3539,(R (R Z7737 u28 28) u30 30),(R u1 Z37 1)⟩,⟨Z926,Z4688,Z926,Z926⟩,⟨Z1515,Z5250,Z1515,Z1515⟩,⟨(R u113 Z2557 113),(R Z6784 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3756,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1056 23),(R Z4850 u8 8),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1776,Z5587,Z1776,Z1776⟩,⟨(R Z2782 u120 120),Z6977,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u80 Z393 80),(R Z4044 u8 8),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u23 Z1165 23),Z4985,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R (R Z1993 u104 104) u110 110),(R Z5990 u28 28),(R (R Z1993 u104 104) u110 110),(R (R Z1993 u104 104) u110 110)⟩,⟨(R Z2995 u124 124),(R Z7278 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4216 u96 96),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1348,(R (R Z5117 u78 78) u96 96),Z1348,Z1348⟩,⟨(R u45 Z2307 45),(R Z6426 u104 104),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3252,(R Z7552 u104 104),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R Z7769 u30 30),(R u65 Z69 65)⟩,⟨Z982,(R (R Z4752 u8 8) u78 78),Z982,Z982⟩,⟨Z1575,(R Z5276 u96 96),Z1575,Z1575⟩,⟨Z2626,Z6803,Z2626,Z2626⟩⟩,⟨⟨Z265,Z3830,Z265,Z265⟩,⟨Z1102,(R Z4876 u8 8),Z1102,Z1102⟩,⟨Z1837,Z5631,Z1837,Z1837⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7016 u104 104),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z471,Z4096,Z471,Z471⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R Z5012 u96 96),(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨(R (R Z2046 u104 104) u111 111),Z6118,(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7419,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4362,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1385 u28 28),(R Z5141 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2337 45),(R (R Z6534 u28 28) u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3339,(R Z7601 u30 30),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R Z7791 u30 30),(R u65 Z130 65)⟩,⟨Z1008,(R (R Z4774 u8 8) u96 96),Z1008,Z1008⟩,⟨Z1591,(R Z5342 u96 96),Z1591,Z1591⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6845 u28 28),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z295 u78 78),Z3874,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1131,(R Z4912 u78 78),Z1131,Z1131⟩,⟨(R Z1887 u108 108),(R Z5710 u96 96),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7112 u104 104),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z505,(R Z4131 u78 78),Z505,Z505⟩,⟨Z1287,Z5056,Z1287,Z1287⟩,⟨Z2201,Z6214,Z2201,Z2201⟩,⟨(R u109 Z3143 109),(R Z7456 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z749 u16 16),Z4520,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1407,(R Z5171 u78 78),Z1407,Z1407⟩,⟨(R u113 Z2507 113),(R Z6586 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3436,(R Z7653 u30 30),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,Z7685,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4586 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1494,Z5235,Z1494,Z1494⟩,⟨(R u49 Z2529 49),Z6724,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z184,Z3710,Z184,Z184⟩,⟨Z1033,(R Z4831 u8 8),Z1033,Z1033⟩,⟨Z1731,Z5462,Z1731,Z1731⟩,⟨(R u56 Z2749 56),(R Z6937 u30 30),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4008 u8 8),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1152 23),Z4946,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1959,(R Z5778 u96 96),Z1959,Z1959⟩,⟨Z2963,(R Z7218 u30 30),Z2963,Z2963⟩⟩,⟨⟨(R u107 Z554 107),(R Z4162 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1336,(R Z5089 u78 78),Z1336,Z1336⟩,⟨(R u107 Z2240 107),Z6370,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3211,(R Z7523 u28 28),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3557,(R Z7744 u28 28),(R u1 Z41 1)⟩,⟨Z931,(R Z4734 u8 8),Z931,Z931⟩,⟨Z1550,Z5257,Z1550,Z1550⟩,⟨(R u49 Z2588 49),Z6788,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1077,(R Z4858 u8 8),Z1077,Z1077⟩,⟨Z1781,Z5599,Z1781,Z1781⟩,⟨(R Z2786 u120 120),(R (R Z6992 u28 28) u30 30),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4052 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u23 Z1172 23),Z4994,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2006,Z6010,Z2006,Z2006⟩,⟨Z2999,Z7398,Z2999,Z2999⟩⟩,⟨⟨Z599,Z4231,Z599,Z599⟩,⟨Z1352,(R Z5125 u78 78),Z1352,Z1352⟩,⟨(R u45 Z2311 45),Z6442,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3317,Z7564,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R Z7773 u30 30),Z88⟩,⟨Z986,(R (R Z4757 u8 8) u78 78),Z986,Z986⟩,⟨Z1579,Z5290,Z1579,Z1579⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z6819 u28 28),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R Z270 u8 8),Z3848,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1111,(R Z4883 u8 8),Z1111,Z1111⟩,⟨Z1853,Z5661,Z1853,Z1853⟩,⟨(R u56 Z2841 56),Z7032,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z476,Z4116,Z476,Z476⟩,⟨Z1254,(R Z5019 u96 96),Z1254,Z1254⟩,⟨(R u56 Z2055 56),Z6138,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7429,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4431 u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1389,(R (R Z5148 u78 78) u96 96),Z1389,Z1389⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6546 u28 28) u104 104),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3357,(R Z7618 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z151,Z3653,(R Z7803 u104 104),Z151⟩,⟨Z1017,(R Z4782 u8 8),Z1017,Z1017⟩,⟨Z1614,(R Z5373 u96 96),Z1614,Z1614⟩,⟨(R u49 Z2700 49),(R Z6851 u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3878,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1135,(R Z4919 u78 78),Z1135,Z1135⟩,⟨(R u45 Z1892 45),Z5730,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2902 49),(R Z7129 u28 28),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z509,(R Z4139 u78 78),Z509,Z509⟩,⟨Z1296,(R Z5061 u78 78),Z1296,Z1296⟩,⟨(R Z2205 u108 108),Z6294,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R u109 Z3151 109),Z7463,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u80 Z753 80),Z4552,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1411,(R Z5181 u78 78),Z1411,Z1411⟩,⟨(R u113 Z2511 113),Z6618,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3452,(R Z7657 u30 30),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3510,(R Z7697 u30 30),(R u65 Z28 65)⟩,⟨Z906,Z4620,Z906,Z906⟩,⟨Z1500,Z5239,Z1500,Z1500⟩,⟨(R u113 Z2549 113),Z6745,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z188,Z3716,Z188,Z188⟩,⟨Z1037,(R Z4838 u8 8),Z1037,Z1037⟩,⟨Z1756,(R Z5467 u96 96),Z1756,Z1756⟩,⟨Z2768,Z6954,Z2768,Z2768⟩⟩,⟨⟨Z380,(R (R Z4012 u8 8) u96 96),Z380,Z380⟩,⟨(R u23 Z1156 23),Z4964,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1967,Z5827,Z1967,Z1967⟩,⟨Z2979,(R Z7253 u28 28),Z2979,Z2979⟩⟩,⟨⟨Z559,(R Z4168 u78 78),Z559,Z559⟩,⟨Z1340,(R Z5093 u78 78),Z1340,Z1340⟩,⟨(R u43 Z2246 43),Z6386,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3236 u64 64),(R Z7528 u28 28),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R Z7749 u28 28),(R u1 Z45 1)⟩,⟨Z936,(R Z4740 u8 8),Z936,Z936⟩,⟨(R (R Z1566 u78 78) u96 96),Z5262,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u113 Z2603 113),Z6794,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3811,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1091 u87 87),(R (R Z4862 u8 8) u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1807,(R Z5608 u96 96),Z1807,Z1807⟩,⟨(R u56 Z2795 56),(R Z7001 u30 30),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4076,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u56 (R u23 Z1205 23) 56),Z5001,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z2021,Z6050,Z2021,Z2021⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z7402 u30 30),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u80 Z608 80),Z4250,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1356,(R Z5129 u78 78),Z1356,Z1356⟩,⟨(R u109 Z2324 109),(R Z6494 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3322,(R (R Z7588 u28 28) u30 30),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,(R Z7778 u30 30),(R u65 Z115 65)⟩,⟨Z992,(R (R Z4761 u8 8) u78 78),Z992,Z992⟩,⟨(R u23 Z1583 23),Z5302,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u60 Z2648 60),(R Z6823 u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z276,Z3860,Z276,Z276⟩,⟨Z1123,(R Z4903 u8 8),Z1123,Z1123⟩,⟨Z1862,(R Z5665 u96 96),Z1862,Z1862⟩,⟨(R u56 Z2847 56),(R Z7086 u30 30),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z483,Z4120,Z483,Z483⟩,⟨Z1275,Z5028,Z1275,Z1275⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6174,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u45 Z3111 45),Z7440,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4476 u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1393,(R (R Z5155 u78 78) u96 96),Z1393,Z1393⟩,⟨(R u49 Z2492 49),(R Z6562 u28 28),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3375,Z7630,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3670,Z7812,(R Z164 u8 8)⟩,⟨Z1021,(R Z4793 u8 8),Z1021,Z1021⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z5380 u96 96),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u113 Z2713 113),(R Z6863 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u23 Z317 23),Z3882,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1139,Z4924,Z1139,Z1139⟩,⟨(R u109 Z1924 109),(R Z5753 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2934 113),(R (R Z7139 u30 30) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4146 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1304,(R Z5065 u78 78),Z1304,Z1304⟩,⟨(R u43 Z2216 43),(R Z6314 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7492 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4558 u96 96),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1447,Z5197,Z1447,Z1447⟩,⟨(R u113 Z2515 113),Z6642,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3458,Z7664,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3465,(R Z7673 u104 104),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4564 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1464 u96 96) u124 124),Z5207,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u113 Z2521 113),(R Z6662 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z176,Z3680,(R Z7834 u104 104),Z176⟩,⟨Z1026,(R Z4811 u8 8),Z1026,Z1026⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5433 u96 96),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2725 113),Z6875,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z331,(R Z3976 u8 8),Z331,Z331⟩,⟨Z1144,Z4929,Z1144,Z1144⟩,⟨Z1939,(R Z5762 u96 96),Z1939,Z1939⟩,⟨(R u60 Z2949 60),(R Z7158 u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4153 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1316,(R Z5073 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2224 43),Z6334,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 Z3188 128),Z7504,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3525,(R (R Z7734 u28 28) u30 30),(R u65 Z34 65)⟩,⟨Z922,Z4672,Z922,Z922⟩,⟨Z1507,Z5247,Z1507,Z1507⟩,⟨(R u113 Z2554 113),Z6781,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z193,Z3733,Z193,Z193⟩,⟨Z1042,(R Z4847 u8 8),Z1042,Z1042⟩,⟨Z1772,Z5482,Z1772,Z1772⟩,⟨Z2779,Z6966,Z2779,Z2779⟩⟩,⟨⟨(R u80 Z387 80),(R Z4026 u8 8),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u23 Z1161 23),Z4982,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1988,Z5970,Z1988,Z1988⟩,⟨Z2992,(R Z7261 u30 30),Z2992,Z2992⟩⟩,⟨⟨(R Z589 u28 28),Z4202,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1345,(R Z5101 u78 78),Z1345,Z1345⟩,⟨(R u45 Z2301 45),(R Z6410 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 Z3242 128),(R Z7536 u30 30),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R Z7759 u28 28),(R u65 Z66 65)⟩,⟨Z970,(R Z4749 u8 8),Z970,Z970⟩,⟨Z1572,(R Z5270 u96 96),Z1572,Z1572⟩,⟨(R u113 Z2614 113),(R Z6800 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z255,Z3827,Z255,Z255⟩,⟨Z1098,(R Z4870 u8 8),Z1098,Z1098⟩,⟨(R u107 Z1828 107),(R Z5616 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2830,(R Z7006 u30 30),Z2830,Z2830⟩⟩,⟨⟨Z465,(R Z4084 u96 96),Z465,Z465⟩,⟨(R u56 Z1216 56),Z5006,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2041,Z6102,Z2041,Z2041⟩,⟨(R u107 Z3044 107),(R Z7413 u28 28),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4330 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1371,(R (R Z5138 u78 78) u96 96),Z1371,Z1371⟩,⟨(R u45 Z2334 45),Z6518,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3327,(R Z7598 u30 30),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R Z7787 u30 30),(R u65 Z126 65)⟩,⟨Z1001,(R Z4771 u8 8),Z1001,Z1001⟩,⟨Z1588,Z5321,Z1588,Z1588⟩,⟨(R Z2677 u120 120),(R (R Z6839 u28 28) u30 30),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z289,Z3866,Z289,Z289⟩,⟨Z1128,(R Z4909 u78 78),Z1128,Z1128⟩,⟨Z1879,Z5696,Z1879,Z1879⟩,⟨(R u56 Z2859 56),Z7102,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z499,(R Z4127 u78 78),Z499,Z499⟩,⟨Z1283,Z5041,Z1283,Z1283⟩,⟨Z2176,(R Z6198 u30 30),Z2176,Z2176⟩,⟨(R u109 Z3137 109),(R Z7453 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4514 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1399,(R Z5164 u78 78),Z1399,Z1399⟩,⟨(R u49 Z2502 49),(R (R Z6578 u30 30) u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3432,(R Z7648 u28 28),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,Z7679,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4568 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1489 u30 30),Z5216,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u49 Z2526 49),Z6690,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z181,Z3686,Z181,Z181⟩,⟨Z1030,(R (R Z4828 u8 8) u96 96),Z1030,Z1030⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5444 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u56 Z2736 56),Z6933,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z344,(R Z3984 u8 8),Z344,Z344⟩,⟨(R u23 Z1149 23),Z4936,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1950,(R Z5772 u96 96),Z1950,Z1950⟩,⟨(R u60 Z2959 60),Z7170,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4158 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5082 u78 78),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u107 Z2234 107),Z6358,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 Z3199 128),Z7509,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,(R (R Z7738 u28 28) u30 30),(R u1 Z38 1)⟩,⟨Z927,Z4692,Z927,Z927⟩,⟨Z1516,Z5251,Z1516,Z1516⟩,⟨(R u113 Z2558 113),Z6785,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3763,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u23 Z1057 23),(R Z4851 u8 8),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1778,(R Z5588 u96 96),Z1778,Z1778⟩,⟨(R Z2783 u120 120),Z6978,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u80 Z396 80),(R Z4046 u8 8),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u23 Z1166 23),Z4989,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z1994 u110 110),(R Z5994 u30 30),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R Z2996 u124 124),(R Z7281 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z593,Z4220,Z593,Z593⟩,⟨Z1349,(R Z5119 u78 78),Z1349,Z1349⟩,⟨(R u45 Z2308 45),Z6430,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3263 u111 111),(R Z7553 u104 104),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R (R Z7770 u30 30) u104 104),(R u65 Z70 65)⟩,⟨(R Z983 u87 87),(R (R Z4753 u8 8) u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1576,Z5283,Z1576,Z1576⟩,⟨Z2628,(R Z6809 u30 30),Z2628,Z2628⟩⟩,⟨⟨Z267,Z3831,Z267,Z267⟩,⟨Z1105,(R Z4877 u8 8),Z1105,Z1105⟩,⟨Z1844,Z5641,Z1844,Z1844⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7022 u104 104),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z472,Z4100,Z472,Z472⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R Z5013 u96 96),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨(R (R Z2047 u104 104) u111 111),Z6126,(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z7424 u28 28),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4428,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1386,(R Z5142 u78 78),Z1386,Z1386⟩,⟨(R u45 Z2338 45),(R Z6538 u28 28),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3351,(R Z7602 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z139,Z3641,(R Z7792 u30 30),Z139⟩,⟨(R Z1011 u28 28),(R Z4775 u8 8),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u23 Z1592 23),(R Z5353 u96 96),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨Z2681,(R Z6848 u30 30),Z2681,Z2681⟩⟩,⟨⟨Z296,Z3875,Z296,Z296⟩,⟨Z1132,(R Z4913 u78 78),Z1132,Z1132⟩,⟨(R (R Z1888 u104 104) u108 108),(R Z5711 u96 96),(R (R Z1888 u104 104) u108 108),(R (R Z1888 u104 104) u108 108)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7113,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4132 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1290,(R Z5057 u78 78),Z1290,Z1290⟩,⟨(R (R Z2202 u108 108) u110 110),Z6218,(R (R Z2202 u108 108) u110 110),(R (R Z2202 u108 108) u110 110)⟩,⟨(R u109 Z3145 109),(R Z7457 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z750,Z4528,Z750,Z750⟩,⟨Z1408,(R Z5172 u78 78),Z1408,Z1408⟩,⟨(R u113 Z2508 113),(R Z6590 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3437,(R (R Z7654 u30 30) u104 104),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R (R Z7688 u28 28) u30 30),(R u65 Z25 65)⟩,⟨Z883,(R Z4588 u96 96),Z883,Z883⟩,⟨Z1495,Z5236,Z1495,Z1495⟩,⟨(R u49 Z2530 49),(R Z6725 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z185,Z3712,Z185,Z185⟩,⟨Z1034,(R Z4832 u8 8),Z1034,Z1034⟩,⟨Z1742,(R Z5464 u96 96),Z1742,Z1742⟩,⟨(R u56 Z2750 56),Z6939,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4009 u8 8) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1153 23),Z4950,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1962,(R Z5788 u96 96),Z1962,Z1962⟩,⟨Z2965,(R Z7229 u30 30),Z2965,Z2965⟩⟩,⟨⟨(R u107 Z556 107),(R Z4163 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1337,(R Z5090 u78 78),Z1337,Z1337⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),Z6374,(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,⟨(R Z3232 u64 64),(R (R Z7525 u28 28) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3559,(R Z7745 u28 28),(R u1 Z42 1)⟩,⟨Z932,(R Z4736 u8 8),Z932,Z932⟩,⟨Z1552,(R Z5258 u96 96),Z1552,Z1552⟩,⟨(R u49 Z2591 49),Z6789,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3774,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1078,(R (R Z4859 u8 8) u96 96),Z1078,Z1078⟩,⟨Z1782,Z5601,Z1782,Z1782⟩,⟨Z2787,(R Z6994 u28 28),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z437 65),Z4054,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u23 Z1173 23),Z4995,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2017,Z6014,Z2017,Z2017⟩,⟨(R u60 (R u43 Z3002 43) 60),Z7399,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u80 Z602 80),Z4232,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1353,(R Z5126 u78 78),Z1353,Z1353⟩,⟨(R u45 Z2312 45),(R Z6458 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3318,(R Z7569 u30 30),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R Z7774 u30 30),(R u1 Z89 1)⟩,⟨(R Z988 u87 87),(R (R (R Z4758 u8 8) u78 78) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u23 Z1580 23),Z5291,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z6820 u30 30),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z271 u8 8),Z3854,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1114,(R Z4888 u8 8),Z1114,Z1114⟩,⟨Z1856,Z5662,Z1856,Z1856⟩,⟨(R u56 Z2843 56),(R Z7073 u30 30),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z477,Z4117,Z477,Z477⟩,⟨Z1255,(R Z5020 u96 96),Z1255,Z1255⟩,⟨(R u56 Z2061 56),Z6142,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z7430,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4432 u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1390,(R (R Z5149 u78 78) u96 96),Z1390,Z1390⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6550 u28 28),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3359,(R Z7619 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z156,Z3654,(R Z7804 u104 104),Z156⟩,⟨Z1018,(R Z4783 u8 8),Z1018,Z1018⟩,⟨Z1617,(R Z5374 u96 96),Z1617,Z1617⟩,⟨Z2705,(R Z6852 u30 30),Z2705,Z2705⟩⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨Z1136,(R Z4920 u78 78),Z1136,Z1136⟩,⟨(R u45 Z1898 45),Z5731,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2921 113),(R Z7132 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4142 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1299,(R Z5062 u78 78),Z1299,Z1299⟩,⟨(R u43 Z2212 43),Z6298,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3158,Z7466,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z755 80),(R Z4554 u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1412,(R Z5182 u78 78),Z1412,Z1412⟩,⟨(R u113 Z2512 113),Z6622,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3454,(R Z7658 u30 30),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3512,(R Z7700 u30 30),(R u65 Z29 65)⟩,⟨Z907,Z4628,Z907,Z907⟩,⟨Z1501,Z5240,Z1501,Z1501⟩,⟨(R u113 Z2550 113),(R Z6755 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z189,Z3718,Z189,Z189⟩,⟨Z1038,(R (R Z4839 u8 8) u96 96),Z1038,Z1038⟩,⟨Z1768,(R Z5471 u96 96),Z1768,Z1768⟩,⟨Z2769,Z6955,Z2769,Z2769⟩⟩,⟨⟨(R u80 Z381 80),(R Z4016 u8 8),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u23 Z1157 23),Z4965,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1968,Z5837,Z1968,Z1968⟩,⟨Z2982,(R Z7257 u30 30),Z2982,Z2982⟩⟩,⟨⟨Z565,(R Z4182 u78 78),Z565,Z565⟩,⟨Z1341,(R Z5094 u78 78),Z1341,Z1341⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6390,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3237,(R Z7531 u30 30),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R Z7750 u28 28),(R u65 Z62 65)⟩,⟨(R u23 Z941 23),(R (R Z4741 u8 8) u96 96),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R (R Z1568 u78 78) u96 96),Z5266,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u113 Z2604 113),Z6795,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3813,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1093,(R (R Z4866 u8 8) u96 96),Z1093,Z1093⟩,⟨(R u107 Z1815 107),(R Z5609 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 (R u23 Z2796 23) 56),(R Z7002 u30 30),(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4080,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u23 Z1206 23),(R Z5002 u96 96),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2022,(R Z6062 u28 28),Z2022,Z2022⟩,⟨(R u43 Z3018 43),Z7403,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z615 u108 108),Z4251,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1357,(R Z5130 u78 78),Z1357,Z1357⟩,⟨(R u109 Z2325 109),(R Z6498 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3323,(R (R Z7591 u28 28) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R (R Z7782 u30 30) u104 104),(R u65 Z116 65)⟩,⟨Z993,(R (R Z4762 u8 8) u78 78),Z993,Z993⟩,⟨Z1584,Z5314,Z1584,Z1584⟩,⟨Z2664,Z6824,Z2664,Z2664⟩⟩,⟨⟨Z277,Z3861,Z277,Z277⟩,⟨Z1124,(R Z4904 u78 78),Z1124,Z1124⟩,⟨Z1863,(R Z5666 u96 96),Z1863,Z1863⟩,⟨(R u56 Z2850 56),(R Z7089 u104 104),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z484,(R Z4122 u78 78),Z484,Z484⟩,⟨Z1276,Z5030,Z1276,Z1276⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6178,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u45 Z3113 45),(R (R Z7444 u28 28) u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4480,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1394,(R (R Z5156 u78 78) u96 96),Z1394,Z1394⟩,⟨(R u49 Z2493 49),(R Z6569 u30 30),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3378,(R (R Z7643 u28 28) u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z165,Z3671,(R Z7818 u104 104),Z165⟩,⟨Z1022,(R Z4797 u8 8),Z1022,Z1022⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z5381 u96 96),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2714 113),(R Z6869 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z318,Z3883,Z318,Z318⟩,⟨Z1140,Z4925,Z1140,Z1140⟩,⟨(R u109 Z1925 109),(R Z5754 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2937 113),(R Z7140 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4147 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1305,(R Z5066 u78 78),Z1305,Z1305⟩,⟨(R u43 Z2217 43),Z6318,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7496,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u112 (R u80 Z810 80) 112),(R Z4559 u96 96),(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,⟨Z1453,(R Z5198 u96 96),Z1453,Z1453⟩,⟨(R u113 Z2516 113),(R Z6653 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3460,Z7665,Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40526 ok40526)
