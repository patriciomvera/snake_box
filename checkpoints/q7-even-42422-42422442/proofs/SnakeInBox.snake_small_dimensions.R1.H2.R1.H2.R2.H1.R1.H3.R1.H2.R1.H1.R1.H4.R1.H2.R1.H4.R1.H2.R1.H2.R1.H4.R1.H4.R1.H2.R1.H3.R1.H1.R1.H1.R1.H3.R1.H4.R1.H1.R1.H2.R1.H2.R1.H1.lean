import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s33386 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 1071950177185005610) (lf 57349)) (node (lf 1466531) (lf 9371657637358869921808) (lf 1466531) (lf 1466531)) (node (lf 131405666967695) (lf 1144030862041055272) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930605) (lf 950363987328352312) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 79791760605864921497911300) (lf 900827137522073616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062944631225090188) (lf 8855148807692109463576) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777863) (lf 9372081002112122585152) (lf 1777863) (lf 1777863)) (node (lf 66528306159701) (lf 1044923083607834632) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9346855575561) (lf 878296495940796446) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437512784544167936022) (lf 1116979577059786780) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 6510321693) (lf 950363984107126792) (lf 6510321693) (lf 6510321693)) (node (lf 17114816755) (lf 882782497342455820) (lf 17114816755) (lf 17114816755))) (node (node (lf 101715631349897) (lf 1135017070347386952) (lf 101715631349897) (lf 101715631349897)) (node (lf 1614019) (lf 1144001175226744862) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 950367283447365652) (lf 16443613413) (lf 16443613413)) (node (lf 3473695) (lf 1310780) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597587) (lf 3195245) (lf 104465953177656) (lf 1597587)) (node (lf 2751782949) (lf 7379562399781945344016) (lf 2751782949) (lf 2751782949)) (node (lf 53331750363153) (lf 9371846803936382615596) (lf 53331750363153) (lf 53331750363153)) (node (lf 1135039063399366828) (lf 134154579509308) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 2885787659) (lf 107212584583192) (lf 2885787659) (lf 2885787659)) (node (lf 925741) (lf 7600833261072361553944) (lf 925741) (lf 925741)) (node (lf 8120901717) (lf 139651802185806) (lf 8120901717) (lf 8120901717)) (node (lf 136905641205973) (lf 7674611221371986198536) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 114909770817677) (lf 107215269134376) (lf 114909770817677) (lf 114909770817677)) (node (lf 12819259563) (lf 1080958476085461020) (lf 12819259563) (lf 12819259563)) (node (lf 1843297) (lf 950349690724188172) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703836) (lf 130851279847436) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10671579275) (lf 1144030866671910996) (lf 10671579275) (lf 10671579275)) (node (lf 5302198343) (lf 9298059819944828796958) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 127558315409512) (lf 15638257831) (lf 15638257831)) (node (lf 3277107) (lf 8781397866791225835556) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 16375513148) (lf 10000375941)) (node (lf 11611234443) (lf 139647641436176) (lf 11611234443) (lf 11611234443)) (node (lf 1008921229322158224) (lf 9298167914032467279916) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1144046262788374758) (lf 1062977069569114216) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 9887652997286160605194) (lf 1143997876691820568) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11216124835160998084624) (lf 8855337958876459368472) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 14564270233) (lf 9298167932724164952142) (lf 14564270233) (lf 14564270233)) (node (lf 17114783975) (lf 130851011411976) (lf 17114783975) (lf 17114783975))) (node (node (lf 46731190509587) (lf 954857689941966892) (lf 46731190509587) (lf 46731190509587)) (node (lf 11658900736126696652828) (lf 14227767324) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 106994141370981130044981282) (lf 950340894765252622) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3252619) (lf 747685509006147604) (lf 3252619) (lf 3252619))) (node (node (lf 105014166282395) (lf 1144052854756982908) (lf 105014166282395) (lf 105014166282395)) (node (lf 44535120437257) (lf 9298239963929923944478) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 1044957720103157796) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440961) (lf 1062939679261163556) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134610055) (lf 3539327) (lf 10134610055) (lf 10134610055)) (node (lf 7315234853) (lf 900803493189877784) (lf 7315234853) (lf 7315234853)) (node (lf 134704470204565) (lf 138551351017536) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074449) (lf 16376291444) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080497671) (lf 116561319460892) (lf 2080497671) (lf 2080497671)) (node (lf 101167016476820) (lf 8855446045267516456984) (lf 101167016476820) (lf 101167016476820)) (node (lf 1810635) (lf 9372081032898448162936) (lf 1810635) (lf 1810635)) (node (lf 1121531563521933528) (lf 1062937482385784844) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10268893331) (lf 954870336271843392) (lf 10268893331) (lf 10268893331)) (node (lf 139650863194270) (lf 1144037459110920220) (lf 139650863194270) (lf 139650863194270)) (node (lf 8929278100447367282850) (lf 1044957718626762766) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3358995) (lf 1098968479770247204) (lf 3358995) (lf 3358995))) (node (node (lf 123705863905425) (lf 864770297587531792) (lf 123705863905425) (lf 123705863905425)) (node (lf 8560262138234951729288) (lf 1008916274136809512) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 14161330214) (lf 7449976939) (lf 7449976939)) (node (lf 3539279) (lf 101166210285606) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 7674728333653995716650) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 1008885487810969616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8191291231262545068174) (lf 1144037459110920232) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091627) (lf 1071972722139840568) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 110510650499207) (lf 1080943082922598416) (lf 110510650499207) (lf 110510650499207)) (node (lf 352271) (lf 864774695634141208) (lf 352271) (lf 352271)) (node (lf 2023635) (lf 131954818023496) (lf 2023635) (lf 2023635)) (node (lf 13724936103172250681444) (lf 6789140484234552836104) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1140957193) (lf 10940039198) (lf 1140957193) (lf 1140957193)) (node (lf 8120705081) (lf 109955994943516) (lf 8120705081) (lf 8120705081)) (node (lf 15101305045) (lf 1062965519663857672) (lf 15101305045) (lf 15101305045)) (node (lf 2056427) (lf 9395732492) (lf 2056427) (lf 2056427))) (node (node (lf 7969714099905612644488) (lf 14228676692) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11953940559313576148996) (lf 8855211861385427648542) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547813) (lf 1071972719723921428) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 13154648132) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 1044939574134423612) (lf 2483101701)) (node (lf 2751782921) (lf 8855301925681393827856) (lf 2751782921) (lf 2751782921)) (node (lf 12396716473473078722576) (lf 131952938975276) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584211023) (lf 1826876) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 878296495538143256) (lf 11476770955) (lf 11476770955)) (node (lf 532497) (lf 9150359763266782461976) (lf 532497) (lf 532497)) (node (lf 6510288921) (lf 138552693194836) (lf 6510288921) (lf 6510288921)) (node (lf 16980549861) (lf 8560117987306438590472) (lf 16980549861) (lf 16980549861))) (node (node (lf 936836693155233932) (lf 123156241842216) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 137451705614506) (lf 12885426204) (lf 137451705614506) (lf 137451705614506)) (node (lf 1585320401457348688) (lf 116007872462860) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902398014) (lf 1071944681774759950) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 33537050976269) (lf 1117015865977405536) (lf 33537050976269) (lf 33537050976269)) (node (lf 15503794375) (lf 136350046027806) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 1310815) (lf 16577781927) (lf 16577781927)) (node (lf 3408183) (lf 7674611236765148987428) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 130854635290686) (lf 13221666949)) (node (lf 3020251173) (lf 9298167898639304491024) (lf 3020251173) (lf 3020251173)) (node (lf 1080987069898621072) (lf 9372026947921477763116) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1144045712696983758) (lf 1099005866588143720) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 95117487743109) (lf 107212987154460) (lf 95117487743109) (lf 95117487743109)) (node (lf 1990835) (lf 116558433779736) (lf 1990835) (lf 1990835)) (node (lf 761931) (lf 9371954912317672259668) (lf 761931) (lf 761931)) (node (lf 66528440295481) (lf 7674485122781442850828) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182981046450943836164) (lf 1116987273641295907) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8523358271) (lf 16912449564) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 950350790370050062) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 1062930883168141332) (lf 3326211) (lf 3326211))) (node (node (lf 8191075032088930599054) (lf 684626310882066448) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128106595147973) (lf 9372080983420424912926) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 1071979317867429924) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178821) (lf 8560226089090658467876) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 878285499884830736) (lf 13356032135) (lf 13356032135)) (node (lf 33538124849165) (lf 1008889885857382424) (lf 33538124849165) (lf 33538124849165)) (node (lf 9002984002601856041108) (lf 9298086860234290741312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919587536) (lf 6272523563778688778248) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 87420906365063) (lf 131954482479132) (lf 87420906365063) (lf 87420906365063)) (node (lf 134152365310100) (lf 9150666008041444212760) (lf 134152365310100) (lf 134152365310100)) (node (lf 2056415) (lf 1004380791356112904) (lf 2056415) (lf 2056415)) (node (lf 1121531562716496056) (lf 7231862344203410636812) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10671546503) (lf 1080971125838446656) (lf 10671546503) (lf 10671546503)) (node (lf 4362575929) (lf 1135043453861691420) (lf 4362575929) (lf 4362575929)) (node (lf 7047258181) (lf 14161133582) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 855775199403425830) (lf 3375385) (lf 3375385))) (node (node (lf 1008894837821472912) (lf 1080943082922541072) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13893197963) (lf 15033172008) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 1071979318270083114) (lf 16040960235) (lf 16040960235)) (node (lf 3391829) (lf 8781505954281794551846) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138823) (lf 3260771) (lf 114360618450986) (lf 1138823)) (node (lf 1026915284114751620) (lf 1143993478645350416) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712209) (lf 1135043453861691432) (lf 1712209) (lf 1712209)) (node (lf 132507057823917) (lf 14966784056) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 110511187435657) (lf 1134996725959720976) (lf 110511187435657) (lf 110511187435657)) (node (lf 909351) (lf 954846689523728408) (lf 909351) (lf 909351)) (node (lf 1826967) (lf 8855392028460266979400) (lf 1826967) (lf 1826967)) (node (lf 136905641320661) (lf 90169080578056) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 79724190736521) (lf 1008913529518686238) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023593) (lf 123151745089564) (lf 66524816023593) (lf 66524816023593)) (node (lf 794719) (lf 1098994316682887176) (lf 794719) (lf 794719)) (node (lf 14020088513050675216444) (lf 8707745985290935238668) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7969822190145161560200) (lf 16912769148) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 117111478853765) (lf 105563719991326) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 122606553661476) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 15839002732) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3178869) (lf 1062957271447273532) (lf 4630618117)) (node (lf 2751766537) (lf 109960827043856) (lf 2751766537) (lf 2751766537)) (node (lf 132506252353743) (lf 9150512896649229615148) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735787) (lf 1044951125180874820) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13624270987) (lf 13087473688) (lf 13624270987) (lf 13624270987)) (node (lf 3020234769) (lf 105563317338136) (lf 3020234769) (lf 3020234769)) (node (lf 15101272277) (lf 138553498501216) (lf 15101272277) (lf 15101272277)) (node (lf 2023543) (lf 1044909887320457224) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 136350381572136) (lf 3422740499) (lf 3422740499)) (node (lf 1126004372394033306) (lf 1116998268757737500) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 123709890896033) (lf 950367282910494732) (lf 123709890896033) (lf 123709890896033)) (node (lf 140204310388927) (lf 765690006005432334) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10478164998020038557708) (lf 1135030264486920288) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8486430125394151096454) (lf 8265096195010743402526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642343) (lf 1004396186398179364) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178813) (lf 8560090981101837107236) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1006706695) (lf 3416479) (lf 134156257230956) (lf 1006706695)) (node (lf 33538124898341) (lf 9372026932528314974224) (lf 33538124898341) (lf 33538124898341)) (node (lf 1990867) (lf 7822320312737077985344) (lf 1990867) (lf 1990867)) (node (lf 7584211049) (lf 1071986468652433516) (lf 7584211049) (lf 7584211049))) (node (node (lf 94567664820362) (lf 94562496643100) (lf 94567664820362) (lf 94567664820362)) (node (lf 16443187379) (lf 138548666662936) (lf 16443187379) (lf 16443187379)) (node (lf 1007699) (lf 9298240000213807661152) (lf 1007699) (lf 1007699)) (node (lf 113643491687329514818043960) (lf 6272559594774731063308) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 117108257235077) (lf 900825489529700416) (lf 117108257235077) (lf 117108257235077)) (node (lf 516127) (lf 1117005965339246620) (lf 516127) (lf 516127)) (node (lf 1892547) (lf 1004400582968360974) (lf 1892547) (lf 1892547)) (node (lf 3227913) (lf 130851816718356) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140077751713934) (lf 8264825971336519286800) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912455598217) (lf 12885426216) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899593) (lf 950357389050527782) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342661) (lf 134151425392676) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133852209159) (lf 878288798419763216) (lf 40133852209159) (lf 40133852209159)) (node (lf 95119232770189) (lf 1143997876691763224) (lf 95119232770189) (lf 95119232770189)) (node (lf 729111) (lf 9371900858127027437632) (lf 729111) (lf 729111)) (node (lf 8255348851) (lf 76974940848136) (lf 8255348851) (lf 8255348851))) (node (node (lf 113810124955783) (lf 138546787147804) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228325415) (lf 9372062965723380514840) (lf 4228325415) (lf 4228325415)) (node (lf 1728667) (lf 1004392885984198664) (lf 1728667) (lf 1728667)) (node (lf 8389615731) (lf 8781397853597086302220) (lf 8389615731) (lf 8389615731))) (node (node (lf 10330573011789929414664) (lf 1135012667535679552) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953567416) (lf 900806791724859422) (lf 12953567416) (lf 12953567416)) (node (lf 7315693605) (lf 950349691261059092) (lf 7315693605) (lf 7315693605)) (node (lf 3522841) (lf 855777398426681386) (lf 3522841) (lf 3522841))) (node (node (lf 1008911880453030032) (lf 711647908646338576) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 100949364644900102929465414) (lf 17046683688) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846282987) (lf 950360688390766642) (lf 16846282987) (lf 16846282987)) (node (lf 3359063) (lf 8560226090190170095654) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3228009) (lf 11945869362) (lf 1204363)) (node (lf 15436406946) (lf 8855211853688846254096) (lf 15436406946) (lf 15436406946)) (node (lf 62128917192783) (lf 109962706092076) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167084) (lf 127557509644348) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 900803497552822404) (lf 89620398440472) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449436199) (lf 1134990677302902808) (lf 7449436199) (lf 7449436199)) (node (lf 9076798002143725928598) (lf 116562057658446) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443662549) (lf 8781397851398063046664) (lf 16443662549) (lf 16443662549))) (node (node (lf 114908697059465) (lf 1134996726899245086) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711688377) (lf 139646432772124) (lf 16711688377) (lf 16711688377)) (node (lf 1843423) (lf 1004380791624548364) (lf 1843423) (lf 1843423)) (node (lf 1139548161054703836) (lf 8707908114877520871436) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1946378251) (lf 1008922877850550356) (lf 1946378251) (lf 1946378251)) (node (lf 1026930679425286276) (lf 9150449838557864919070) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 14161281084) (lf 6912794663) (lf 6912794663)) (node (lf 3260721) (lf 6789149506826970382372) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9463472261) (lf 3309941) (lf 15570108476) (lf 9463472261)) (node (lf 7046897705) (lf 123154966773776) (lf 7046897705) (lf 7046897705)) (node (lf 123709085524113) (lf 9150539918246993887276) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203907735759) (lf 14161576004) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1155085) (lf 1080971123154092056) (lf 1155085) (lf 1155085)) (node (lf 4362412049) (lf 9298023787849274884120) (lf 4362412049) (lf 4362412049)) (node (lf 15101272265) (lf 139654083887216) (lf 15101272265) (lf 15101272265)) (node (lf 16712130803) (lf 107761266884616) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 138551552344104) (lf 12013707411) (lf 12013707411)) (node (lf 1423172670715166748) (lf 1008916274136809500) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1013431976714764448) (lf 1071979316256817164) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1148553160883421374) (lf 104463134605326) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10551960982613777399822) (lf 1135039058432458864) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874311) (lf 9150593953745941037086) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642281) (lf 1004407181514620964) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309885) (lf 101166076067876) (lf 3309885) (lf 3309885)))) (node (node (node (lf 9597689991) (lf 3408255) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723179) (lf 711652306021744664) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135043605) (lf 116561118134336) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584161873) (lf 15839518828) (lf 7584161873) (lf 7584161873))) (node (node (lf 2080514063) (lf 109964249595932) (lf 2080514063) (lf 2080514063)) (node (lf 12416491669) (lf 9298086838244058185752) (lf 12416491669) (lf 12416491669)) (node (lf 1007643) (lf 9372081019704308629600) (lf 1007643) (lf 1007643)) (node (lf 136905775456441) (lf 747685508469276684) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237015) (lf 12885450816) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 1135023662652096540) (lf 12953575583) (lf 12953575583)) (node (lf 1925283) (lf 950363984509779982) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 855774099891798052) (lf 3244301) (lf 3244301))) (node (node (lf 106113677910161) (lf 9371630615761105649680) (lf 106113677910161) (lf 106113677910161)) (node (lf 128107668906121) (lf 1116998268757737512) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992019110461640) (lf 1044951123167608870) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457353) (lf 828753594928267302) (lf 3457353) (lf 3457353)))) (node (node (node (lf 40133852274697) (lf 774708755769425936) (lf 40133852274697) (lf 40133852274697)) (node (lf 95119165653132) (lf 7379409281792660979736) (lf 95119165653132) (lf 95119165653132)) (node (lf 974871) (lf 9150666030031676768320) (lf 974871) (lf 974871)) (node (lf 16443662515) (lf 6124985639985762959368) (lf 16443662515) (lf 16443662515))) (node (node (lf 927828394321764490) (lf 89620801191966) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11437512784544570687526) (lf 10603446300) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 9224371956932425629850) (lf 950357387037261832) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114833147) (lf 8707628891700623392780) (lf 17114833147) (lf 17114833147))) (node (node (lf 84122774184073) (lf 954873085252239432) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953518240) (lf 1008893184392364062) (lf 12953518240) (lf 12953518240)) (node (lf 15906709733) (lf 950357387842568212) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 855785095008075832) (lf 3522845) (lf 3522845))) (node (node (lf 417827) (lf 8264852992934283558928) (lf 417827) (lf 417827)) (node (lf 100949364644899552838074382) (lf 1008922871206674472) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15772246187) (lf 1062965522482430002) (lf 15772246187) (lf 15772246187)) (node (lf 3391835) (lf 882798990016872490) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90119) (lf 3440993) (lf 1098971775351881770) (lf 90119)) (node (lf 1351717) (lf 864770297587630096) (lf 1351717) (lf 1351717)) (node (lf 131405532717199) (lf 1080987063388209192) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016824881924623630630956) (lf 950367285863284792) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 79791760605869320014209030) (lf 13087408144) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 129753983254668) (lf 9150296712871999160344) (lf 129753983254668) (lf 129753983254668)) (node (lf 2023641) (lf 113263120072776) (lf 2023641) (lf 2023641)) (node (lf 68727597867093) (lf 10738532360) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140973581) (lf 864780749256523806) (lf 1140973581) (lf 1140973581)) (node (lf 1515577) (lf 1134993975837704220) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 950367282642059272) (lf 8389369941) (lf 8389369941)) (node (lf 17114816747) (lf 1044912086343712780) (lf 17114816747) (lf 17114816747))) (node (node (lf 119307817394313) (lf 1144024269602144328) (lf 119307817394313) (lf 119307817394313)) (node (lf 1630403) (lf 94568603549726) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1044951121959649300) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 1071961175657136190) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 114361557975096) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 105562780467216) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843385361) (lf 113261241024556) (lf 62127843385361) (lf 62127843385361)) (node (lf 1957999) (lf 679996) (lf 1957999) (lf 1957999))) (node (node (lf 5033271307) (lf 774702701744513048) (lf 5033271307) (lf 5033271307)) (node (lf 532521) (lf 7822194189957278826520) (lf 532521) (lf 532521)) (node (lf 5973385241) (lf 123159530176596) (lf 5973385241) (lf 5973385241)) (node (lf 16712114405) (lf 8560054936911655288840) (lf 16712114405) (lf 16712114405))) (node (node (lf 114909770817673) (lf 109964249595944) (lf 114909770817673) (lf 114909770817673)) (node (lf 12819194011) (lf 1116987273641295900) (lf 12819194011) (lf 12819194011)) (node (lf 12986944728738600517712) (lf 1004392886252634124) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139104597410012) (lf 81373390077966) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1302683) (lf 1080987066810892384) (lf 1302683) (lf 1302683)) (node (lf 6912811079) (lf 116558836432926) (lf 6912811079) (lf 6912811079)) (node (lf 16577847527) (lf 130856850292846) (lf 16577847527) (lf 16577847527)) (node (lf 3309875) (lf 91270471270436) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 8560172060188781084734) (lf 11074117765)) (node (lf 15772000427) (lf 9150512881256066826256) (lf 15772000427) (lf 15772000427)) (node (lf 1080978823360086160) (lf 9371954890327439704108) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1080995317913796814) (lf 1062977070374420584) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 9887652997285959254020) (lf 1144003925751349272) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466419) (lf 9298059816646293913624) (lf 1466419) (lf 1466419)) (node (lf 16711884953) (lf 9371954909019137376334) (lf 16711884953) (lf 16711884953)) (node (lf 1144050661371822310) (lf 134149546344456) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 46731190542357) (lf 954870334929666092) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564735) (lf 15033171996) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 122606285078542) (lf 1892581) (lf 1892581)) (node (lf 3260675) (lf 1098966279941685268) (lf 3260675) (lf 3260675))) (node (node (lf 88521357582479) (lf 1144052856904466556) (lf 88521357582479) (lf 88521357582479)) (node (lf 57729259970569) (lf 9372026940224896368670) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487591464) (lf 1062965521542905892) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3506497) (lf 1098968476816998436) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208351879) (lf 1597475) (lf 11208351879) (lf 11208351879)) (node (lf 4094009357) (lf 10200776728) (lf 4094009357) (lf 4094009357)) (node (lf 9003002018649834406084) (lf 139650862661696) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856721) (lf 16376389748) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5301854223) (lf 123156241842204) (lf 5301854223) (lf 5301854223)) (node (lf 134152768077988) (lf 9150593950447406153752) (lf 134152768077988) (lf 134152768077988)) (node (lf 2056413) (lf 950336496316022792) (lf 2056413) (lf 2056413)) (node (lf 1121531563521933496) (lf 10738565132) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10671562903) (lf 1008911880586788928) (lf 10671562903) (lf 10671562903)) (node (lf 1581121) (lf 1117024657037197340) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1062972117136277518) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 11007164452) (lf 3178773) (lf 3178773))) (node (node (lf 123708011454617) (lf 9663905808) (lf 123708011454617) (lf 123708011454617)) (node (lf 8560262142083443769480) (lf 1135017065582231592) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 14966636582) (lf 7315742763) (lf 7315742763)) (node (lf 3211601) (lf 855775192826740774) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 8560172049193664806954) (lf 1204357)) (node (lf 10773348923200854310916) (lf 1080943082922639376) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8781650092566125297806) (lf 1117024657037197352) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057873069) (lf 1098994319904112696) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 110511187370119) (lf 1080953530431176720) (lf 110511187370119) (lf 110511187370119)) (node (lf 909355) (lf 900803493189976088) (lf 909355) (lf 909355)) (node (lf 1728663) (lf 138551887888456) (lf 1728663) (lf 1728663)) (node (lf 13724918087124272316500) (lf 738665109706276872) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 44531361882121) (lf 13087522846) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825541145) (lf 327708) (lf 3825541145) (lf 3825541145)) (node (lf 16980386013) (lf 1062972116733624328) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 8560145011103226118156) (lf 2072701) (lf 2072701))) (node (node (lf 7969822190145161576596) (lf 15033983072) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97926681115941660810297348) (lf 9150359766565317345310) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 1098994317488193556) (lf 15369543845) (lf 15369543845)) (node (lf 3227941) (lf 13959954512) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 12751192124) (lf 4630585349)) (node (lf 7046766631) (lf 9150449830861283524624) (lf 7046766631) (lf 7046766631)) (node (lf 123709085573321) (lf 136350985551916) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523735147) (lf 1071979319612260414) (lf 8523735147) (lf 8523735147))) (node (node (lf 13624254603) (lf 864780748853870616) (lf 13624254603) (lf 13624254603)) (node (lf 925761) (lf 9297933715856727310360) (lf 925761) (lf 925761)) (node (lf 8120901705) (lf 139652204838996) (lf 8120901705) (lf 8120901705)) (node (lf 16980549845) (lf 101164197019656) (lf 16980549845) (lf 16980549845))) (node (node (lf 936836693155233928) (lf 123158389325864) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 137451705614490) (lf 927847081589604380) (lf 137451705614490) (lf 137451705614490)) (node (lf 1585320401457315920) (lf 122604942229516) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544365527102) (lf 10738581518) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10478020865789331144716) (lf 1135030259721961507) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13490512007) (lf 138549069316126) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 1826976) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 8560054952304818077732) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 130855037943876) (lf 13221798021)) (node (lf 4094009387) (lf 9371954874934276915216) (lf 4094009387) (lf 4094009387)) (node (lf 696403) (lf 9298276000423524368428) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 15570985064) (lf 1974385) (lf 1974385))) (node (node (lf 774698310208405636) (lf 13086556188) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16308920467) (lf 123155503644696) (lf 16308920467) (lf 16308920467)) (node (lf 1007709) (lf 9298239993616737894484) (lf 1007709) (lf 1007709)) (node (lf 66528306077753) (lf 8781289767206029213708) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268876947) (lf 1116987273641484332) (lf 10268876947) (lf 10268876947)) (node (lf 4362592287) (lf 17046683676) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 1004393985898496014) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 9932603412) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843104918) (lf 6346364587667236257808) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107132035271) (lf 11543085096) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915977) (lf 14161313828) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227973) (lf 8781695104366632828964) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7305658333200028598407) (lf 89619861569552) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723173) (lf 1080947480969052184) (lf 59927477723173) (lf 59927477723173)) (node (lf 9003002017000365523092) (lf 9371873836529263165504) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507124990160) (lf 630578718649188360) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 113809185431687) (lf 136352529055772) (lf 113809185431687) (lf 113809185431687)) (node (lf 134152767963284) (lf 9298239960631389061144) (lf 134152767963284) (lf 134152767963284)) (node (lf 1826971) (lf 950340894362599432) (lf 1826971) (lf 1826971)) (node (lf 1121530463204868280) (lf 8707601870102859120652) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 711652314142883974) (lf 1116998271643877440) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1441187619047702584) (lf 1144050653250650140) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 14966439950) (lf 7047258149) (lf 7047258149)) (node (lf 3408153) (lf 1071947981517602854) (lf 3408153) (lf 3408153))) (node (node (lf 1008911880453079192) (lf 1116971880478375952) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1053955576127045770) (lf 16107044904) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846266603) (lf 1099000916034355242) (lf 16846266603) (lf 16846266603)) (node (lf 3424597) (lf 9002866883166711824422) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 8707908131370195288106) (lf 1204359)) (node (lf 335911) (lf 94567664025616) (lf 335911) (lf 335911)) (node (lf 53331750412361) (lf 1144050653250650152) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091565) (lf 116011227922492) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 684626317392527492) (lf 1134986279256612880) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 516111) (lf 1008889885857480728) (lf 516111) (lf 516111)) (node (lf 2023623) (lf 9298167929425630068808) (lf 2023623) (lf 2023623)) (node (lf 16712114419) (lf 6567788562548890320904) (lf 16712114419) (lf 16712114419))) (node (node (lf 88520417992845) (lf 1080950779503992862) (lf 88520417992845) (lf 88520417992845)) (node (lf 66524816023577) (lf 131948911853596) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 14161084424) (lf 778319) (lf 778319)) (node (lf 14020088513050138345532) (lf 107761535320076) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269787) (lf 16913031292) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 7600923336363444011038) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274567) (lf 122606687879206) (lf 7047274567) (lf 7047274567)) (node (lf 3162411) (lf 15973220462) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3195253) (lf 13153894460) (lf 2483200005)) (node (lf 7046766629) (lf 8855337954478412857360) (lf 7046766629) (lf 7046766629)) (node (lf 123709085573265) (lf 9371873825534146887724) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192090831) (lf 1062965523690389572) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11476885643) (lf 954870333587488792) (lf 11476885643) (lf 11476885643)) (node (lf 7583670313) (lf 8265006119719660945432) (lf 7583670313) (lf 7583670313)) (node (lf 14564368585) (lf 139653010145376) (lf 14564368585) (lf 14564368585)) (node (lf 8523817079) (lf 9127297032) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422773267) (lf 136352529055784) (lf 3422773267) (lf 3422773267)) (node (lf 35738221912093) (lf 1135012667535654940) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709622460577) (lf 1044951121422778380) (lf 123709622460577) (lf 123709622460577)) (node (lf 1148555360443678942) (lf 101164599672846) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1302559) (lf 1144037463741677664) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 9150539910550412492830) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 116009483075620) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195197) (lf 97867541135396) (lf 3195197) (lf 3195197)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 134156391448686) (lf 2617319431)) (node (lf 24741897609229) (lf 9298275985030361579536) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728659) (lf 9150485886046581620800) (lf 1728659) (lf 1728659)) (node (lf 7584211025) (lf 1099008065611399276) (lf 7584211025) (lf 7584211025))) (node (node (lf 94567463469188) (lf 107213926793244) (lf 94567463469188) (lf 94567463469188)) (node (lf 12013838485) (lf 139648178307096) (lf 12013838485) (lf 12013838485)) (node (lf 679963) (lf 9372026976508780085344) (lf 679963) (lf 679963)) (node (lf 13872496543862660726840) (lf 666609714691473420) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14295441557) (lf 900827140743299136) (lf 14295441557) (lf 14295441557)) (node (lf 1040447) (lf 1135020364117164060) (lf 1040447) (lf 1040447)) (node (lf 1892515) (lf 950360685974847502) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 747687708834709540) (lf 3293449) (lf 3293449))) (node (node (lf 88521357598865) (lf 8855121781696298680336) (lf 88521357598865) (lf 88521357598865)) (node (lf 128106595131529) (lf 954868679756480552) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 950360687585460262) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293511) (lf 765703200144965670) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13745036271621) (lf 79167521841168) (lf 13745036271621) (lf 13745036271621)) (node (lf 130303739125925) (lf 711652306692849688) (lf 130303739125925) (lf 130303739125925)) (node (lf 778263) (lf 9150593972437638709312) (lf 778263) (lf 778263)) (node (lf 7852679219) (lf 720654014831771656) (lf 7852679219) (lf 7852679219))) (node (node (lf 711647915559436422) (lf 138551552344092) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4228276263) (lf 9372080980121890029592) (lf 4228276263) (lf 4228276263)) (node (lf 2056395) (lf 950350789967396872) (lf 2056395) (lf 2056395)) (node (lf 8389615723) (lf 765688906493804556) (lf 8389615723) (lf 8389615723))) (node (node (lf 10330573028832560988180) (lf 1135014321366990912) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115624272032) (lf 10603528222) (lf 106115624272032) (lf 106115624272032)) (node (lf 7852564549) (lf 1004392886789505044) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 1062942981286101034) (lf 3375389) (lf 3375389))) (node (node (lf 303139) (lf 6346391609265000529936) (lf 303139) (lf 303139)) (node (lf 100948774286038799349235726) (lf 1080977167783411752) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 116010422599730) (lf 16040943819) (lf 16040943819)) (node (lf 3424599) (lf 114360350015526) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335435) (lf 3309929) (lf 127555295051826) (lf 1335435)) (node (lf 126455045701766) (lf 9150359758868735950864) (lf 126455045701766) (lf 126455045701766)) (node (lf 53331750412305) (lf 7822320301741961707564) (lf 53331750412305) (lf 53331750412305)) (node (lf 1080994218402152620) (lf 129756532932668) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 900803498022609030) (lf 107212584484888) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 368681) (lf 1143997876691861528) (lf 368681) (lf 368681)) (node (lf 1777753) (lf 123159127523406) (lf 1777753) (lf 1777753)) (node (lf 139104933028069) (lf 91268592222216) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 114909770817679) (lf 1134993975838007326) (lf 114909770817679) (lf 114909770817679)) (node (lf 16711622809) (lf 900814488306286620) (lf 16711622809) (lf 16711622809)) (node (lf 1827023) (lf 950340894631034892) (lf 1827023) (lf 1827023)) (node (lf 139105000128748) (lf 127552744914956) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 2080595987) (lf 1080980471888609364) (lf 2080595987) (lf 2080595987)) (node (lf 8412670170696942895236) (lf 9298023791147809767454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 14966587452) (lf 16040927463) (lf 16040927463)) (node (lf 3309873) (lf 747687702123823140) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 1099008059235991612) (lf 10000343173)) (node (lf 7046766601) (lf 131951059927056) (lf 7046766601) (lf 7046766601)) (node (lf 132505178546321) (lf 9298113870836938735660) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203773485263) (lf 1062972121565462608) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 24740957921293) (lf 1116999920173121560) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583834153) (lf 9371810764144247308312) (lf 7583834153) (lf 7583834153)) (node (lf 16711950553) (lf 138555109113976) (lf 16711950553) (lf 16711950553)) (node (lf 17114800375) (lf 114358336749576) (lf 17114800375) (lf 17114800375))) (node (node (lf 7748434236364146507923) (lf 139651063988264) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1423205656265465900) (lf 1080973869248479260) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1013431976714698912) (lf 1098994316951322636) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9408965512754617893054) (lf 130851414065166) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777367054) (lf 1135039055815114819) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535120453641) (lf 9298167906335885885470) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129453998121) (lf 1004410480049553444) (lf 62129453998121) (lf 62129453998121)) (node (lf 3350935) (lf 882795691481989156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3441023) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 83565568294936) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726248130400632900) (lf 123158187999296) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992464) (lf 1099009165123027054) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 43432789811215) (lf 1335324) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443187365) (lf 8265096191712208519192) (lf 16443187365) (lf 16443187365)) (node (lf 104576584825608356753915930) (lf 9298276037806919712880) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641238745) (lf 765699906978791436) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2080579607) (lf 13087801408) (lf 2080579607) (lf 2080579607)) (node (lf 17114341567) (lf 1080987063388209180) (lf 17114341567) (lf 17114341567)) (node (lf 1990851) (lf 1004407180038225934) (lf 1990851) (lf 1990851)) (node (lf 3260685) (lf 882795697656070180) (lf 3260685) (lf 3260685))) (node (node (lf 123705863954577) (lf 711647907975233552) (lf 123705863954577) (lf 123705863954577)) (node (lf 8560262142083443769540) (lf 1135012667535654952) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117020816129425608) (lf 1044957720237375526) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359055) (lf 7010591501604692099110) (lf 3359055) (lf 3359055)))) (node (node (node (lf 40134926016521) (lf 878296495001272336) (lf 40134926016521) (lf 40134926016521)) (node (lf 129753983303844) (lf 86871619387416) (lf 129753983303844) (lf 129753983303844)) (node (lf 103367511432038938879508502) (lf 9298239982621621616704) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880243) (lf 81372987424776) (lf 16577880243) (lf 16577880243))) (node (node (lf 927828394321764486) (lf 86865915215902) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11437512784544570687510) (lf 927828389891653660) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1810525) (lf 950360685572194312) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 9002776796880513089548) (lf 16980599027) (lf 16980599027))) (node (node (lf 88520954929289) (lf 1008916278633300040) (lf 88520954929289) (lf 88520954929289)) (node (lf 1597507) (lf 1080950779504033822) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 950360686377500692) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 12349341752) (lf 3359007) (lf 3359007))) (node (node (lf 1351843) (lf 8855148803294062952464) (lf 1351843) (lf 1351843)) (node (lf 131405666967755) (lf 1080980466318344232) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224444023324234301610) (lf 1098994319501459506) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440987) (lf 936842186350624810) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 11408998442) (lf 77978150488493595035746308)) (node (lf 10773096719422698307588) (lf 900799095143464976) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 131405532684431) (lf 1117015860944044072) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429734148749317144620) (lf 1044951124375568440) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 79791760605869320014209028) (lf 1008895936393117712) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 352295) (lf 9297870665461944008728) (lf 352295) (lf 352295)) (node (lf 1777815) (lf 116561655005256) (lf 1777815) (lf 1777815)) (node (lf 66528306045013) (lf 6125057697579801018376) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1140973577) (lf 878307491057238046) (lf 1140973577) (lf 1140973577)) (node (lf 4362543145) (lf 1144001175226662940) (lf 4362543145) (lf 4362543145)) (node (lf 6241820701) (lf 1044951121154342920) (lf 6241820701) (lf 6241820701)) (node (lf 2089211) (lf 1062926485121630220) (lf 2089211) (lf 2089211))) (node (node (lf 119309428007049) (lf 13826023502) (lf 119309428007049) (lf 119309428007049)) (node (lf 1663171) (lf 7822194193255813709854) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1062965520469164052) (lf 15906676901) (lf 15906676901)) (node (lf 3522847) (lf 1098982773421408318) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3309933) (lf 127555697705016) (lf 872488965)) (node (lf 57727112241189) (lf 7600923328666862616592) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192721) (lf 116559775957036) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574799) (lf 1728572) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9597722763) (lf 774708756306296856) (lf 9597722763) (lf 9597722763)) (node (lf 335889) (lf 8264916047727113371672) (lf 335889) (lf 335889)) (node (lf 6510288969) (lf 131955623329876) (lf 6510288969) (lf 6510288969)) (node (lf 16712114389) (lf 93467615510536) (lf 16712114389) (lf 16712114389))) (node (node (lf 720655664502898824) (lf 1597480) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16845889707) (lf 1135001672419213340) (lf 16845889707) (lf 16845889707)) (node (lf 12986944728738600517712) (lf 1004393985764278284) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089087) (lf 747685508603494414) (lf 2089087) (lf 2089087))) (node (node (lf 1269907) (lf 1080987068958376032) (lf 1269907) (lf 1269907)) (node (lf 98531217785703672605851654) (lf 123155906297886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 1310803) (lf 16040911047) (lf 16040911047)) (node (lf 3326259) (lf 765702100633337892) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221601413) (lf 3473785) (lf 114361960628286) (lf 13221601413)) (node (lf 1053936882281627786) (lf 9298086833846011674640) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1080987069898670224) (lf 9150666019036560490540) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1144046262788374734) (lf 1071984268823871592) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 9887652997286160605188) (lf 1143997876692082712) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1378164161560985618) (lf 9371846792941266337816) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 9150593986187708924056) (lf 9298239990318203011150) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2039929) (lf 720654015100207116) (lf 2039929) (lf 2039929))) (node (node (lf 46731190509573) (lf 1008900885470511148) (lf 46731190509573) (lf 46731190509573)) (node (lf 532543) (lf 16107044892) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 950349690858405902) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 10738630676) (lf 3285391) (lf 3285391))) (node (node (lf 105014166282391) (lf 684626310076760080) (lf 105014166282391) (lf 105014166282391)) (node (lf 57729796874249) (lf 9298275992726942973982) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205353373736) (lf 1062972118612672548) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522881) (lf 11006345252) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355835527) (lf 684626310546522128) (lf 13355835527) (lf 13355835527)) (node (lf 7315365933) (lf 927825091356753944) (lf 7315365933) (lf 7315365933)) (node (lf 8117540287063797563540) (lf 8265069192104676802624) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587536) (lf 5239505895649074839560) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 87420906365067) (lf 123158389325852) (lf 87420906365067) (lf 87420906365067)) (node (lf 134152768077972) (lf 9298167903037351002136) (lf 134152768077972) (lf 134152768077972)) (node (lf 1810587) (lf 1004379691844468744) (lf 1810587) (lf 1810587)) (node (lf 1121531563521802424) (lf 6272631652368769122316) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10268893319) (lf 1008913531800387648) (lf 10268893319) (lf 10268893319)) (node (lf 4362592317) (lf 1135039055815114780) (lf 4362592317) (lf 4362592317)) (node (lf 7315726437) (lf 1071979316391034894) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 828753601639153702) (lf 3277077) (lf 3277077))) (node (node (lf 123708011454609) (lf 927820693310242832) (lf 123708011454609) (lf 123708011454609)) (node (lf 8560262142083443753096) (lf 13825065000) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8255299691) (lf 122606955495466) (lf 8255299691) (lf 8255299691)) (node (lf 3342673) (lf 1044926379994873894) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 107763548586026) (lf 1335429)) (node (lf 11611185285) (lf 1116971880478474256) (lf 11611185285) (lf 11611185285)) (node (lf 8781650092566125265038) (lf 1135039055815114792) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127639725) (lf 12348710968) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 84122371432581) (lf 1080971122617221136) (lf 84122371432581) (lf 84122371432581)) (node (lf 516135) (lf 10200875032) (lf 516135) (lf 516135)) (node (lf 1827015) (lf 139651399532616) (lf 1827015) (lf 1827015)) (node (lf 13724936101522781798484) (lf 8560027915313891016712) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5435957261) (lf 927831144039825438) (lf 5435957261) (lf 5435957261)) (node (lf 8120639529) (lf 113254932480028) (lf 8120639529) (lf 8120639529)) (node (lf 16980353237) (lf 1071972718918615048) (lf 16980353237) (lf 16980353237)) (node (lf 68727329366077) (lf 104463000387596) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7969822186296669536392) (lf 16107724912) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11953940565910645915652) (lf 9297933719155262193694) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003074085041038983332) (lf 14161182740) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260709) (lf 1071984265401319528) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 3506545) (lf 936856480001851452) (lf 1409392645)) (node (lf 57727112241161) (lf 9298023783451228373008) (lf 57727112241161) (lf 57727112241161)) (node (lf 132505178595529) (lf 138550008840236) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523735143) (lf 14161526846) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403045515) (lf 878307490654584856) (lf 10403045515) (lf 10403045515)) (node (lf 925713) (lf 9371720692151699734552) (lf 925713) (lf 925713)) (node (lf 5973286937) (lf 131956428636256) (lf 5973286937) (lf 5973286937)) (node (lf 16443547861) (lf 882780298319200264) (lf 16443547861) (lf 16443547861))) (node (node (lf 936836693155217544) (lf 131952334995496) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 137451705548954) (lf 1008911876090232860) (lf 137451705548954) (lf 137451705548954)) (node (lf 123709890961617) (lf 950363984375562252) (lf 123709890961617) (lf 123709890961617)) (node (lf 14093884494345342271550) (lf 6272631653468280750094) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10478164980977407000588) (lf 1135030262339436640) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15503843527) (lf 139648580960286) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 950350791846445092) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506487) (lf 8707628904894762926116) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 127557308317776) (lf 7231862348606289805445)) (node (lf 3020251149) (lf 9150666003643397701648) (lf 3020251149) (lf 3020251149)) (node (lf 1745107) (lf 9372062976718496792620) (lf 1745107) (lf 1745107)) (node (lf 62129856946281) (lf 15571083368) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79174300680324) (lf 94560953065500) (lf 79174300680324) (lf 79174300680324)) (node (lf 12416606373) (lf 131951596797976) (lf 12416606373) (lf 12416606373)) (node (lf 761883) (lf 9372062998708729348180) (lf 761883) (lf 761883)) (node (lf 13872496543863466164312) (lf 78074720927756) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14295408787) (lf 1144008874291871788) (lf 14295408787) (lf 14295408787)) (node (lf 8523358271) (lf 1008919572671741980) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 1004396184921784334) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 8560145015501272629268) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843104910) (lf 7084234350616960499728) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912455614601) (lf 1116987273641295912) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803301) (lf 14966620196) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260741) (lf 127554355527716) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122313) (lf 107212047613968) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 1116976278524887064) (lf 59926403915789) (lf 59926403915789)) (node (lf 729159) (lf 8855392024062220468288) (lf 729159) (lf 729159)) (node (lf 132507124957392) (lf 7674476113383164837896) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 113810124972175) (lf 138546786885660) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228325427) (lf 9372026936926361485336) (lf 4228325427) (lf 4228325427)) (node (lf 1728715) (lf 122606285029384) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 9002749775282748817420) (lf 2056315) (lf 2056315))) (node (node (lf 1253401) (lf 1116999922857476160) (lf 1253401) (lf 1253401)) (node (lf 106115691389089) (lf 1144052852273938460) (lf 106115691389089) (lf 106115691389089)) (node (lf 7852630117) (lf 116009215361044) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 11141382182) (lf 3424537) (lf 3424537))) (node (node (lf 1008911880453079184) (lf 1134986279256293392) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1695823) (lf 16643981352) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 14161362986) (lf 15906726091) (lf 15906726091)) (node (lf 3490133) (lf 104464745218086) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 129753781469226) (lf 1335431)) (node (lf 843815) (lf 7822194185559232315408) (lf 843815) (lf 843815)) (node (lf 62127843434569) (lf 1144052852273938472) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127590573) (lf 116011630624828) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7379382255801213173892) (lf 1135014318145765392) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 909375) (lf 1080947480969150488) (lf 909375) (lf 909375)) (node (lf 1630359) (lf 9372026963314640552008) (lf 1630359) (lf 1630359)) (node (lf 139104664576213) (lf 6789149491433807593480) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114908697059469) (lf 1080950779504255006) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524279021593) (lf 136347495235612) (lf 66524279021593) (lf 66524279021593)) (node (lf 1040479) (lf 14966390792) (lf 1040479) (lf 1040479)) (node (lf 139105067245805) (lf 8560226075896518934540) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2080612379) (lf 17046986878) (lf 2080612379) (lf 2080612379)) (node (lf 1026937276696404162) (lf 8265006123018195828766) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274535) (lf 122606956314666) (lf 7047274535) (lf 7047274535)) (node (lf 3211569) (lf 16375873652) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3228021) (lf 1044949469739221052) (lf 4630683653)) (node (lf 57727112224777) (lf 113259361976336) (lf 57727112224777) (lf 57727112224777)) (node (lf 132505178595473) (lf 8265096202707324796972) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203907735783) (lf 1062972120760156228) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13624500363) (lf 1008895936929988632) (lf 13624500363) (lf 13624500363)) (node (lf 4362444817) (lf 8855301930079440338968) (lf 4362444817) (lf 4362444817)) (node (lf 16711885013) (lf 136355548954736) (lf 16711885013) (lf 16711885013)) (node (lf 991351) (lf 104462731952136) (lf 991351) (lf 991351))) (node (node (lf 82814444134824463330082835) (lf 138546786926627) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 68723839311901) (lf 1144019866924613660) (lf 68723839311901) (lf 68723839311901)) (node (lf 1013431976714764496) (lf 1062965519932293132) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1148555360443547838) (lf 9529950222) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10551960965571011592206) (lf 1117024662070427760) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729259987013) (lf 9298113863140357341214) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 122606552842276) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244349) (lf 7674674287159932289060) (lf 3244349) (lf 3244349)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964965) (lf 9372062961325334003728) (lf 59926403964965) (lf 59926403964965)) (node (lf 1744981) (lf 9298059838636526469184) (lf 1744981) (lf 1744981)) (node (lf 7584194665) (lf 1099008066416705644) (lf 7584194665) (lf 7584194665))) (node (node (lf 94567664820356) (lf 105557411520540) (lf 94567664820356) (lf 94567664820356)) (node (lf 16443138213) (lf 7822347312344609701912) (lf 16443138213) (lf 16443138213)) (node (lf 1007691) (lf 9298276029010826690656) (lf 1007691) (lf 1007691)) (node (lf 13872496542763149099064) (lf 8707529812508821061644) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14295408773) (lf 12885426211) (lf 14295408773) (lf 14295408773)) (node (lf 8523341855) (lf 1144027563506122780) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 1004403881503293454) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 765702107344224292) (lf 3326217) (lf 3326217))) (node (node (lf 106113677910169) (lf 9150269686876188377104) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107668971721) (lf 1008911876090232872) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150666052579048063176) (lf 116009617293350) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3342663) (lf 93469628776486) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40133852209157) (lf 79169333821456) (lf 40133852209157) (lf 40133852209157)) (node (lf 130303739125901) (lf 6346391613663047041048) (lf 130303739125901) (lf 130303739125901)) (node (lf 974919) (lf 9298167925027583557696) (lf 974919) (lf 974919)) (node (lf 111830139851395719213236274) (lf 78074452492296) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7600770206283894702214) (lf 139651063988252) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3422871575) (lf 86864103194652) (lf 3422871575) (lf 3422871575)) (node (lf 1663131) (lf 1004393985495842824) (lf 1663131) (lf 1663131)) (node (lf 8523833459) (lf 7231889365801174908940) (lf 8523833459) (lf 8523833459))) (node (node (lf 84628054252196339615170568) (lf 1144021520621748288) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953567392) (lf 927828389891735582) (lf 12953567392) (lf 12953567392)) (node (lf 7852564517) (lf 950350790772703252) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 11409817642) (lf 3391773) (lf 3391773))) (node (node (lf 319523) (lf 7084261372214724771856) (lf 319523) (lf 319523)) (node (lf 100949364644900102929465358) (lf 1135020364117164072) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 950367285460631602) (lf 16040943787) (lf 16040943787)) (node (lf 3490135) (lf 8781695105466144456742) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597579) (lf 3342697) (lf 855785088431390776) (lf 1597579)) (node (lf 126455045701766) (lf 9297933711458680799248) (lf 126455045701766) (lf 126455045701766)) (node (lf 62127843434513) (lf 8855337969871575646252) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135039063399415980) (lf 129757338239036) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 900803498022609028) (lf 734173610880778264) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 532525) (lf 7379472332187444281368) (lf 532525) (lf 532525)) (node (lf 6510288981) (lf 131955220676686) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028053) (lf 765686707470549000) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88520417976457) (lf 1135014319085289502) (lf 88520417976457) (lf 88520417976457)) (node (lf 136902151184537) (lf 11543085084) (lf 136902151184537) (lf 136902151184537)) (node (lf 2089183) (lf 116009215295500) (lf 2089183) (lf 2089183)) (node (lf 139105000128732) (lf 9003074034455920082956) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 2080595979) (lf 1117009268907638868) (lf 2080595979) (lf 2080595979)) (node (lf 1026937276495052932) (lf 9371810767442782191646) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577798375) (lf 116011228725310) (lf 16577798375) (lf 16577798375)) (node (lf 3326257) (lf 7674593222366639472676) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 15838576700) (lf 11074084997)) (node (lf 1400875) (lf 136349106503696) (lf 1400875) (lf 1400875)) (node (lf 132506252353681) (lf 9371900847131911159852) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203773452495) (lf 1071979320820219984) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 80999653353768227677749252) (lf 1134996726496591896) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583637521) (lf 7822320290746845429784) (lf 7583637521) (lf 7583637521)) (node (lf 15101272217) (lf 139654620758136) (lf 15101272217) (lf 15101272217)) (node (lf 16712130791) (lf 8781695088973470040072) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 11544059948) (lf 1220629) (lf 1220629)) (node (lf 11658900736126696652828) (lf 1135017065582231580) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1013431976446263456) (lf 14161117196) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162371) (lf 134149948997646) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572064459407374) (lf 1135039060579942512) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729259986953) (lf 9371954882630858309662) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 1004417077119418404) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375425) (lf 936838887815741476) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208302727) (lf 3473791) (lf 11208302727) (lf 11208302727)) (node (lf 4094009381) (lf 774702701744455704) (lf 4094009381) (lf 4094009381)) (node (lf 102762089264516544363790356) (lf 131954281152576) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 15973638254) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301739535) (lf 1597468) (lf 5301739535) (lf 5301739535)) (node (lf 16443187349) (lf 9150539907251877609496) (lf 16443187349) (lf 16443187349)) (node (lf 1827037) (lf 9372063014101892137072) (lf 1827037) (lf 1827037)) (node (lf 136905641238713) (lf 87970325954572) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 204823) (lf 927847087293972544) (lf 204823) (lf 204823)) (node (lf 140200686117023) (lf 1117015860944044060) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990819) (lf 950367283044712462) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 1044925284241702948) (lf 3293453) (lf 3293453))) (node (node (lf 123708011454623) (lf 79167521783824) (lf 123708011454623) (lf 123708011454623)) (node (lf 7969930299079227113608) (lf 1144019866924613672) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117024664621465800) (lf 1062965521677123622) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3440975) (lf 7674674288259443916838) (lf 3440975) (lf 3440975)))) (node (node (node (lf 40134926082057) (lf 864780748316999696) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062944631225090188) (lf 7822131139562495524888) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777875) (lf 9372026958916594040896) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 738678308946083848) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 927828394254614662) (lf 107212987236382) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11437512781245633052694) (lf 1008893184392282140) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 6510321749) (lf 116007604027400) (lf 6510321749) (lf 6510321749)) (node (lf 16980599019) (lf 93467883945996) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715094462601) (lf 1080973874818842696) (lf 101715094462601) (lf 101715094462601)) (node (lf 565315) (lf 1116979577059868702) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 116008409333780) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 104464342564924) (lf 3408159) (lf 3408159))) (node (node (lf 1368227) (lf 9150296708473952649232) (lf 1368227) (lf 1368227)) (node (lf 114912858300559) (lf 1117009263874179112) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941613) (lf 14161428530) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 1044928579018129450) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 1106053) (lf 3490145) (lf 104465013653546) (lf 1106053)) (node (lf 10773348923201055662114) (lf 9664004112) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8781650092566125297862) (lf 1135030259721961512) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788191944845590572) (lf 1062965522885083192) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 84122371432583) (lf 1008913528579162128) (lf 84122371432583) (lf 84122371432583)) (node (lf 516139) (lf 9371657641756916432920) (lf 516139) (lf 516139)) (node (lf 1728711) (lf 123158724870216) (lf 1728711) (lf 1728711)) (node (lf 68727329300565) (lf 6272631650169745866760) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5435957263) (lf 900809546275553310) (lf 5435957263) (lf 5435957263)) (node (lf 4362543129) (lf 105557411561500) (lf 4362543129) (lf 4362543129)) (node (lf 8389369885) (lf 1044957718224109576) (lf 8389369885) (lf 8389369885)) (node (lf 2056435) (lf 1098955282677465100) (lf 2056435) (lf 2056435))) (node (node (lf 6789122479188201341064) (lf 14228414548) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1613893) (lf 8264916051025648255006) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 1062972117538930708) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 12751994942) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3342701) (lf 130854232637496) (lf 1409359877)) (node (lf 3825541159) (lf 7822284257551779889168) (lf 3825541159) (lf 3825541159)) (node (lf 12396716473473078771728) (lf 123156845821996) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8523751535) (lf 778300) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403029131) (lf 774702703288090648) (lf 10403029131) (lf 10403029131)) (node (lf 925737) (lf 8855211858086892765208) (lf 925737) (lf 925737)) (node (lf 8120967257) (lf 136353669906516) (lf 8120967257) (lf 8120967257)) (node (lf 139104664461525) (lf 8560090965708674318344) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 936828446616682632) (lf 116561319460904) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 104465551409306) (lf 1144008871808172060) (lf 104465551409306) (lf 104465551409306)) (node (lf 1585320401457348696) (lf 950360685840629772) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544902529118) (lf 936836692953399310) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269899) (lf 1117015863829921888) (lf 1269899) (lf 1269899)) (node (lf 13893181639) (lf 131951999451166) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 1728672) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 7231889378995314442276) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 127556100358206) (lf 11074183301)) (node (lf 1417261) (lf 8855446040869469945872) (lf 1417261) (lf 1417261)) (node (lf 8855446076609906933904) (lf 9298239971626505338924) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1144046262788341966) (lf 1071984269629177960) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 95117487743115) (lf 1144021517937393688) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466515) (lf 113259898847256) (lf 1466515) (lf 1466515)) (node (lf 761939) (lf 9150593983432754987092) (lf 761939) (lf 761939)) (node (lf 66528440393785) (lf 6124958620587021942796) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10182728842672787832836) (lf 1008913530458210348) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362592287) (lf 16643981340) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 1004392886386851854) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 765693304540315668) (lf 3318163) (lf 3318163))) (node (node (lf 105014166282383) (lf 5829855753602429288464) (lf 105014166282383) (lf 105014166282383)) (node (lf 99135754527527676485877768) (lf 9372062969021915398174) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803303) (lf 1071972720797663268) (lf 136905372803303) (lf 136905372803303)) (node (lf 3547567) (lf 8560145024297365651492) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 684626312694005776) (lf 11208417415) (lf 11208417415)) (node (lf 7315234829) (lf 954846689523630104) (lf 7315234829) (lf 7315234829)) (node (lf 9003002018649834406036) (lf 9150512907644345892928) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507124990184) (lf 720652915320127496) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 113809185431691) (lf 131952334995484) (lf 113809185431691) (lf 113809185431691)) (node (lf 1098979476094877844) (lf 9371954879332323426328) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1827019) (lf 950337595827666952) (lf 1827019) (lf 1827019)) (node (lf 9187586568371679461560) (lf 738667308729532428) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10671546515) (lf 1080969474624847936) (lf 10671546515) (lf 10671546515)) (node (lf 4362592313) (lf 1144046255204073500) (lf 4362592313) (lf 4362592313)) (node (lf 7852597349) (lf 1098994317085540366) (lf 7852597349) (lf 7852597349)) (node (lf 3293461) (lf 91270203015206) (lf 3293461) (lf 3293461))) (node (node (lf 864779649745617040) (lf 1008885487810871312) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15772278987) (lf 14227767336) (lf 15772278987) (lf 15772278987)) (node (lf 7449960523) (lf 1004410480452206634) (lf 7449960523) (lf 7449960523)) (node (lf 3375445) (lf 11140562982) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 8560226092389193351210) (lf 1597573)) (node (lf 15369347237) (lf 1134986279256391696) (lf 15369347237) (lf 15369347237)) (node (lf 8781650092016033906830) (lf 1144046255204073512) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091621) (lf 14161477688) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 110510650499205) (lf 1134986279256350736) (lf 110510650499205) (lf 110510650499205)) (node (lf 319503) (lf 927825091356852248) (lf 319503) (lf 319503)) (node (lf 2023647) (lf 8265096218100487585864) (lf 2023647) (lf 2023647)) (node (lf 139104933028083) (lf 8781388844198808289288) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5435957257) (lf 1008895937332641822) (lf 5435957257) (lf 5435957257)) (node (lf 8120639513) (lf 116553870016540) (lf 8120639513) (lf 8120639513)) (node (lf 138553499295956) (lf 1071979315988381704) (lf 138553499295956) (lf 138553499295956)) (node (lf 14020088513050675347548) (lf 7674728317161321299980) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7969822190145161576584) (lf 16644595832) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 125908377215173) (lf 9371720695450234617886) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 14966489108) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 15570567272) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 1044942872669356092) (lf 2483134469)) (node (lf 3825541157) (lf 9371810759746200797200) (lf 3825541157) (lf 3825541157)) (node (lf 114912858284177) (lf 139649520484396) (lf 114912858284177) (lf 114912858284177)) (node (lf 8523735119) (lf 14966833214) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476787339) (lf 900827138058944536) (lf 11476787339) (lf 11476787339)) (node (lf 4362444841) (lf 7379562404179991855128) (lf 4362444841) (lf 4362444841)) (node (lf 8120901657) (lf 136354475212896) (lf 8120901657) (lf 8120901657)) (node (lf 9298276040563618513108) (lf 936823494652952584) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3422724115) (lf 131954482479144) (lf 3422724115) (lf 3422724115)) (node (lf 137450900242586) (lf 1080969471201902620) (lf 137450900242586) (lf 137450900242586)) (node (lf 123709890961569) (lf 1004407179904008204) (lf 123709890961569) (lf 123709890961569)) (node (lf 115457101795695841518534718) (lf 747675607495917582) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10478164998020038606868) (lf 1135030259721961539) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 13893165191) (lf 9298086841542593069086) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 1004393987374891044) (lf 1908841) (lf 1908841)) (node (lf 3522871) (lf 93469494558756) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3391869) (lf 130855843250256) (lf 1105927)) (node (lf 7315234859) (lf 9298239956233342550032) (lf 7315234859) (lf 7315234859)) (node (lf 1728707) (lf 109964048269376) (lf 1728707) (lf 1728707)) (node (lf 7584211053) (lf 1071986467847127148) (lf 7584211053) (lf 7584211053))) (node (node (lf 774698310208405636) (lf 94568939094044) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416606357) (lf 136349643374616) (lf 12416606357) (lf 12416606357)) (node (lf 680011) (lf 9150666047623862812768) (lf 680011) (lf 680011)) (node (lf 13872496543863466033208) (lf 6051198665889813790732) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10268876933) (lf 1144021519279570988) (lf 10268876933) (lf 10268876933)) (node (lf 69823350956063) (lf 1080977167783411740) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990887) (lf 950357387439915022) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 104463537258516) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627843072142) (lf 83572547584016) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107132035269) (lf 900825483422728232) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388489) (lf 1004396186532397094) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293509) (lf 129753378816036) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13745036271623) (lf 734173610343907344) (lf 13745036271623) (lf 13745036271623)) (node (lf 59927477723149) (lf 1134990677302804504) (lf 59927477723149) (lf 59927477723149)) (node (lf 974937) (lf 9298113881832055013440) (lf 974937) (lf 974937)) (node (lf 132506990739664) (lf 8707493781512778776584) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 113810124955787) (lf 138549404860444) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825623079) (lf 9298275989428408090648) (lf 3825623079) (lf 3825623079)) (node (lf 2056403) (lf 950349690455752712) (lf 2056403) (lf 2056403)) (node (lf 8523849851) (lf 90169349013516) (lf 8523849851) (lf 8523849851))) (node (node (lf 31337759285257) (lf 1135012670153392192) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115624272032) (lf 864777994169024542) (lf 106115624272032) (lf 106115624272032)) (node (lf 7315693637) (lf 122606285127700) (lf 7315693637) (lf 7315693637)) (node (lf 3490073) (lf 93469226270762) (lf 3490073) (lf 3490073))) (node (node (lf 8265006124671624741008) (lf 1143993478645252112) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 61028197523471) (lf 16912449576) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726059) (lf 14966669354) (lf 15906726059) (lf 15906726059)) (node (lf 3539285) (lf 8560172046994641551398) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 134151828045866) (lf 1597575)) (node (lf 11208507526) (lf 8264916043329066860560) (lf 11208507526) (lf 11208507526)) (node (lf 44535523123217) (lf 105564659515436) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135039063399416036) (lf 116012436029500) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 900799099506311300) (lf 1144021517400522768) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 909327) (lf 1116976278524985368) (lf 909327) (lf 909327)) (node (lf 2023575) (lf 9372062992111659581512) (lf 2023575) (lf 2023575)) (node (lf 16980549875) (lf 8560036922513145774088) (lf 16980549875) (lf 16980549875))) (node (node (lf 88520417992841) (lf 1134993975837745182) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953526425) (lf 138546786926620) (lf 12953526425) (lf 12953526425)) (node (lf 778271) (lf 950337596096102412) (lf 778271) (lf 778271)) (node (lf 139104664527069) (lf 114358605185036) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1946378259) (lf 17047249022) (lf 1946378259) (lf 1946378259)) (node (lf 954873085387358340) (lf 8855301933377975222302) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449927719) (lf 116010826072120) (lf 7449927719) (lf 7449927719)) (node (lf 3244337) (lf 6272640672762163413028) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3277173) (lf 13959299132) (lf 4630814725)) (node (lf 3825541129) (lf 116557896908816) (lf 3825541129) (lf 3825541129)) (node (lf 132506252353737) (lf 8855392013067104190508) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192058063) (lf 1098994320709419076) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7453250302387237781643) (lf 1008913529116033048) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583670289) (lf 9150449835259330035736) (lf 7583670289) (lf 7583670289)) (node (lf 14564368537) (lf 138554572243056) (lf 14564368537) (lf 14564368537)) (node (lf 1040503) (lf 8707745983091911983112) (lf 1040503) (lf 1040503))) (node (node (lf 10134659219) (lf 138546787147816) (lf 10134659219) (lf 10134659219)) (node (lf 68723570745373) (lf 13422362652) (lf 68723570745373) (lf 68723570745373)) (node (lf 8302034753247350751392) (lf 1071972719187050508) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1148555359906676926) (lf 8781505941087655018510) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10551960982613777399830) (lf 1135039055815114787) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 40136939708425) (lf 8855446048566051340318) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 950363985986175012) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277117) (lf 8560118002699601379364) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (node (lf 33538124898317) (lf 9372080975723843518480) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327403610181) (lf 113262583201856) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584194641) (lf 15839420524) (lf 7584194641) (lf 7584194641))) (node (node (lf 1171471) (lf 107215269134364) (lf 1171471) (lf 1171471)) (node (lf 16443138197) (lf 8855364980474223640600) (lf 16443138197) (lf 16443138197)) (node (lf 614427) (lf 9372063005305799114848) (lf 614427) (lf 614427)) (node (lf 136905775554793) (lf 738678309214519308) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 954846693886673028) (lf 12886237248) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8523341855) (lf 1008922871206674460) (lf 8523341855) (lf 8523341855)) (node (lf 1925315) (lf 116008006680590) (lf 1925315) (lf 1925315)) (node (lf 3195149) (lf 90170691387428) (lf 3195149) (lf 3195149))) (node (node (lf 123705863954585) (lf 9297843639466133225488) (lf 123705863954585) (lf 123705863954585)) (node (lf 128107132035209) (lf 1080969471201902632) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117024664621465828) (lf 1004407181648838694) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424585) (lf 8560090982201348735014) (lf 3424585) (lf 3424585)))) (node (node (node (lf 22541666230281) (lf 107212047712272) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739076749) (lf 7084261376612771282968) (lf 130303739076749) (lf 130303739076749)) (node (lf 581655) (lf 9371954901322555981888) (lf 581655) (lf 581655)) (node (lf 16577896691) (lf 6051198663690790535176) (lf 16577896691) (lf 16577896691))) (node (node (lf 927820697673220230) (lf 86864103235614) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11437260579666500304918) (lf 774706000279355420) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 2056347) (lf 1004396184519131144) (lf 2056347) (lf 2056347)) (node (lf 8523833451) (lf 8560054939110678544396) (lf 8523833451) (lf 8523833451))) (node (node (lf 10330573028832560988168) (lf 13423370312) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115624272032) (lf 954849988058611742) (lf 106115624272032) (lf 106115624272032)) (node (lf 6778560549) (lf 1004396185324437524) (lf 6778560549) (lf 6778560549)) (node (lf 3440925) (lf 101165807665208) (lf 3440925) (lf 3440925))) (node (node (lf 352291) (lf 86871082516496) (lf 352291) (lf 352291)) (node (lf 100949364644900102929432590) (lf 1144027563506122792) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 1044951123972915250) (lf 16846250155) (lf 16846250155)) (node (lf 3539287) (lf 127554489745446) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335443) (lf 3178861) (lf 12348522552) (lf 1335443)) (node (lf 126455045701766) (lf 9371720687753653223440) (lf 126455045701766) (lf 126455045701766)) (node (lf 62128917192777) (lf 9150485875051465343020) (lf 62128917192777) (lf 62128917192777)) (node (lf 1135037413930598572) (lf 130856044576828) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1006739467) (lf 878288798956634136) (lf 1006739467) (lf 1006739467)) (node (lf 368657) (lf 94568200896536) (lf 368657) (lf 368657)) (node (lf 5973385289) (lf 138552290541646) (lf 5973385289) (lf 5973385289)) (node (lf 16980582645) (lf 7231889363602151653384) (lf 16980582645) (lf 16980582645))) (node (node (lf 114908697043081) (lf 1144021518340046878) (lf 114908697043081) (lf 114908697043081)) (node (lf 136352328261784) (lf 954857684640038940) (lf 136352328261784) (lf 136352328261784)) (node (lf 1826975) (lf 122606285062156) (lf 1826975) (lf 1826975)) (node (lf 139105000063196) (lf 129751768203276) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 10671579283) (lf 1135023667417153620) (lf 10671579283) (lf 10671579283)) (node (lf 1630279) (lf 7822320294045380313118) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 122608298491966) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 8560036937906308562980) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 15972810812) (lf 13221568645)) (node (lf 10994736873683535806474) (lf 138548129792016) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1080987069898670280) (lf 9150593961442522431532) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9372026984762366017742) (lf 14161674320) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9887652990688889487364) (lf 1135014318682636312) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583834129) (lf 8265042148516679974936) (lf 7583834129) (lf 7583834129)) (node (lf 16711885001) (lf 139654889193596) (lf 16711885001) (lf 16711885001)) (node (lf 17114783987) (lf 127552476479496) (lf 17114783987) (lf 17114783987))) (node (node (lf 15944596496403) (lf 13087637548) (lf 15944596496403) (lf 15944596496403)) (node (lf 1423205656064000028) (lf 13825064988) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 843877) (lf 14966423564) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 738678309751390228) (lf 3227907) (lf 3227907))) (node (node (lf 88521357615247) (lf 1144046259834699888) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729796874309) (lf 9150666011339979096094) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820840) (lf 1044951123033391140) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408193) (lf 1044925280483246116) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (node (lf 3020201997) (lf 864774695634042904) (lf 3020201997) (lf 3020201997)) (node (lf 102762974726248130400632852) (lf 136352327729216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 15973736558) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080497675) (lf 116559171977244) (lf 2080497675) (lf 2080497675)) (node (lf 16443023509) (lf 9371900836136794882072) (lf 16443023509) (lf 16443023509)) (node (lf 1810643) (lf 9372081028500401651824) (lf 1810643) (lf 1810643)) (node (lf 136904835801273) (lf 936836692819181580) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 253975) (lf 954868685058244672) (lf 253975) (lf 253975)) (node (lf 17114325151) (lf 1135030259721961500) (lf 17114325151) (lf 17114325151)) (node (lf 1597603) (lf 1004417075643023374) (lf 1597603) (lf 1597603)) (node (lf 3326221) (lf 1062939682751217700) (lf 3326221) (lf 3326221))) (node (node (lf 106113677861009) (lf 774698303697944592) (lf 106113677861009) (lf 106113677861009)) (node (lf 8560226109437932765320) (lf 13422362664) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621449416) (lf 1098994318696153126) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3457359) (lf 8560118003799113007142) (lf 3457359) (lf 3457359)))) (node (node (node (lf 79790579942186610048679940) (lf 878307490117713936) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129753983303820) (lf 8264852997332330070040) (lf 129753983303820) (lf 129753983303820)) (node (lf 1827033) (lf 9298276011418640646208) (lf 1827033) (lf 1827033)) (node (lf 2007157) (lf 936836692550746120) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 774708756708950046) (lf 1187857) (lf 1187857)) (node (lf 11437512784544570589206) (lf 1080950779503951900) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 8389402717) (lf 855758701561626632) (lf 8389402717) (lf 8389402717)) (node (lf 2072827) (lf 101164465455116) (lf 2072827) (lf 2072827))) (node (node (lf 88520954912905) (lf 1135017068199903304) (lf 88520954912905) (lf 88520954912905)) (node (lf 581699) (lf 1134993975837786142) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 950363984912433172) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 129753110380604) (lf 3440927) (lf 3440927))) (node (node (lf 1400995) (lf 9297870661063897497616) (lf 1400995) (lf 1400995)) (node (lf 131405666967751) (lf 1135023662652096552) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930667) (lf 116010825252920) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375457) (lf 1062942977796046890) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p33386 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x416a8ccc317030d465e18b8378a32b129c2808526a3271ca48938526a32310f429d518f863e3dea8c6c5670a8220543dd87a5052204c617c82ff02620b128c5c51f06be418a233c15308cd462625591878b6e1b4a8c2c45109f1460e2d085d8a3034164011517f886a10328bec48522ed43de30486fd0e311dce0d7877321ed45de28f9176a2cb1bbc8b2905aa2f712942108524a2f3123c24b917786b2418a8bac50d08cd443e280910ea18311348605173a21e056c40581b70f0b1f1c3c2517189ee1c728b7c8430f5545b628084a9221e05cc8b5c80322d3210c3b651678d7a1ae42b051658322444a8b1c6ef066a442a8b0c50b22bf1bfc38e515d88f61da442b87f0900f1ef43e1885710121dec40381b7099a149a885c3492216445a41ac83b1069456e31c8406a2b314741ae81cb09ee1cd2898d1310ef5455e2008642a2ab1c0c3808560a2a71144380867ca2a31474382835f0e75453e22684669ef30da47bc4463889a118a8a6c809100d452e1d084a50826144c27f85271fe61ffc14788570fb60fda855c5e90cba42aa8a4c15d02e5451e3ba876aa1b706540ad90db036d45168358172813b05a41d584988137026c003809ca287142c38e50eb8b9a43aa375c59b0af21baa8a0c51701b206ea89fc15d21f944f634986a30ac144e635d851d0d1e1a6c37c9138a2770cd47c051398e6644de31886350ac144d6288905d0ffe215c3bd905aa267130c0c5512f8a2a44ba898c8570ffd43de28a90f6a25f149c3ff885721ef1dec42a90f6a213145488450f98a0e43e20d0c1a101ca072287ec4a3089643f23d7c7c70f5d44b682e912b86d6201c40487c2a25312fc2e986e8a1ff43fc3f451278ffe449642b8854a247174c33751218dde41743ff911f90ae2154889511d820206b288dc3350e21446637791178a2a1adc1a48728a22b1ffc82e51138a2a1adc1aa8728a1f30d3c87c51118ba619b2887c4a90a4d4436394910b90aa215c3de836aa21313fc3889101109e11bc42888010a4d441e35b8349220143be28c90eea20b0e9c1f1510390a2213a880c5150dde1c44394884f21ff214442c50fd88be05cc87dc7e910a21daa87cc5150dde1c4442788510efa216487bc1b708f21ca287ac7050d7643ce28e835b0e6943c63f488510ef943be25d90e6a1db166c39950eb8d7614742e385610e0618c439950e98d1e1a6c2b0478390121e0a3bac8510ee9439e2858538a1cb125c37250e3900e202442350e1868e419c1b5877b10ae1ef286fc51d0d761cd2388c6ef0e2143760ca906721b706bc86cc77b0ee7215c3b946218a32188286bc6bb21ab1a9425a86e4841300dc10450d3862612bc0bb506d87d241b2868c0a9146916ae2d585a90931433e2fa8640843b07f42d5821ca19b010406950cb908e1dbe404876ea19302a406550c78af2175a862c57b0bad42ae2bc861a904f209c3c440d58b42426a068c0d100120352847c3390f1742ac3c5421f8b4e17d4847821ea103120424190808f6f20a43db50c38b361902860c50908cd42fe0578244871b0df41c650bda0b2034a3e7c7fd0f9d428632690a0a1770eac011438b86fa11641c550b9835242d285bc1f30aea081a85ac09f020602f2859c4b309311bae32e85d8843b01a410e46e38dc6120c375481990762062858c1a7034a008a3abc84d0ead42be2aa86408e7b1cf400250ad834a0caa855c83b0f6942a632885bea14f20ec41148339066213440b50a586fa15cc22c838ca14712cc233479f90961e7a3b8c1770e9b1d343b848398d1a05243a38838a14317842c88603213f150440f884b10191c6e38d84e30e450e761c0839ca13b166c2ec48378b36175a3e6c7cd105220da84dc0630435209e42687948e971d2c41350998706019420285a50761425e30b85ed8bd617b427c5095800e002410d854d04891e862f782448e8b1d143d050938702012c2c583988ecf0e04025858b07351d1e3a387668f27212c3c950918bde186a847c01104891d763fe875ca11b1d64845c83b0f95307e0fd804b0b1608425e6c83b0f15203e2b8803304151d063a0880f0a8128d62fa82448c43142425885368c3b18742a2862081f7215c3bd40f981f2004407d441d883a2f3451a441d946a322420e8c82979b108c20b8c9c946b28d451d8415146116ee5e685bb183d2fee6068c0b0d062fea844c0b509f1421e2b086370c3542162d390838bd21922840c5190a661ccc27984068fb320ac3ec45df8a3212e421c85368bbb177c2a185dca0ff146422684b109313a3611582211d1941f628c84bb0a7141be28d906e9a5f17d43214d2d9a5a34bc24c45f78bee091283dc32f20f31c24383856087cb068401143df87ca12041ef45f18be617c427c5077898206323f5c4c1031d171640085c390a21fa229fc5c50a7e170a3bbc1ad0fd6210c3bb50758a0206b429290738eea2144400507189721464215906d09c214d2239c47908e61ca2837c3a7081941b61d3851908561022323c7050e6d1916323854d0c8941ae3bd88570ed10ca639481918f06202442f4187832212140c34327865213dc19350698af61752833c517032a417a832c60d0c2a1582831c1a303954186257830f0d9d417e1a3905aa0bb144424e84fd0a4d416e0af81b68a4712a42915059814e02ac27c505783e6082282ac0410199) (ReplayFast.packedGroup 6 0x87a3fec2291d191fee0ff90948a5707cc40741b98a2e06e2162c5110a5508fe0fc82c483ef07dc11f438986fa0e22103c1f3040d082e0f9820a87e7144c1f9445f8896117a22dc44b08b514a628885288e53145439441bd8a2e06f20dac517036906ee28b81ba8e57145439547278a2a1c9a397c5150e5d0fe628983f887ef144c1fb43f18a260fc21fac51307e908160f982048ec320243b0473f90761cfa3a8c83b0ea11ece42687b28f1321343c447f9909a20823e9c8430fa51f5642188408f7721443ea467590ae19d209ac85702691d263dd87488fef1eec40e47e58f761f923e8c7bb0fa10e963fe83a48ea71ff43a9476590521d923fac84b0fe91cf6425873c8ceb20bc33a4541902215023fac80d0a811fce409854089b71fec26d47d58ff2136a23dc7f708f51f4e3f9847a8ec31fd423d43a58fa60e923a4c7d5074904d63b08134800b1d2400247438e86001239fc73f000949e60af81b78a2e06da93bc4a90a4b1444292472d8a2a1cb2830c6b520c1417e28b905ea1db14748765233898248ca93ac1e5237d439e28e90e6a14b00d485240d583fa035285fc1ff217d426e0fe909aa1a307fc86845f783fe17da323c51d0c8d0e561c0839487370e041cd467d88a219f209dc453027508460fd82108a77146429d45398a3214e229bc5190a6d14d628c8534843707f410d421983fa086210bc1fd042d11ae226846a88cb11342324469889a11a21f5c38507d50e5e1c0839687330e041cc44098a36102229ec5190a790ec61c183b0848b07fc122440b8a36102a203c51b080d103628d840c881f146c207473b8a3a1cea399c51d0e651cde28e8736839f147c0e741c98a3e0722831c51f20c5072e28f81ca839b147c0e647358a3a1cd239cc51d0e7149ce37c90dea2a71afc8a952718b5e1b8a0e8c51f03a149be1d48498a4db06d426b83f2a4d70e9c21783e2a4d30574291c4a90a2205dc8b585228ee31dc44055267897e49962e986e0a36b46d4367526384263a52930c57b0d5e153c2eb525f82ba0bfa876c6c121d949763538695226d496e30491b28e47183c35487228343147c0d0513f861644fa8f6c519097e10dc29e50a78286214e288830b23d91f2e85387ca8fdb1fb442952598afe176292bc6bb0636495637286e90d2643aa887c511221d1b562578683239246f436a52538b724822928c0e501d2008a8e4c4af0a0e4722927c1632315149e2888526a49b06548cd524b887602440c4849507c5492618686b50d9d491e257831500fa16f40bb9245a1961b4a921c19522c949061a99192a47f145c0ad81b6a47b2a9c0a18c36a4771a7c37243cd879a026a91cc13d229d48d637e86fb0ac11f5e42187d6a41b483437147c78c1e48d23b6c76d10861f041b547798f8e1de291bc50b232148d63048560a467058c0e98091031148c6285885ca45f16bc33648558da620f442b851510aa1ca2916c51921cd48ae188836aa453438c369512fa25e11c42378328a44f1a7c18d86e2a32314640ed9190a44b1ad43694467896e119a22ec44b08b9488e28c85390a6a488621e81e6a43f141490ec14321f91eae3bf88430f56478a90dc5b90b7a307290cc13d22eb12d48ba5217868e4842855d0ab0e3548560fd82e2a4271aec372477b8ffe215c3bd9066a42314040ca91738a2e45ca233c6ab08cd28d60ff8a34a41f056c0b9520d8cba1c6a905c07702ed416e28b835520b5482635a830d0da5481628081950a2e4814903c7ff10ae1dec8cdc517233548162538526a2b70e9c8ad520389820244096812b014a034c022804107ba480624a81888fdb20243f64e998bba3e3a747cebd1d1e089474c47db90ae1f6a3d0c1ff0f4147fe28591fd8dfe1a7c38e51fb86a6478a8fcc50b238714640eb91c2a3ef136426581aea2eb11348ba51f588e211bc17f51f386920daa872c48521c947c635e85c70dc147be24c86e10ba60ec28f6c15d22d947ae2dc86d2a147113428686ab214547a68f48c16a3cb0c6c34f871b23ca1b928bac69d22e947a61518bcaa3cf1e9c3ff519f8946467a233c44d0a1a119a40ac1630a3e074c0e4818f0316039440a51e58c1e18248b34815829646ea3d2c541026220543dd87a4a3c7084c17f51e1889a119a8e9c6b30dde0d34886484fa3a6213a194c5150651475625791d4a3bf12bc283844b02861a0c22f91dda37a1b3a886c5152219476e33f871ca393112c0a191c8a3b3143439051d78cfe1c6a8c9c51109fe1bbc8c947e98a061fa28eac17321961b3a8e9c851107d1fa637786b30896128434187e8a3a314140a1815b21f90ca619481b6a39f12dc0c551a78a3a469a8e6c4e309ca0caa8e5c44b23931a0c22f51c78a32470a8e2c40101f1470e25e8538a38302443f551bf8a3246423f4c45f0fd21fb44288809107e216442986cd0e4e193438751bd8b8620fa8ddc08d010e008a880c6b3220146e601c80ce8f4f215c3d351b7907e1b3a8dad12510791fc642b87f108f546ce35f86c10ac146c638e871f0bd2160430d51af8f620cfa8d6c4d92225217628c8437097214d23e2c7c70f8920ae42e87df90561f7a8d5c1430d0643f28d4c67f22bd469e37c8734a34b01e40bb51a38d56143438e51a1868a0daa8cec1950a2e46728cfc14302e5459628b835522c9467628085270ffe215c3bd919b86a2)) (q (ReplayFast.packedGroup 6 0x4494282844b000a228c4538a7515521a0c2e287270d6a117c55686cd028a0d7438285b70b6a16c40d1832b058601bc37886f326c101be38786750bfe4d82002d05d100645a440085c30a0a050c8e4845f08ba2e2c4a4894b0d0e07640ae8a1b02e21094039807900de0014084883a800b065c0cc80050fa20e22967cc17259e30d461d935521ea490461e52cfa6aa305c9678aa5155643d49208aaca59f2c7460b915b1882050c87a8c4327024d54967538186162f2a967c6b70dde05749678172a2b7050c9d44135a6aa2c740d981e9270204d45518195275e30d209ac0ff153e050c09a8c41259630fa09ac15b028614140ca9211221e210c3ff8801100603ec3ba85c322d206d40d6845d02e2027c0158051026a0bb693e8c4a826b0df40a1844b23922524176813522b54e0658e8c1727022a8c61a921121ea0d5c61e5381963a305c9d58aa527022aaa9d5cc1721ea4eb49d553b1832a4ebe8cd80fb0ffe443a9d6c19522ca0d549088c40a757050c62193a990a62f2a9d3c76901f64de29d2d2f307ed4e8e2708534a2734d8c1b850f98df244e435d92730e660db490647d79002200c2e187d722d243e2905c31524154d8e181936302ed4e860548244a73f41749ced2e10ffd4e6e3d38768a73300fc1ce5397870a13e29cac0e303694e4e8a6905ca723438c82e514186ae45029c7c4fd0a494e3631c8406a71744c482e538983221cb28d8c6f906da46c439b53878df21aec939873306da484c374871f0d361a3c2cd9366a70b1bbc35b92d2a7071a0c96252418d6e49029c0d12121ea2ab29bfc59b22a94df624b81d0a5f301e497c537b8b3615ec2b0537986a245029bbd1550e6547ae8f58bcaa6eb17e405a8244a6e7417440187d524954dc63d6916f0f0646b642d91aca6df1acc367536d8a8a09123a4c74900094dae61e91ad17094da62c093678bd215829b2d0e320c14d8e03b8bcaa6c31fcc3e78388a6bf1c1419547278dde1acc38786cd0c9a1c9a9aed08d07114c7e06d931f07e94d6e0d981e8a6b3036c0da535786a240829aad355154612a461a535589461274552535380ee42529a8c7d10f214d3e50a8aa3187630d403b84ff21294d3631e863b0ac14d2e0ca905aa69306540db51bda37a1b32973c7dd10b64b9a99ec7d50fae1f4c36983c702b20c0c99e534781b206e29a2c78510914d0e4239341a29a149a99fc7d50d9d4cf6036818ea6770e9c2035339a46a1c620d7c195035d4cde8a68528a4b7183c92d418b892e062a99ac0eb00454a8e951845ea66716f490453318d761ba292ac6bb24a94cbe0898408a65b44c4292532b8df24ca635d8732a64f120424a818ca5371adc94d53258b160e72402c7df10094c8e0b1818ea643057c953531f89ae06d298ec5e90c35436e25890daa63705749365319897210dc29e53178eea06b28bfd16b22fd4c5603c92baa4fb057493e53138b36190a988d1dd08bd4c3e33f845ea61b01141cc530b8a2a057435b876110be1c9a984c3f110561c9a983c15b01b605c4982d16910a14c0e05280cea603125c0e552ff885a4afa97ec3a101b64bf44285269a4d2117a97ec7d7078d4b26964919ea5f71bfc38c52f98b6e4b4297bc35f25eb1c1439a52f38fbe1e02978c6ef255d4bbe37f84f8a1f3117c0b8867f08ee43e2976c6ef0e4d4bae2858534a5d31f6c89292e787e24b9626a8726a5c7136439452e181f644948d6d1ad20b54b7e2b092dd87ce18cc20352db8bc215942e0860525b31fe440b52d78dde4b563598726a5a703641ab81bb03221ca2968d2bb21964892967c769224a0d4c39452cd82864b2e18791b6a5931d3443052c78a9e1aba51ac0af146921463bf87dd10a14b1695d90cb20c14abe1aa92af22254b0e3598728a58318bc39652398cfe48e2201c5f108060faa912c30f24494afe1d38408a57b47c491a871ca57705741878176a5731acc8c952b787420fca95ac03f072d4ace24a8408a563029406952af90be1e0c0dd52a5a54a1f9a956c4bb0a691dde28381430eee4722955c35724214aa60d181d08b8b13f4341905d0b8a116a953c5010a4e06543ff92a581f606d2951c5c31002149a950c3f710561caa94fc30f02e54a76359929b8dde1ca294cc1a303914a5e2c38398a52b142c29d51b789461a0c281845f21fa170c23c91b6a52712ec29e52918d6a128c22586830a06418441e883f0fe2170c1db845a904f415c41382c0a51f135c1f9528d8a4a171422f528b82ce04ea944c5a704354a1e2359285a1260baa941c6f90e6d4a0691f878310be49fe313872ca4fb0c3c8cf46c78d8e11ea93dc4b90a6949de1de87f0a4e315f41cc526d895e050c8e49269a1f605c292ec509096214d292bc67f20c11d8e39e8762a4971a0c83051fba1c60b128f9c6f90e65465692e8732a2ff140493b517b88c6453c0aa8398a2db01241cc515b8e7e02fa88dc62706a61cb287cd271078d1cfe39f8758a1b7142429c5095861649a2843c03f20eb160c1cc4e8d80be126242bc67f027a11a2428c51324d921362f490869097130c92b48438a2245b2403c511100d210628b90da9077144483a482f8982492a414c6b723f5208619a90f8903b0c248f94813885a456a408c51b22fd203e288917a841315dc104480d8a0e446a404c5112329027628f809c871b15bc1c6421f83fe) (ReplayFast.packedGroup 6 0x57c0ca8355271606da9dfc1d927694ef61ac81a306554eee0d181cca77303ec92653b7a0c2438c88740eb875e03ac20453b586b20dd29d9d39120c14ebe35b919282cf067c0b381caa54713f49515351a6a20e229d6c43b02594a2e0cf928aa7570d640e653a986a24d8a9d3c7ef0e9a49f29d2c5c101024e1e3a9881aa70310042225379807203329b6c67f23a94dae309871ea67f4cfc3bf53638286128c9b0c19522894c06219853a957b12842558abca2b34c0429c8483090a4562980c4e509c60d74980835d0e69477634191dca6af12e421c853ca43b14140ae921ca6ab065491f5315895e4c528eed1dd08b54d3e3c187aca6734e940de51b5874246d2987cbcd0eb14c1e3098282a54b4a94124825f04ba3bca952d2a51dca098c7d252cf8492098412e8ffea54b09341258ee6826f04dc0b543d5894e0f52940c61304f545160ad9145247d47ae024839c8a4701e429151b580f24c1a8d4c4cb0a4d456e39691270a492b6e0af815d15050f5625084af15b50f2e1ea83cb0931331e2cf859d09312afe24e84a3093e2afa3c5cadd0952331a2e2c57b0b890d06103878b06811fb672c870d1cc51c463f68710a2731bbc8da8728a1f31b3c848d0e30a4917de19585f7064d312e0048244988f10c429d4c4184ea1e8261fc0a926d930d626684cb06512876121856094331ebc430494f89421a0c2819310929b12e429c49478d6a477a49ecec5021239ca480c4250a51201e1a3815f100e0daa47fd3650a4d00160028c2490f7174c18c912910f31b8c24986a307c61f5e9cc83da8e4f1cd439b86bf24b644dc379c6a90e3500160028a9e80df057c9bc4005982e01bc0ee81e5163a00143eb86f303ba2e0c43d850b03ba079443c8b8302b646a439348798a16077436284bb255a310443c911d0cfe47c447f86e324261734331894d129e4ce247fc36d24e61c6c38e894d129e183c91a46f3982e1bcc50c8947097624f418c867f143a2e3c47f890124a9287688e90909433050c50e4947989a2e2c50d835b0c8e18e407c894586a2036479c493d89760c649098c2e8faf07740f28a191712447433f87d722c2311a3ebd11d0cfe065461a8c4509760c649099165189101be0378a9e8ceb171c3714135a2624e3a037cb1d026a01ba176c15d0333050c421413582ba2f2c185919f0ed21e9c414406f963a01bc0028c17185206640a18505026a251c4a28c3f1886057418786b524fa1be487e87690cfe1e9c38d860f24b6469c3998343226e0bec1619152826b04d4176837106ba19d48b4880320b90bb6181836d02ba050c28290fd0cfe0bb438d4135826a2e0a176cc2f127a24fc92d91a68333305c002806f185206644a3894521f2310a0cccc17163a00149aa806f1852050c2828199189607641768a1f0fae30842e985fe9897305c58e806f000a30a409a8c41971e23fc48090f883330db49398c2e80df4d5458e8c1700de0664552924115552a8e34186ce8faf01e440784210fad285625f85d307b506669aa819922b64eb45c3883b86321bc61ac837080e70574421406fa6aa305c0378aa515562ab487a8aa90d06417440187d506b61ad403986ce80df2c749aa806f182d065e87586e280df050c0cb806f20ba200c8b48675026a1bc40ec835d10764174401916902ba44e20cbd15b032d066650a815d061e066250acc3f2482312a378d1eb171506660a191b710863102002cb1d182e00140cc8aa3142a1bc292bc6b323630d5c9404a158a1607745c2864b23fe30e450a8c3d26961dfc3ea925722bd28568d8830f25491bc60ee8b850de230f40ca916518751bc655181dd170a079450a90f50de230e2965c00901291bc60ad830f0d6a1bc4952c35b26ad1bc625786f121964d8a0cccc17000a066458e51a9a35244760ad81950946050c282926908be1f9c3f780fb0ef244740da45b5a6961e0c42f83550d6e49fa0ccc1990b6a2a7a393c1430a0a1c9c50f90fd0df2476a2dac4a30286142c28281dd0c9616d443d86b723fe2e2c18792a490f7128c0a1850b0a0a065482d877d0b864c3c8af45b58946050c285850503ba16d447f8901171e21ec5c5830f0d6a4a968d4931090f7142c95245b58b6a1bfc28584a30286141418786b523b64c422dacc2b02b6065425181430a0a30bc93985b5068619fc0db90f108bd21e628581e510f221ec50d8a1f254b12ec9c3419983322a7a848d0f5143d06660a181dd03ca066450eca1d212247ae9658b8ca123056c9d3927c986b056c0ca8777239249b408092a4943b1b1450e8727236d06660ee81990de72e0c2d8c19522ca30b20cccc2b21ea30ba002cb1d182e00142d89355186a14040cc8c390a4e200c3ea86f31545066661a850126aa192c29387ff01f6449487a936b0d3e0c640cc86e2929702bc011483ba4fa286a393c30f14351bce91285b917951bc618191ea8d0f0d6c1b84675a4fa31322ffc69f0dc506660cc85c58af21c6a2dad27306da1b8c38d85790e361be435d931d0e6516c658e8c2722b62a7a176c35d24e5066637f81a306b20cb4848871a832f43d462141358286056c9088843068601ce1818370800b4d5458e8c17026a4b3c0028b85186a076450a8425269e2f2a002cc17000a2a94037cc41259a30fa002d05d100645a400282ed1555001682e88030faa200488185c30ffe))) (q (q (ReplayFast.packedGroup 6 0x13a428c84dd17fe0cbc16a872102be4bc46034bff84ee0a1c35b851b09d613a426e847f065e0b4c16a8721229e4abc5fa8bff0836057ca14c49d271e44c40dd52af8dde464c23892aea84b09dc27584e90a3a146428f84dd08fe2e045bc832f065a0b4c16a83430e42453ca125427851237baa12cb7716fe508e35b849d232550862d38648a83f0a3c6e74da38ea21e5a6cac70d162d350e68f82711b2a0a2c6d18289050a350c0d88d92a83b00bc102541b8a36147c057806301f90be626186e885ef0be423c82f682f305e409b54198052415a034c06900c610229e1c5910ad64f0ca0b51578bd2169c32f9156a82f00bc82b540987a2424a3aac7d10ea94fc6317872a993b00e408893f0991332242098c9c990f10546434c838832107c64154018bd2185a9f1c11908914ba625a850d0d3a118a914c637075a101a1cdc3d30afa00fc1cd482f812220bc0c485cf092a0e741ee521b8af2160437050a1894a104c292501b894a0b127edc565214119a621a86689faf12941d084130c5e0b1497487fe9f8f018c9f341518d6a16f4368408d896e02340a881889f671b9c0c68fb1807e15f41e983989f4b17bc2c282730c3526d6138804301a50bce10983531fb503be37c80ef0e3e1c6c1b882d1239903be4da82f30a1a4f7c077800f0aae00742a4836306ea3e940698005048a08449524fa585e614349ef80ef0a1613ec8d386b124e6184c1b88303131e3e944d282a712553e967d2899b117223a4853892e9f4b48a449388cb05da2282179c2f3136b0c5c1b842f38df2468c37c871d1f4a19fc9ef80ef24e60bcc49989b49f4b4f7c07785570df2184c9f18e9385a20dc2499c8b9061e3f1a179d2730a3a4f7c0778385234e122437c84f903461c7433f82f30d821cdc3259417281224cc1b880170436192c33f83810aae1ac418182d106ea190c74981e51f4a3f5c8c38fb3203608cc4914e93801e005c049921b1d0a3a4c7d8521b90ee249c47e88cb223a22827ebc8b711ca48744cc4fc7933622e490e88e89f7f12bc2828143274e117a499c8bb133a23ac56d89330616487a785c00d0036034a2c3c5830b0e1c6a59dcb3b0b722c22773cb130b6e2c22742c233045608ec74240ef8df23b9c2a28737234e1afc36083711f823c2c1ba8493092e1aa438e871b09c21394285906524b6190c18b8fc701de50048688eef9dde3f1412f8f089ddf09741318eee81df07a4a0781d101de0912785c6c10d7e0b6c38d85e920ca3c2a7d5cfab1ffa09247df4fab849609747d54fc18df2468a753c639088219ba2ddcbcb243616ec6224e939d4e08d41128e929d4f3f5c1118ea69f4b124c241842f07b52ff622c8bfc9dcf469c37c8737283246ca129c2531f4a3bcc12a8ee69f4b096c7d242539e0a3f041298ffe9dd73bac12b82691f593bae77c82511dd550662f485f527a21c7aa0ac5850e35503e06892a4a8030dd49528121265d410e004801902ad40a6003801302ad3fbe32e90c6815b06fc05680f29fcb007400780d29f8f0d8c1ba8371062e0012179c2c30df20bcc7a6d1cd0e3d0bce37c87370bd20b0c17993e29e171614a008210868300f417ac58504210bce8d386c10d7e1be439b92730e160d8c12394150e3e1c742f486150c2619fc3559401073a505c863940f03fe09d4832837106060c5c16e8fe505e60bd41a0822b124e228490f88ca86833d347e3902920863c2c110857703520d027f2d1a70d7e1b0437c94150e3e506c9398613218e1c74a0b86150d561cdc2f49401073a091c3858363283a3fbc7f28f9f006e15dca0c833aa83b1be4a0a871d0e3e469c36086bf2836505c123870b06c63e8ca0e878d0f6e0cec7f3541d8ad608cc103541b83fa086c00b9064a8331ed45e6820aa82f0b6c1b8541585864732946c49d2519504e0ea81ca826b127409a5411861a48a2a07c2c3064d50362809228a817078c91654098b8a175a7d2c26d1f49501e77782671f9d424684886d2a80b084c7f05229894e16e49148526a80708845e55401801a003c8d941b18b4e426a0d5c1ab099a06c29ffc9cf084a2b329fec04900454fee25385268d4f143430786a70e314fe61fa84c90a494fde39b87390d8245529fac35d02cd03c607880ef00454fce02293f1814a03329f7c0a901994fb640d85c0a7d715442ab8642a7d3151432153e784361cee36085a70e7530d60af86b5094e0d5461a939da73a149a3b1c351004e48fc0dd84d3032a06740cd80510fa605241bf8762839f1c7c0e7871ca4730d0c90851fb8faa45a491c5187894e107c8fd9186a7cb07d40fc82fca7c70c9c19581a704894f863b28148a7bf08040ff8326a7bb1e043ef877f0a2e036c1d087d327b7133c1f95317a62e1df29ecc4af02e54be625792f8a47312bc91c9060a7af13541f853d58faa462291cd23902e54f4e0d181e8a7a3138c272832ca7130d549c4934aa79f1e0c9a553cd800e03328aec5ab043533fe289815d0d6a12bc1d08079262a33fc8ae53cb87d2008a9e4c40d081612549e3c4f503a1494625983e2a32b09142fa85ef0cd53dae1478f6a87cb15342ea41cd80820114232416782ce07320e7c6f924b646520e6d25102ce073c0e6816907c945fe05280f68a4745fc8cf44218842148a9e2c4a90a4d43ce38290f2a78717043fb8790a7830654903905ca717) (ReplayFast.packedGroup 6 0x6a46834cf586ca33d46958dbb1795123e246848f092211fc6968db91bae36eca014d5f9aa213ac2748d5e9b7b19cc11f41ef8a32147c0c0811703dd348e6dd8d2b04ba348a6ddc25f04c636d26d7c23304be2f2a6d5cc35118d352e1b18e551c5e0d8c6a54da1925624a48dd4d938afe35da5ffc5190922147c23f8bfe9aef00f41084d738a9a186a683c34715ed2d6622c8b5899e333c468382311b8133c61198cf09acb00b485c4d639b2208841198d9316de3682676ce1104723932674c9db13d627bc61a89e6924f249c10548fd86164d8a3cac8fd1c51111e6d58dcd030208c468a4033806633b4166851d0a3e111c27584e90655158e169832e888f111c1b040338066158c6748d6304421e526b1c0331bc633a610c82170b4201746748dc119e308ec6784ce9846608c46744d618b4e08626afc2cd0655356e164867c9aab168410c4d4d80c6085a67accf5044208a46784cf599ea08c46d746058bc218126a5c3530a3a147c6a583451739352e28d851d0696038c635403b8076025a6a3c05d0435349602e821699db00cc70882370472089c68a8e4d16de378a674cd1500ba086c2d08e4c96df01742d0821a8fdb1fb471445638ac609ec6f792f108c1158e28d851d284a4214230c4611b5e08cc6ed4461845608846e0408789d213749b54033810e158c1b182470a36147471480330f6e1e645b74033810e0d8c1238339010e11841b1824700660b4c16f8e630676118427584e90e1a33a472c4033806606a46c74ce984e60cba2b1c51b0a3e03fc676942688c334940438363006602e4123851b0a3a147c13c856301f202bc07e8d7701fe0c842308b6f8582192c3228e5f0a3614745b747959b5e0a446e44461809e03fc1b187970f2a2f343a887b3283a36d46788339004a01fc04081a902da36446b9836d023640a41718dbd08c20f046dd4563806602e413c8283010e0d8c123851b0a3a158c6748e5f0c8a4bc4325938f283a1e243ca8103058133a612380b905060a5c2b1c3631a8e50743c4879519d204342b18d5f1ac235346a58d649a9b146c28e865f0c8933a628d851d0582192c3228d6516df18a45b745638a36146407f8109021a33a46af86630ac5352e1b18651058203fc6f54d39986a2bd2692c51d0a3e38bc68cc35306a22e02687c1910e5d33b628d851f16e9314618c923a888f0db46d5408797a2342c0438033017209e419084471c5d2fde2528c5096df189c5fb4927a61e02f247ec3691c21021e27584e90a3a147c04382cd1275021e27584e9010e395419642078a0212949ce408799da2dbc10681fb09d2146428f84dd08fe09cc12087211a160b4c1638321229e343c0f581ed010e05b407f8023040e24ac47e89392242249a043c5190922147c23f81eb03da021c0c64d0f9b360d946cf4d0b89d613a428e851f127533b627584e90a3a147c6764b6f89d613a428e851f16de33b616a893a96df2c1c6768b6e99ef1bbc8974b6f8a322f5426e847f229e2f4c24e85010a3e2dbc28e939d17b933b628e851f09d613a4169893b86c20caa103c51d092211fc5088a9b127646ec0c640338066146c28f820701fe0414a134207848e00cca108029040a1e243ca851b0a3a147c10386450c960b041b1844706c238ba5f2c6b31fad111e28e851f069a0d2c5c04207840e397a019c20717ca146c28f803304f609e467680a5088e03f467b8063050a33d2676c51b0a3a33b48428d0b1a9a0a146a54d0b8512507a676cde905123592223c51b0a3e38d2019c207006609d469c8ce50a36147428f90851a4a0a3c68c80af1a1500ce103942117ca091c28d8519050602a401987910f121fdc3ca8ced1a1e39446bb8d65052638ac6a88d550c96195432b8e471c7a0f5c08f84469aab146c28f82c116eb036406e8b749aa3147428f836306c133b6054851b0a3e4bc46a88cf5051e33a407c811319d935462fa851b0a3a19242c786450c964bc46f78d771bc60a3c1468d631ab635842b883210b8235441d9851d0a3e0bbc1b08d5506c60c5c16080ff013535de28d851f1a17016407e456387ae111a103d4212852158c6bb403383e608241028207216e00cc2b585711a15158e13a8563048e146c28f8291052e0a548f58d6b01f203fc08a8e3b058147ae28e851f06c647ac1b08d5aa3d7146c28f80f90226506c6c94e3b8ca6193c71d4deb8a36147ca134d779aee50a26f3c6511b9f16442e04d778a36147c1458291052e373c6a68063014a03f22b1c1f3048e1e5c5e68209040a081c01480330ac615ac2ba85711a1609d41458de71aee37ac23091ea9a17342c721542997ca09e414882971a4a506c68c4e558a3a147c1b04e35822203e26c3c05d0045342e6858d871caa38d4230839aa84f03e46b554258a36147432e8644a8432f946e652f18a361474978538f851e36ba978c5f5284137be28d851d0bea166c3244be597ca09c469f4d43832a14040d64be597ca34fa5ffc18d03d52f9613b8d43284e2ffc6f7938f25e2146c61a8be5140e123423f811d0242044c6b18d5f0cae104c5ef8bed17d6174c1f1538f8a3a2fc2978c51f16e537be28c8be897ff509c6f78bff28494abe37486e50b8e44f2600c49d271d2ffe28d84eb09d2147428c84dd08fe2ffc6048bf708360cbc19682d305aa0d0c8a7815f285230025ffc27709d6)) (q (ReplayFast.packedGroup 6 0x10f429e5493866a396299fd0670d6a0c2499f546f8d6a0d1c0af946ea923422427c548f84e24322a46c5830729522e06b81248d531aa434b8560a91310c492e5487897252162158534a8ff424ca3f8398a1131c14844832d0bf317e41f553838b6e42ca948d2912705430625890c0a90712e41d3842b07b942ee1c190baa9030ef43e9547f8b0609ea3ebc42b074e12e43eb9104a8fb160c2bc83daa5c71d5c3a75081862612bc359834f25c51d9631c8431188e420429a4743a26e1cca0a3c2491f89015e02b819b033a1d0c3b28146a8f71ad418486ce8bab15e42ea54778efe04f4a3b547985460aac6015477863e50c2a3ac2a3180d51ce1ab929ca8e30d1c3b480fb0f4e51be0dd828f05fd4bc607d912525e151b637c936aa8d701f40bb54478a86511aa34c5510ab61b0c77354678a9215442ea4de38aa20e0c2ab83851bc54c462509310a8cb0294a31c05901e54eb604893aca64b4494396404b80964c92a30c09b1d05517e2c38394a8bb15142a685d6a5c71b3c41e80fb224a4b8c91f545b87ae1772a2cc0a501e5515e33d86c28b57085c10c80670b55515641e8e3ba24a446a1d5c3ab1c753f3e12e8fcea8a707ec0ff8278a8a31aac943541186b6504429c544f864209eaa26c0770b724562938c3cf24e1472e25091caa8970c8413c54498bde185aa23c54d0c2d475618791d487e7036c1f9544580b2024aa21c5450aaa1abaa20d43d286950fe0ad935888ff11fc27c543d8a8e155430b4c8f894212ac647511f86aa447a99ac6b5061e057c8ea40e781ce4cd2a1dc241065950e61a88f38a86f03ec03754358b021abaa19c2fb05fe08fc2cc8082a35b1dfc8d65431861e1ad43ea916f20c20bec33f942f85860b927d7d00504ba3ebaa16d16923d550ae1b68f80a7db1be438f43a5874a4fb2a14c35b0c8d509e4148b7ea84b0d0c1ba5421875216b2a0fc60b0ac13a9e2be8ea70ccd506e1ad8372a7c34f843a154138c721be4399925b0e3d504624192f4a8170e9c1f454038816103c1d38448a1131474382908906594a1e8a784b3250d4f660fd82e0a79713640dc533d8b6e4cf29c7c007001203ca882c4b908564412987c0fb224a4c3a88fc15d02e645143b484d9223d4c3e1a792f1a586136491f52d1895e0c4c369470f909e1c3a727ce410ca2393a773c383089e126259dcb3b0b7a3b9a063c0c70192008a962d0c70af235ca900c2c724014afe2a2854d0bb548060b0813a8317120c0c548df890248023a2c3e307ba15f41ce454180b200e404b408591be238401140838e8a1502000c0830002021248ec919123a008a95dc42f257d4a3628a91250fe213449615225886614dc2408485081213d40e44151861a0542905c6b5282147ae257920aa35712bc9625159895e4b42058c4e1016138d62578e349913320c6444c878832321a88dc6b7223544be27e928c8f170f543c550b986320dc2859c4af2449421625792ba835f14040d743a586fe0e92410c19510413fbe2cd8fee9feb058ca09417980b605e24dac0a913692af62578abc902712ec90942098a3a204a0f9c1f304110e36018838c9f971f9c07d923e8fd314543f44e4782c6391a6b5c4b11ad53e8625e940a9ef307748ac4ebd8a164ab2747c6ff2345398e16491529cbf141c8d54e598612438272ac6ef069e44ba728c40d08160ebc9e54e4d83c6436a723c1d522ed38f636086bf22aa44dc39b4e3b889a42ca1f8c41307420fc2201c4f9016302c42014e358d6a0c3c368418f83a6058c0c781a1237538be1b28f789c571a7c38d4e1d93262634300893e9bdf2164881870e9bd712c428484629bcb0e142ab83830aa210cc6f24dd787020e0c2a88549097210e42eb83da845b375c747822d046a3e826f4c381096e054c2324de58c82101a6f1c641081d13de27b871e9bb718a431789be9baf3af47fa82231f951ff674287fd1f3e08c474b4dcd88f206da6e4c20304a609ac7754dc5864613e26e0c6ff0e3d36ee4c2841312ed36e621a8db8905f13044174db9870a0e0c9c64db58c261c6a50ac3810706285209ac135036d36c60ab82e49b3f05ac24c4d9b8d3e130c18d92129b230c4c9ec43e981ce0fa42044d8fa802185c2f587329adf188c2d786669ad714242324d6381762e0a6afc4bd21cd34fe6c78e29035234fa6a5c5012739347e0ca8cf69a1714a489881b899eb1e1443092c099e3132c26c917299db1e14430872a97ff1e9c17e4bdb9aaa33c23f6c04509d3160c1ce44dd806607bc60b84dd1a4613a46da824b04ca36c46208dc489d300cc0f78c1709ba348c12e824919ea31046f244dd89ba0b3468544dd806607bc60b84dd0422010c023803d17fe366c1318d1e89bb13a426e85850b1215fc38e87ed19da2f6a696cc310c5e31323cac2d3065507be0f787949a2b09141974d07840207fc1974c4181523102223c67d0ac107be69684470636341c6af81ef1b9a08c468a803900ba024c08e8d62888f357c6a58363088e0c7a6a8c54d0489352e0198bcb1b9a09747144d2d806634ae14e8bca9a0f0a740198bcb1bc60884114822b1b9a34546c98e4c99eb38741308db485eb010c17a44eb8afe123e021821083df1e546a58d6b1abe354401984eb09d2147c196832b28360b3c0f78d1f1b22366c6b78d9f04d2341a0f7c363006607bc67a848e9a0f) (q (ReplayFast.packedGroup 6 0x164c115868c9b23056c6c8542da85a200a9fcc09b0bba1ff29b6c13d26d94c7e06d931f08ee0fda8c2c51b245246129c6d4370ffd201639987350c460d0c9a181b9099a135c292880507e946162b0907923094d0e3c080fb0fbe1ffc9fc533d886a4e32973c3ad102146f620f91a9832a140490385248d8f46f422f41738d8e04ac0b985172352533c9a184ab18b6316428584bd1abe46fc29b844b18c6317420884330d66315c1d08625267a4b9a9a1c12b02e64d0c2859480a303122c0b29180a903177c6275477832206f28a9d153226d4eb60d291baa35348148d45343a35204ac9028c5aa6831ad418694c4a48b050c22f51d78a02482a363c12b156205cc8eb91bf2352065409586c718c6495c62e4315895e0c542dc9245233d48fe18791fb23591b1e257815b02e6142c2ef81950256145c87390db0a7636941a18433247e1df43bf87850b8645a46278c5918ae14140a1919f07421b1c22f530f894e352a8ebc12b23ae2ac294bc6f90d4e38f28ebd1a902564ec462d51af8fa6200a8d4c12b165145668a7846b0966424a71ece3d0e6941a67b182211ed9350e35a83091a851efe88687bf06d53dee6478f7a9d3343b42ea90690e3134ae2408408991f0da47c04b57907a46a442343118f3e46ba095c3091a56323c0ca82a3062204ac25581730a2e2d5c8ac86b51d3216dc6078c0302be0d1c833850b097a14dc19487850866134423d83a117e53a6609583b30d8a34ac74c515996ae04ac6958c8f05460c440b98d5f18061ad46a1d067268a4622695c173191e04ac2558e5920ce0ccc3bf91e90faa184c8eb947a96af2d5c6474c9188ca4a5c8a74c8f82560ecc3628c8f0bba2cec7c74c8f82e604ac15191bf09562c44a52867f1b6a34aa560d3410f85215635988550da6132c9a148558d66215246fc5bd00fa4562417c31302b612ac28b86b3261e0d3c194883d0ed248fc26886d321a652043bf4311861251da095c12b02e6142c56085df29b62f7c188850b0bbe2f7c28585df237e357c46f82bb069e1acc4178c9091bf0aec64a42239d063d8c1118f6c905f128441741a582960692417c15f235a4dc43ea82ff04564822095c12b1582323c0b98467061220bca3c412b9582323c46f88090ffe03ec4008775032a0244095813d1a8602e41a5948b037104ae0ca84c10256062246fc1731582323ca6d88dea407057c1a381ba91bf0c24a59882f8982024421d8f7b105e053c46f83dd008a4eb2417c43b105e0b749014c8f82e62b04a6a8b3902be1ad41a3830920ce1dfc3ea916f08ce0bfc64786d304562f828d4d125229a46a2a6ad4db28de5352a6dcac108ce05caa6ad05d19091efe3df877523ed480e21d8db5240553468988808958305cca6a94d1158146fe28591be9583142c2ef853b087a0aac56054d98d564302873d0e70906469aa6ad4d529a22b2aa6ad4d128de5352a6bc0e3151d53564048a62a9a738bc7be54d1862651da8ecc6ab23b151462869450a99f3a3c0b9c83302e63182a66c4e30e69532e31286451f2553260d48ee28ec70d5c0dc417382e620cc28b876329922ac462c84bd08961a0c2509357189e477462e85b702be1ad4366883d01f61fc41cf83a118ae10cc29b84e106a2102459480d7032a06f2a64d0db0ec5531e3998e63226d53160af835123c5492e2c1858108c51d8e419876324960c345ea47638ec60654419924b0d6a2f543d5c15f06a21eac8cd524ba9821d8a46ac4a70fc3481ca4f47778082055a0b9c173106631820dac7e10f0a06d20b9c763032a056c0b9877724da472405c806d0fce03eca4581b482e720cc62c90db02e620cc62d476390662ca20b9d3b110662ccc18784af293e200c8b487d50ffe03ec41988d502b6145c0b9817724961ad43b154c38d6a461aa60c4a7293e4ee69dc87fea96b216c3ea86cca1f31ad487c50ffa53a43fc8e5517389fe45ca551c4a115454cce2559332a92f12843419248a4030a4439651a9a3524b0a0d2c1a52401483e1548f2b8556293a419c3091066525c02b920f097a07bc0d994951b4e14f421885ab01f23db41478f2aa92f0d8ca3bc6c5231d483e155894f854630323fac7f5106120ce4a7805728e91a3634688330b81253e4a78b578ef620224a7c05705462c5a095c159292d015ea4994a9025605b44a7805716ae253c09594a9241d51c615489e6a41f12dc22681ef162216ac1098f6c8257524ca5a894f295229a41b186c50626056c25786b5068e51c4154920f21a6279c036812b28ee06ea095c0d701c604ac21a8b4ca97f15ac1055291860644328eec4bd2929253e948816d297e524c02bc6830a06128422585170d6a0c241a3815f28f647744a7883d06fa00d407d87a70fe2417c0dd93e500ad52fe86d9493168152f625094bb8d0651eaa5cc0db296f03e47955291a92652d498c90db157a145c5318b371682056c94854b5a92652ce1558b44839b073406654b18eca18e421884e109c6101c2498732a95f0aa415589d2a95b1ffca508328a957129ca4f51cb8a06472a8a2c313228952a6253946f293d529e21c8620a9471ad40af82fb0f5a45343c194a2a94b51ec41e884701f64534a51d05f29431334293549f89fe149a87cc4a721f15276189920ea93710ec33754999d0608c47b1546f8ffe03ec3d3830928dd525e1a581b6a92b) (ReplayFast.packedGroup 6 0x74c0e5558189860c6c0c6529982c6074c94c557f8d6253c2abec0dd07e920562618814aaf70784a9555798d7a1ae4832557781b21d8aabac6a523c155ce1ab9348aae3137c24c541b83c60c5ca0d534786964d1a2f9c09d00450fae2f983eaa9ef53dc30d556f8afa1b82ab6c4bf07c555ae2008644a99b1aeca66907ca9c315a4a70556983461c141af832ca0131acc3964ea18926120418d86e88e7740241e18ea08e031cec10c46658e021992ab3d03f200a0a647f351018a061a0c88055658d662bdc53a8e8f170a14140a1815d061e0664988955d170d558e355850d29b237ac38d871d02aa160c37e9562aac31bfcab055638732217430d556186c6468c002512ba256443aaafd47b2abb19fc8b0555b8612442aaacc20103fe0cc2aabc2a914990ac61588bd7056e280a158c2b1056628a2aaad08d0185249e1368571124d46060b09180a21b1bbc19a910c8b3b12d4286859caaa70d6c077543b804642c4a1d46f38c1e1bca99cc3a1082e036c99c541783a6493a9d5c1d72a55496e2b8826d282d1d0e0ee93aa8e471be428594e90e3e1c8c34b925b0e8555462549192aa9f0c343d547138a0e0cdc389554d8482008aaa5c35725714bc61ab92f09eef12ec18c850b1c561a7c7bb859caa93166c32085450bad42462de84132121463631683490d6e129c18486cf231a21528f2c4c323c9551e8878e3b9c761ffaaa2c35f24e5550e3098e2aa573129c95c554188ea0fe2a9fc1d7249d54f619a91a186124682a9dc3350dde54d2a9cc6bb25ed54de35d94e28e0343ac3809328a2670c6c89947eb8c4e37322cec71d0dc61b942ce92348117059404587eaa53f057494f5535860e442a12ad03d1f8a09548025533a36647caa98c50b29a7184c6e04f778d4615e43714e2fa9a638bc1b38f76aa5f1aec39c552d87820e22a95c4bd0a791f36123861a8d1711641c587cd0d1554862f181f69ed7087410d806709313d9e0ca87aa9e830f4ca904f259e4a3dac7944f25852e0a44792452b84aa14aa79fc2b917dd3bae0088009012d3b6676c8f3f04423d0276cced91eae06a476b4ed99dd606a41108ed89dd708847b34ee580220024049425384a63bac13782591dc954a632786048cf719dc33d82e8830b06141ec809aaa4f4fcc64e83dca2930c1c8a4552583b64d5aa91c0e302be06eaa90c57d0bb549ee21c927aa38f07848e351a5895a4692a30c0ff00f25182a8fc35d01dd0bde14882f6aa3b078c8e3520188664802a8dc16503a603a40e455199d660f0c8195517803a003c0674a338cb20f1451950c7a88e431aa8ac4fd0a022d02a89c195226954460ca950f8d6a1eaa848c4a721212f6e5ed85aaaa1b0c5ca85c1df06f1542625392a69a170654685519983be02448cc550783b6177aa82c35f03464bd43238497146a0742a81c56907860004a80c755071153fe1098feca9231b2c730540780a200940808080a7cf016404a800901ed3d867b09406a6fb0d7c0d187050a3a5242238c40326f90f1e2388477078d1b4634186d09f8f4f9c7e3816903a1478625b91e0a9fb078c002414983520522a7dc4a705890fd63ed912507e953e625783130d9d522e35e86b90ac243a4a4554f78bde17ac19654f5880e102c1d780f2a9e7004410d54f189861b92a77c02d035202f2a76c233282d3ede7db822b1f3153ae0d48b1c9ec3098412e825f1e093d6e7b08f3f08b23d6aa74c6f92285539e35b82fea9cb0d3493f54dd83ae058c94c522586c605ca1fac3f707ea11d4972520181da48940ed84e109ca102424a81c890571cb441583f889931ffc89287a706261acc0ae834924020bfa0dac41b09921ffca6e81b489af06ec0dc847708f2135c26c83f910561cba7f4c35304263fa2a71c7050e6553861e18388a66f4cdc88d54df8a1a1a748af54db887a4a4a40ac31b031f20540cf818ea9ab17bc85f53438a02149a420c143108111ce1a78472a63f17442e5915488e7449407d847289931f6c07d931e88db1e049a187df08da0fda0dac529058a13240da528f89fe14a21f9d28f0ffe0fca912c1db244905462558150816313d40584541822215028f7d1f123dd47ee18791fa90f712fc43d4e5589fe39529eec41727b949a62519268a95313fc40752f386ae4bca9e5c15f29514bce07d93cb29a90fce06d841b29b60b1426684c908da06e497983f2836b11c40da53cb81b24f2aa6ec4cd0a5106d606d81b507e911ce0dc81bb09b211caa6dc41b0a524a3c3ff480581c620126e6c0fb224a1cac39684d91b99535689280fb06ae11cc8a0513180de44c42944ec982123b22a67ccf119c11fd63fa8688900f12a41838806a9670eb420454ad861620a2a52c077294933c6254815b06aa1adc9ce8cf1099a0ca2a54c6b706511c4e3008712a66f4cdc42f509580fa4252a52c30b02ed4fc61ab93f0a947005c00e838301e61022a45c5cd0dc54a3e3ed80fb01b606ec0dc8477251d52060ad81baa81713a41ef4b57894e2d5a978ccf102b6129c35992f129591d3e3d9874e885f10bca0553d98b9e4f62a37c043291d0ee615583b8a7b317242b05397889e4e5a992d3250ffd289e10093d88d1b28b42338a26898f022c83b43b9894e52941848347294619cc0af94a90d6a145ca37852720ba0b1426684c720be1dfc3ea916f0fa61b4c17f83b90ace))))) (q (q (q (ReplayFast.packedGroup 6 0x458433f921f1849233e7479161128628da2ddcc2d065206ccaf68c170b765582423c2bf18892116183830915511f6635b86b518990ca661683290fb207947d08c1c8fb31f64417c2a9182d1f665098b83182e0ca461687d9105e419c3bf87d50a1607844228aa71556488c554849b2abd21160f0850b24f62a746a191fd155120be52e81e113bd1f66b008b8302da30b460b87d9270e3a3c61b47d9982e0c1c0b68c2d06522e0c2859223164a12ec42287d9105e2c9cad28c3c8fb330b428592230906469c4a088ce8b7730b47d08b8c865330b41948b830b7643bc61545bb90b205cc7d0815f153e1ad49238bca865330b419483a3897a48b2194cc2d0a1621641d990ef154216ec4238b8b185a436c877885925c21da43ec83291436272c93e8a3686534d2c3c2886102be0d5435b819506521bdc37a84cb10b230b46d48da5245a126c8d687d307460dfc97087e70ed2436c877894922362a9a4a4c079210a25243fa8c388fb32974591931513bd16ee3ec85bb1f1d2a86647922d093643bc42c850b188e2a84a088c2e954336946d48b8b25c246b435b815f107a1f4c8af83a10cfe30c48308aa0991f43bc60b8c8f231d211e6268a1f155a4be4624484595522c8cad28c388fb31be474c44238742105431293d725a90f1e03c85b70846462442288470fb21dbc1e34c1daac657ca60dc1912aed2e161558aa6905f0d8c0b681e705560d8c0b6850b24f63074592882f15ee5574840482f86261acc4178b850286141437f91db262120be18981952be220bc60d4c1d97122c8460e8195105d1fd6922845d0ae61fd25c5d565171558061558c16abff55ac7c955fd83ba436a93bc15d0d6a42cc93b9084a0e710f431041aba0e606aa88ac15308d137366e69114abf7482c5e5523f82b648faac5d38d20b9556e06c92a6a3f7057c9b894e698331a94860485990b230648fd8b1d26ae556c5098c2f1ef254ac5c1842b2972308aaadd3571426556c72395faaab73e842d854cb866a30b2a52c6ef2ab547ee60c8c1726ae0aa45094859983247ec42c8c1726ae0afc50952138626251a8fdd3191851216660c94a518522c74a5292131ef22a7c61788591856562c21594cb184521667bc8c2f097248b461688590c4e4b5a42cc4b9245a30b442c885b0b864724612850923f645daa52c3632949484e58e8a9f2bfa484cafd95fea42757fcb0084b921b630bc612911d0cfe1a0c9098c2aac0312e49168c2cabfb57f4affd357142557f625c922d0b6257ee07f95f981a2358c77155f7886214f28fdc15923f555868be922c971b0774ab08b8cabeb076ca6d53dda7ba1f4c26993589557272c555843d1d7957ce0f38363000921e625d885d086e174c894850910f157c61a59362a60b036c20b83a102b64c148d2506ba0d64692af7c4332af54bf6256807925f957b615489deabd7071c07c52df89261ae496f55e98dc605549385399860e487286cd25d218237ac02492708d37174c34d41af832a06bc86c81b68d37130c17c84930dc60f6c1f1869d0d364e62af3c6bd0b8e1ba27eec6bd0d72579a7dad5e91fba08847da55e9845e089c7ce55e78cde4da433655e5896a16aaa56c15d29593a2674a82211d114ff6052905482c3077c4ef408b81224704045818702c24ff2180d16f0601451e8a3919ea9c300aca7055e38c6217eaaf0d5052ad1577e00b802102d63b9aaeec2331fbd54be1a89522a6ff1aeca97937f0e69576e28e8d610b5613bc99455d983c2536aa52d31910ba1424002534f89524af60ae94a48b0f4ba434e850d0b0e4af28a0c15d295a4d3c8a055d78af61abc980c54f0bb548860f29300908314144204c3b832a4ce24a1c67f2439250660b8361164a30ec8b0867f244248744a089430e45488645288a90e4530ee5558b8d2b4a30ea592d0db24424972467cb251642234c4678722abab12ac9ee41cf8a1a1be40e755d3886e4972ae8c691226d1d963b286392b9f138c99455cd9832104c61355cba2d645229c3caa72b4a2c8229fc051078602049c3853ea9eb53d407c55c98afa4c3276dc24f1db50e2e01a838a9db709947b7417d80b605f40494dbd825e36f212dc25b1dba3b6c12c8ee0ab8f11647c455c5939e02ec5314f7385aa0cba12dc25b1ee6095c7bf425b84de096c7b755c3ab7e3b8a7bacee3049a3dd2ae0c5550c3d56fe12380d0ab7b116401a8839825e19cc41c55bb8c8a18a47c955b983c205ca8a2c34b22890f1e1e391a48f831f048d055b786c656caadac195268d56cead98bf09943307c2344c8d99423232ad9c2a318c532862098ca0ab6319fc8f055af82a64302ad6c15d23f537361a78dcca67712e421593a3267556ae311872cab53018c07b55a783e207b40b192a8ab4b0d1c1839362a54318bc950554189aa5502ad1c6b725c956868b791f4ab3f128489cc6830d6644e2acec64f0caa39129b2d36527f54b96850862f0ffe1f6c89292e507e111760a1845ca1cf0d7c873559b869e48427ecc28d1fb14c96992910eab331aec97a559783ca41f2ab7c50909621a946f5956f22f556560f290daab2707641bc559183b20dba909c319242549162829244a90b14242589484ab1f00e404a958d802203320d6c505028606b2ac5c4bb03ba14f2ac4c1dd2459561e28684f89cab065472a55858c5e3e4aac1c1a302c6) (ReplayFast.packedGroup 6 0x68c97b849703a2420427d846d094e149c40191690a1a007400b88dd131249f4458941701ed0fde4c28dbb07ee0e844bb484f869a4402406c6830d66213c40649258aae15443219428910312e41c0800f0706005c98c843707ba07940f1809288db11b4440890a92470cd48834881931e249425d8519130a248c440898d12ea1aecacc94e3127236a489383430c4628540ac95d911ae254c61d887e9b930794a6d498d931e43d44cb8881931e372479191db131a41240078017124a078c04a8531003a033423680f5130a248c79b8ebb1142220443480db1d9122069eb807d110122864508876a3b70074824801708da03d439289850c5e26148ed92c981c63ca28edc5570aa21922824c925131e3c8c39289850aae15440f294db0c7e56124c6c9251e4626347c1c1e526ad26364928dc90aae263c50a87250aa218fc791846d130a007400b80f51f064124312898ca0933ca406d88829f0712ec1c0800f0706005c0f185312abd3cde25d8381001e0e0c00b8411252607940f1955f2726105c4bb4dc99b923c8e491895a9b93263c49291db13122374492898f002e11b400e959701ea26146e495972a3a21a40a1800f0042476c0ab80e31e4537260078925131e547401091db02ae005c236801d2b2e03d44c280db282a22c2687c519070a113c28592ee9273263c2ab85510d76190ca7141b9832a06e2491c8dd130a038c1a3815f06c60654833878510c224e488c82a3132e263c49284bb0a3226142ab85510d76538c89386230c86576450a88772672248a49cc98f124a12ec28c846d0aae15446878dc90d76538c89386432bb224e415288949b93007400b80fd130a155c2a8864906c23cdc4e14d0f924a47fc4c7491f8dde0d5435b8d0f269511b6236898b1f06263c4c29049123e37240eb88b111ba476c183815d2592266c8cf8769224a44648e789bca593476c50a898902ba0c1c35b85130896128c8cf8769224a1fc488c83a1239e260248fc98f2092075c8ed8f83123e2614a9c93870c4a0afc51b886910da0d2435b830702ba4b243965387857e225a824cf83131e372487789930dde237419a93869f07247c492895b003a005c07b9616924b11b44c5491f88da263c4c285570aa2005c48f892512ca0d6487a89b30c92086c3178fe91255249649289971ef2256a492d5f5130a155c2a887250c7e256c4c683590c4a0d4c824491f88da263c4c595f5100b263415d892488db263c48f846d100a261420c8dbb25aa2632402c8051b9354e44cb4805930a155c2a887251b92263496a89771f06256c324862f10093e0e80d87ff0fb64494317961a9b934cdc27d84ff234e264a402c1d906b20d4c7c1446d931e20144858985131a1064314962527d6265c07186bb0e720d0c2369522900b247c4c7898525aa36ec6e4890b2afa1294b128804aafb4b54a9b96251305372648592d512ee12946dd89850aae154440287250c9120164cb86bb0e0a201248fc98f130a220c6e4891f0c4626140da890a923f55f4b119537123d0fce1a583f2aafb106cb12890a9b93263ca9c8997131e589c1c092e92a2a220c4c2841b0a521ffc6e4957cac4f263c4c9883b12b6261444184ff083654e429487ff224a44644cb562581c618bc1ab846d09ad588e20d835107e558861a492c0ac3f0d0c9a4561d81c61d8a9cad395118d586e1f884d5222d58263219608a72b056c0ca9394ac330cd48bfc30722fd585e0d187429e6f18bc1a98f36ac2b1a0c0f18f94ac2749f44c455f3896625f628683812be516f64be85b70b7a24ba4bec97d0b72248ab08c9a10d06270ab07c683130158363419052ac17376c7944fa99ff609747d456098c523ca2b03cc011311581620d84191119580e1c0800f0706005c25c84372abd58060e981632381213e4278aa2abe71aac23155ed87021aac6f551a5860e4692ab2c0db112d5156a2a922c9e7b036c79e48a1a7ae2282ab1d005049e40f2aafc09307b9515624193eb23e5507e21e81db0c4150560a18f22a82335ac16f8deaa7af01e403b8922a79b03dc0e85397882622026e4c62f1309094e6e48252a65b4cb49a4524789fe491a9c9c95b03ca220a9c3d10b060a2492923c50109fa491a50ac43714294bf628584bb24454b5621d8a14a4a70e044d092e9138526661c089b125d22662923c381001e008400e8017010a4ba447951db870247563528deaa39f142c8d3c6ff2101463e0a19148a2ff0d14895483383d620ca893d2f72bbd44563528e98a103147c0d193969e9b1ad45514de98a1237a2773c67f1d3312dc88a4da98a3212ec7734da58952490268fc3571a3d350e047812c9a5b08ac7b644f789ca13da647c6ff1e9930f60ad92fc986f02ec5204c318c22507a1c5c56707860e2a614c4bb0dc130761b88379022e2e360e394629717040c7334aab814a4f348bf4aa1861e44e254ec153239d284e0ae86b723a9161e2c3838125d125263128f928b0f12d42c3494186864eba467c2db282a084242cc31906f1211ea2a92528fb3449c88745bba726217a1d1cc2d06520e8c0ed92372ac2305c1558c2887470ca461685bb128255848fc8c1723fe25041d183090552233c4e543a3982e439c50d83a3108a2164554815d234a1da4892850b0fb2313442383490e5a311c696494183ae2a7c8ff81dd182e075c422815d1d1e)) (q (ReplayFast.packedGroup 6 0x225e28589691f42457c86d867f126522562ab85510c7e07140d9846d130a007400b8895244a03d444680db2c1522560e283630aae154431f81b308da261400e801702e603d4adb8625259120160da94548e87120c8f941b5900a256c0e2846d130a22540da88970e8623a244bc4a7032a4d0c3ff80fb2c3906d623681c5112a129caa9898511ea4d0c3ff80fb036a077c9ca41b5912a0714aa981b5130922562ab85512aa618fc37f81c5114222544d9850b1f42079447a871d2bda231c44b867f223a2682450c9a50a163e840f2871d2bda22e4474888d0cfe44744cd4895838a06cc4c2800f0042007400b862513163e840f295ed01ea055c79d8f5101b621a44368143146d06d644a88971bb606d244ad6052c491f760ad879581c654223a1c4192c490b1620c850101c60d2c68541c5858a07144c545bd81ba3cd20e2c90b0346007400b85bd0e860712211c30f243d07163ca898508da242c21187dd038a068c68788ad12e6235c35a830f23be436c4b045bd912a2614236890b08461f740e284970d8a375c9f591511bb61b14a3385bd1f1922564c2846d1216108c3ee81c5090a525448581a30f2a007400b895b0e8703dc3a14795930a11b448584230fba12140ac81c5115e23fc0d18d0f06c61b141c0800f0ab600842a4853d1f12436c98c8157142a10f43578abd1e8a22547ca834308b21e5445088b291ff11b448588af130a108c3ee81c50aae154431f8ddb1f25232e6b582dd1bd522be48587dd10c7125c97b41c5892e05640d18d0f03b607740e2886325ea225644a88bf118e1ad444d83090692443244ac381062622544508a151ad637ac35a936c914354ec154886c912b003c00b889513860afc1a489bd2c06025467f898090c707740d18d0f070222b44b988d70d6a0c3c72f89611ad64db46f547dd9216007400b87dd06be462c95481db01ed1f7648581a31a1e108c28f846d0d8a51a424d84b909621f74431917720c622b44b9896112ea0d0c550486383b6077443f88ad12e625844a988d700f24c6a3eec46d0d8a242c28f9469096212e43ee81db0a66108c0078017012a0d8c48581a31a1e11b450a855b0d8a152435789850702155c2a886490c5e3b04829904f20960f0449c47dd88da1b14485851f28d212c425c849b0346343c211898520c60d0c3ca834306c6068c6878a150612003c010801d002e44e4459953b01091e5628988bf133e1ad44c089c30896057431783a10fa6216c80444239216147c23686c502c6108c3ca84bd28d11e56162898a884730ec485437b8fba216c21142c592160dec72382c488cb1ad40ae87f0858b232c23684a70a42147c3628985003a005c1ac88ff03b211942628863058a200c8b480f725521e544c684970cfe2f94450846d224e5842450c5510aae007400b80f72552125c97b8649130a218c0d185210dfe1104196904f048a36d46ed486388364e5a3cac86308cb23fc0ec83590346232c23689850702007400b80f7255212143ca88a12102118c23287050cfe25e445786b51fae231a450c00f002e02542908381239a36ec2208ebb11420b4416784689143005c2a8821b1f6a22823cacda909c647343ca82d508d136a623182df08c923fe46583592776035c47f917925ee26146dd89972c0e1ffc1fac62f07e923fe8bb848506b20e0447f48cba77e232a509c9890d06264a470c38107060f6c08c83e0919722c4470867f08da129c4c28381119612cc2348463027a13ec5098525100645a4253929e919726144658a138836220a465c8b1001e008400e80171426021443684fd26a6232a509c8b1221e200c8b4961308d9238643188e1116123fe47f8a1308ca4734168836e94270b741b748ff870211a423191cd059e0dba470c46d09660d640d184a7070223fc4bc88e108c925e609e82d706561c149db8a1311e923fe25984a70702118c470c4fb11fd218e23688b110c64ecc2364863a76e23821fbc14325450dee485846d0a3e1b144c283f706f6218c4ba8da9115a3b9c46b910f0ffe4494317897890c70fdc43189969b53058c25b946890c70dec77383f708da147c3628863096636a40b194689b5336a43ff94ab101223ca6d4d125223223cc45f84c91011218e1bd8ee708da36a443189809dcf14348d34da9930a2f942364863869a4ae21bdc95b07ee11b4253837b132e1acc46e8863131220243ff88030f4e44943ea947b222e0d2434086f7231a1cb250ac9751342270c47a9213118d25e635992d70e5a0d344b94939ac1e25e242bd5a727750fde382908109f611b425383810a4e1ffc40187db0faa45a450a893907ee235c42b947b1dce226a49cc705210213ec23684a70a4e285440187d51272003c010801d002e235c47994bd010928566d48f2312720d7c0d1801d002e285445f4f2388da36a41af81a3003a005c7918705210213ec253852710161f14a9e4da99b521c1484084fb08da129c293880b0f8a200c8b487d50ffe1f6c49c83811e6e0fdc42bd06110ae4a7a1fbc35f0346120c24284b322a2074431180d707ed3cde4cf953d12c136a6382908109f611b42538527100645a493e835f0346007400b8da91e4728544564da98e0a420427d846d094e149c40187d5127230eca5d88be98770d7c0d1801d002e28560b19417279926364bc88d924fa22ba49cc70506be) (q (ReplayFast.packedGroup 6 0x382c22c8e029cbb0a2c72e4e97847a13c427782c3065d3096107936704fd2a466ba828b051236240d88d40903f114422793688fa3169c2b041f7805e08bc10240c3818615fc6f6844d049a07dc3e8881f04223094023845919d5207e05c827e8fa302e46f6824d04fe11341088bcb008e08dc74b8d7a8ac71c3467e41f7818637b40fd8e9503ee158a303c4f109de0cba0fbc45908fa122c09e818d089a07dc0d48b0f14ce0c2c1458e0883ef11f4245818d089a37fc67e8de5046e2a42061cded03f6364c12381f71d2a181c01880a1214a1f443af828b018606a470f460783f607dc74a8ded0ac7158c1458d888bc703fc081809700b235022b1c4f109de158a0fbcd93048e37b40fb8f051c4a178c123857301421c34303881f0f271e4ca904f0589e213bc2b18d8483ef395c22c81f707193bc61778ddc9d9f1b2c5914ecd822e5112765c3b30ecd3b1e01f84e8844b15ac11285950b813b0633093809d2b166c74a4ea98afa0f7274bc45918493a56228844f0af24d9a72fc051020a02026f4c70d185934066bf816f1a0137966be816f19f911fe23e847e9bc7092c7824dc384be099c6e14ddb8a8615143204dd7802e00740794dc589261cc42034dbb89c2101a6dcc0af01e536aea5883609ad70c946e2410b804a042c04041398272055a687c2a90556291a685c1a326bd33fe0528115080256a2493c02f124d28ce0878a32988f07649fa4149805a052261dc02b2a051b4625086d090ab129c42a48b1806e22c21fbc49d07ed30a6257929e971b02bc5c64be58ae656f2095c4ad02552af638195e288bb128c22e4aa18ade54b250ac25f29d9284e0ee9560937b1aec61449a1822a4fca4cfc11128c9266e2519244931b142c62348ff870a23fa4c2cde301e926066f280f4816313b405842f584ee0bd22fcc0b50bf125e66dc80f492ef0aa414f8c1692c3426c2a690be88ef11dca19495381ea47ba4a4c705298d24e60ae94309267138484446c789421b1a492c6b3251923fea5180f491d3142c9b548bf8a024cb20d7c15f035d20e6386883883ef178c05087c90f2607da458c57726a207ca457c0450fda494483a4897915a225c7a948ad8452089c74448a1914208841158fc891433fc41198f9c912f08bc7b2468b8ae61a2a44ac895112e08e411b8e96912f225474a823b1fbd2256113822904563aa2441c8830442089c7db4883910608bcaee48839f3208e47cf4869a7fe2b2a402c57128311f7695f86668f2b1e54148828f1d951e5677882971d8d18fe2808d0a88db462c24b9150838b0d6407693ba81fb07848ee40f5838a057c4c2846d038a23743ca846d038a03f446e863f032a03d43ee880512e622fc18988692be2267a434c8bf095e0e046b5813d2289201623681c501fa237431f80f50fba0e0440288ad10d235ac6f5813d0cfe4cd2434c8ad12c220ce34188a0900b11b40e2949311b91f760d9883312c903d623681c501fa237431f80f512ca524c4d840f5930a11b40e280fd11ba18fc0d986c50ab600742a480171bd21abcadc80f50fba25cc4b0887f0d063cf23eed493132518fe402863f038a23740ca80fd08da26140af87dd110630d4ab295088fbb54343ee480588da237440288090ffe03ec92681c4900b0d6c3ee880503be0dde18b8376900b071431f835b0366261400e801701ea221c06d94388fbb261423681c501fa237431f8195100a21a43ee8883936245944d948699b5622da402c98508da071446e863f100a065487986b10fba0c3c3d5892a900b22dc0af87948c7f03f423686c50ab6152440286af2b2a156c07e854908da1b1440286af1bd207144c2863f124a23740e2819501fa11b44c288b102b6220c9ac87851326376c4cb886125ad18fe1c08d6b027a220445884af0c7d201607e8993130a11b40e28869100a005c0d9801d0d8a22046eb80f50d063cf44414869870237ac0e288dd032a03f42368869112a267c8b2941b1341225646e898508da071407e88690a26112c25088950742225c35a815f0fa61dfc9a5941b1385225e23681c501fa2374b0a8868912b06544c0941b22ca260a434c3811bd6284c1b18805001e0e046f5802102ae22c40a1911d27263d0a402c3811bd6262231fc883116225dc095c417236903f609580fd038a11b44c5895b2aa630d44cb41b59da60974767412b81fa04ac28581b5065349d44ad41b5838a06cc09580fd08da261400e801701ea2374a988fe503661c2c194863f036a036c76641b58a1621fc7d0915f2bda21a433f8fbf146d03f6095870b038a06cc0da80fd2a620ca415a88828c7f02ec44143f38a1614ec97582c5897a079a07ec1b5025610f428591c7038a48c437f81b3001e007400b80fd26d63f9404c8126836b262c0e283b908d904ae0e2846d130a06d4402863f2aa60b144d2896902562234b0283f2858b18fcaa98805036a0714236898502e60b144b288d710fe129c06d9320858b18fcaa98805038a06cc0da846d0aae05cc00b801d01ea26142a882c501b65822162c1c5130a221c162886c8c7f06d42ab85510c7e07140d98985003a005c07e8ddb259120160da846d130a155c2a888050c7e225444b88af129223d2457c1c5036611b44c2801d002e22bc7d089750c4a05cc07a887f01b63ca2457d5ed0a16457c33f8949118e2684450c30f23a1) (ReplayFast.packedGroup 6 0x9cc68487210e1a23c47ed41f7889a307c58f84591a0505860618ded0a8600f4108844f08a607fc02e954c8293013c0618ded03fe113c2298d89029207dc2d08d83047633ac01e805d004602bc0b041f7809e36246a38ceb0476360c06a8161852e35020a4c44d1e4635c412f82330462360c67580d5073635046c0809f020615dc767820a809f363471281490352013c79180c31bda28d412381b11bc2372c1108205211e08143c7875d055203120a4c04f0292098c0d4831102c207dc6a28d490462169c6a38ce683ef013c79180c31bda02e404f8103216a1d645e681f70506087c6d689271bb907de0ff8e9503ee207c2d38dad046637620fbcf3b1ac236b20b0c31104c6013c79180c31bda17d40ff80b908a2113c0b090b50eb21d6c5e687b7283a36b42d3821f0ac20a0c2c0833905d20d941908db682c317d40ff8451089e35146a482050b4e087c3c6856105061edc2c0833905d20d941908d5882930c446b08dd4809f030c6f685f503fe0bbc0b082cd05b635840a48df31c4235f470c8dd5045630e401681ff0bea0bbc70c844f089a114c0578a35041a008c6de804f00b21e8c67e87cf0ea604241c580811d9638520a4c1f709e2137c0b082db059a030c6f681ff0bea0bbc2778451089e0bc40a48d831b1608ac6128a3504e6083c6c287210caa1c3460691371ada0db40e3893a82930b6c166814906230a3c6b4414983fe17d417784ef09be28d413987211cc206a40a48df71bf208ac6ca41498352098c226812f1b7a1e8c3cf87470f62052419f84590e1a012c71942f184c605846b080c31bda0b6c1668ddf1aea37440d482f1146a09cc6ee8dbd0e1a0c42178c1a904c600b46ef8dd11a9236f485a875d0f4507de0b082cd09e213bc195416183ee37fc0fb82f11c0235ec0618ded089a098c0d483650a5628d460b8d5306de040c0b080048a5707fc2fa8451089e083c2b085a7051a374a178c0c31bda07fc2fa82ef03ee38146bd8451089e114c6ff81a905e209cc107820d1c0e158432a85a71ba608ac589828f1aa602bc011805919f604244ee8d97023619ba178c5f503fe11442278a351aa60c8414782e51ba616243e841f7818637b42fa81f7048e098c51a82450022355c944828f1ba90bbe228844f0b3615fc2b041f79ac207dc0618ded0bea07fc228844f05de1584107857f0a562f2a177c1f7018637b40ff844f08a6166c29582ef1baa35d46ec879306d206a401687b90f6e1d743cc90b51a9202bc51a8273041a3774011865500b20b040848cf285df166c2c781f7018637b41788a35051a0a3c1778d590642353a178c52b018637b40ff844f08a609cc10682410046013c17880590dca2a446be8d831b0a33ac1b486550aca042401282c10f2e20643a885bf061e01fa548c44d0352386467e8de5021230ec0258e148dcb11f4181848b031a296c1468d0106420bbc6bc816f19f10bc66128c390dca1ee43ae828d05e20c845484c39851e355a612c28f1a812a46177828f1a9d14ae11382391bb10bc67098d7f1aca35620fbc303018637b40ff80b90a56091c1758283103e169c18182e1018637b41908a9103ee36b41788db695231e343db8793051a384c3728d7e8f2737546ba86e586d206a419c452b8606030c6f685f503fe0bac10f820317fa08f612f82631b65080e228844f26f5030e05c823d1cba38fc1018279018619846d78dca8187397410180b9047a09e4061824d15222c82101ce5d1d2e169c06182031c7e37f4100823d0172114422782d5184a0c0c100824d091211f4372865f1d2a14ac3738d8b1b061b2c62246e5849a08f405c84ef09be1c843728c2d0a561e4c712870d1cc114ae23e83030912093461c86e70a56311471086cb1c3130e6226848b08fa19846c98b21031a48f25fec8831795030e0618d8c8dcb362c6be84ef09be3614390827f1bd1030e1018e5d049a030c6e581f70f1e1d74372828505123ca2372c24d01420ab4a7740c38172080c6fe82011cba08f4228844f089a0b54061820f04fe17a474a85610b4e1b940d487871c9237641138b0f08b22c8e0258e308f0f11f418184890dce08e4a488b148dcb11f418184890dce113471085751c323854365823917f9030e6fe82d504060c0c126823d089a122423e852b1c4215d470a845901861b9c70c86cb187115d6226804a8a57093426f830309de1134244847d03522c7c38e8e610dca30b43418b22840737f41018e0f059a372a101cdfd1cba0934050802f0f0e080c2958d7b05a2392c6c5857504161e3c3ae8f37017914ae0178201049a028470782d11b5e3a5472580bf0eb22f34295820b0aea394a725c2bd179536be6d78e4a9e7752fc10585751c91080e101823d017209e23c3c787040638fc72e823d017209e43c9824d16423cde72e8a91850a0a2479481a915211e4e32f8e568f0f00bc12680a10ae2082c3c987869e5337540d88d569e4700bc0168d70807f1134243847d007d3b3e3c7875d017d38fe71f8d8c807f13a4a46803f07c538fe79180b91c7e08f413f824d163938fe71f8dfd1cba3b3c791c1a91c493b3e050802d021a093405e8759179a080474a80b9091211f47918f29297e372c16682d51c1e1ba47678e609e53080474a8e4a9e4708042f4823d08a2113c13c820f0ac2169c74bc2851bc137f674b8dfc9e0b)))) (q (q (ReplayFast.packedGroup 6 0x19d261dcc3b1e0e09348014c3b84c6092c77d4c39849a092c7844c2589e648a491a4c0d981a30941268de2984b30347ff82631df130361328267049e3bca5fec28f1fa52fee226958697cb52645e54b77886a10225b8c4c32bce43a4a4594f096b314342354b238bd219748614b1f998e176a587c5c721d12a4608781051d91281e2a192c68e730d6c1ba45d7a1ea0d6c2eb88370d821ce24b0c35b1f0d1d0e3a1922c9277056c25488be927301e45b849278c4e302241cc1a30659208e3228ddb0fad207e5c08b7b16fe1fa45bb480f8d6e1fee37787f982be4b4a3f9c54f215d1f465bc835718111f261a88b78898f0c5c04d416582ca131a3dbc70521d91ec61a992b88f471c1471e4799898249aa3c9c4070812188c06b94770e5d1e361878e0d24ed1e2e0ed90ee8f0f1c14198475ba2d224e409e8c288e8f09149ba81a709f11cfe182856c88e31224238473d897e1aec93246e586b20dba36dcdeb22da430236bc43125251b2e0eb816322651a3e261831b247518161af8d0a8c070164200811901ed178e32686048bc315bc01883888b2f193496d40f7815e03da2c7c107021e39ca2bbce7f02123b7a2b6c56d15120c2454b456d860e0c3c5ec453f8ad608d482b452b8a8635ca231c68f0cf9111e0ff8321088d113e38d871f0dae1b6cab843d5993a3aca1cdc6ad229d0e363c583d5093a128c571438b84fa2ff21b2cea90bb90d0679a833f851e3f9a178c4b505e10ce61c180f512f2375c31c840e85e3082c35086e0847b104c84a420b8afa15ec231420581f61ffc9a141d1a56607420fcc00b012d07de280880e83eb0c1c8954161a12e161413c412f8d7612ec409857b0dd1030e0b181d70395018e031915c809f06c47f3402da4f6079a001c04f025e000c791802d018613bc2448733040a1e3c3ae878d0f6e38946c681a9216a35a419c836306ca369c71681c706c1030e0018dca805b097c00180c31bda370c123804f1b8e53540b0400383ea000c097804f018637b40168bcb04e607dc0fc8d831c8206a4ace820a83f3013c097800303ea030c6f6802d179609cc0fb81f9041606a46c48d850b221594a9492d9215107e632a8e4e83ef386c70f8e192b3a16442b285bf102e1fe4a94402d890e122412382630622307c6be8e1f1c3216140fb8e15005a194410885ad007a258467e8d57021214fa0fac003009e030c6f68487091207e412381f5062107e6001812f009e030c6f68bcb04e607e470d8d851c9e06a4105c667162507e60618ded025e2f2c13984df0006013c277959d04160b3416d872103f20bc411e8e2085e31b14226866717f507e66c48d831afa35e46c581f90ce61c3449b8fda841704bc5e5820f018637b413986c500061144226833f0d5e082c6c18d8b0d9635ea105c6c5089a1144357820b03522c3c58b868305e21e1c705433f89be13bc0618ded025e2f2c139871e8623098c1338e1a841738646ff86cb1c4107d62c281f704221fec2d640039c4a000c6c98247007a07d42ba812f009e2c2c0d48d891b0a36046b6856f2a5200c4411882521161d741c483b30bc6281c05f8117013e3502001c1f50aea04bc0278003041633ac11ec1a91615082e13181f50aea04bc0278b0b035236246c2820b1b0215bca94420b804a0424412875d052202fc6ba809f0b42426c6a040039c3633f46be8e1f1c2a099c08480250ade54a4411882521161d443ae838d017e0314001814300fd07d671280c31bda09cc0978263179504be02780c31bda121c244812f041608a40fa823d03ee09cc2d68d931a2508f610582211b9507d611e820b044202e40fa8d71050653ac6d941f58416089c02781f5052238220fac311047a082c02782cd05b6137c2ba84ef0e42395c0fa833f1b1236046bc8d8b0b2e17841be856f2a5219cc84f433f83520cfc1488e5a867f1c345a443118416089c0fa804f1afa37fc70d8e1f059a0b6c2f085970aea37cc7108e150ce615b422c837d0fe61f3c1c6423d84c6099c70d8263048e082c114823d068233f2105c12f1bc1058614b8d44825f04bc10c85a11a4a05260a48233046234120a4ccef047636fa097c1611a8e082c67e820b0622030c6f6816103ee052411b823b005a386c7108dff1c320b3406a85751be6355c70a81f9025e027c028837d08b21cf43e4838c86230b6c67e82371bfd082e0618ded02c20524027820b03fe53cc1888d0d21360a5c6734311889e114c01e8d8685e33904177c70d1c91082e0fb82370476082c0d48263005a0b5416d8df11c0a07e409780d50aea354c1778e02841706a4131802d0416382c72482cd01aa15d46fd8d671c6e07e409782ef813e014485a837d0e7d082e26f84ef0e4206a4226820b01aa15d41778e071e0a1c3465442ef8352113416682ef1bf237d43868b5885df06a401681f9025e0bbc22c85731072395a177c2631c663574386809f00a242d4478873e841711347028e41059a1c346fb8be5164507de0ff8451089e17bc2c2856082c3052402780c31bda11342c785a102c208dc11d8e051c8a0b3416d8df71c9238640fc867304c606a40fb8273183e2c7c22c8e3083ef386472484ef09be1c84720864f0bc21c342b6860311e2427a0b0c5a10292013c0618ded09de137c0b08d0d1a0a08e467e8cfb04c606a416682db19f234440fc867303ee) (ReplayFast.packedGroup 6 0x14c2ca93a480bb2f2c45682330462088475f805d1fed22b67e6823b04563a447d1805d823e0174944866c877703ac1dd92a5025a3a3c1b1800517963d8c1198f8e90233cd41449001052e3cc23f7c6ff065d1f761c28b76816f138427280b687771bcc1088007042e04b43798211008e00f460f836307762f2c44a82db16b200146968f8e8b8b09341318ffc88d71c7414cc4e5065d04b614c84eb025a0eee0758323987240141318efc825b0c8c14c812d06c600141dd85c528a2055410843bb8a1a0b6460f82db08d504b66c984eb02590a660758299254a2f2c1dd87dd01d60db46aa82878fde3fb41438fd48fdf0a1414690068fbb03ac14c92a50f1b2f2c117c7dd0f1a2dbc11782211fc11f767dc8237044e3a445b78fa28f932f2c3c68fb9046e3a423c6c231045e3aaa3a7c24b1f51167e1248ffa853303ac14c81479f5e092c0a3429986c62f2c14c8695000a0eee8348b6f29310a661dd870b07460c8c304865d1e162f2c22785c501d615842cf85a120d2044c4088298889f0e0c1c2840701e90eee19180eb0e360954335836317961aac0028d6120d10c8e07586630646048408f84eb17ca095612a92cf049609947d643238cc61c6c21d80eb181a0c8c1bc82db0e360de42e2844f1796168483443238cc603ac606836319de0012094c8ad1fc103ae09480eb064607940ec871b2aa637042868cc8864703acaa993bf0e361aac8df8129199103ae1dd8e8f188203ac1b180050c120914004860f06451c5e3e48cfa89a70b1c856413587060e1407a84350b0d04a6269871b0f1a138407581ff0e9e10ec2698e2b025217d43ee4129aaa64efc269871b0f1a143409481ff0269134e3f7878d0e2e182428680eb09a60dc41228321003236c2269cc4101d61e342868363077600141b684d31ddd1fbe30480eb18951e3637f871f18821bfc38f80eb0c121e34122800900323a3c0ab87ef1a7e1d1a3f7cd3d1c4a06a46c6478d8252298a2c3c675080d06b68b392668253554c09481ad03b2161c37ecaf9186a2d2a33aca3526ea10222c3c1ad03fe1fbc33a8b470b0e21ea33ac7ef0dfa1824aa9860f035a07fc3c688dd168e2cfc612916706321a7c33a8d5b0f8d1e360ae84a90a222d1c59b8b4b0b0e104c3c647efaaa606b40ae84a90a2207fc208843b086a2cfc5a38b371696161c3c6c3a10d6e54545a08525089646ba2ffc3190bfd1bf609481ad095203ac38d867f0f1a10440908b1d1ec222cc33385af0fde1bf438f84fb0a4a200c3ea8e351c562d1a459c5f50fdf1c6c2c487e7848a0024108478d81d607fc1b1866b0cde308c2fa8a350b8a43440938d931ec2001446987798d2a1582094c1ad01d60eec3bc866b146a434409447798e360de421d8779015209142a2854d0bea113c33347798e360de458e82db1ec10eee1ba837901d618246208245015e04a421d87e68647084477741ad8776182430781ff0dfe06b421a866301ea17e43bc91670f1a0dc437486e306461c5c23f478d86321de61dd8609035a10ec74784a90a021044292880322d21f5440085c30ffe4efc075878d0fce0dd4090877889a71bfc26947e7848a31041b68011001202bc04c81248f1b03ec254851106e20d0c122832126aa002400c815705ca19fc4cd8b9f0f1a2eca0d6ce8f01d60eec30487e70fde1de412280090032055c12280af02520db419093bf0a020b9433f81ad17451de637f83630ef11fbe62083ba8fcf0eec62086ff01d60d8c91c877986e20dd40028eef09a70b6c16691cd0e390eee07581ff077633bc6e0871b09c2134c3a7c66b184617d451a8b770d51134e38d8363082224ec1a18c8f06ea0b540908f6100090eee677871b0a0212a433f83bb0bea19ac33384110b5e149440088030b861f544cd93bf1c6a38ac5d9444f8dba176a1ddc3bb277e2e8a1ddc67f028644bc208866b01d628d428081ad82860574934806d2742049a075c1ff06c61c2c12386130e3619fc37f93bf2a62554c6e0824309c213ec2868cc90a2204d425480eb02ba113c5d181431336487489f912f24d21f9c3f7830308221de41b8866b0686188c5c091250286112c0ae86b70e5e1fc426c91f700aa0eec0d6833b0e9e042a227c6130e3619fc1f78cab26ca0d5449d84111846550c4ce86a887df056c8e8899b06061f9c1b880fb2c3d03ae309871b026a2d2c309871b0cfe021c9b280eb2a862c02075c71b0cfe4d940ae83ef0cd619bc611864901d61aa41c1802111d605ac22743ef86aa19fc9b286b70952144420884350a4a03d43ff80fb224a416ca4084d309b21fc4397862307de199c5878b50826b04d4538889b14b230d45368b0f0cde104421a962514c904d609a8adf14fa22cc61a8add161e19bc20884352c4a2b5209ac49d026a2a1c46391a90822308c354413594f630d40af819506aa04d42088c231c5622ec3544cc98cfe3324565867f1a022ec457e921d061e38ac5dc4d018cfe2d0c0ad95730efa170c4cd8ca299932ef46648ae716c206541a88fcb133533ee5fc8b7916224d8c5494c238cd6166c33746958a1a1bec34a871c853303d49ec8c232022413c14c8ff2984757346114cf99f2e092c7cd4cf384ba09247e94b7787062ddc07a4cef8a1a3702675d45f0099289e006801f02ae289a673c19502b6451c0d64c45933643c49aa46758d3e)) (q (ReplayFast.packedGroup 6 0x17ea677c34306e1332611d92089957084c7f54ca9a7de09ea653c3db07521922652c6110b9e19ba651c2cd04f53266003958c990b10ac29e4c598d76486c6c74445a8061112628d2b9052a4b5a625c4f309ea0caa61cc4e109e61c72612d2bd273652b260dc19523612f9eabb819128e52f962cd86e89747306c93f4b77884a44c25a8c0ed01e92d061069306920314044804adf81221762564cc6d03ee31c2560ceef133b31040a34989881e03d24c3c3511f0d25867ee86e291770c74a85487b8a02347a431cf091dca46e2415c2fb058618123f5c34505f51a6e1a488ba882b0d24254836b12c254d20fbc425266d07168b384e109c648a489e8d5b0ac1030e1a8936081172ddc0618ca30116329c25381c5146e1d3c401916903ee1a6c5d18e4722ee2b240ac8414838b20ac655808b194e1acc0618ca3094e07dc56f8c590e9e1ffc892869b1746071464c835325811a6e0458ca7105632ac0618c351945022e0458b76885f0d5c3f5408b905632ac4c489870d362b2472384c31746022c65491e518a232943588b410c4e4e22045c69b15920694261831903ee030c6518989130e218c3ff949f251e12942088c8510f6329420c8425193228dc21783a72376022c1ee48638d362b24723886317451a6e18c81f70d361b945d1469b905632ac0618cf1194507de4158cab0186328c35b835316822b7c62c81f71746068c1ac8ff51592554465486ff06560b0c0ae80c319462b7c62c882b19560d4c35b910f0ffe1e9c17d830f2172329a0fbcb4115be31644158cab0d6e06548b28ca903ee00dc0ef8ca523622b220fbc0c319462d0456f8c59105632ac61a8ca7032a4594654934b0f0a218407d87ff0366545451b81e903ee0c74642882b1956030c65185292236104434d8ca492c3132c56048df86a22582415c0c3194620ac5d18adf18b2554c65490f5194e52ac3ff886381f649345a0482b81862ddca8f850f078d1cd6431918a878f1c1423840c396ee237c5d181dd018645f429e40c391be2e8cb0b88df174607740618ca51ef232ac31395fe8187237c5d180c3146e076c90091912a4a536c21e8c9909ca3214653952b0a7a0e842558ac9090a072c0e4834301ae2ddc46f8ba3078e32a47bc8cab0d6a1bbc317930b099e20aa061c73511be2e8c06181d715920f1c6548b4103ba3164a9d8cab2962326406e834506be3ce239ac8df1746030c0eb8ac9078e32a45a081dd18b254ec6558989130e071c4ce8c85097210dc42e84e30e6a38f424985cf28fa19ba4cec0c311be2e8c0e381d715920f1c6548b4103ba3164a9d8cab296203fc1d9807927ce0d1475a40c396824c6464280c328c22b22061d319190a237c5d191c302c64eac27284110862072464c80d70742030c62c899d249e32aa4cec3c719520cd4377910b060a2f9a061c8df1746030c1a183c719523de465586ef2541237e0d98adf18b2237c56481e3133a28dc5f28b51086252e464c4b51933a2d4451b4be595be316446f8ac903c654aa5efc30306f1267656f8c5911be543456448df97ce2b7c62c899d146e079446f8ca729b60a9c65248df97ce2b7c62c899d146e07949ab88df19092ece0f28378973f0c3c88f4b51855a32924cec2a517cd10568f58be6878f26244c38adf18b20f1c7bb8ca6878f2b7c62c83c7194a48c46428bb31592142c20a4625832a55da20ac037146e01e48af867f23550f1e1e38ba315be31645d98ac902b62e7c65585150a160ab451b922103ca565c93d8c99245a329c6428625082a0e8424d86b306f61f4c268899c878f0f1c65384bb0f16562451b8c5917ca2d421e3cbdf078e32945f2d237146e284c1548c5897bf2ecc1878ac8878f2e7c65586b30a160f1c5ef8a36878f2e7c65586b317662b241e38c85097256241558c5897bf4804a838c99190a4f541bd4bb39f422dda5cfd55316ef2b7c62c44718346147c1af92f708e2191a3ccc0910f312d4615f8ca4961f0a741d14adf85462f9a56ec28304f2492ca244ad58bf235aa532d0931b512676267930891a712f40eb816303112246448886b066a21f245dd10f0ffe1e9c183815d0d6e539c1489324916718dc97342359d663f1411a9038910703b494c474faa2a149a398c22f110519de0ec81c488d71bfc235459f9fa208c476143bb8776097412f8f0687773f0c1318eec84a3454ca99412d9f5204b4128859e825b1d3c7de41258e6219dc3614037aa1a00da075c547260100de01b80eb0c261c6c27b92810dfe3dca02ecd4d1a4a049201bc3bb006e010c3798210806f00dc09680eb0776017446988b3023e04443368f2d1ac20a3c67c48b391a603ac1dd803711660a3c79681131ea922ce09680eb077601747d588d3006e3a1c11d82550c1e22cc67c88bb08762f7a469c0eb025a0eec02e803704960a1467c88bb02423d5a45dcd610cd922ce1d9930d1166092c7dd83bf07863ef408f8e8a91673e9c1df83c31f52047c743403781d604b41dd805d04aa183c7d5825d049200dc1d9930d1ff20efc1e18fa9023e3a7201bc12d07760174124825d01d63eac3258037087619b445982330ad603fc1478f3102223a7401488ac806f04b407583bb00ba3eac119824904ba15ac12a860f0c9603fc9868ff9006e22ec3368d6119e622b474e8111051e3cc245dc1211edd22ce6b08cf2915b) (q (ReplayFast.packedGroup 6 0x130c18d88152c024c8c2a5855303f607fc2ac85410c2e1764129838a88bf1c4422f4197832e3314097876d15be1adc4dc93890c4e32da4dcc981055626e440a8bc0998b04bc3b68adf032e0d2435b82ab15d656945d78bc10ed2480489292c119892ebe251918e8bcb1da43b587a7224a1fc42e194e705f61ca439685990ce617943fa4adf8556337a3b6c197025e1db49218abf8dde0cd48858abf06060c141558ba703c2260425d94dd2646039449693ac957f1bbc19a953b22160c141558a948edb04bcadb4197825e065c19a89c31436127482e87ff100603ec8929169157e2b7c833911b0ed92b7e0e9831b1ef52afe1a486b7231e1cb43138aea94370aac66849c399b227044e1849d20ba1ffc40180fb22d2419c8c78bc9102a2bca0cbc197157e286a239cdcd20ba1ffc14b8472957f0d8c1b08abf069e40aa55fc1951a260aac6694a1b832e0aac3b6cbb717862f041a49422832f065c0e98f80832f0aac1a2876d15d6065c570476d8286128c3b64197893a4ebc896830715d904be5d78adf025e065c6af81e1157e54c450d4adf825e2b7c6a2c33519752b7e5d78adf1a8a0aac0978baf0552290e4fe8a4d296203e452180e31e6935160cb812f01fa0aac6a28bbe9a930c148704d45a1c20c146054d0b86660cd41d14abd9a5a1be419c946d0c261bcc270878d226e2af4a714baf825e2b7c2828d0b175d34b634b8e629a17127429387ff01f6419c5d445238e4e148c9414baf825e32ba56fc12f032e505c561c2a90546283250dc2a9053a286a55fc2ab2aad065e0978acf032e04bcad2891985462df2486c2ab177d065e48c812f032e52c41af80f50e0a068caac8727121a32ea48cc19719f204bc486890f8556336a486c335120f050c25183450ed9065e097890d032e2a0c1a38906921b065c097814308aa0e34ae5890c8e4f1c14393419786be065c09782a3152d065e0a18197025e11541c685050e0a068caac890f2b96149a487c9a9068a1db419a872719a9065e0cb812f068a241a486d05d15c656945dc490788aa0e34483814302ba0c1c9b081991771241e571951315050bb6282919f21f611720cbc1a306be1c140cb812f06c63f1c18f890708da0cc40f88117112a1cfc54b82ed1809241e1b1835f120e07c47174907aad21f2497b80ed0d8234ba0cbc363032e22fe0f8873486630cc48a8489d80d6031a0cbc197112f0d7c3234197832e03b43e4d2f706630d7c24b92a884fb0d7c0d18330832f166c09bcd2f2ad104be097813704fa065a3b2c0391dd6033213ec76501ea03f435d831b109621e417c8015003600340fd81ff05ce09f23c6c4f71a0d08d611a8bca832f04bc09b819703661aec18d82f92a6e197419c884b03f607fc13d82550f19065e2618d9b0d760c6c17c91292bce53c43518693032d09f6066809704a609f43e441978d7654dc97b86230c7218c433095db067215844878919121a452c4834137825e065c09b42e78cc61974ae792ac832f1d9407a84bb0d760d8ca9b870525ee18c431a922309be13940cb8d072279065e35d92f70eca03d425d851d137a398c8758015003e05ac4a94137825e04dc0cb869f0cfe06cc35d84552a6e4bd4318863506720d0c89e8a270606474417383351179065e39e8abf03661aec22a953725ea225c731863906720d0c0cb830326c60b9c19a815f15ca2b0c56c8413117d0b9e89682a31525065e1738196826f04dc0974339870a0ce2291c63901e90ffe1828a9285cf0804006801f03f6055c17341378d7654dc97b86390c6218d407a8897026e0cd45428bbb175e24640ae8307227a148c39e8413174104de35d92f725ea0d0c09b830307fd225ea9b863901ea1c1435d869f23fa1bcc2728d0712910ffe896845505461c5a09bd5370c7203d435d92f506860d8c97b81eb0c6a18c48948abf026e1b8c89e889d02861db209bc6bb225254dc31c80f50c6a18c497b85cd1ac204dc89e8948826f005400681fb11f2026444b412f826e0ffc15582a9025e28ea3a7c54f1a1504be35d84c306361ba4097881303c255ec8e3843309c6139439990ed15be061c16b8d2f065d0ffe1ff81370e9e0aaca9c8d2c9a7f45549944d2d9b361274907949f0ffe03ec83382a913f51d3e1ff8d0e8e330cd465843ff855651e409b9417093a141429387ff01f6419c5d343cb89e2072209bc7190e9e04dca5743b1ab6a273a09bc3632a72079c83e84e509c6137c949814308aa3d1499484bb0d7614748148137093216941ff83b11a5e0f2c19782cf0dd11d3e38c874f295d343683389c68e9f54e43a74d0b8aaa190a38cd5390e31143e28784028e33342c6868ebd08721c62686cd2d14f6128c0a18d0d174934b69398343032a569489a8aca9a17342c68fc2ab1599344e1a391349a17128c0a195a517560cd4685474fab4a0aac3a78bb68e33142c99586f90d3e26f437587189a1b572c8874d0bab320d0c3b6c3070eda45223a7c455093a1d3c4019169231d2af68d982431579342638595310745341631c843501da4f22681c513095e4c5420b83a10ed21f6c9ed8464924b443c40191690faa1ffc89287a70d6612bc1a9815d061e4edc8598c2925860bec49286730ace04fc37b84769a0303a40354ba386ae2e8a67dc35f10ad00b6016894c99f31bfc285847099e7446c63843e787ce) (ReplayFast.packedGroup 6 0x9043c34391950a10545e442f1816a1a941c882f0860b2a1434d8bc885e3027417887bf060a485c15dcaeb05762a62182c335100e0aac87083051529201e19a88068f7f1efc4cbc2ab17811efeb0c8a7a85e302d435282f107221efa491c22d15c91efe50d8335055608b4570439186360df6872899685e302745d2422d860e438204ec37d23fe00ec04e837d011614248e1808b07220bc4284953909761a948608deb02aa483c956885d23e249c421886db2126026c2a282190c9208b45688c8b17de12b4612422d941e2914317822c8f171adc1a483070f7d0bc6045839112460cd4377850910ba0d34178867f0f150bc628484bb0db6082c17886e30d624a42491cd1307211e2e283892286fb00ec1be804901150df601d808b1372027401d878b135e0df434d8ad086fb02743c583350dde54ec154837c935f022c4d789b982c6265a4d7c2a9149254ec4e849978d4a054c88a831b2b023ec437149298c724ca23e1c4b50d4a054c88a831b1f651b9e7d886e68f1702741c8c2a92a7229021c5c39108d1027601d809d0f86076c3c595f50e4a06cc494899707162b424cbc725157d24a63c595f512521adc1a4830703b6147cafa84bb0a12529c226872513024804352917b218237ac2a58393027a059c3df8ad528fe342a494d53b0556332a3e1c09d0076022c4cb804912521f0c4ccc335111d1f0e4cc8929069a1a9425a87c3060a2a323e1c6b70a020dac8b187bf0f7a1f0c09e9125229a453cb10872d0a52138456c8623082203b420549ab8e5a18bc660499992522b941ff9162932f027434d899680933b9c0244997807602740458997066a26640248718932f022c35b8349060e54ec3df813d22ea32c204ec09d016a17b60ed90da88c711349259096816b00ec045409d807654e44cb870b24a6022c024c6ff0346341c28f850d0346113437f84f922ea4ba4024869d096a118c97d814d20ea17b492591670ac202742e580230dce02d416787ee932f54e401d808b1252265c65f961915a5265ea9c8cb2932b084c601492982c6074c0a99132920f102407a4831871e11a2074c0e90ed9205609e90dc8edb07840b181a1240203d43b64775855629323b6d1bb0046053c469473f89ca45c2365cd4b22362efa01dc2a300762fb2239c6ff0346341c44180f5032d06b61b1873e832f06940e981a302c60684a8d80c71682008a097c091087655b201dc1ad025e00ec0cb84730d96576434792430e551b2e3478bab22c60c145b94473832e06b4347803b025e11cc19a86cb2716065460386b7060a1eaa239c6cb248611cc34790e1060a301a365c68f0d960cd43b546cb869a1a3c3658bbb0eda44b2365c31b0d96127488491930cfe55fa3b5c2a316fd1b2e3478bbb22c60c145bc412f835a00ec0cb812f0d961a3e37f869f06361a3c91391fd0b9a483438d84e50c12198c683844f22cd1b2e18d8bad197e0d8c19a834706c240741828bf0872b459c957423f8d7a1ae461841ad832e00ec0d6836325fa07ac11f819685db54ec5dd423f86c6550c8f483331f0104ce1828a728077065c099823f007509b61368edc847f489c18d869f0dfe068c906871b1a0e198c22791e4807704cc0cb823f02c6075c8e184e503924c64afa84c306361b2c9918059007508fe176812f072a08fc82e87ff224a4464395cf3f0e230a8c507423f99620cd4154823f14110e5665983950b33295c15c8c14872b0d1419a912d060a0aa450842ed826604bc4419583068603d4261831b031e0bb44c8942313290bb607a84c30636063c1518928838b084c6044133826647fc0d6c1ad05da07121bec71113910bb65688a8d066a08fe3778710838b06b40978ad2835b04bcadb953b0a2a128c225939902ba2ebc18386b706920bb43b4876b22d21fc41be85730f4e44942e194e727ca08fc17d4133832e04cc09781c50e562b2c82e87ff224a20043ba81a30dfe11541b1869f2a861bcc683871b23d2182419990410b3211648198381035a0e52395c133025e065c0e2819706c6550c8f48333082a0abc5f441c583461bfc6838ad30a0a128c65989b90a4a104434f871b0c121bcc8fe899722ce07149338c8c8bcb0d34317872b2c4104ce40a812f106204cc48382a90bc9241e88c885f229a417415489d0906320c4449c2a913b120c60ae83070332241c19a8cd8902b04bc40a81331062223e1518a98906344648b1885f060a453482e8a9282670574099481593860cd44838ad2826754ec1838199135e26ac09947f58666532a3cfc307060a2a6a0cbc79f23fe065a3cfc79f28f204bc1558cb9093a14149ce8ba68f3f1fd409782ab197251e482e87ff224a445c37682a30346341c3cf82a914151fd6a3c82ab20ba200c8b48baf042b0a8c54a4133869a1adc5d78307273205743b4876b22d20bb43d391250b8615cca7382fb042a04ca395d5410e551e7e94c8b5110291cbe35b93888bcf05640cc44638dfe1ae41648462882b0c1c20a4599a3ee445a0cbc2ab032e0aa451d44dba48627c211fc599026719cc25185150a0a112c3fa86890dee20c4397879f0bce08fc09984da8bcb1454282844b13ae224c44784a3175e0574183939906921adc2f24d13aa7652ba662ce3b20b932de92189f895bf0aac1548a50937345ac5d7476d860a2dfa388c30522150e2e4c094dd1a9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11de23a84768b3b12bc93b45998d3a16722cbc0af1839164635e92de8923113c332447189224602232c4ed126510862578464882b0c3c36a439b8b22165a1c8c417187902d605a90da871f24f40828b8a83eb1424258828304f602a40e640b587360e3c0eb80b507220aa44ff81f507ff00ec18483fe83eb07d4adb439b807610541cd80b50c96142425895ad074b216c1a4d11709a21acc1a4872d0626057428a84af05465884316829129ce1eb43d3876f0ec220f4842805525a253e41de8567074910561c781f5073610545e48509096200ecad6877f20cd10561c781f503b616621ffc34f07fd0e6e568838f83ea00ec19a94a52b6d07d61c780b524ba10f4ae994b103ea075c51f8bab00761ad4833815f193e5754645438f816a07d428491e10d5a52c407a86990962574c0a98c91001a44dc1c78335089a001ca58851915aa538c360821b2acd07d605a94b106c607d4592438fa96203d4ae984b10a120e6c648800d0f450bb61478f34816b02d417681e1241d0bb601d82ed292602d40eb8ba6860f51ec42483058f8a4682176c0b503c2483c15f80b503ae078401d949313ed02d615480b485774d348a841f583461c141af81f4816b02d415d8f2b066a02d415d803b0556274c528831323a50aee92e85090962076c93d812114ca0aec30e82ed1ec20e8a176c2ab174e0c14adb42bb8a1212c456e40b58a120d8c05a83c703cd02d60ed82bb03b602d215dc2bb0076142425895ad0efe419c4cb40b58076524c53d803b066a142425895ad0f8100ee01d80b4845b1ab41c78dea83eb1424226851909f217e4196403b8552005418382ed0076119c4ea403b802a0bb41168a55060e00eca6c813d0f1607d43ba422d860e08b401d85090df211c2176c03b045a507c1764307845a00ec28491c3045a00ec2848015060e294c4ea953b078e2952183c5ed007508b61168467002a00ec116841506960d8c5928adb20ce1dfc8b78fc10556337457486b70e5e0c1c14882fe882b0d8c592890c845b00ec00a822d05da192c1c889fd14a6490c19a8a4314a908b601d8363164a08b21ffd1fb05221cba116c015045a0cd4487422d855608b21f3ca53248629521c8c1e120e508b600a8bbf045a2ba2182c3350a0e06541a788210dde19fc860813d0ee508d612185fa83eb00eca988d0a825f18cc12183e6807702d401d812f08ce00546a28015123235245f6416b894a527a01dc12f007602d400a872503de05ac56141cf9e6a061e144900482d712dc0d18163034a074c0d092992a360234a348d4d00463db41098930807704bc00a803b02d60cd40c38ccd08ce33820c3c33503460bb400a870506be55642918cba82d70d1411a835f205504be00a81cf02d6061c5718a8315e239541a7812f0721061e0fa869b030d07d60b581cf002a2f1c90b8cd682d705ac00a8ace82d705ac28f81cf05da068c0c386ff00760054045850d089a1aac97d86090c261d1c196834303ea0ccc34d8c4c82d7073c0b5801519ae54ec66a41cf839e0ffc1a283050076005404583351d1e0e421ffc2ed06c60d141ff81f10e0a0d7c0d1885708da462c7e3863902d23da407b82851ee10ffe17681cf06be00ec00a808b12f21c140d19559252e0a8c1ff833518210ffe151801522fe2a5a1c8caef24222f12182c01503ea2a0c6a48a96839f00545718305177200ec045822d002a269c4d482ed066a073c66a4305802a269c4d4803b01160bb41af929719aa0cd41af82f1868a40aa176c2ab002a32d211ac0151979088e66b8bb9248633520c5c383070a26220c3c015195d05ae00a869b2c32338209bd06523b1027697b87c9112e1b040768136805b0df40454015802a02d401685092ae900b605a8015013a1a9486081551bd6142425d836321b6497401681e70242048c9388a6520ea0a0c7b08d0b046904ce35290c102aa37ac4de927124b9005600a812f9d1e02d200fc6bb2a6e1cf409995d0802b02741b1812f03da00ec1788187002a0cd400f872502d6062c38c416b860a0bb200fc015066a0d8c0f6801f011605ac579921719b105ae35284b5066a057c0f783630d760ffc39e95df0266435428083031292224445e842112fd007e5e482231769005600a801f02d639540c5d59b15a105ae39288f8803f005439282ed082a54ec53d40158316022c373850107221a9425a844d03de1aecaef81331292005400f816b12a618e499484e3102a453a373ccb307ff1a9425a81ef0d761cf4aef813307fe252444288b512f6056c835906683170d8c0f6818b175a088e35284b5089a07bc35d873d2bbe04cc8f8809b1ed6088c4a4418b94fa45fc5d8418781160c6c26186a502a644540c3818b0dcd1a8607a8435089d04ce25a86a10b9a1b82097c0b50d4a0bc409981530636445494280910ba64c9c097437d86361a941be4133816a027417887bf124604cc3cf8335242e223a3cfc79f242e352454c479f9caa0e463cf90e082671efc0998305866a0c12099c7bf02660e4220ac415150904ce3df8345135e0c1c09949afa256458c5434923813a02d417887bf05da1c6447c43ff860e0ffa47cc923032a4384183916515cd0bb653f82ed1779201e2e9812e8f7f25e435d851d096a113435290d70dc20c6c2e68949002a007c0b589530c7254da111c1fb044623e23c3d0b10046) (ReplayFast.packedGroup 6 0x1bfc02b80b50c96184c8ec808b069232ca00ac34500ae1994401803b02da00541b1831f0eb50bc63d3912505fe0a448044215a07e013e0278f34839300541b180b500ae05b418f8197066a51d4332880300ae00ec1a2875a832f0d8c02b816d002a00ec189831f203d062695c8b8080af0624332877b032e015c15582a316f5065e0cb87250312199440587c510061f543ff91250f4e00ec253805706c60d34184836106d64ae4804936f06661dac33f91e90c264bec8e682c306120bda0cbc0570392065c02b8363066a0ccc3b58abd23d107261518b80832f11e40c4c18907fe08540e48195032e0ccc19a8057016a00ec1b1830905e247a455e80b528f10bc6a878c06842b02d41518c088393065c199833500ae02d45de8bbb170e2af41558bb6833f16ac7f041978e32062605a80571749023605a8ba480af015c0c4808d00760c240d1803b0cca200c3ea84a726de1acc36985670ffe44943d38725069a0a74b1094e505460aa46289009258618ac31682910dda1bd4683819f06c647a40e4888301da065c5f941c990e621d43d2419f941e220c5fa408d853a0624046805681db03d407687dd1309023601d830906c647a40e4888301ea068ca8d81d302c606840d2808d033e119c37f8d07004646ec0a7923305e1067e19a80b528e902360e492991a9a02d4155808d08e626547f3408d8076072494c80d703a602d41a682a9033e1ef4915808d180e1dcc5fc41c9816a0c120cfc7db224a179494e8cc1110629220c4c29d0429023625b816302a60624919808d153a06846d0819f2516072416882cd0a823a6483a8282842b085402b95b7282e0c1c15482ab0546282a183c1a30e0a0d7caac8523282e0aa423c83350e210bc6063820d19d5085602b80b5042a074c44194171986310c17895bb19a50bc6a0b81d3016a11cc89d8cd8842b085405a8d0e842b02d410a83350552292c442872b1491085610a82f0860b0aa41518a08842b02d41af82a91495015e1d8830700760d8c05a81eb042a05cc02b8a7506660c12334c6ef0e250ec61d8829d069a00ec3598057016a005455288a71146211442a84a70cca2d5ca3d85670ffe1e9c8929009258618ac31682910dea1e9223cc66510161f1423c43b1853a0ec223cd1a100750ec602b8b8500ae2ab405a8aa506be199440587c51152229401d91a10e4e1fd2183c3070762199440587c500ae00ec15489cb066620721d8c0b500ae2a9415a89d0860f085418386650ffe03ec1548d0c860f02d41b181f10e6a224a02bc2ab060e085402b834d0076015c33287ff224a402431192b910061f5425386b32c420a8c1d88acd08f216bc184885488f3184c3348a8e87632bac56c8309086a48bc3694307842a0c1c15489d2860f00ec02b834d25720c1c33287ff224a4b0c376861323b2022c184803b0cca1ffc892834d201218b496186f50dee200c3ea87a7094e1acc36782a905221a1443388650f490c1e15489d6842b02d456540578556085405a8363036607ac01d80570cca1ffc0b980fb0761015e10a8057016a06cc5738abd15c1015e01d80b506c606cc0f58057032a2b9433287ff02e603ec9a389d6842b0c1c10a8a87157a2a0210ac2150dfe068c683872b2b6d0c1e4cc8479060d20363e492f7112e55a407686c10486190a23cc0b5007611e41828a7e88f31c1400a836303460d7c7e381ad063e3f6480e4307816a00ec573830590120c1440540e999f6462c23681690c7203da05ac03b016a0c1c074808b094211e48b047bf8a0a022a3cfc43107e511e633f933f00750c1e15587bf060e11e43cf8ba6860f11e43cf80e92a6203f468583071ac627da3dfc0b5011611e43cf80e9104229ea3cfc0e923f202d4045880d1a3e03a491b80b501162084074870b2a620e8c68595c5060d11e6074850b08f2471c3cf87bf05562052410d55d2731205607480b5011600ec54091610626250a3dfc47903b603a487395b68f3f11e4074843d25d6120c91b95b712f247cc31a863122c22424354476d9b824f7c832447981d21db4a9884790a160aa4155879e8edb1c2c587472b86be148a23cc7bf0a0a03a401d9531295e0c240a184790cfe53a456f430781a23c22074c0e907fe205439583071042471c3b689969043205407e872a8edb1394a8d81a513221db2395c3070e55205618380e9016a022c568880d85560d2601d927d0ed244941a44307807603a405a8335109e022a074c03b101a03a41b195b900760aa418380e9032a1ad418487ab141d03a64068307055203a4a9f89ff01fa265a074ca5717922704074480d901a06543df834b02be06dc3bf9169102a00ec250814329392056183834b032a057c0db877f22de00ec9a08a98901b0c1c40688150f821daa40ac307197d203615483070f7e00ec4eb8a5713fe050c189834506be18147a782cf20411f060ed8734860f0cd418340e9a53206940744479a1fa11e498843078f7e00ec34184a1060d1efe05a808a8f3f470c4fd40b59d1e02d23c6ca1d06591a2e01a868a88cb13d4232478b889e39423bac6ff0f1904962d181248bc715942f14773901a00ea38cce59007509f6382827c8a7f00a429f46e78e0e356a36ac11717191176282845c8d5b00ac55044e78ad62852058c4e701611996404803a802b1b1400a45ed8c6a18c431c80f50ac1)) (q (ReplayFast.packedGroup 6 0x197c9c04031806204349ae80c48f4b00c4aaa83888bc70f5c30190390bc640fa3c6c23b10321d446f380811cbe40fc0298f3522ae3f9a1c3c3b31d6604243b9903d0b0a07ec018838707be03143ac908b071215cc8208789200a17bc7d282730c3e172449f86a88f130a147f382890b42426c79a47738062099c2f0908d01891d7e08c809683e73f140f984e7044240e45b78fe68e973c2401880950a423f14777874b0f1e1d7485a8f350ebe4f8c81b475f821a03123a5c1f309ce088481c8fe70af2460a19fd03d0ade099c01880950a4211043b98f35216a1d7c3a59529207e18dc6a3833e8ee700f43abc059012d1c660918f80887f166c92c4401a06e009408480950a42099c2b780c50eb21d7c845874b29c254a481c903f0cc210fc20084299e6a0a3c6aa8fe6884f08ec14590050bde0f0c2b48de7102e206c3c4875309ce501c7e28f3504e642fa04ac09516850fb62c1930c87ab0f141e090392b9240ca157c289039f3cd40898f8082c309cc3bd40c1852e40fa04ac161012a4d5c060811320e23cd4a9281ce818302540b0935703ca0ecc1ea843d206e192c07f8f0907da045c79a842916522c2c04f87e3055e1d5c06043ed812a0f5421e83ed024e1dec057919487db3c247598025012a05841d983d5087a40dc32580ff048e10a406287570fc5058604a81611d6611cc04a83d5087a49740b08eb3256a40cc81b8b37077e40e41f68b1d1b263bba1f6c09507aa10f492e81611d664ad481990371e122cdc1df903911ba236c018864b01fe091c062875f0fca109c1f68719200a09fc145865d207d1c6612187190cba40fc14b82911e6a1c9e06a8fe68e330a0c3358c230afe158432485db0d7e1b5634986e688f340cc1e08b3682c302541ea843d02c111ce08e8f8087ff195c5a243fd82423e021eacb45054e2c2a15bcb4505562ca20e7cb3f01c62be20b0c0952af62cdc531807d1615025604a8b42815b1b5414a902a812b278c05680d11e12073c1d88103206e3e0479a853100b2058421b8431012a470c23c409581a2025401e8eef163905861ff870b07460adc5a240ad93c6073c1d89037015a10dc21881611e123274ac78f3529ba075e57c80db167d05861d89037015a10c40e780b902063cd402c80f7200a09fc32f836a815b0ec481b8473039e02b4784958f1f02078c38c40ad876240dc1ea81031e6a0ff40e780591f0214c405c8e251c5202b427c86ff0e4e075ca31824102c209fa393c1031e6a01647c0872701291c461d28f08839f3acc3888f09039e1dcc21b87128ef7085480247739d661c44784877313c511ce7c0853108e5073e38981cf08621dec79a8e251c520a241498f81200a40ac2988ad48ef7073c38984311555073e38983d5039e1dce0828f811e6a02940668727a71e077438cc2a9055a2cba389d0370762278a388ceb3074b04244f141cf93d219941d284010e22073a1d2d03f28520e92388c4011e6a0a3c1498fe72056169c1ad90ce80f3277452d8079161111cea438479078e1914239903f169e18bc5b34101813e040405e46f9a12640ca353c4011a5d061e06680a9030d1a6ea8c90388ccb0ab415589e08c5b12e464244738c8a40fc31384728c57321c64d46298c4e18a46614615939a2abc03d8a888c1b183453c807b14e5183603b893881bb037406c80e3144903764fa80dd17250ec60868107021e0ec22decb152b3e2c5a23cc5bd08f117964ee8a5b161a4c1458445bd81f23cd4291c0d901c6279223ccafb13b603e42de447396ce18a45aa4215850a0a24145821488871a0c04543ff8c3a0e6481e43d5883a110c81b43b19e6a0f5478443a58c4e27ba1cccb451692180458e436b851640fa136cf7f04da3d5a1a6c2291f450d2e2a395c086930d5c67a961c868b2b343008ad0866b31743008c608667005405d8a22860f00545c842ffa486334217bccb714910bc680f942b20550a761aa93ca84a30a2479a41ef83de280c03e8a2083df01e403b8bce839341e43c64197802a318205ace4d182d023600a8c5a80af0054631403b9562005602b808d242e023401d8363016a015c0b681b303d600540cb833302e60aa450b408d83de00540e4808d0cca1ffc40187a722d20a741788333068a0aac1288b8885e311e4046429d85e202360f7808c839307bc00a805700760c4c0e4834522560ccc34d8b8e839307bc1b18361016a015c0b681eb002a2e1c0e483331ef9094637c8057007612bc18986b502ba49f48a482fb011604f4161850d0d4e1aac8518b5921ee0e041cc800d04a107be14e81a30cca07bc178880322d21ffc3d3803b0d6a0bda178c01500ae1fd48bf429d853a0054af0429d83460a7417842f78dfe005401d8057062605745d7834501160bec5fd82c326ea0cba178c03b016a1ad40f7801500ae0c4c621834d2a760aac0ae8349185a022c37f8bfb26ea1fbc16182fb22de0e9215dc6b502ba1faa0e4c34b069a2ef200ac01503920bc41a2805702ba00ec35a82f7062602d415d808b2b4a49f43b482ab0f4e20ac5db42bb9a5a0bdc37c805702da02d401d8363089a14348ec86150c1a0aac68789a5134646cc15d81eb02e62eda15dc2bb26f90bde37c80571b6a468c33f939901150bc600a81c900761ad41a2805702ba00ec18980b505ee3a3c045927d0ed20aac1788cd285ef) (ReplayFast.packedGroup 6 0x3c2412381090581025681e802f002a174c332805b17960254759818528a60a0c13f803d051e3cd402c80af0132025c0d288bb124246ea0c2c54105d902562e9805b0cca192c148903f0cc240dc08782c10f2e2f3484588050d5a1be47e2405b9c5238941108229044e3f14759901f063600f436f86d90132016c746407fa07a061481c866f0cce08ac03f83bd06d63c241338bcb012a09fa1dec22b207a3f141308bcb012a09ea03fc185207208ac81e85650b2a19bc3258eb30d2a01fc07f949b212640cca8c864c80ff192c0c290390cde165411586951d66014c208903d0aca388c713802f002a1b547848109004a099c5068a09115a0b0428084a7077a1e5c29287510ffe108403f46d580860a3c79a867d26051a56759903d0aca00bc00a8fc504c200a429f8bcb104e1e4414181050fee3cd42e089a12a31061681e802f002a061434a8eb30daa0a3c79a80cf207a19942cd8f4120661c4401e8bcb005e5114389831706f20dc42cb80a104fd1c4e00a8bd08e232f2c7e2828311620ecc2a046d5a07a19945e5866b07ae0a3c79a80bd0a8200f414146958cca2f2c3258053052240fc3309037021e0b043cb8bcd100a3f1414581191e1219f6138804e8ccb091c13382611e1213ac7e24185844208a41138fc51d66407c16c803d0afe0b6c7a59041030a308c7a085db07b340cc1ec845908d2022a0c2ce291c4a0f5c2ed8719030a05f4663464d805622b2112c053044918365eb8015162517966f28dfe8bc7178c81783c51d59178e1df83c11d6115c610c82170a86001c108456b842e08640088d5089cf0484271853488f317d4989447389622992213d443140e192220fc213162d100606c860c8307060c0bd849882c319940b043ff83f6459c1ca913d059a19f21fec011001202621eac5e515e90ec61d882a3054a28a21d8ca0b05522f5a1d2c2ad14050e1e2bf8836867f18e407a86350c6246cc22387a2855f0abc79882851e5d0abe1448bfc8517166c2bf85da84a312242778732844b009404041f3800634a20e7c04b079e49720c3c10f104d05864f482a9165d04661d9908b0ea217840859033079e40da080cd4d1e69033e08b8f80818b09c486840bd80b21d7a056c3d7067d02860e3899e812b180c176404f850a4012017c0a1020200bc2c2803d04220584017c0a102023f1404a9037030e3c24777802f015a40cc7d8908720720ecc32c84e704664f0c3c78791207e1d743fb90b5044a013a056cfc5005e0ec405080c50eb22f340f940959f8a028408080950a42033c7848eef005e02b41d983d7207215ac08c40ad9f8a02540508101019e3c240178eef210e40cc0f9874b0f1e197c3ae903f216a3cd41459005015a3e02050ceb30202073c12880a1206e02f415783df0702012c25983e3075205841ea8b1d0bde0c8a0b0c16102010abe75982511e12028408083a5024e0abc1c394d506450e1e0509037055e3acc0e782511e1202f41c38c1f20650abe75981cf04a23c240509037017a04042c281fb048e09cc1c3900520660e04025828b207e19742cd94010d2a419205ed09308f1028675982511e12073c08080a1076602f481c823b07fa10ec7d28323055d0ff675981cf04a23c2408480a1017a40e411d83b3020216141fe89df0f8a0c8c81f85ef084e187c8198e8f00950ff608080950a42091c13987bd200a1e2479a40bd8202198c7d285e281433acc1288f090212009408081cf0b0a424c81983fd207254642b4878d0eb202843e28427207d02861238273017a028480243fd8202198c7d2900505161bac81f43d58b0a07ec3bc861e84a3073c4da9005020209dc02192b104a1073e7598fc504622c2a0c3c10118821dea081cb37083e2d12080c1871e1240f404a8267020240dc1ff88db11ba2c74335866f184609fc14185f50afe15840e78fb1206615bc01881030826176c59f85910da9073e0c3903d020240dc1ff866b039e3acc09381b11fce08a45854101839e040438c8eb2867f198421f41018822073c07f81871e1240f41338101067e0ecc3b99033079e40e411d82af855e1ef479a433f830e3c2481e84010df104067848025207a099c7e2823124b61e3c3ae81011e6a0abe08d8f80839f1c4c0e78eb3030e3c2481e80950a420abc14194092066040c19f8448855f061c784903d04ce2c720e7c711030f073c23981cf193a3cd401c8186839f073c4da8043200a0abc3f580cc839f3acc81e8fc5005208c413088050f1e1f3c3a9857107fa0f541d98e5f039d15c6759903d1f8a098411888050f221fdc3c787530f9e00a404a852101a209ec05480cd008a40cc35690370ae240fc32690390caa54641128e5f1fce33fc79a464d8cc23b042248f350766397a2b8ceb304c208c440287910fee15c414882971fce3cd406a90392a321932067c039023e1f9486480cf200a1fae05282508fcb148408f8275200a0a2c81f865f270209423f1c5e90cd91f1632f931c86d700e408f948f200a094402180a5022a033c1389005050a3f9c67f836a87ab40f481b83d50d5a397c8198f352b923e0481c866f022628ca326c64d1b9d1ef6012810125c6397a3c4c7bd06d5178e3c4900482070ecc2b785e104ce1dcc3e780310f4a040c412903701423cd42f190048233139c119878f0f221d743fb90b51bce3cd481f81190f7b))) (q (q (ReplayFast.packedGroup 6 0x53fa1e7c3cf277e551c3a343cfa77e0f3c56984a70d6614043a543cfa77e1be439385010ea2189c34f85ff1c5616bc59185fd20a621a4827865b08920f3c41692e92096453404584570a491d4628081f713a91d2e313835327fe456a399c9d5108e272237cc6f90e662bac66f89b7137624941ac90b919b51cce37c8733095249049df8a51054a303a399d3bf13a61c661528a948df31ccc9df86f9055a1f6438c4733a77e1ccc3a3c2a7055a2842399cda5054e0ab44e44727855a27620b4cd4d042e05a49544719a236295a37cc5010df11c462548c248df3275c0fb8af28dcb0c6437246df8c8a2bb454a8ad70c5e3fa236cc49d0952299a36ac46718d91b262e992268d5b49f463c46958896050c22e87f1076e05c2348c30b1fc11a2e5818143150919f6472801512c919ce582801517391996315808a8ca30324328441b8836315a32bc2190e61194621d8d428c9f320400a8b6c8c9b0054aa38ab88c5712749204603802a2be22f1c49d17ed09f610081ff04f9178618594048b7f0a8455a45b1855227b22d3d4ab10061f5425394ba8b3b104c2ce80d7099e4ada2cac1a30e0a0d7c2ca4597802a091c4bb8a228b2b3f1c1af82472a0a0a1a1c5c4b30715162e76d8f908afb12cc4184565aa72079a1b5c36b29290d0662a8a2d06822ae2289d539168d0a8e1518b0a87cb0f94531407b8a2601e403d8a608a830c2ca354537861601f4a56939b02ed144e0b6807700f1117e00a8c5e88533d14ae38f9487cb3e845a443d9802a2d1a1e9c015166d036e06d83a10956145c0af86b527ba21421decb69002a31fa1d6cb53002a31a21cdc94f18f50e463b58b9a868331fc634834117350e1e2d88c2086d7120c87943418742105c28984af02b6036c982839110a21b249ee42f18a06022a176c4b12b590b06251814302e10abe4ad8295802a2372142c957002a236a114c9f5002a276a10fc54507c9040651a93ba81831ad492f4095802a2d1202dc50308bd014e083810d1cc90146186856c805f1034205848109c214da014c0011d6600bc00a802900a23f9c0d8903f00a640e411d865117ad014e014872700a3000401780151d6608a45e8402980023acc0178015068210a481c823b17ae194402d40019d66000404a8029047608dc81c865d207e0a54178402980a6040404a80531d66030408280510c9600bc00a80010cbe197481b9039078a00a43a9879b05820a24123821f200902560298d4d0129042e0ec81df16f62a540ad84a9254d025679a80c11e6a014c00085e90b4e0a4c157864080a73f9c04a8fe71d66042c17690390452192c029802f002a000432f9037021e0f141478f35070e0b041428797200a1d44620836a85db000432e809482173f9c04a8fe705da3acc1148053005e0054000810b20720e1c1cd9037021e19641e282c11b4600a21cdc28d055e55aa1c3c247146a051c17a8322821700042bc85d7164500a6000810b01023c2401482f51f890dae0858f08855f0d6c81541ab8bc606aa14bc5430a9a187a148c5ef04e616143f3425f8902124c90d4225991232b210ac51d1ad506ae81a8eaf078640b20c3cc830c55017e02f83da830b12d434886e082330e0c1c28906814317bc05040cf80224b2a062c5790bde07fc2e391670ac244f437340bd9b66097c69440a18dfe1d1a04bced31e021164783407f880e37141d69376800300046b0903f052e040202dcd61207d013e1238244804f04749bc4001805e005481e8fe7009e000481c865504562f5c013805b007a01fc5e5809704fe02841478f350c0602f481f83b3073502861158f09207a195481b810d051e282c0678f34812f40e41158bcb009e00bc00a903d0caa2f5c013867d00b501fe7f3804f000240e4013822b005e005481e865517ae016c01e82472ac6099c1088c3f1e11016e115903d1f8a09845e58283051a0a3c8158f3506b2267a013c22b207a1954497802f002a2f5c49685650b2a3acc02d807f17960a4481f80271e1209fc08480250bea0a3c4568f35078a546481b858b2ad646cc87940278456009a03fd03d048e558c1338f09187e123a02dceb3207a159432a802f002a3f1434a82610052061c81b40019fce013c81e802f002a199402d8bcb012e0004759807f018a2f5c18c80a104fe165c17640a1802a2f5c18c837106f22f2c13880a1055d031632b864f206e02b481f407f80023acc81e8665009e016c5e58fc5050619940c283b307a622c48194001809e00bc02d903d00fe000481b8291207e10fc1d983cf206603147848109044a1d542f040c58cca016c013c67d17950006029805b0cca005432b810f18060a44160903f0f2e10fc3a881190766020400080270356443a03fd03d0cca016c5e58fc504f601fc40283b30f1e1f3c148903f0b3642742be90330d5a40dc35382ec812f40f402d80971d66516c81b865717d5025e2ee83b3207a199402d8bcb00fe0e1c04ac291207d01fe029903d1f8a09ec01488050f1e1d4c14880811cbe40fc0878f350b361a9c81b405b844208a41138fc51d66407c16d82d9059a41047a590190ce601fc362805b07660f4c345903280ff3d2c82085dd07a60f62027d03d0c9601fc3628095207219bc33385950aca08ac14785bf1e6a1fdc3ce80970c06013a04bc22b0b2a00bc00a8eb30d2a085480280c5146a) (ReplayFast.packedGroup 6 0x52e5e8830d189e2f4462b86b52121024604892330982058c0e981a1029e052c0cc41b58832315a0ccc19903690a4e1009214851b32a414141b5804642ec68041998a3e35341e585aa830b53247a241378d7a49ba074ce47007501f628081f680c32b3420c8ac6809310ec2e98185186219ba01dc061000a00ec887880322d201f4024954501d234b41af81a30dfe341c28f8ee717f604dc23286c10c7a4542024c06100fa00ec887880322d2001402495431d1e03a60da808a809301f401d910f100645a43ff9125000a00540248e8f01161ab488d8198809301f401d910f0ffe449400280150092066488d8c5c80fb001429082932ad20ac403e81f101d101f61498005056254e403095690486181416482c30e0a068c1af8fc7002a09f401d910f100645a43ea87ff0f4e12a44bc831f02ba01f45ec856d0eb61ad414682fc80fb0574185817700da01f444a85af27b2482462942b18526001429088bf00c2203414942a1a48225ba0ccc0150541039600a895a80c3578403080050076039400a8c63095206646d2910f0ffe1e9c35b815d061e4f9400a89711249066692083bc80c3068c0308005002a0a4c34f86ff00921c6c683860915620664150cc71214e2f720ccd10f0ffe1e9c00a86b7033252b45e9419982ba443c40191691002170c3ff84a90a2200540a181990d2a214c1818921179e522c8944293802a001401d8c63002a369463041b5802a49f462f40d1a65642ac371406180c2001401d80d101cb443c4019169002a3a3c045814310a649f45ec40d180c2551401d8005002a443c3ff87a701ca00ec88787ff224a0184aa28005002a034401d910f100645a43ff912500c255140248005002a0574185919f19e5039663e94ad17ad034688d8bdc8077001401d406181ca0054002806118f60d7c3268c8080c3001403084a901ca005460b949f1002440c068835f036903960028015182e03941508c7a81cb001400a80e5182d06d663e82b317b903962908337002a40ac0148f810562045c1498f3481a30054334829b17ad018600a80050b7e305a002c061000a06d4068951f006e550c6da867f0d56022c0728a9b054a2762072c99b274e32f2068c1b500c20014072851f0a42068c1ac80d1277e0eec60a8705067e43cc3e4864708db122428743bb86b24efc1b883030a420a941ac90b914ae294c302833f0d6a057410982c30116467c9cd82fc81a32bcc54c822501a10e7618c9592836b001403081b50c2636d41ac8e93191d06d69df80e50a020d6485c81b50952196c9fd87ff0f4e11dc38885f6836b2a64068c2a513ad00160728061000a03446168bcb2a3e00dc5568a1f0952443c8b592bc81a3001437880e500c214840d183592bc232fc01b86f30dfe3a3c0688c3706560cb4045846d05a20b3c166871b0f4200241ce81b50df20eea002c0e5002a179c61683591d1e00141ba45e78de201842f3803703460d6437f80d106560b3477746f984ba116477445e78de20c6418180e50a020d640b487270e521acc9fd87ff10061e9c8b485e708ee05749f2934f0df1179e28093fb100645a43ea84a903b21c248bb85e701151ca614d8c108e4f2a6438cc21306a63fb237cc9371249196e5298c25182117de49b8935124911dea568a0e85e70c34179435d86ba0dc2236c8630001039623684a900c2148432d94ab1002200c2e187d522d2472404586f901ca4efc19f80ef17e10cfe1ac93df0e0a1814ab4868721e6191c16882cf09060cfc23486110afa3a9a072c8010b864724045880322d21f54af080e501de2f2c14f8a1081cb0d640b493df03460764076959122ee4eec0b3848501ca05542fb82d108ee2fc2384c6b30e4a0d640b493df03460764076959122ee4eec0b38303090a056407281550da64dbc0bb85f70b5e19fc03682cd0ffa453c2348bcb27a201143d08f608cb701841ac90b927be1be438493bf197a1c1430295690d0e1f2432382cd05a2196a384d5e118260a6c62646f99b4a11b61ac93df00c211b411287050c0a55a434387c90c8e0b3416895050cb718e419f80f70c22326414145f3a1c62a8a236cad30f6211b223bc38b08d2424c0228ed888db0d6485c8ace88932bc41ac8a970d6e0d4c394885b054a45bc4ea81d92b2245dc181815910510f3e106815505d108961ae81d906e903be664908481930cdc000406181de018438c910f100645a49a78bea80c303bc11281a30c0a0b0c382835d27be43d47e38449019201840ae8a4d1416443c35a830f04262ffc3ff40c986ba274c45c81d92b22311c0648a9481df0ab411280ef08920184887880322d21f541ae8501079e28f49ef95690c0a090c12082c7241649f461493b7270621dc045813d0cfe2814226857d071612cc8d985f281930b3416780c91db11126af0822481df089423b83cf0a02112411280618c0a0b1cab4824306ba4f7c07781d92b2219dc236918b27760b3407a864300c2150c0638617050511de11283cf0a020d7408081d90891040623681012ad10f3e1ae9598844b14841e740c1861e03020c3c187044911ce2848472839f073c849412f8e1204ba0c2c6b903090dfe1bf8476888f17d4223452595de482c54c4457abf62aa2224c9d5241627221e7c6f9079e112441d910f100645a4747808b24fa32d2224c3cf15da0d4c1ac8a9502d2)) (q (ReplayFast.packedGroup 6 0x5343fe82d905b60b348e6914f09361f82171c4b306ea4bd4a14820b09261b0417142d78a0221ec54d8af124162bb2105c4b30632175c2a1820b05ae0b3c8e642e3a4d60f8c3218d2f024217a413f42d78bae43142be42b1a7724f12150c4a902b61dc49e24061832a01841b8834306b645cc43d88d515e107e61a89172829b0654280814d240e4f120aac2790506090c30b414d952e2a2c54a84a7237901861b8834300561a9414990f503f20b941718155029a435437190e506f2124c35e8d550afe074c108907922ce1764121832f2162022403580d701ce06548b980610c7d07e61a190f500560b0c86a86b103f109f618587aa83f306548b9887b23362a6c3bf821302be0c020e9c98502360f2a0dcc6991cc5058e1698ca08123490c61740838952056caad4055894a12a453c402b80aa00ac03e955300762eb2015c08b093a140401585270ffe03ec312807d0122140401d802b0106022c24e852710061f5407f852102c60c0c18b936f03d219fc6da95f882c701f4048850101061acc045849d0a4e200c3ea87ff224a058c6da861306e219fc1a186cd1ade1cb20b1c02b00760a7c5c1408381161274280802b0a4e1ffc07d807d010600ecaa9816300de2f1a0b1c08b093a140401585270ffe03ec312808300762ea20a5c7ff01f6052a041c07d007614840418090829703640dc40838d1e020a009c01303f104c6a7895790e35024602a807d2aa600ac01d850101222e9a03ec08b093a00ac03e803b0a0204c45d5407d80fa0c5c34380550116127401d85010a4e200c3ea814b24822f1c34192491701052e045849d005600ec85c8343275e0a945c04131a71a149a048c1f7175901f602a807c8103115c553407d811600ac290803b01fe07a4040807d0e721404045849d0076149c40085c3012247243328bc68103022c290803b005603fc0f490f5063204c41b9402b81164f0404081630056052a0d0c7ab153106663d58a968297015401b808b093a14040cc868721e60c0c18b86b100fa149c2f9814a833300dc045803b0332068418b81df06de0d0c0e98bc900761a0c24e8b81272249220e9c03b25722eaa0d0c1990116127401d807d0d060fdc048419980762f1c3328bc482c7022c9e0802b02c600ec4fd89fd23ae27c20b2c35111f9058e015816501164f04a86808b0076058c5df8bc31502554c9b98bc082c7022c01d85010296058c03e955302e3482c5c041638076140434183f702c5052e01d814a82cb05949c5808a82cb00ac045803b174e2ea45b9849d108d058e9058a7280fb00ec03e414b96fa429c5414131868604c209bd1290ba62582098d513007604c4543814310a62e02098c49d0a02149c3ff87a7007604c454294ad16fd04c624e85010a4e1ffc892929a81ef4e74528402b811600ac9e08081807627da015c08b278200aa02ad3c1011500ae45d90f5011600ec53d8bad221e20042e1845d100645a40a1849d02ba05c4015885307ee15cc3ff844b0a221adc34a87f100aa54040404091a4822a1a041c03703d2216203ec68b150a2f14039c30f00e500ee01d81650262119c041807d0c72225a03ec0e902ca00ec23380830a42505c67d95690c0a0054280807d0296024409b80f68123147c01d816508ce020ca0b80e904fa148467d816306be02440d29569015e03d430282c90346054c1c5857d00460eac36081c912ed05960b2813100ae063e13e872a82cb022c074807d1012200c3ea84a7002a318400a8683034104c600a80e90262317209bc2d705a20592098c2ad012101f6074807d08bd024601d8057282e063a03ec07d01d20054a9c8c6280af015c03ec03b00fa119c392808381d200544ab813680fb022c82e88030faa1ffc89287a7093a066401d83bb01d200544aa895900fa31745e886c918be1acc0d0835304260c3490486810d0a4b0c09885b30dee020a03ec07d0332068c392803b02c603a400a80910402154c0ff855910fa257c0e98883246647044ae864905ba18bc18d87ef12d658344b7419983320a84233803a85431c9400a80e907a212941504199802a03a40cc82b10a02178c29388030faa0f441fa801518be4ccc5e843f58d1e00ea1e8c01501d2313a0ccc1990a0203a400a81f718b90f2e2a885570c82113a158c0e9002a178c39282a1854204da0ccc03b01d200540cc803b01d2140400a82b112ba254443e841321424a643ff80d707e90ac6392809185620242159c5af10a90ac601d8883031f03a40a74091807604dc0c780e9002a03d4158809114562894359870b0d1a0d4c31785bb0e590ac60748501002a0ac43598c4f25ca315a158cc672b46314a0c7c1370e1603a401d8015031e21fc34691e5198a28a209bc0e92b6603a400a8c61026e1ec4074845e8333220c511413785620acc09b805781d2015a09bc03b0636130c07481630a3e140400a83bb089a054c3e186a5222a55d40cc81372b0215f435886b905d60e0460f84e109c6139461883d122ce16440e48243068617ec311872d10be453420d8528877703a400a866518c10ace158803b01d20df428080150566127456442b38562005407485010a4e1ffc89282b3055a31f2159d24122360e6a158c015007603a40c7837d146e28b43158a2e831f0c6c26180ed031d06869248bd08333054c18d86a5250a44520a7c0151445) (q (ReplayFast.packedGroup 6 0x11a2236c219042e281c64c944b05d10f360aa90db06b6146429e85392bee137c07c85ab1e4a197c13d82430642192450382e882ab436c045835b08da0f342378219042e150c64c815488df436c2378f25271e0a341cb944108510f363f98ddb0d5e50041e6446fa1b618b441180f91e4911b693090c7079b513c1744179862e03bc86d835b0a32131c7729319129a12e49bc84df0a7a09e414183cd064250f4a23944105d21b0c0bc849888d316f458c4461a3664bd2033c219042e08742d4902900ce41fa22bca0113fe1fa44fe444993a6293c2328a50844b0a941538a4682fb08943fe846102fa3a34049441f846208ec7e643f793b228dc1e7c3532b3d0dbe15289fc82cf0d44655410b8796271a077c319021603bc1b78e4702ce301c66a8ae50d6a52b41a9815d0f5a45bc3b7885b23d6292433b89aa82cf0dbc077810b083e0fdc1ac93df0606057435b844906ee24ac8ef835301164a7442d87d522de418417d867f0586473422b8a0903b20f3c0b34457a2d24c54ad684b317c111261b7810b01de119420fc35902d2391c38c8a92821703bc0858cb287ef0dbc077810b1c8e29a45b08b5f08ca2c42077c31901dd0cf615389e881df0dbc01d83591c8e0c0c123836301de05a41fb88ed16d22c5c20f8a6f11e21ad42538353295a3f8c3d3916f067a20f442d87b520c21b4c96185670b661bdc37a874087ef0dbc08580ef1b4a1bbc72387b1089103be1b7803b02162c6401d8e4714e212a45b58b6d01de52aa1e8c6b30dde1a0c3878aa286df042c18b836f07a20c0418c845687a30dbc085830316222bf45af83cb16c10dbe18c83d1062e042c1fb83d1062e042c181836f040a11a45428bc5122e246c4924469986a0a82102c20517910dbe1e88317021601841b78da50f622a0a1e8c319062e042c1e88a5b16322c549788af487a3042c18b83d1067d1196a56835314324a6a22fc20b162108160ca87ab249a11bc10244578606115c5de8bb914fe0fd45dd44578836490c66a93712681106e0ca950f19ad0fde1fb8b7d170229cc47b88fb12490fde0308c1525562a621b7cbc7150e129c1b743d187a22c045828a5907eb52b41a9916f10b64a721e8c4ff07a2552c1f1ccf114d90f465388b6b278a479c9a0433f96d22db419f8b0287971bbc88986b710b645bca6243bb9632296c6788af48757490c5dc438b895e3092105c20b16b90cfe9788a6e860330245bc8b112486301a143cd39163108966928bda84172bf45af830116c245bc42d947283472c149208b02830b129c29394ab099a132c14e8b6c82170d6c38290f5021600440c281a30c0a0ddc9df8fc705a20b3c1668225067e082c143422586b64bd40c281a30e0a1f2424487370a3a143a0c2c35b25ea1b0424984830e0a1cdc08590f50e0208941c5837503be0614105839307561ff46028b7d162a4ec454b43ab822e047409182791a5e10242708adc87270b6416d82cd239a453a1c5c31703d21ce2112c35b25ea1ac408590f506060c5c0c2822506e601f47b38bb886ef301401d8b1486e70a9c5b14225980a00ac58a4011803a0044004801905c5042e1ad87050a3a042c11281a30e6e4bd423687c885fb084c17e43459eb608ce11982311d010c069a08afc844b042c1ad8303062e061411292f50d620a9c1808bb71ece2d6a180c08b00562d949b98a6a844b022c38b802b14b64dcc58b410b86b6042c30282d1059e0b3411292f5090611a419f956904820562143c7fd098e12cc0ac846882170c5c0c2810b06060a1c35a8301068a05745db8aff13f62deca16910e868b1ad4180834516f251344fc428783d2237a085c35b0606061439c92f50d62042c18084af050e2edc57f8b7b06df443c077c0ef10050a1e1a282a716f1042e1ad87050e020a1c1a88fed051e084c4ca810b16250a1e1ad92f50d821c1439b820b06a23fb48238659050e0a3c82286a71e7103be3ea916901dd0d161a28af5160613fc90543458a02482c5b9430194fe2964540940d14e5082e87a835b04161772172ca6f15ca2bac280852485af29643fd8a6e8543533c57741f996d62c045368cf116b907362da8af082c7073456e415982b20e4c022815482b30334146858302a9054e6eb898480c300ac030831706fa1a1c0a9819511aa06548b28a55054a304a0a9c3170056054c0ca850103be466454e837702b20d0c67b934901f61ffca55949f094a325a0a6c153096e1a94175816305c90326030831706f2077ca60802b06fa14040648c0b16ee2832064c2a7054a2932030c195029a0184181831901920d6c97a86b1298206620c2c35b0e0a0ce438092f528524f7c2698375092e124c36086bf0bda07a4618820f0506044c08e889c8193065443d8a9b2a1e2bc2030c14d00c21a1c0ca887b1186466c46380fb0ffe52ac947949f15e21044252813715890186290803b00c207a40a688df019105360ca81f88193140443d89d916ee2bb2040c1851f0101860ca8061063202041a1835b22e60b5a040c06106320c0c28080c900da0a840a68081066e18741a2903c829b0c64280830300da0a8416b819500560c040a692f50d621eaa180c70509a612cc044808f04160b8c1c280f511c24aea171d3df2875032603083190a02148417193b101920202171c19500c20c6401593b105ae1c1417187010bba) (ReplayFast.packedGroup 6 0x9d40c984f100ce3464085902b1e9e06a4786406786ea022c0338d611a4a35546a6821d0b56103c25c8533083a413411d8eba80cf142c9fc80ef0972521c1d492eb0c8a516c2d686b100ce1efc03580c3243a2b3a061d31102860af436f406b947a128498881430dbe1ccc4ec406786e6043c03384a10d9e057486591ea800b0c6418b80110dfe554c181806b000a1aac16893bd01c2037a002c06b062e004437f9553060600141ac8b0b23460382002c0111b6a004403583172aa6091c086955322be13ec061800517d1043618b870b06060d8c0f48d1916163e147be80e1067614343da8bcd216e3d6416c915880d701ac16d810d02830db48348d252931043603582d100220c5c37f832b27a60dd2035c319062e00cc00886ff1b6a457c61c871b2346137c0358d611a4a355410b8d4d0b56001c222940b098901ae008810d0e360db403582cd20d10436008810d062e36d40a0800504490506152833c821b0c5c0f4837482172bd458a8a5b1632495c58940ef82ee08c41a640e1811600ac5bc8a930fa24d8a06fcb15050e2c42061c9dd16322c4c0fb8b1080d711ac13990688023004407781dd276900be4238448802303bc00881e50e7200bc18c959500d6022c1818d1902da0432035d59501160c0c68c8317021500be18c80ef00225654045802f0946079439c844b060601ac0a180c301c2145406f815d0d6e52b43d487ad22de170c3b7876110b611740ba839f076e446c0368ba1178210e432884b90e8903860b28bc88187119406140df86ae4d8a061d3a9128e2f1a035cb492b2a022c03583cb07ea2c02035cb6b160a4d043d3883d1e9900be18c80ef0022079439c959501160c0c017831702b100be077801103ca1ce4061819500d60c5c5798aef02be0d449a086b70f5a45bc3c1885b037a035c0718ad9086656ac017406b81de00440f2873901860654aca808b06060c5c06f86b700d6066206fc1950a2e112c57888c511821ad434184a106a253140af87a90f5a1e9c3d7847b0b861e0c41e91cb037a1b440a881450282038c07080df0b661d22061c3192b2a022c18183e501862c141e78b008187030c1e58b6a81872d2c035c3572b3d004618c801080cf0a944e2401181de019c0f1836d0606004403580c31a32043404584b10a124974465839310ba10c40fa809b07da05540b38eb502123c320b3ca0d142248fc4f8415581f2059a086c4690216050c9b18b7d236e2dfa061c06b01de019c0f1836d0a32030c045844d0962142492e83930b5621740fa809b0cc61ff2061c06b002203bc03381e306da0c0c22a80c302aa0b6416d82cd0096473442e809b021a01dc0bccec31d72116473d4155818603bc033801100d611540f1830302aa043403b8177043235846aa82170b5219b40a480070a6605f20bbce9104423a6a086c10d2752058e50089ff07ea27f2061c30301de019c0f1801108aa0a940614159950e0d4c0bc415583c60db42638ee528c64de421b84b902aa41c413c82830cda090c7638ca682ab4f7c42e88810b92173c27291cd05920722061c9d707ee2752035c01101de019c0f183030186022c0358d1908d2042c0a19363103e2df2085ca971536567c54c406b80ce03bc0f180c30116004418182a5021601ac08640c386da03bc28c84b10a12232c1c9815903ea069c231406b8286128c061845713f50046077806703c60db49ef83030e0a4bd439b87010022134c35886c10d7e0554035833929621e8c3188c3101f2083c14181f501721ddc9bc808b02c6059c6738b7d128e2dfa0b3ca7329ae50e20b1ce850ffa4f64aeb816302ce050c03b8e77044239e20b3ca7b032a06840cc86830b3d058e4e78ce713fe10544fe406b82aa019c1b692f50d821ac4241870500221cdc07781e306060f340358a8d02ce022c2848163290a11ca0b3cbed23be2fba035d2f509061c1439b86c1079a1afc249849709a6004438093df06ca4714215809b0bba01ac3fe82cd041a1e1c15282a711190556033836d25ea1afc36086b10926120c07781e30e0a134c00887010e6e4f7c1818155067252c43d186311862083c0fa8283051a022c3bb9379008a059c1ea843707b9059e3fe93d92bae0ba4161816714c60574251807702ee1da43d382fc82cf27ac4ed89ed0d06059a0aac10f02aa0ab4589415580ce0db407781e30e0a1cdc97a86c1079a1c040aa815d021e1afc358849309060044181837323d61d3442483650a62521c04d85dd071e1ff4532808a879b34bc32183270bd2328a1c7cb3b0da20af45b24365a7be14d447f84e109ca47349e881c9059a34bc204946306ca1ff20aaca5b054e29aa087c33d13b9019e18c80668217276408589d680cf03bc1ba90db0116019c16c82db021e4c640aa4179950e2a14acf8a82821f436c045810f02ab1d9c214410f86b61464316894d097203e432284df0b563c92086c9ed13d60fd44f74067862e03bc1ba90db01160d0c1818179021a019c814904301e64154087828313c613343fe8fef1e49043e0799055071d043686d808b06b60d0c28c815526320f3423e848108da11bca4c847706420ba4aeb84cd021a14b42188ad4821b19bc13a8577021a043c73344cd93924d8c4f8447784f209ec05c8c9928b23c9432f853b09c2102423b858f16ea3c9a23bc9c919ce27c2237c3432932))))) (q (q (q (ReplayFast.packedGroup 6 0x27644e285b513a500be0178087022a07540168fa11749021e017802d1f4232bc08a80f7032a067c0ea802f005a3e840be815f036e1e1443080870a1a534c65686b5020d021e08a80f7032a067c0ea802f005a3e840be815f036e1dfc35a808b0896145c25087d3073e14143ea877d0b861c2c002824706c6052c3258613010e0dc4a698db509be19fc22d81510d9a0ed42d785930ad217043338817024a1ecc0c1833b0001052e016811503aa3e840be8cad0d6a06540af81b70f0a2184083d27f196503de017802d1f422d0a017c02d005e119c015402f805e04540ea8af8805f04540ea802d1f42067c017802b0a1a534c07b81750686052c4808809196900be0cf811503aa00b47d0802f020e1bfc0fb936b0a1a562c045410783ea041a07bcce90a02074c07b8a4c841b00b4002887110de276c098869d0055082e4f7802b149507de5b38b5b186a2d8a083c15f16d62d7435b810703ed07d6212938d29f503de25380f683a7074c0fa8c35148107d652585b513cd074e52a85b513d5067eaa9802c832713645d14189800a25041b8418785422f12061c00502ca030a0bbc6b71835041e26592d281b3398471c84591b19030e0f48378811f1d6c3bf405d94da0d4c04793ae805f276c4f78c3513d500b60168bef005a045401781e303ba01740de80c280bb277452d8af502ba06f402e402f800a1bc40178115005a041c0de81e902ee0c02017c115005a041c0de800501b200bc074837718121bbc1a98169a586058e3ad885a81b300b408381bd0602064c68c80d903122df206cd24302be0364a848c12820f00b408a800513ba2c440de8b190dde1adc08381d514b633bcaa841078d6e1fe457a40c396e6490c5f8405da70a2c62017c1d501d22a4a016c11500ba07740f1802d000a00bc87a84bb06e20d0c0b480c310f2579c04d82190cae11cc045816300ee041c1138e9a82c723f44fb40c3854a0a9c224402f822a0174016800503ba078c3438169005e0a9406141079d56026c7729463086e3ccc0839022818714640b1830b1c1e4ea404584b10a1216ac42e84730e6100be0f181dd02d2030c1528a5314ae12bc01740c383c607740b482a502c6030c185951082d30a940c3405d800a04540cf81d5005a03a402e90f506b205a40e483590e31072657381c50d21067e0cf805d005a43d415282f71495067e08a802d00ba07a40bbc37d00550176016811500ba05dc00280e906b2075457181690bc105de0cf802d00ba03a408a81d502ee292466c838b15c9068e66c8cd10b72189c8129549204d05de0cf805d005a03a408a81d5000a0d640b481a308ca05da0d1c2f315cd06160c28ae0833f072402e4177854a292a0bac00506e101760de802d00ba088c35a830d1ece0a944fc405d805a06f402e836f054a0f9a02ec11503d200ac25b844d000a202425388030faa0172037c06f06a62f1a037c35502ed017618692091c2208ac0cf402d837a00b408a81dd03c6017403786b705ae11948a08b0280df29c4582821306160d44037877f22d245bc8fa92bc805b045401681e902cb0014378402d822a07540de8165054a276c4f689e713de4484016416582ca05d458041658416129c0d1835102c90726002835c837b001434341a782b61dfc8b482c083332b9c0308a868327283c26d8a10830f27644e3924313ad0616186821322360d4c42395a110b505f61a98351177905e635a830d05f905de66b806119c105d65b589eb101e2da20b3c1950289059622f81850ffe1e9c35a815f061a478a0acc8471781055657f884716090546924934524f1051635a954e828341b49bc4115800a0de2087c6b30d0652d494e410b977a01f458240e19526042c57140c388ca2952047c4a9095e2d72035c01b001a0334a29405d93da27bc23289c4802307941ba4005862e004400295530606023c02e94df277e030c035405d811e0c5c02e8011000a00dc37f95530e160c0c123836300661aac16882db277a01ac28581e50bbe48841ba922d0a761774322847d15aa09e408f811510220cec3da8bcd1f1e3d8c29f8e82811f0c6404740c383ca43ba047c05d0022001401b803305b6023c28581e50bbe48841ba922d0a76177423e8ad504f2047c070408f8022001418b805d05a21aac16d82dd0d2e19fc1818141277e022c01b86ff2aa60dd48e68c4b064e134c64781d30eda09d40478001018600ac08780ef1ac2353410e810d081e18a2087cccf0d6a3d9c5db410d9e4206a47a840c3818603bc2088d4d024d03861198e7d04763d72061c38d01862d845ad884716b9030ea8a8c010ffe43e4061405d862e0044070915f0a1a142c38d836d06b20014aa9830300d60174166827308d5017604590691a4a355410b805d20521fb41a2410b95c2211c57340e1a17200441ba871b22be4f4413991cd0a1a30e400280372aa6074c0f281df03b24f7c37f830309a60b24167906500d6022c0e981e501c2023e6928123022e023c2ee88a12966061a070c0ef1aaa085c00384e9083e05e2047c08f01120b8a061cb0116c610bc5b5407987762c42035c71701c20eea033c847176d001618c83170066004437f8303000a142c8af91a30d2e0b7416882db0116019c1b6894d098e52647418f4500f2050c5464067aa62284caa981530a16457c33f8dc10dfe312c193832b0eda) (ReplayFast.packedGroup 6 0x1e0c9aa813080cf0594002868700ba012407b815102d101760b2804901ee2bf402e80f7009200b445d8a6911c6239402a8b39095a057c5888537037a2d8202ec005005a0094343804901ee00dc22f404982ca00b40128037000a017485c88bb06860124033807d0d4a435414986e30d6217342e98ad100de2eac49d84110826264c2c88c9e80df2e845f1819504f9019e0168025006e012402e88f311de015459e88bb14de12a4581815b000a1a1c5b6853707750156012802d000a10ec09b4049800a0094016805d21720d0c45d8037009201f403086870d4a435437186b10ba62eb402a9192809300b402e88bb000a1a1c0248b0514b212a40c44049804a00b402e90b9000a1a1c27f8343117603dc0338cf1004a00b445d8005113622640c4849b094a1b64af3804914c1019e538815f278a1ffc07d81bb2a5e035c5aa88b30432178403c405d800a00b4012868700ba03dc01b811503be019c280818702c6129c0a593fb0ffe4e74187815d0f4e509a02ec0050d0e0544043805d0f6200b4012803700c203dc54184a900de4eba02ec08706a60172043c02d004a00dc002808700c22f1c54394ab02ba4edc18787ff1702210c33f87a7027a50bc0bc405d81ee4ae402e4087960a2dac0748a7080cf0594002802d004a1a1c01b833e804b00b400280c300ce0de40ec950b020e03dc04380e129be022c3df8cb30a2a2b2c5d281070286112c01680c3000a019c1b883430d8a1c2c07f824706c606549aa884107de03243be833b0216170c3da87b9004a117441a875d0ae61a2433887bb014602fa070d5530185019e06181652aa6041c07b808702a2019c6678ae319ae05dc5dc406780ce3a3c061406782a2059408380f7010e00140338bb7025e2b82033c0870186554c07b810702ca054404580e1071a019a070c6b515ce334c5de815b062a3022033c6b500ce306c070406780ce2de2083c0f71686021e0618165010e00aca6f815102e2554c0ba81070952443c3ff91250d95041e0838a8282eb14045e382b115e105c6043802b01861aac2868005250e04f40b8816502a230d40398a7a82e3030c0b29553010e481428081711785021e0c18175018605940a8818b29be021a0c5c15102ca05d457c808b09fa1b649ce4183805a0014ac98182830b30d457f418382ea1c9437e41758186554c5a540c3805a0014ac980c28217065498b9354818706140c1802d022a07940ef80c321ea05d40c180c3022a061487a810a830b060c016811503be0614568910f0ffe44940c5819322362f020c9c18b0306045401681df030a4aac568418b8306030c08a802d03be061487a8162830b06146d28183018643d40308bac830b060c016811503be018453d4183830600b408a81e51685060e0168115018643d40ef815882eb2eec6688cd902ee2b92085c02d03be07940b480330602042c22684b50b56119401681e503be00140e4416982d229fa085c08b021606548b2835102a905a69218ae682c72f241a88af324222f220accb4b15f233c4531415595ce23f4604410b821629fc098c46516f103260d393548187054406480c3037a00b4002815501165654098822306e212a41a18187275e48445e341558192030c0de845500fa03dc1114151aa1a00b2064c0f7000a06f41b883430192030a0a5cae515e64c3c54240c9805a543400280c905ca052c180921116fd052e18784af034648440ac8204819300b4a86814b02a20c0495c80c91701054625781512572490c0334151854e334c0648bc28297066495c81850601030e0de80c301ee00b4a8681f8818700b40028bb3018606f4016800516c22d7ca8683710dde29a41a18168818706f401680050a4254341b88079068600b4a8684a7000a0cfc0aa92b9018629c2098cae315de0324541412f832a023e1a8808f233503de0168005176503a61a880c3894e1d6c3bf8803294249e2043c3e3160100be35e8be4805b00b401791ff005e00b4a6f90f5010e0014074816500d6030c07b8b43025e188c5d2872f196504be309866b0cce174c220812f16e2375c0c540f7811600ac82e87ff286e2be2074c02f21ea00b4002869f0526030c016802f022a00140ea81530261021e016802f23fe0454043816d03d2278c01d8a38810f045404381b303ba07540744087805e00b487a80f71f4254c404389c681ef00bc07b89f9041a03a207bc02f005a537c51b86ff21ea0454002814b0c26534c3ba84e103d2082c07b802b110e1cbc5b886230469052e51b820b01ee00ac2da8a4681ef4e7c4f3402f833e03dc017811502a207745d4802d022a077428594d3000a05d40b1915f0cfe052a0b1ca0113f60d4c0b1911a82eb00b408a81dd0a16534c4e382ad1501054601780c281d3271c4e880e91389052e18791ab0212041477f8f3319325162092c30f02be4d249b1877f05da022a083cae9039a29b207bc0f702be00bc01695530dfe049428588e922be19fc0a58107197a1adc0a8911d2346022a0a8cb6325a613648d8410795e21adc083414b93aa2954526817713d503de017819f0d6a00b437f80f7024a142c474915f0cfe041c83094371079041e0af810715a61cbc3138acc820f29c40838a6a824b06cc0f48114820f064c96940f7805a1bfc08a935b0a1623a48af867f010e418441e80fb25c2466c0ca89ee810f)) (q (ReplayFast.packedGroup 6 0x3d45d98107022a0c0ca8686b7277e2a140ca81a0822b2ecc07a83032b2a022c0f2837506864d8c9df8baa8217001414d8070820f32fc07ac00500e20cdc0f28f8081db310475140e984963a1a072c005274103860028eef00e103463018b9080ab015413640cb8c2601c2060c0cd012102fe0ff81fb28a64a94038408f84f609540384085800a01c4039c1ff03f6051a010c54327d1007600781ff1295005e71585ff0af20014038861b0bde005c00e88bb281d0076007869f0632005c1758e2b0bfe15e4002861b0bde11ac16382930b3201c43bb92a4802f003c34f8e2b0bfe15e4002861b0bde11ac39f831901a2005c1498599005643946c982d32b02056200bc00506b253da007c085002e1434007801d001e0abc00b808f11ca554c47a8c3501d1003e042801708ce005c0428381001e04f43558b58801f021400b95f3055e008407484a72aa6003c0399343017e200c4df8983118e1f549c14073804200ec0748073113d02fe010930f01d100860428017055e554c04780e9070226cc010891108ce1aac4be88b716b2126c09e8b9e804302147738016803b469c464400f802e003c01b82ae801f00742ab800f048a021400b850d29a5003e007801d002e0334010861301690086007801d019a0c8c0384017852a256c00b80050aae152430f8fe5131602141c09411017d005e07484a7001e008400e8017018223cc01d919d1239030646e803b00c2242a047d5ed010b0a54042808f12e6001403880c101ea003c2ab8549019610cc0f28119089e4ac451a861f04b5032e042808f12e6001406080f5070a155c1c1854901c210c42c3861f01950386047808512e600142ab85490c323874a8b80e0811f03b42ad808f0a9202143578557003a256c0028071048a187c820901704b24142060c0c101ca256a076c08f0886263a072c015010a23cc07480e50b4e022a074c08f131d039633e80c181da239400285570a9202140608619000a01c42ab801d048a021a070c00500e2155c00e8f1f207a095c122901481830304076855b0a92157c07085ed28510386045862b11e9030607688f3010b023c06080e1002a02144d4802b12d9021607080150182021407281070cfa24144ba8809032a1ffc07d842f25e61d8c4b480e901ae1f72083c0e1018203b6015898a81c3030404280e5011e23d447588c9186a2392060c0e50182260404281528183142c0428295018102160428005003a155c37f80e0810b02148e7867c810b03940078021003a005c01d88f5010a023c01d88eb11ae03d482e84c91136220c15480e881cb2374aa980e481c30914061c3591071030607a8431065223fa047c2af000a007404785570a92186c7f280c2811f038407a89790d421f7421a80ed0c46035c06095d91b923af44ad80151136232447a88f3069e1bbc04740c1818203844ad8005006e04d400285570a923f9430f80b48183038496a801511b20054070897911ea00541b180e112f203b433e84a5248e030207bd54300e103a6436801510fd038646e801512b603842ab8005003a09142a4861b000a032e007801d019602d2070c005001e007406580f5070a155c1c18245107623fc6eb840f0cbe02d2061c245016903069ce88c8817f155c00e8245012102d6606827f00e10246140825300e1023e676948080e302d40388b1d002a305c047809124ba0c6460c86a52bd1024603891d5011f01c458e8015182e023c04886e51705024658e801500e2305c87a8b1d01220e8a038c071016b309c58e80bf016a00ec5c140bf802a305c747802a816b005460b8061185901c658e8015182e30ac0388455011e465c00a807108aa023c1d186830942305c35a80b517be1b3a05ac071074620fc2e191c9153d028e0f28738811f53f460b4075a7e2064426b40718116023c03890db03b6077460b801513bd01c604590db0116023c03889f315ee079400a8c1680e3022c0478071182e56540f189cb011e56544ef8509014501c6045808f002a277c0f08a5d002a022c0ad88d1119a12c428480bf163602d46c890d300ea01c4ad6877f20be06740cd93e0817f0054284885d05562c8205ac7690f4e03ec1a39203051e0302047c0b5011e2e0a05ad5fd105d023e04782a90169023e05f8195011e12c428483a324862ab4ad6877f287e30cc0618c49086214d2061c509096256b43bf808f0746490c0ca943f18661c2c97c9485070d02fe04784b10a12297491f8b26811f0aa404740a386a20492047cc1706b650a425880ff0a1214d40d991c51289021eab1824b04ca405203ecc5b002a2d0a03cc419036a005459f406f92ce0054473406783fe287202ac05504d609a477040559dae09bc7af404984963b4422c8ef4806709741328f5e805b30dc7834025983e36a2002c049005a009401b80f700662d7c00290b906860e745dd88bb15ca4d543bf916902b626c44d680551926301c02ec4ad0a81001601980f7009200b4012803702ca2eec024802d004a00dc07b803316be065466a800502a2023c572403380ce00140168687073a22ec02e804901ee05a40199243026100ce002802d004a1a1c01b8049073a03dc18090b9068622ec0198bbd02aa0714185808b1fc2383caf2406780ba012407b80050d0e05940338079075605f40374079977a335c187841b181101be37792c310be) (q (ReplayFast.packedGroup 6 0x188404580af18c21a0c5c88b29223a2ac2057ca2f145a27d44f089cd06ae050c87f4065802610c4002820b042e12041d792eb1b72102c2fa95bf0cde06dc2c28eee802710c400980050416085c24083af25d636e420585f500ca15fc11240138f3e10c4a58801300ca03ac057938f04822c8c13440eb849a52c4631824d172209343cf82490c46318448f8b2880cb090c1224013849a10c4a378013041607e410b83af1b7203ca009c0650afe10c40ff8155007a03ac00990710515004e83780130f150556a37824d086203ce0298a2281d710c40ff86d70976079c0fb85f50311019621880af01e6019496e938f28c607342bf81ff02aa03ac086866a81d715fc2a7870701d612ec0c94155897205543a2823f0c4109a6a7a84e104b714d4162853a84a704bc373413b859604ea126c0150545092621881f6848f00544f14245ab7e3d82121c5ef0af206da0c4c31b031108fe0f386992b5d07de206840b09024e8a0d7c03b160d014e0298a911d750616598803b18e5058e6718ce509f105367218e4109f104fe77182671f21014e5488052821b166c09f410186be040206fc3fb07d5030e28e85f12651025610484f31251019e1318d3c80c3005401d8c7480af08fc841402ba49606da00bc09500ce00ac5b380570116005c723939f15fd005e015809500ae022c5b38067002e2d94890806115fd005e04a8067005629ac0ae8057011613f45b3801716c60c3c0c2835301861ffc9fd40c38d6e1e9c89282fb25860b0c37693bc80af00ac5b3809500ce1484002805715fe07dc18c814d19e229aa02bc05700c300ac04a806716ca2d9c7238da514d5015e04a86ab0a1a147c22680050186028497d402b812a019c002802b00ae018419b80df122624545e18bc129be119c5df89251501037e04a800500c20cdc033802b01be119c18b8cdf029a058a06fc09500ce001403083370056037c6788c3515d6537c57440df812a019c0028061066e14040158aed19be4f1428694df100633743ea95ad096632549998c0e80c30254033802b021a018406f93b115d9037e1aa8cf1248630d40d78aeb24322ba2030c10d012a019c015852108ce018406f8cdf02c730d466d410d812a019c02b8ba6812b0254597816304862e5c122810d032a33c41aa91350daa2ad2122c095165e090c5cb8163048a4f3c42f424582c6025463d86ef012a090c5cb911302c5090e04a8b2f00ae0432038c247069500961238024801f003c038406b80d601c20a6c247029909061468070800b0014038423f848e0a5a080c2470201028612380a08477091c6bb4235848e15aa119c2470f8908c61238398830f061c038422b848e1e82112c2470fcd088e65280708443091c85e421d848e3c2a10cc2470ce9085e12385868423091c295417782ee01c2107c24729a9083612395048417091c9ba40c7818e01c2102c247258907e61238d9283eb091c27541e1848e28d20efc2472605076e12390cc83b3091c8684115848e04520eac27700e1074e1388070839b09cc03841c9848601c20e2c247042106f630580708377091c30e41b7848e187a069c24701a506d61418070834f184403841a384f201c20cec24100e10436033810c82c731f400a8b66821b025462e4067968a00140388cad021a0a7c0088889149e222c5288fa102c6284c4e98a4d00ce27ea086ccad197204349218ba6821b07740028071066e3e0206fc31d000a053404580df0056127427e939d16cd037e5ad82ff19a5025e6f6824b049236ca01bc2651e31001e131824b1cd1000604b8371000a068c2c482110012123c6bb86ab0d3e0b5416f955306b215c40d384f71b8202d40ce850b0bea0004003945d112a037c015810d124e300a003c005034616246bb81a71b82142c000848f016a084400482d509ee06742fa809700e20dc42b88359000e00dc07982630f29069e00281a30b120844004848f00e21e8419141a3800a307c38d85850422011c5ac800905ea01c404587a10091068612582652025067e045819b8336098c1328f111e3a116476a419d8dfe001468a4097800a233c00282db00121c6c3d082cd05b611aa024cc3b0092025c1268f4708b23fe2024c2630091030e37f80c28337025c1338f492062116481d403380663dfc1308f56827f17d407a4067832a056c25786b30a2a0c3c1aa829d25c246b49b8936109a21bdc37a883d027e1f4c36786d30ace0dfa007c00f00cd03c600780f08333003c23040c5801e031203fc00f00fd064e00783fe8323003c9fb418b801e34fa0c4c00f0729007e007801e830f003c11f4183801e459a0bec00f088d05e600787a282ef003c6184175801e1f1a0b8c00f26fd039e00780e682d3003c3544165801e11c20b1c00f1eed0566007872282ab003c9ec4153801e4c7a0a8c00f2309052e0079412818f003c063413d801e4d3209bc00f109504d600792348263003c92a412f801e44f2092c00f21d5046600791b2822b003c426410b801e41e2083c00f20f503d600785608047003c011401180222d2c5d98319002256545d983030116079408580f5006e509423440f5802256545d9810b06062c547c18b090d66022c0f2800500e22c4c8c487d506f62c342199295162e140c30083d080230014038829b01ea00441a1959517660c0c045950d151a4d8c5098b7281eb) (ReplayFast.packedGroup 6 0x5c2013c4bb001a53a40448c59036a009ca6684e721bd009e4de84bb001a53a40448c59036a02a405c80a30bea204c6b0859b21b20c0c321835f2bde10cc9498027015e00540778b0a815f03440458ab119ce2ca204fc5f50bd2023a044c089137a003438290df26521bac21f81b5011e02a4190905505d1022635d800d137a17442e5806b02a605c40c5817d102612eca748c59011e022416681ad20f902264de806b102617440b8836d06361592035c00d097607ec0ff806b010b1a7ca74406b98b2023a023c2471445006e06e80150a45003625d8047040207fc00d808523fe06b400680fd2445006e00d8f792bea21ac00a887c808f1aeca9b86350c6204bc11f81251379006e023801b002a47fc5a4404780360d8c07f870b2a72003200dd53900361c2c07f90f5001b54dc31a8631008e0034330929303ce04dc0ff818900d5003625d89bd001a4cc2023c6310c6a1aec25d865d243606dc4de806b0d2605da00dd5390036011c07f94b1097603dc044831b026e4cc40fd81ff05ce023a044c0890632289c0984089872231bc5998c6902aa2ae40a1812a803703fc35d885d225247b427190df06da159418d9128801b0b6c097801b001a07fc06040478d7655ba01ac50b00023702018c4372245000e2ba83b300060b6416f82d3006a022402380d90bfa13c426f80e9006208e411b8227015e03cc2d08d470ac63442018c035000a2f4407483b300060b6416f82d3006a022402380d9002a0da41b38e151b32384c2b780e101ca1e943b98031013e03fc15f8e171aae57ac2168bea81c30da46cc81d3042e03846f640e98766000c16c82df05a600d4044804701b2001407481d30c0d03a61d98c61002a0da470a8d291e7e1dca06cc0051bfe380c705870d1bfa37b40e98d2718c22fbc00a82b90ee5022627784f100060b4c01a82df09be03a4390404780060b4c27884ef065e00d400182d305b207347038df91de2121c23e8d551a4a0f8201ac0350006011c1888d2904ca34d201ac48708fa00d40f7946f0112047c0fa83e0806b011c001c0d905aa13c4277832f01f2000c06c82db0b1226d469381f31a3600d469a823b039900d6698803507661144243847d04ca15bc0b183db021a34dc1c487cb2a51058e132800506d20f5c699865504721834583843b086e2f5468e803b03d903e600180d905b613c427784ed090e122c26f847d07c20f7483b80f9136a349c0f98d1b02c608dc1b4816f033634d413280051511066e3318fa481f313bc2788f7301b102260fd8453090e11f41ee83db03f2022406340e9839a0cba072cd290e1a34ea06cc44d01b2022a070c2891aad033ea388b2c8167033c05e400180020012038cef704963c0a000c0b300e217bc0028585000206da067c25d1a4101c603880e0816701c4191407785aa041a038c00500af0bd44ce405584ba03a2023c585008e0712024c0051dde00b600280a32b7d004602b837900ae00b41b58010805b012402b90db00aa0dd41a180710e7200b2038c05522c100b600295bf01160c0c4f18a3f0d060cdcacf802c80cb0cdc51f404980ae4ed418b800501fe56fc02a805721b601c4032804880e3015c98c80ff01360014adf830301f201c403b80b303ae02ec73340b381fe03e473a407781fe56fc03b84012b8a3b12038c0ff01f2026c1ea80bb1cce1004762405580ae436c16d86c5000a02cca218071011e039402a407180e250d2059c005237e56fc0ba922d131a142c2fc8dc104861c54059847e80af00140f295bf00ae033c16d8eee819f079400295bf00ae033c7778005004a022c025800105b2066c0abc5ef0b0a06da012c0050962142401240cf82ea02d42c282db0092142442e86da809305d4002808b00960b6402440578d8a055c1b881dd03ca001406781a3002617e42f7822b01661a1c19281cf036e015c2bc866c839f142c23f92ea8347079400295bf0645033e362815706e2079400295bf03c614c421b8431064656fc28c85f90456033c6b5844d2086019cadf8d290bca57120abc1e5000a56fc0ee81e3016a06d400981cf0cce19bc2fa8531086e068c849800900321a1c6e0941102ae109c0cf41cf83c6079400295bf036a073ca08808b0afe077405a80130bf20dc405f8519048a14c4127820b2886066c8149043008e008c2298d6a849f15fc1128004848b19ac61185f50d0e1922121c5ef0345082e2a68555041501fe49484f30c7210d499e849104be01fa120c43b222108fe2ae825281871c0c06140db882e036a02ec15d00b9085e08993fc821b07fc08640a3814600420d1c04f0009064e100867901e906462a3819280ff01fc0c841758646068a07bc69f01ee05d4adf80be80eb038c317807482eb12ec8a1871b23e21bec0ba420b82ea04d438f41b59ec206d20d6c4e3053106262a581fb0ab206dc12a405180a206b40c4856c83df37b4125824f1c3501ee07f814d002a01ea0c4c30b156d055659e801518a905360f7861481e737746ef870d1ba902be27784ed029a0bbc70c401381e6055405780650026093421894b118be2e445948c63255a0654377835709c23a8435b815f0f250556032879f049a3182079c0650f3e09346308065049a52c46318a2317222f9c0ca8b28815f019412681e70dae317c126806508621e7ca5880ae81d7138469540af83ce)))) (q (q (ReplayFast.packedGroup 6 0x415407e8138813b0004175831f01fa234c009408980022cd401d8c7680ab01541ef80f280ef3e3c7c583bf1f1101ae03584d901c601acb0e834909aa1e0423a808880c7000403b40618002006c0028307000200140318b2501fa0182031c00129620014079809d00c6315c000800d0016036c62f409d8002006c002808b1722000407e800b18be0a14558815910663182031c00117210186a588c570002002c62f80f301b60032010c00102e5006e0008b28800b0004002802100361654684807c8037008467c8001000a006c00a8061282e033a030c01b01ee0054002830901e632b435a9189107a1e9c30282c300c629a2010c005003603dc00a802101e62d7c3e089ed002a54fc5378605058603743b487a700c50016000801b01ee00840798061000a0e6c97b86b10612461a002c0610036005401085b1003603dc362800480c70c4c15d4061803603dc3628061000a0184a0b86050586006c07b80f3013a0c24a61806323ce406a04ec01b002a040a031c30905762b32030c18f0002006c00a81608037000400d8a230f82019a002c0050f91006e01080f3003654fc033401b800203fc03088bf000203fc00d94b1078e1f2428580d71572340c1d6401b800254e41de8b31030a006c684406180020d7c04e806301b20614939806081b300040058cf9077902760008ab919f2027a031c00125f2036467c8c7a80430274010810100c6091c04e802102020aa4031d2f70002122424b835f2552147424180632a7e002c072814d063e014404d92628213000462e4101860a000451180f9854a039204ed5390f920274002c35f27be1cd42ca80050226046c0d3805f0369008607c809d0002008207cc00102020086079953901f2288ca5480010076200c3ea8b310a424ccc010410189fe00ec0799539282e04048508a630ffe200c3ea916901f200043ed83a10076144459881090c460fc4267842082131f6c288859d06610406000835f1a0a00ec59580f981ee03cca55880301ca1f5499940f7802a144a079c3d30002313a072c0010e262c2a06ec15d234902be33180ae80c300040308b3281b3000406c4055825a3eac1e280550355030e0848f08815f40cc75983c1206d023639e86350c6204ba033c001165200ec03e405b80ce3892023c31b05f1001644b835f018655a2000c05b000a26d40008046800b0014032cac1011a01947e2408d84ca3f3a040c1f50109016e000805a80cb098481e405b810a0012023c087000900d600a803b18c900c678982572019004600880310782092c752403184964032008c24b2021003600689e3002a00d2006c9e30022011c00295bf000228f4018831901ca1a9451b80651462127c51f8001001a19fc0028a411ec2016c16f81430102078c4e74011848e00445114035806a288a041c11922a101262bd81928037006c00a8595009207b4ae1401b80361c1425e953f2b7e450c28593ed01e616049758015017e020c228825103e6471409e80dd1a8206a468b40838a164fb428e807581420c8a00dc7050036020c0d981e700ea142c8a183f30e864fb42c0823280eb020c0d981e70036002c00a80492b7e01d476e94b126320cdc1a0407580ea56fc0dd8ee08107020c2ca81e68107020c0808229072202ec19b95bf1db9020e00d800b002a1c148a185950cfe079c53b8b9921b60c3c0ae80ae803700540f8810117220054558808d0106053c00d835b000a16544ed81e9130d006e0f889e10e6a00544f383630452006c1dc89ea8037005438282ab13d224a41b18229003652da079c2df01e63bba04bc451012e07fc2f780f481e70b7c4ce40e989ba2fea072c6e3010a07d404780a903b60baa070c5a328ad037e08e858a81b332b401d8b2e818717d40cc40c18dce03d205ec2631e3502ce1318f12815b098c73740718b8a01c2051cd1d04c6366204fca5f00762aca042c0850127099c131903c810b3c7c1328f0880ef0f6462f4075866a0054118406b86ae01d202fc66f051619aa024c333165100b602181de804f00f404d8093086e12e402f4025897e1b84a10812e804306bc5ea400d8d0e0014024802505b2012c16d8001005a067a005c021004e01ac00684bb00ee021426f84e309ca437c99486930d4604f404f86bb0a3a06d404780a919320c846979539019a415417085a500160c6c6cf409f8d760b5416d86e908f20cba042c077097614d404f8085036a023c054953701be028a042c4bb0d7602b404286e8815b009c36e806b0b121a4c25d802121ea01dc83e8535013e0b7c05687b701e902b60b8854d0e06030c0c581c1015a043405a804303ce05940c6409f804e01ac00682510166080c04f8003087d02ce01386bb09761ba416d84bb00421aec37490f5001a02cc0a483b105560e92059d0f5004213bc86f835f20fa06040f340a3842a5662042c2db004d01de25d8027001a1a7c62c402f8166098c05e40218266028ca9c806b004212ec219853509c64ca431e80270c7604ba010c4bb001a021462c802700d61aec06091c709ca538c3a7802106361ba4017810d00ee023a060c0c101a20054acc8343004e19fc0458c451561030600682b6815f487c04540898fbe0fe2013c6bb29c626f4409808909760034a748c59004e023c21f927b059a06b2013c9bd0b3601ac00686bb004e10fc2bf815302fa) (ReplayFast.packedGroup 6 0x2bea010c00506be0082012c5d30e7a1aec25f95db011a1a8c012854d031500869ef8013087655a40bc820d044500660a280e480272d1400a8108801f298c00a80ce801b2d5400a80b08013002400c800f0026003401081b48027009c07980ff001e006400484310072024400993ab006900e625c83a72a4e050201ac0ff001e00640048ee526f206d2013c24d076603fc013816d001e0064004958f0369009e1d980ff001e00640048431019e1d9404893ab0025003e0079489004e0934a588431007a120425d84bd0432018c0458d09007216bc07b809905e21a0c3598034807b009c0078009003206d40ec86331a1202a40208405092a00f40798637291209340ff94b1086214d433784e30b5e0124009905525520d0c19082e9025e018c04584ab01ee043c04c40498012009c0078019036a07641d781ff29624804063805109a5010600c8009086206d402085350a7a13849974041801200640da8027296210c400786370432067482a80130c66146429a853d0cde137c270840900ee071c24c91cd0cf60124020810c807b522400c800908620e9c25c94830e8a01140da40358d8e033c0a1801a804f0064004808e803b040c5a4401980321384218801d004e48a42718009016a19bc335805f0afe043431984bb0321007601380190a12012c2708009086212e497f948300b200f429e80b51d9a069400e40278032142402584e1004e4bfc64e94828043480408e86d70042018a013c035136a006490084e509c652c401340358086033405284310032138420484950902102c319922909c6137c0fd80090cde15fc07a81910afe146458f402180420342000c0010069041e000859681d30004074409f8002027a081c001032d034600080d080df00040374079800201e203ec00100f90406000867281ef0004ad940f180021372077c001244503ae00081ec81cf00044ae40e180022f5206ec0011205036e000896281b300040f540d7800222aa06ac00118c503260008c56817f000462d40b78002288a058c00118d502760008b928137000463240998002318203dc001156501b60008aba80d300045ca405580022e5a029c00114ed01460008360809f0004636404d800231da00cc01900730024218866e8033217421892ad0516003e218866b0013000400484310032197401c81f7038e36aa004c04d0032197421884e124524cec2bc85db009a13849ef93d1003219742188407092648a42bc85ef025e0024373800e809b10c400c865d00724cec0fb8535097a013408b809a809b006432e84310a6a120420384f509e64b7423e857927be0cb41958c4101920b1c0278001003215e4218853508fa120496e80c9255a12f492e82c71882197499d948d03ee4804078800d009a0b3c06a80e500f60144744404f800210c400c8535097a4ab432e933b24ba52340fb825b01ce013416780d501ca014409440398a7a14ec2408dba80330064218866d00721384027802300d24a22027c03909ca137c00c804f086219b431b85e90b0a032407a82c9020d00e6000803929620d8402a84310a7600e400c9201038e003402995bf03a9015621880190cda3584011404f83fa07ec0114039886219b431b85e90032441492e948d0072013c29a848127be05dc07a82190b0a0152027c50b09ca138c01c84310cda18dc68393d102ee055c560403980324414218866d0bd2151c228803900da4f4462080130192013c093406d89ca138c228843129621464036909900ee072c29784990d7203841954077890a070c29e406d89ca13840e84039886219b42f4853b0a6a1204242803900da4f1c204406d8aba151c21880b1037e054201cc001086214d424084510aba151c00c866d0c6e146412d810b007213d4204806d05920c9a036c4510a8e17a4064804f8362008a01cc403065a3104093402780020d8419640238ffa0392003c007078600c200cc019013200e421881a72b7e047429e80d309020fa200cc43100da00640de81a724ba1f5c011809b086212f4a958535030205fc27082eb05c248a40c940238032069c218925d0fae3b1c03681fb007a0734336863702ee009c25e952b0a6a05ec0bf875709ca138401e81fb016e10241d7813b004500662188019009e07ec33685e90c6e045404e81b6809f006402785e902ea00bc05f404f886219b200cc585158100262f7804f041e002400c878a80db01b42c28ac1034d01b621885fd00ee07ec33685e90c6e03d404e824d086219b431b8623240203f4036409d83f61bec28581690e3901b60fd80f50862497403694b1013a4ab425d84e3032103260e680bf819206da03bc43124ba1f5c90080fd1d8e01b42fe94b100ee045c12488b3017e05d431185e901ea093422880c9036e02740c384bb025e1b82067c0011561032628c80cb0a16028204ec0010116018c04e8673019e0e4204ec001013a033c5998ab906ae0322067c6b30d06140c3778def25d90276000809c80ef10c403b409d8c9e2cd455d815b24d901de03b80f2813310c404c8111023a14f4075853a813310c492e87d70ec901062a185450c9210c492e80410b1a01141cb83a7097241c464e87448083150c2a28649086249742e685cf011e0394054809d05d2010482a80fd2052086c04c80ee813b0004054843124ba033c175809d063e03f49bc40cf8082)) (q (ReplayFast.packedGroup 6 0x3ac7b48d9d0b55003e1d3842d0ba6201cab680eb1a4a3da2004c00b0006001407980150012025410484e101ca003c0338063002a01a406e84a71012052c401801d0faa525c92495b10115003e072809502ce018a004c00b0006005402c800101ce009c09b924d29a2018a002c011001e001400c80170012003200cc0050766004400a80610025001600780030022005400f80050956129403180db026e32b2002c00f003e0ecc002800300220054010806901b632b40ca813700310086280800f003e0ecc00280030022005429387ff100603ec3ea924d00aa037409b80632666039200fc3b3000a00540268101094a4672002c015000a0222007c00f007a03441038006801f004439280170017005401b40038022007c0118003001e005c566800b003a00b4015400b802e002c031800500de0054966804f089a1424116956926fa06e40e4813d0105003e00f8023001e001400592312ba60074019808a801f003c01440038046003c00f8011002a000c00e810700260084018806c801f007c01e8015001e00443928017006f00240644031abea507c03192cd0115003e00783530c5e1adc018872c804700f400fc011006e007c00584bb002e03bc285801d00460342012c62f00d5008e00a924301a9007e01b8011002a008c00e8025159a014c03d80d706a2490c926951300da03ec04587ff003e05ac0794025803a004400a8039195a036c0349243249a01343bf916901c2009402e80f280730074008910f0ffe03ec01c8035002649342548507002a0374920810100fe01f4013807901c900e6887880322d24d3c07240238046004a01bc03701a1006600c8062806f018c0ca80188067018c966800e8063216c8b794ad01c900be1a98351020100b635594e880570574a74800b0cfe018c211808a8053005406a4011854e0392003c015017d000e02080032b7e03c402540038082000c04380648007010400183ed01e600cc08e81211882004401440038082001c00185cb0b920812001c041000e15e4001802d01e200aa001c003012d00ae021802a805b0104003857900e604d2015c0370441001e0208033000e048408e802d07da1fb40228583115e00fc24683a9043a12cc01b802b044100b60198007023a00a4090824b07be03cc020802d005e00c41e08c41201d00c6620900a805f0474014824b01d900b608e8029049604841ef80f3005a0efc1e28c411d3d00b608e812118821cea003c007006e00bc02040078082161411d800700820c8c016843b1f4900b60168040800f03cc01c80490052001c21e8077212600c40384007809201047d2800700e1012601c8519008200cc01b81230a6a11f403a40398072010401980d90a3e012a01cc0f300821614233823b0ece00a402b80b307860122003c02901e6424c7d28006806300e41df803080af02f481c404984c639c2019c0490b16012402b89b50065012602b804900bd010e021806480bf051c17a805780ae04fa02dc02300c5015e01b80f11eea028c050404b806e016c03a4049815208aa01cc029009200e412b873a809340d478a8257201d01066e0803780ae1434032804b010a0204047804101e600dc1df808c806f024c01b8f0280830214032850d0096015c040804100921384285808f027e045c20892bb00be19bc009408f80ae0214032850d009602040208049136a037a020c41100520f7c079808f136a01040d0408f805202341e0826501590236049808e81030194040805780ca015c043c291064502160428093010a02e40438eef0b0a08ea043c08504c600a2042c08500ae021a042c08d0109023e78882651e010236024850d1e2e0c8c777819b00963e942c28f1b1e2610ec07983c3047639c2024c29f006900e67878e6d1e2a0f7c01c40478d7604dc023831b03f608bc07240238d3e1c6c065806505ea0c8c38d86090c1e07ec0c180c50dc2130c933860f0c12032c112822b00920ff411a802280fb02341204079847a03ca024c5790b8e04bc0c180c080830f141df8eb704b23a7a01ec01500cd00b6093820f064500a60248099005201141f685830fda12cc10e80d3014e02ac020802d007a12341d483c900562fec04740418376084409a80e8807b012404c8029005a22bc0fa8ac0805b012404c802907da10ec0164029808200f4014405f80f201f202cc09b002a2d3201ec041013206ec02080990422016475e80990082024401e809f24f6175202cc059013e010400980990092048421c81bb21de084407980630baa16dc6208faa80b31464020809f013201240fd80430b0a01640908439037643bc10887cd01a603cc0488135043e017c82c40598082004c01e809d0b36016204ec03d0082026404e84b90976175204ec09900824bac0dd4041813e0264024804101e610ec04e8064813f56fc0244053813e014a04ec1f500790266024808780ca26d4043404980920212048c50b0051023e3f181b68057138c2f5813500550126024832280bf33f470a83c31c3101260248fa51ddd012602f804900ee10ec07980652126010203bc12703c219b202fc5790bde012410781270cc61f3202cd0370ca640fa024c035018639ac15a80bb003500b601a8eb300ca04140168f34808302bc34d403d87be06ac0794039878603ca017c1751a4600bc0504035848e02da013c09d002a) (q (ReplayFast.packedGroup 2 0x2fc00080e302be001400180152a120094031804701a90016008801280030044009800501e6002c004800f00b2000400680271a9621ec253805b0039003e00180170366065402881b301ca05141098351001e018a00bc00301ca146c2608015042600f40348051020200bc0078063061a005c1598798802f) (ReplayFast.packedGroup 0 0x126801b0006000400280fd01f200d2000c001000e00ec0684001802a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33386 : (runProg 6 (evenMask 217) (s33386,get4 s33386 0) p33386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h27 h38 h64 h78 h84 h87 h88 h90 h93 h94 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33386 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R Z7602 u94 94),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4783,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2032,(R Z5407 u84 84),Z2032,Z2032⟩,⟨Z2749,Z6538,Z2749,Z2749⟩⟩,⟨⟨Z164,Z4016,Z164,Z164⟩,⟨(R Z1146 u94 94),Z4933,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u107 Z2228 107),Z5788,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2949,(R Z6774 u16 16),Z2949,Z2949⟩⟩,⟨⟨Z354,Z4196,Z354,Z354⟩,⟨(R u27 Z1386 27),(R Z5070 u78 78),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 Z2333 45),Z5998,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3143 109),(R Z7002 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z608,Z4616,Z608,Z608⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5207 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2553 113),Z6206,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3464,(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3811,(R (R Z7747 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u24 Z990 24),Z4859,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z2067,Z5480,Z2067,Z2067⟩,⟨(R Z2786 u102 102),(R Z6594 u94 94),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4060 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 (R u23 Z1205 23) 24),Z4959,(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,⟨(R u43 Z2245 43),(R (R Z5822 u38 38) u102 102),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2986,Z6812,Z2986,Z2986⟩⟩,⟨⟨Z394,(R Z4276 u84 84),Z394,Z394⟩,⟨(R u93 Z1503 93),(R Z5098 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨Z2435,Z6042,Z2435,Z2435⟩,⟨(R Z3209 u94 94),(R (R Z7035 u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u109 Z659 109),Z4692,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z1789 43),Z5283,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),(R Z6276 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3559,Z7408,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R (R (R Z7796 u64 64) u94 94) u128 128),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),(R (R Z4882 u38 38) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2097 u102 102),Z5501,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R Z2835 u87 87),Z6674,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z271 u38 38),Z4117,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1227 24),Z5025,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R u107 Z2277 107),Z5845,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3042 107),(R (R Z6882 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z466,Z4346,Z466,Z466⟩,⟨(R Z1545 u26 26),(R (R (R Z5166 u38 38) u78 78) u102 102),(R Z1545 u26 26),(R Z1545 u26 26)⟩,⟨(R u49 Z2505 49),Z6102,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3322,(R Z7174 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z753,Z4730,Z753,Z753⟩,⟨Z1850,Z5308,Z1850,Z1850⟩,⟨Z2651,Z6332,Z2651,Z2651⟩,⟨Z3616,(R Z7457 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3886,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1108 24),(R Z4912 u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2201,(R (R Z5766 u38 38) u102 102),Z2201,Z2201⟩,⟨Z2872,(R (R Z6710 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u23 Z317 23),(R Z4168 u78 78),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5047,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u109 Z2315 109),Z5872,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3099 u128 128),(R Z6928 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4568,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1623 u87 87) u91 91),(R Z5186 u78 78),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u113 Z2521 113),Z6152,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3401,(R Z7305 u16 16),Z3401,Z3401⟩⟩,⟨⟨Z821,(R Z4758 u78 78),Z821,Z821⟩,⟨Z1887,(R Z5385 u84 84),Z1887,Z1887⟩,⟨(R u49 Z2682 49),(R (R Z6398 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3688,(R (R Z7530 u64 64) u128 128),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,Z7612,(R u65 Z20 65)⟩,⟨Z906,(R Z4794 u84 84),Z906,Z906⟩,⟨Z2044,(R Z5411 u84 84),Z2044,Z2044⟩,⟨Z2762,Z6558,Z2762,Z2762⟩⟩,⟨⟨Z174,Z4033,Z174,Z174⟩,⟨(R u24 (R u23 Z1151 23) 24),(R Z4942 u84 84),(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R u107 Z2233 107),(R (R Z5792 u38 38) u102 102),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2968 u26 26),Z6783,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4222 u38 38) u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u27 Z1420 27),(R (R Z5079 u78 78) u84 84),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u109 Z2356 109),Z6014,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7008 u64 64) u94 94) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z613,(R (R Z4628 u38 38) u102 102),Z613,Z613⟩,⟨(R Z1754 u38 38),Z5218,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2557 113),Z6222,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3489,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R Z7771 u94 94),(R u1 Z38 1)⟩,⟨(R u24 Z995 24),Z4864,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z2075 u38 38),(R (R Z5484 u38 38) u102 102),(R Z2075 u38 38),(R Z2075 u38 38)⟩,⟨(R u23 Z2797 23),(R (R (R Z6600 u64 64) u94 94) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u65 Z226 65),Z4064,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R u23 Z1209 23) 24),Z4963,(R u24 (R u23 Z1209 23) 24),(R u24 (R u23 Z1209 23) 24)⟩,⟨(R u43 Z2249 43),(R (R Z5826 u38 38) u102 102),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2990 90),Z6843,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4294 u84 84),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R u93 Z1514 93) u94 94),(R (R (R Z5149 u38 38) u78 78) u102 102),(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6066 u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),(R Z7065 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z688,Z4700,Z688,Z688⟩,⟨(R u107 Z1818 107),(R (R Z5289 u38 38) u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2616 113),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3574,Z7417,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R (R Z7816 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u24 Z1096 24),Z4896,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z2101 u102 102),Z5505,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R Z2839 u87 87),Z6682,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z285,(R Z4124 u78 78),Z285,Z285⟩,⟨(R u93 (R u90 Z1287 90) 93),(R (R Z5030 u38 38) u102 102),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u45 Z2299 45),Z5856,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3061,Z6895,Z3061,Z3061⟩⟩,⟨⟨(R Z484 u26 26),Z4357,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u27 Z1579 27),(R (R (R Z5170 u38 38) u78 78) u102 102),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2509 113),Z6114,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3327,(R Z7261 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z772,(R Z4735 u84 84),Z772,Z772⟩,⟨Z1866,Z5312,Z1866,Z1866⟩,⟨Z2660,Z6340,Z2660,Z2660⟩,⟨Z3632,Z7474,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3976,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1112,(R Z4916 u78 78),Z1112,Z1112⟩,⟨Z2205,Z5772,Z2205,Z2205⟩,⟨(R Z2889 u88 88),Z6718,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z331,(R Z4176 u78 78),Z331,Z331⟩,⟨(R (R u90 Z1358 90) u94 94),Z5051,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 Z2320 109),Z5960,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3103 u128 128),Z6939,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4576,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u24 Z1636 24),(R Z5190 u78 78),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u49 Z2525 49),(R (R Z6166 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3432,(R Z7312 u16 16),Z3432,Z3432⟩⟩,⟨⟨(R Z825 u78 78),(R Z4764 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u109 Z1931 109),(R (R (R Z5392 u38 38) u84 84) u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),Z6440,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3708,Z7543,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3771,(R (R Z7622 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z932 u84 84),(R Z4798 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2049,(R Z5415 u84 84),Z2049,Z2049⟩,⟨Z2773,(R (R Z6568 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z185,Z4042,Z185,Z185⟩,⟨(R u24 (R u23 Z1155 23) 24),(R Z4946 u84 84),(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨(R u107 Z2237 107),Z5803,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2975,(R (R Z6792 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z380,Z4236,Z380,Z380⟩,⟨Z1431,(R (R Z5083 u78 78) u84 84),Z1431,Z1431⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6022,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3181 u64 64),Z7018,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z617,(R (R Z4642 u38 38) u102 102),Z617,Z617⟩,⟨Z1772,(R (R Z5269 u38 38) u102 102),Z1772,Z1772⟩,⟨(R u49 Z2576 49),(R Z6236 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3496,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3842,(R Z7778 u94 94),(R u1 Z42 1)⟩,⟨(R u24 Z1001 24),(R (R Z4868 u38 38) u102 102),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2083,Z5491,Z2083,Z2083⟩,⟨Z2815,Z6634,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4092 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1213 24),(R (R Z5013 u38 38) u102 102),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u107 Z2269 107),(R (R Z5830 u38 38) u102 102),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2999,(R Z6851 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z420 1),(R Z4302 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1518 93),(R Z5154 u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨Z2476,Z6074,Z2476,Z2476⟩,⟨Z3255,(R Z7098 u94 94),Z3255,Z3255⟩⟩,⟨⟨(R Z697 u16 16),Z4704,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1833,Z5298,Z1833,Z1833⟩,⟨Z2633,Z6300,Z2633,Z2633⟩,⟨Z3598,Z7439,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R (R Z7851 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1100,Z4900,Z1100,Z1100⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5755,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u24 Z2847 24),Z6692,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4131 u78 78),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u90 Z1337 90),(R (R Z5034 u38 38) u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 Z2307 45),Z5864,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3076,Z6904,Z3076,Z3076⟩⟩,⟨⟨Z500,Z4554,Z500,Z500⟩,⟨(R u27 (R u23 Z1589 23) 27),(R Z5175 u78 78),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u113 Z2513 113),Z6128,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3353,(R (R Z7291 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z776,Z4746,Z776,Z776⟩,⟨Z1876,(R (R (R Z5374 u38 38) u84 84) u102 102),Z1876,Z1876⟩,⟨Z2668,Z6358,Z2668,Z2668⟩,⟨Z3641,(R (R Z7488 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z150,Z3984,Z150,Z150⟩,⟨Z1127,(R Z4920 u78 78),Z1127,Z1127⟩,⟨(R u43 Z2214 43),Z5778,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2898 49),(R (R Z6730 u64 64) u128 128),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z344,(R Z4183 u78 78),Z344,Z344⟩,⟨(R u27 Z1365 27),Z5055,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2324 109),Z5972,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3111 45),Z6956,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z587 u16 16),Z4583,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1673 u88 88) u94 94) u128 128),(R Z5199 u84 84),(R (R (R Z1673 u88 88) u94 94) u128 128),(R (R (R Z1673 u88 88) u94 94) u128 128)⟩,⟨(R u49 Z2529 49),Z6174,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3439,(R Z7324 u16 16),Z3439,Z3439⟩⟩,⟨⟨(R Z829 u78 78),(R Z4768 u84 84),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z2017,(R (R (R Z5396 u38 38) u84 84) u102 102),Z2017,Z2017⟩,⟨(R u113 Z2718 113),Z6494,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3716,Z7552,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3795,(R (R (R Z7704 u64 64) u94 94) u128 128),(R u65 Z28 65)⟩,⟨(R (R (R Z984 u84 84) u87 87) u91 91),Z4809,(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨Z2057,(R (R Z5473 u38 38) u102 102),Z2057,Z2057⟩,⟨Z2782,(R Z6582 u94 94),Z2782,Z2782⟩⟩,⟨⟨(R Z191 u84 84),(R Z4050 u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u23 Z1161 23),(R Z4950 u84 84),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2241 107),(R (R Z5817 u38 38) u102 102),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2982 90),Z6803,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z386,Z4246,Z386,Z386⟩,⟨(R u90 Z1452 90),(R (R Z5087 u78 78) u84 84),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6032,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3205 u128 128),Z7027,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u45 Z627 45),Z4676,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1780 u102 102),Z5274,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2591 49),(R (R Z6258 u16 16) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3548,Z7401,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3848,(R (R (R Z7790 u64 64) u94 94) u128 128),(R u65 Z62 65)⟩,⟨(R u24 Z1007 24),(R (R Z4878 u38 38) u102 102),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2093,Z5496,Z2093,Z2093⟩,⟨Z2821,(R (R Z6650 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z247,Z4108,Z247,Z247⟩,⟨(R u24 Z1218 24),Z5019,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u107 Z2273 107),(R (R Z5834 u38 38) u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3028 107),(R (R Z6868 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4308 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1540 u26 26) u29 29),(R Z5160 u78 78),(R (R Z1540 u26 26) u29 29),(R (R Z1540 u26 26) u29 29)⟩,⟨(R Z2484 u128 128),Z6092,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3262 u128 128),(R (R Z7151 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4714,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1843,Z5304,Z1843,Z1843⟩,⟨Z2646,Z6320,Z2646,Z2646⟩,⟨Z3603,(R (R Z7452 u64 64) u128 128),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1104,(R Z4904 u78 78),Z1104,Z1104⟩,⟨Z2175,(R (R Z5762 u38 38) u102 102),Z2175,Z2175⟩,⟨(R u24 Z2859 24),(R (R Z6700 u64 64) u128 128),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u23 Z308 23),(R Z4156 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u90 Z1347 90),Z5040,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u45 Z2311 45),Z5868,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3087,(R Z6918 u16 16),Z3087,Z3087⟩⟩,⟨⟨Z512,(R (R Z4559 u38 38) u102 102),Z512,Z512⟩,⟨(R u93 Z1601 93),(R Z5181 u78 78),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2517 113),Z6138,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3375,(R Z7299 u16 16),Z3375,Z3375⟩⟩,⟨⟨Z811,Z4750,Z811,Z811⟩,⟨Z1883,(R Z5379 u84 84),Z1883,Z1883⟩,⟨(R Z2677 u84 84),Z6382,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3656,(R Z7522 u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z159,Z3990,Z159,Z159⟩,⟨(R (R Z1142 u88 88) u94 94),Z4928,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u43 Z2224 43),Z5783,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2928 113),Z6750,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4190 u84 84),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u27 Z1382 27),(R (R (R Z5065 u38 38) u78 78) u102 102),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u109 Z2328 109),Z5986,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3134 109),Z6967,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z593,Z4600,Z593,Z593⟩,⟨(R (R (R Z1677 u88 88) u94 94) u128 128),(R Z5203 u84 84),(R (R (R Z1677 u88 88) u94 94) u128 128),(R (R (R Z1677 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2549 113),Z6190,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3458,(R Z7354 u16 16),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4779,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2022,(R Z5403 u84 84),Z2022,Z2022⟩,⟨(R u113 Z2726 113),Z6518,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3735,(R Z7598 u94 94),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3760,(R Z7603 u94 94),(R u1 Z8 1)⟩,⟨Z883,(R Z4789 u84 84),Z883,Z883⟩,⟨Z2038,(R Z5408 u84 84),Z2038,Z2038⟩,⟨Z2756,Z6542,Z2756,Z2756⟩⟩,⟨⟨Z166,(R (R Z4020 u38 38) u102 102),Z166,Z166⟩,⟨(R (R Z1147 u88 88) u94 94),Z4934,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u107 Z2229 107),(R (R Z5789 u38 38) u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2958,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u24 Z356 24),Z4214,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1413,(R Z5071 u78 78),Z1413,Z1413⟩,⟨(R u45 Z2335 45),Z6002,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3145 109),(R Z7004 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z609,Z4620,Z609,Z609⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5214 u38 38) u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2554 113),Z6214,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3465,(R Z7374 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,(R (R Z7758 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z992,(R (R Z4860 u38 38) u102 102),Z992,Z992⟩,⟨Z2068,(R (R Z5481 u38 38) u102 102),Z2068,Z2068⟩,⟨Z2787,(R (R (R Z6597 u64 64) u94 94) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z201 1),Z4061,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 (R u23 Z1206 23) 24),Z4960,(R u24 (R u23 Z1206 23) 24),(R u24 (R u23 Z1206 23) 24)⟩,⟨(R u43 Z2246 43),(R (R Z5823 u38 38) u102 102),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u90 Z2987 90),Z6813,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z397,(R Z4280 u84 84),Z397,Z397⟩,⟨(R u93 Z1506 93),(R Z5099 u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R Z2456 u64 64),Z6044,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3210 u94 94) u128 128),(R (R Z7052 u64 64) u128 128),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4694,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u43 Z1792 43),(R (R Z5286 u38 38) u102 102),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2612 113),(R Z6284 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3560,(R (R Z7410 u64 64) u128 128),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,Z7798,(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),Z4886,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2098 u102 102),Z5502,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R Z2836 u87 87),Z6676,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z272 u38 38),Z4118,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1254,Z5027,Z1254,Z1254⟩,⟨(R u107 Z2278 107),Z5846,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3047 u91 91),(R (R Z6883 u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z472,Z4348,Z472,Z472⟩,⟨Z1572,(R (R (R Z5167 u38 38) u78 78) u102 102),Z1572,Z1572⟩,⟨(R u113 Z2506 113),(R Z6108 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3323,(R Z7186 u16 16),Z3323,Z3323⟩⟩,⟨⟨Z755,Z4732,Z755,Z755⟩,⟨Z1853,Z5309,Z1853,Z1853⟩,⟨Z2653,Z6334,Z2653,Z2653⟩,⟨Z3618,(R Z7459 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3942 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1109 24),(R (R (R Z4913 u38 38) u78 78) u102 102),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2202,(R (R Z5767 u38 38) u102 102),Z2202,Z2202⟩,⟨Z2878,(R (R Z6712 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u23 Z320 23),(R Z4170 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5048,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 Z2316 109),Z5954,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3100 u128 128),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u107 Z545 107),Z4570,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1625,(R Z5187 u78 78),Z1625,Z1625⟩,⟨Z2522,Z6156,Z2522,Z2522⟩,⟨Z3412,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z822,(R (R (R Z4760 u38 38) u78 78) u102 102),Z822,Z822⟩,⟨Z1888,(R Z5388 u84 84),Z1888,Z1888⟩,⟨(R u49 Z2688 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3690,(R Z7531 u94 94),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,Z7613,(R u65 Z21 65)⟩,⟨(R Z908 u26 26),(R Z4795 u84 84),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z2046,(R Z5412 u84 84),Z2046,Z2046⟩,⟨Z2764,Z6562,Z2764,Z2764⟩⟩,⟨⟨Z176,Z4034,Z176,Z176⟩,⟨(R u24 (R u23 Z1152 23) 24),(R Z4943 u84 84),(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨(R u107 Z2234 107),(R (R Z5794 u38 38) u102 102),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2970 u26 26),(R Z6784 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z366,(R (R Z4224 u38 38) u102 102),Z366,Z366⟩,⟨(R u27 Z1421 27),(R (R (R (R Z5080 u38 38) u78 78) u84 84) u102 102),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2358 109),Z6016,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,Z7011,Z3158,Z3158⟩⟩,⟨⟨Z614,(R (R Z4632 u38 38) u102 102),Z614,Z614⟩,⟨Z1755,Z5219,Z1755,Z1755⟩,⟨(R u113 Z2558 113),Z6226,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3491,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R (R (R Z7775 u64 64) u94 94) u128 128),(R u1 Z39 1)⟩,⟨(R u24 Z996 24),Z4865,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z2080,(R (R Z5485 u38 38) u102 102),Z2080,Z2080⟩,⟨(R u23 Z2802 23),Z6620,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u65 Z227 65),Z4082,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R u23 Z1210 23) 24),Z4964,(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,⟨(R u43 Z2250 43),(R (R Z5827 u38 38) u102 102),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2991 90),(R (R Z6847 u64 64) u128 128),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4296 u84 84),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R u93 Z1515 93) u94 94),(R Z5150 u78 78),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6068 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4701,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u107 Z1819 107),(R (R Z5290 u38 38) u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3575,Z7418,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R (R Z7831 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u24 Z1097 24),Z4897,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5506,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,(R (R Z6686 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4128 u78 78) u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1299 93),(R (R Z5031 u38 38) u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2300 45),Z5858,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3067,Z6898,Z3067,Z3067⟩⟩,⟨⟨(R u90 Z488 90),Z4359,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u23 Z1580 23),(R (R (R Z5171 u38 38) u78 78) u102 102),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2510 113),Z6116,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3328,(R (R (R Z7264 u64 64) u94 94) u128 128),Z3328,Z3328⟩⟩,⟨⟨Z773,Z4736,Z773,Z773⟩,⟨Z1869,(R (R (R Z5319 u38 38) u84 84) u102 102),Z1869,Z1869⟩,⟨Z2662,(R (R Z6346 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3635,Z7480,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z139,(R Z3978 u78 78),Z139,Z139⟩,⟨Z1113,(R Z4917 u78 78),Z1113,Z1113⟩,⟨Z2206,Z5773,Z2206,Z2206⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z6722 u94 94),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z333,(R Z4180 u78 78),Z333,Z333⟩,⟨(R (R u90 Z1359 90) u94 94),Z5052,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u109 Z2321 109),Z5962,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3104 u128 128),Z6942,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z559 u91 91),Z4578,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5191 u78 78),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z6168 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3433,(R Z7317 u16 16),Z3433,Z3433⟩⟩,⟨⟨(R Z826 u78 78),(R Z4765 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1939 u102 102),(R (R (R Z5393 u38 38) u84 84) u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2712 113),Z6444,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3710,Z7544,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,Z7623,(R u65 Z25 65)⟩,⟨(R u27 (R u23 Z941 23) 27),(R (R Z4805 u38 38) u102 102),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z2054,(R Z5416 u84 84),Z2054,Z2054⟩,⟨Z2775,(R Z6570 u94 94),Z2775,Z2775⟩⟩,⟨⟨(R Z188 u84 84),Z4043,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u24 (R u23 Z1156 23) 24),(R Z4947 u84 84),(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨(R u107 Z2238 107),Z5809,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2976 90),Z6795,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z381,Z4237,Z381,Z381⟩,⟨Z1432,(R (R Z5084 u78 78) u84 84),Z1432,Z1432⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6026 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3182 u64 64),(R (R Z7021 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z618,(R (R Z4644 u38 38) u102 102),Z618,Z618⟩,⟨Z1777,Z5270,Z1777,Z1777⟩,⟨(R u49 Z2578 49),(R Z6240 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3517,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3843,(R (R (R Z7781 u64 64) u94 94) u128 128),(R u1 Z43 1)⟩,⟨(R u24 Z1002 24),Z4872,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2084,Z5493,Z2084,Z2084⟩,⟨Z2816,Z6638,Z2816,Z2816⟩⟩,⟨⟨(R u65 Z237 65),Z4100,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1214 24),Z5016,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u107 Z2270 107),(R (R Z5831 u38 38) u102 102),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3005 43),(R (R (R Z6855 u64 64) u94 94) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4304 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1533,(R Z5155 u78 78),Z1533,Z1533⟩,⟨Z2479,Z6082,Z2479,Z2479⟩,⟨(R Z3258 u128 128),(R (R Z7136 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z724,Z4708,Z724,Z724⟩,⟨Z1837,Z5300,Z1837,Z1837⟩,⟨Z2637,(R Z6314 u94 94),Z2637,Z2637⟩,⟨Z3599,(R (R Z7443 u64 64) u128 128),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R (R Z7852 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1101,Z4901,Z1101,Z1101⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5758,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u24 Z2850 24),Z6694,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4132 u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u90 Z1341 90),(R (R Z5035 u38 38) u102 102),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 Z2308 45),Z5865,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3077 u64 64),(R Z6908 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u90 Z501 90),Z4556,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R Z5176 u78 78),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u113 Z2514 113),Z6130,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3357,(R Z7293 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z808,Z4747,Z808,Z808⟩,⟨Z1879,(R Z5376 u84 84),Z1879,Z1879⟩,⟨Z2671,Z6362,Z2671,Z2671⟩,⟨Z3649,(R Z7492 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z152,(R Z3985 u84 84),Z152,Z152⟩,⟨Z1128,(R Z4921 u84 84),Z1128,Z1128⟩,⟨(R u43 Z2221 43),Z5780,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u49 Z2902 49),(R Z6732 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4184 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u27 Z1371 27),Z5056,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2325 109),Z5974,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3113 45),(R Z6962 u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z588 u16 16),Z4584,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1674 u94 94) u128 128),(R (R (R Z5200 u38 38) u84 84) u102 102),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u49 Z2530 49),Z6176,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3451,(R Z7328 u16 16),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4769,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2018,(R Z5399 u84 84),Z2018,Z2018⟩,⟨(R u113 Z2719 113),(R Z6498 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3719,(R (R Z7556 u64 64) u128 128),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3799,(R (R Z7726 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R (R Z985 u84 84) u87 87),Z4810,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2058,Z5475,Z2058,Z2058⟩,⟨(R Z2783 u102 102),(R Z6586 u94 94),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4052 u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u24 (R u23 Z1202 23) 24),(R Z4951 u84 84),(R u24 (R u23 Z1202 23) 24),(R u24 (R u23 Z1202 23) 24)⟩,⟨Z2242,(R (R Z5818 u38 38) u102 102),Z2242,Z2242⟩,⟨Z2983,(R (R Z6805 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z388,Z4247,Z388,Z388⟩,⟨(R u90 Z1455 90),(R Z5093 u78 78),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6034,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7030 u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u45 Z631 45),Z4680,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1781,Z5275,Z1781,Z1781⟩,⟨(R u113 Z2602 113),(R (R Z6260 u16 16) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3550,(R Z7402 u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R Z7792 u94 94),(R u65 Z63 65)⟩,⟨(R u24 Z1008 24),(R (R Z4879 u38 38) u102 102),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2094,Z5497,Z2094,Z2094⟩,⟨Z2827,Z6660,Z2827,Z2827⟩⟩,⟨⟨Z261,Z4112,Z261,Z261⟩,⟨(R u24 Z1219 24),Z5020,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u107 Z2274 107),(R (R Z5835 u38 38) u102 102),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3031 107),(R (R Z6873 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z455,(R Z4312 u84 84),Z455,Z455⟩,⟨(R (R Z1541 u26 26) u29 29),(R Z5161 u78 78),(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,⟨(R Z2485 u128 128),Z6094,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3263,(R (R Z7171 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R Z749 u16 16),Z4715,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1844,Z5305,Z1844,Z1844⟩,⟨Z2647,Z6324,Z2647,Z2647⟩,⟨Z3613,(R Z7454 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1105,(R (R Z4905 u78 78) u84 84),Z1105,Z1105⟩,⟨Z2176,(R (R Z5763 u38 38) u102 102),Z2176,Z2176⟩,⟨(R Z2861 u64 64),Z6702,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z309,(R (R (R Z4158 u38 38) u78 78) u102 102),Z309,Z309⟩,⟨(R u90 Z1348 90),Z5042,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 Z2312 45),Z5869,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3092,(R Z6919 u16 16),Z3092,Z3092⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4560 u38 38) u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1602 93),(R Z5183 u78 78),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2518 113),Z6140,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3376,(R Z7300 u16 16),Z3376,Z3376⟩⟩,⟨⟨Z812,(R Z4751 u78 78),Z812,Z812⟩,⟨Z1884,(R Z5380 u84 84),Z1884,Z1884⟩,⟨(R Z2678 u84 84),Z6384,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3680,Z7523,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z160,Z3992,Z160,Z160⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z4929 u38 38) u102 102),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u43 Z2225 43),Z5784,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2934 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4191 u84 84),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u27 Z1383 27),(R Z5066 u78 78),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨Z2329,Z5990,Z2329,Z2329⟩,⟨(R u109 Z3137 109),Z6969,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z596,Z4602,Z596,Z596⟩,⟨Z1678,(R Z5204 u84 84),Z1678,Z1678⟩,⟨(R u113 Z2550 113),Z6194,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3460,(R (R (R Z7361 u16 16) u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4780,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2025,(R Z5404 u84 84),Z2025,Z2025⟩,⟨Z2731,Z6526,Z2731,Z2731⟩,⟨Z3737,(R Z7599 u94 94),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R (R (R Z7604 u64 64) u94 94) u128 128),(R u1 Z18 1)⟩,⟨(R Z904 u26 26),(R Z4790 u84 84),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z2041,(R Z5409 u84 84),Z2041,Z2041⟩,⟨(R Z2757 u38 38),Z6550,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z167,Z4030,Z167,Z167⟩,⟨(R u24 (R u23 Z1149 23) 24),Z4935,(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨(R u107 Z2230 107),(R (R Z5790 u38 38) u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2960,Z6779,Z2960,Z2960⟩⟩,⟨⟨(R u24 Z359 24),Z4216,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u27 Z1418 27),(R Z5072 u78 78),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2336 45),Z6010,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7005 u94 94),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z611,(R (R Z4624 u38 38) u102 102),Z611,Z611⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5216,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2555 113),Z6218,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3467,(R Z7375 u16 16),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R (R Z7762 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z993,Z4861,Z993,Z993⟩,⟨Z2069,(R (R Z5482 u38 38) u102 102),Z2069,Z2069⟩,⟨Z2795,(R (R (R Z6598 u64 64) u94 94) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z221 65),Z4062,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R u23 Z1207 23) 24),Z4961,(R u24 (R u23 Z1207 23) 24),(R u24 (R u23 Z1207 23) 24)⟩,⟨(R u43 Z2247 43),(R (R Z5824 u38 38) u102 102),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2988 90),(R (R Z6817 u64 64) u128 128),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4284 u38 38) u84 84) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u93 Z1507 93),(R Z5100 u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R Z2457 u16 16),Z6048,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3211,(R Z7054 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4696,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1807,(R (R Z5287 u38 38) u102 102),Z1807,Z1807⟩,⟨(R u113 Z2613 113),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3561,(R Z7414 u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R (R Z7807 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R Z1091 u87 87),Z4887,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z2099 u102 102),Z5503,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R Z2837 u87 87),Z6678,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z273 u38 38),Z4119,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1279 u26 26) u29 29),Z5028,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2294,Z5848,Z2294,Z2294⟩,⟨Z3052,(R Z6885 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z477,Z4350,Z477,Z477⟩,⟨(R u27 (R u23 Z1577 23) 27),(R (R (R Z5168 u38 38) u78 78) u102 102),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u113 Z2507 113),Z6110,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3324,(R (R (R Z7187 u16 16) u64 64) u128 128),Z3324,Z3324⟩⟩,⟨⟨Z756,(R Z4733 u78 78),Z756,Z756⟩,⟨Z1856,Z5310,Z1856,Z1856⟩,⟨Z2654,Z6336,Z2654,Z2654⟩,⟨Z3619,(R (R (R Z7460 u64 64) u94 94) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3973,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1110 24),(R Z4914 u78 78),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2203,Z5769,Z2203,Z2203⟩,⟨(R Z2887 u128 128),Z6713,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z328,(R Z4172 u78 78),Z328,Z328⟩,⟨(R (R u90 Z1356 90) u94 94),Z5049,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 Z2317 109),Z5956,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3101 u128 128),Z6933,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u107 Z547 107),Z4572,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u24 Z1627 24),(R Z5188 u78 78),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u49 Z2523 49),Z6160,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3417,(R Z7310 u16 16),Z3417,Z3417⟩⟩,⟨⟨Z823,(R Z4761 u78 78),Z823,Z823⟩,⟨Z1889,(R (R (R Z5390 u38 38) u84 84) u102 102),Z1889,Z1889⟩,⟨(R u49 Z2692 49),(R Z6416 u94 94),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3696,(R Z7534 u94 94),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R (R Z7617 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u90 Z926 90),(R Z4796 u84 84),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z2047,(R Z5413 u84 84),Z2047,Z2047⟩,⟨Z2769,(R (R Z6565 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z178,Z4036,Z178,Z178⟩,⟨(R u24 (R u23 Z1153 23) 24),(R (R (R Z4944 u38 38) u84 84) u102 102),(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨(R u107 Z2235 107),(R (R Z5795 u38 38) u102 102),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2971 u26 26),Z6788,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u24 Z369 24),Z4226,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u27 Z1422 27),(R (R Z5081 u78 78) u84 84),(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u109 Z2361 109),Z6018,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3176,(R (R Z7015 u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨Z615,(R (R Z4636 u38 38) u102 102),Z615,Z615⟩,⟨(R Z1756 u38 38),Z5220,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2574,(R (R Z6230 u64 64) u128 128),Z2574,Z2574⟩,⟨Z3493,(R Z7389 u16 16),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3831,(R Z7776 u94 94),(R u1 Z40 1)⟩,⟨Z999,Z4866,Z999,Z999⟩,⟨Z2081,(R (R Z5486 u38 38) u102 102),Z2081,Z2081⟩,⟨(R u23 Z2805 23),(R (R Z6626 u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u65 Z231 65),Z4084,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u24 (R u23 Z1211 23) 24),Z4965,(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,⟨(R u43 Z2251 43),(R (R Z5828 u38 38) u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u90 Z2992 90),(R Z6849 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4298 u84 84),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R u93 Z1516 93) u94 94),(R Z5152 u78 78),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨Z2472,Z6070,Z2472,Z2472⟩,⟨(R Z3236 u64 64),Z7069,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4702,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1827 107),(R (R Z5291 u38 38) u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2626,Z6294,Z2626,Z2626⟩,⟨Z3578,Z7419,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z87,Z3868,(R (R Z7836 u64 64) u128 128),Z87⟩,⟨(R u24 Z1098 24),Z4898,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5507,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2841,(R (R Z6688 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4129 u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u90 Z1335 90),(R (R Z5032 u38 38) u102 102),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u45 Z2301 45),Z5861,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3073 u64 64),(R (R Z6900 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u90 Z495 90),Z4366,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u23 Z1581 23),(R Z5173 u78 78),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2511 113),Z6120,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3339,Z7267,Z3339,Z3339⟩⟩,⟨⟨Z774,Z4741,Z774,Z774⟩,⟨Z1870,(R Z5324 u84 84),Z1870,Z1870⟩,⟨Z2665,(R (R Z6348 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3637,(R (R Z7482 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z141,(R Z3980 u78 78),Z141,Z141⟩,⟨Z1114,(R Z4918 u78 78),Z1114,Z1114⟩,⟨(R u43 Z2212 43),Z5775,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2891 u88 88) u128 128),Z6725,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z335,(R Z4181 u78 78),Z335,Z335⟩,⟨(R u27 Z1361 27),Z5053,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2322 109),(R Z5968 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,Z6944,Z3105,Z3105⟩⟩,⟨⟨Z565,Z4580,Z565,Z565⟩,⟨Z1657,(R Z5192 u78 78),Z1657,Z1657⟩,⟨(R u49 Z2527 49),(R Z6170 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3434,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3434,Z3434⟩⟩,⟨⟨(R Z827 u78 78),(R Z4766 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1996,(R (R (R Z5394 u38 38) u84 84) u102 102),Z1996,Z1996⟩,⟨(R u113 Z2713 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3713,(R (R Z7545 u64 64) u128 128),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R (R Z7629 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u27 (R u23 Z954 23) 27),Z4807,(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨Z2055,(R Z5417 u84 84),Z2055,Z2055⟩,⟨Z2778,(R Z6574 u94 94),Z2778,Z2778⟩⟩,⟨⟨Z189,Z4044,Z189,Z189⟩,⟨(R u24 (R u23 Z1157 23) 24),(R Z4948 u84 84),(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨(R u107 Z2239 107),Z5813,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2978,Z6796,Z2978,Z2978⟩⟩,⟨⟨Z383,Z4239,Z383,Z383⟩,⟨Z1433,(R (R Z5085 u78 78) u84 84),Z1433,Z1433⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6028 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3189,Z7022,Z3189,Z3189⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4646 u38 38) u102 102),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1778 u102 102),Z5272,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2579 49),(R Z6244 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3546,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3845,(R Z7782 u94 94),(R u1 Z44 1)⟩,⟨Z1005,(R (R Z4876 u38 38) u102 102),Z1005,Z1005⟩,⟨Z2085,Z5494,Z2085,Z2085⟩,⟨Z2818,Z6640,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z239 65),Z4102,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1215 24),Z5017,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u107 Z2271 107),(R (R Z5832 u38 38) u102 102),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R (R Z6862 u64 64) u128 128),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨Z429,(R Z4305 u84 84),Z429,Z429⟩,⟨Z1535,(R Z5156 u78 78),Z1535,Z1535⟩,⟨(R Z2482 u128 128),Z6086,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3260 u128 128),(R (R (R Z7144 u64 64) u94 94) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4712,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1840,Z5301,Z1840,Z1840⟩,⟨Z2639,(R Z6316 u94 94),Z2639,Z2639⟩,⟨Z3601,Z7447,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1102,Z4902,Z1102,Z1102⟩,⟨Z2155,Z5759,Z2155,Z2155⟩,⟨(R u24 Z2853 24),Z6696,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4149 u78 78),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u90 Z1342 90),Z5036,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2309 45),Z5866,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3078 u64 64),Z6913,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4557 u38 38) u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u27 Z1591 27),(R Z5177 u78 78),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2515 113),Z6132,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3359,(R Z7294 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z809,Z4748,Z809,Z809⟩,⟨Z1880,(R Z5377 u84 84),Z1880,Z1880⟩,⟨Z2675,(R Z6366 u94 94),Z2675,Z2675⟩,⟨Z3651,(R (R Z7500 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z156,(R Z3987 u84 84),Z156,Z156⟩,⟨Z1131,Z4922,Z1131,Z1131⟩,⟨(R u43 Z2222 43),Z5781,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2916,(R (R Z6747 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨Z348,(R Z4188 u78 78),Z348,Z348⟩,⟨(R u27 Z1374 27),(R (R Z5057 u78 78) u84 84),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u109 Z2326 109),Z5976,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3117 45),Z6964,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z589,Z4588,Z589,Z589⟩,⟨(R (R (R Z1675 u88 88) u94 94) u128 128),(R Z5201 u84 84),(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R (R Z1675 u88 88) u94 94) u128 128)⟩,⟨(R u49 Z2531 49),Z6178,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3452,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4774,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2020,(R Z5401 u84 84),Z2020,Z2020⟩,⟨(R u113 Z2720 113),Z6506,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3722,Z7558,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3800,(R Z7733 u94 94),(R u65 Z30 65)⟩,⟨(R (R Z986 u84 84) u91 91),Z4811,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z2059,Z5477,Z2059,Z2059⟩,⟨(R Z2784 u102 102),(R Z6588 u94 94),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R Z193 u84 84),Z4054,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u24 (R u23 Z1203 23) 24),Z4957,(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,⟨(R u43 Z2243 43),(R (R Z5819 u38 38) u102 102),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2984,(R Z6809 u94 94),Z2984,Z2984⟩⟩,⟨⟨Z390,Z4248,Z390,Z390⟩,⟨Z1458,(R (R (R Z5094 u38 38) u78 78) u102 102),Z1458,Z1458⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6038 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7032,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u45 Z633 45),Z4684,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1782 u102 102),Z5276,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2603 113),(R Z6262 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3551,Z7405,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R (R (R Z7793 u64 64) u94 94) u128 128),(R u65 Z64 65)⟩,⟨Z1042,(R (R Z4880 u38 38) u102 102),Z1042,Z1042⟩,⟨Z2095,Z5498,Z2095,Z2095⟩,⟨Z2830,Z6664,Z2830,Z2830⟩⟩,⟨⟨Z268,Z4114,Z268,Z268⟩,⟨(R u24 Z1220 24),Z5023,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u107 Z2275 107),(R (R Z5836 u38 38) u102 102),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3033 107),Z6875,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z459,(R (R Z4338 u38 38) u102 102),Z459,Z459⟩,⟨(R Z1543 u29 29),(R Z5163 u78 78),(R Z1543 u29 29),(R Z1543 u29 29)⟩,⟨(R Z2486 u128 128),(R (R Z6098 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3317,(R (R Z7172 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z750,Z4716,Z750,Z750⟩,⟨Z1847,Z5306,Z1847,Z1847⟩,⟨Z2648,Z6328,Z2648,Z2648⟩,⟨Z3614,(R Z7455 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1106 24),(R Z4906 u78 78),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2177,(R (R Z5764 u38 38) u102 102),Z2177,Z2177⟩,⟨Z2867,(R (R Z6706 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u23 Z310 23),(R (R (R Z4160 u38 38) u78 78) u102 102),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u90 Z1349 90),Z5044,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 Z2313 109),Z5870,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3093,(R (R Z6923 u16 16) u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4562,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1608,(R Z5184 u78 78),Z1608,Z1608⟩,⟨(R u113 Z2519 113),Z6142,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3378,(R Z7302 u16 16),Z3378,Z3378⟩⟩,⟨⟨Z813,(R (R Z4752 u78 78) u84 84),Z813,Z813⟩,⟨Z1885,(R Z5381 u84 84),Z1885,Z1885⟩,⟨(R Z2679 u84 84),Z6386,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3683,Z7525,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z161,Z4010,Z161,Z161⟩,⟨(R Z1144 u88 88),Z4931,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u107 Z2226 107),Z5785,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,(R Z6764 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z352 u87 87),(R Z4192 u84 84),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u27 Z1384 27),(R Z5068 u78 78),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u45 Z2330 45),(R Z5994 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3139 109),(R (R Z6970 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z599,Z4608,Z599,Z599⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5205 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6198 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3462,(R (R Z7362 u16 16) u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4781,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2026,(R Z5405 u84 84),Z2026,Z2026⟩,⟨Z2734,(R (R Z6530 u64 64) u128 128),Z2734,Z2734⟩,⟨Z3756,(R Z7600 u94 94),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R (R Z7611 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R Z905 u26 26),(R (R (R Z4791 u38 38) u84 84) u102 102),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z2043,(R Z5410 u84 84),Z2043,Z2043⟩,⟨(R Z2759 u38 38),Z6554,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z172,Z4032,Z172,Z172⟩,⟨(R u24 (R u23 Z1150 23) 24),Z4936,(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨(R u107 Z2232 107),(R (R Z5791 u38 38) u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2963,Z6780,Z2963,Z2963⟩⟩,⟨⟨(R u24 Z363 24),Z4218,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u27 Z1419 27),(R (R Z5078 u78 78) u84 84),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2339 45),Z6012,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7007 u94 94),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z612,(R (R Z4626 u38 38) u102 102),Z612,Z612⟩,⟨Z1731,Z5217,Z1731,Z1731⟩,⟨(R u113 Z2556 113),Z6220,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3488,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3817,(R (R Z7767 u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R u24 Z994 24),Z4862,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z2073 u38 38),(R (R Z5483 u38 38) u102 102),(R Z2073 u38 38),(R Z2073 u38 38)⟩,⟨(R u23 Z2796 23),(R (R (R Z6599 u64 64) u94 94) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u65 Z225 65),Z4063,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 (R u23 Z1208 23) 24),Z4962,(R u24 (R u23 Z1208 23) 24),(R u24 (R u23 Z1208 23) 24)⟩,⟨(R u43 Z2248 43),(R (R Z5825 u38 38) u102 102),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2989,Z6834,Z2989,Z2989⟩⟩,⟨⟨(R Z402 u88 88),(R Z4292 u84 84),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R u93 Z1513 93) u94 94),(R Z5101 u78 78),(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6062,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3232 u64 64),(R Z7062 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4698,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u107 Z1815 107),(R (R Z5288 u38 38) u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3572,Z7416,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R (R Z7811 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1095,Z4894,Z1095,Z1095⟩,⟨Z2100,Z5504,Z2100,Z2100⟩,⟨(R Z2838 u87 87),Z6680,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z276,Z4120,Z276,Z276⟩,⟨(R u93 (R u90 Z1286 90) 93),(R (R Z5029 u38 38) u102 102),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u45 Z2298 45),Z5854,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3056,Z6887,Z3056,Z3056⟩⟩,⟨⟨(R Z480 u26 26),Z4352,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u27 Z1578 27),(R (R (R Z5169 u38 38) u78 78) u102 102),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2508 113),Z6112,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3326,(R Z7218 u94 94),Z3326,Z3326⟩⟩,⟨⟨Z758,Z4734,Z758,Z758⟩,⟨Z1862,Z5311,Z1862,Z1862⟩,⟨Z2659,Z6338,Z2659,Z2659⟩,⟨Z3620,Z7463,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3975,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1111 24),(R Z4915 u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2204,Z5771,Z2204,Z2204⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z6715 u16 16),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z330,(R Z4174 u78 78),Z330,Z330⟩,⟨(R u90 Z1357 90),Z5050,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u109 Z2319 109),Z5958,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3102,(R Z6937 u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u107 Z551 107),Z4574,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u24 Z1630 24),(R Z5189 u78 78),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u49 Z2524 49),Z6162,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,(R (R Z7311 u16 16) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R Z824 u78 78),(R Z4763 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u109 Z1930 109),(R (R (R Z5391 u38 38) u84 84) u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2693 49),Z6424,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3707,(R (R (R Z7538 u64 64) u94 94) u128 128),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,Z7618,(R u65 Z23 65)⟩,⟨(R u90 Z927 90),(R Z4797 u84 84),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z2048,(R Z5414 u84 84),Z2048,Z2048⟩,⟨Z2771,(R (R Z6566 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z180,Z4041,Z180,Z180⟩,⟨(R u24 (R u23 Z1154 23) 24),(R Z4945 u84 84),(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨(R u107 Z2236 107),Z5802,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2973,Z6790,Z2973,Z2973⟩⟩,⟨⟨(R u24 Z372 24),Z4234,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u27 Z1423 27),(R (R Z5082 u78 78) u84 84),(R u27 Z1423 27),(R u27 Z1423 27)⟩,⟨(R (R Z2381 u78 78) u102 102),Z6020,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R Z3179 u64 64),Z7016,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z616,(R (R Z4640 u38 38) u102 102),Z616,Z616⟩,⟨Z1771,Z5221,Z1771,Z1771⟩,⟨Z2575,(R (R Z6232 u64 64) u128 128),Z2575,Z2575⟩,⟨Z3495,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R Z7777 u94 94),(R u1 Z41 1)⟩,⟨(R u24 Z1000 24),Z4867,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z2082,(R (R Z5487 u38 38) u102 102),Z2082,Z2082⟩,⟨(R u23 Z2807 23),(R (R Z6628 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u65 Z232 65),Z4088,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1212 24),Z5012,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u43 Z2252 43),(R (R Z5829 u38 38) u102 102),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2993,(R Z6850 u94 94),Z2993,Z2993⟩⟩,⟨⟨(R u1 Z414 1),(R Z4300 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u93 Z1517 93) u94 94),(R Z5153 u78 78),(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨Z2474,Z6072,Z2474,Z2474⟩,⟨Z3237,(R Z7086 u94 94),Z3237,Z3237⟩⟩,⟨⟨(R Z694 u16 16),Z4703,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u107 Z1828 107),Z5296,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,Z6296,Z2628,Z2628⟩,⟨Z3579,(R (R Z7422 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3874,(R (R Z7841 u64 64) u128 128),Z88⟩,⟨(R u24 Z1099 24),Z4899,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5753 u38 38) u102 102),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u24 Z2844 24),Z6690,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4130 u78 78),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u90 Z1336 90),(R (R Z5033 u38 38) u102 102),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u45 Z2306 45),Z5863,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3075 u64 64),Z6902,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u90 Z499 90),Z4368,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1582,(R Z5174 u78 78),Z1582,Z1582⟩,⟨(R u113 Z2512 113),Z6126,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3352,(R (R Z7271 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z775,(R (R Z4743 u38 38) u102 102),Z775,Z775⟩,⟨Z1875,(R Z5373 u84 84),Z1875,Z1875⟩,⟨Z2666,Z6352,Z2666,Z2666⟩,⟨Z3639,(R (R Z7485 u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z146,Z3982,Z146,Z146⟩,⟨Z1115,(R Z4919 u78 78),Z1115,Z1115⟩,⟨(R u43 Z2213 43),Z5777,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2892 u88 88) u128 128),Z6727,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z341,(R Z4182 u78 78),Z341,Z341⟩,⟨(R u27 Z1362 27),Z5054,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2323 109),Z5970,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3108 45),(R (R Z6945 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z579,Z4582,Z579,Z579⟩,⟨(R (R Z1672 u88 88) u94 94),(R Z5198 u84 84),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u49 Z2528 49),(R Z6172 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3437,(R (R Z7323 u16 16) u94 94),Z3437,Z3437⟩⟩,⟨⟨Z828,(R Z4767 u78 78),Z828,Z828⟩,⟨Z2015,(R (R (R Z5395 u38 38) u84 84) u102 102),Z2015,Z2015⟩,⟨(R u113 Z2714 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3715,Z7547,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R (R Z7632 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R (R (R Z983 u84 84) u87 87) u91 91),Z4808,(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨Z2056,(R (R Z5465 u38 38) u102 102),Z2056,Z2056⟩,⟨(R Z2781 u102 102),(R Z6578 u94 94),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R Z190 u84 84),Z4048,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u24 (R u23 Z1158 23) 24),(R Z4949 u84 84),(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨(R u107 Z2240 107),Z5815,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2979 90),Z6801,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z384,Z4245,Z384,Z384⟩,⟨(R u90 Z1451 90),(R (R Z5086 u78 78) u84 84),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6030,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3201,(R (R Z7026 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4648 u38 38) u102 102),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1779 u102 102),Z5273,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2588 49),(R Z6254 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3547,Z7398,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R (R (R Z7786 u64 64) u94 94) u128 128),(R u1 Z45 1)⟩,⟨(R u24 Z1006 24),(R (R Z4877 u38 38) u102 102),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2092,Z5495,Z2092,Z2092⟩,⟨Z2819,Z6646,Z2819,Z2819⟩⟩,⟨⟨Z244,Z4104,Z244,Z244⟩,⟨(R u24 Z1217 24),Z5018,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u107 Z2272 107),(R (R Z5833 u38 38) u102 102),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),Z6865,(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4307 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1539,(R (R (R Z5157 u38 38) u78 78) u102 102),Z1539,Z1539⟩,⟨Z2483,Z6090,Z2483,Z2483⟩,⟨(R Z3261 u128 128),Z7149,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4713,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1841,Z5303,Z1841,Z1841⟩,⟨Z2645,Z6318,Z2645,Z2645⟩,⟨Z3602,Z7448,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1103,Z4903,Z1103,Z1103⟩,⟨Z2169,(R (R Z5761 u38 38) u102 102),Z2169,Z2169⟩,⟨(R u24 Z2856 24),(R (R Z6698 u64 64) u128 128),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z300,(R Z4152 u78 78),Z300,Z300⟩,⟨(R u90 Z1343 90),Z5038,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u45 Z2310 45),Z5867,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3080,(R Z6917 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4558 u38 38) u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u23 Z1592 23),(R Z5178 u78 78),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2516 113),(R Z6134 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3373,(R (R Z7298 u16 16) u94 94),Z3373,Z3373⟩⟩,⟨⟨Z810,Z4749,Z810,Z810⟩,⟨Z1882,(R Z5378 u84 84),Z1882,Z1882⟩,⟨(R Z2676 u84 84),Z6372,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3654,Z7517,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z158,(R Z3988 u84 84),Z158,Z158⟩,⟨Z1140,Z4927,Z1140,Z1140⟩,⟨(R u43 Z2223 43),Z5782,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2921 113),Z6749,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4189 u84 84),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u27 Z1381 27),(R Z5058 u78 78),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u109 Z2327 109),Z5980,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3119 45),Z6966,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4592 u38 38) u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1676 u88 88) u128 128),(R Z5202 u84 84),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u49 Z2532 49),Z6184,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3454,(R (R Z7353 u16 16) u94 94),Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4776 u38 38) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2021,(R Z5402 u84 84),Z2021,Z2021⟩,⟨(R u113 Z2725 113),Z6514,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3724,(R (R Z7560 u64 64) u128 128),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3810,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u65 Z31 65)⟩,⟨(R (R Z988 u87 87) u91 91),Z4812,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z2066,Z5478,Z2066,Z2066⟩,⟨(R Z2785 u102 102),(R Z6590 u94 94),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u1 Z195 1),Z4056,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 (R u23 Z1204 23) 24),(R (R Z4958 u38 38) u102 102),(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,⟨(R u43 Z2244 43),(R (R Z5821 u38 38) u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u90 Z2985 90),Z6811,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z392,Z4252,Z392,Z392⟩,⟨(R (R Z1464 u84 84) u91 91),(R Z5096 u78 78),(R (R Z1464 u84 84) u91 91),(R (R Z1464 u84 84) u91 91)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6040 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7033 u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u109 Z657 109),Z4688,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1784,Z5279,Z1784,Z1784⟩,⟨(R u113 Z2604 113),(R Z6264 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3553,Z7406,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R (R (R Z7795 u64 64) u94 94) u128 128),(R u65 Z65 65)⟩,⟨(R Z1067 u29 29),(R (R Z4881 u38 38) u102 102),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R Z2096 u102 102),Z5500,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2834,(R (R Z6670 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R Z270 u38 38),Z4116,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1221 24),Z5024,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u107 Z2276 107),(R (R Z5837 u38 38) u102 102),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3037 107),(R (R Z6877 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z460,(R (R Z4340 u38 38) u102 102),Z460,Z460⟩,⟨(R (R Z1544 u26 26) u29 29),(R (R (R Z5165 u38 38) u78 78) u102 102),(R (R Z1544 u26 26) u29 29),(R (R Z1544 u26 26) u29 29)⟩,⟨(R u49 Z2490 49),(R (R Z6100 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3321,(R Z7173 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z752,Z4720,Z752,Z752⟩,⟨Z1849,Z5307,Z1849,Z1849⟩,⟨Z2650,Z6330,Z2650,Z2650⟩,⟨Z3615,(R Z7456 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1107 24),(R Z4911 u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2178,(R (R Z5765 u38 38) u102 102),Z2178,Z2178⟩,⟨Z2869,(R (R Z6708 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u23 Z314 23),(R Z4166 u78 78),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u90 Z1353 90),Z5046,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2314 109),Z5871,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3098,(R Z6926 u16 16),Z3098,Z3098⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4566,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u93 Z1614 93),(R Z5185 u78 78),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2520 113),Z6148,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3380,(R Z7303 u16 16),Z3380,Z3380⟩⟩,⟨⟨Z820,(R Z4753 u78 78),Z820,Z820⟩,⟨Z1886,(R (R (R Z5382 u38 38) u84 84) u102 102),Z1886,Z1886⟩,⟨(R Z2680 u84 84),Z6394,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3684,Z7526,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z162,Z4012,Z162,Z162⟩,⟨(R (R Z1145 u88 88) u94 94),Z4932,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u107 Z2227 107),Z5786,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2946,(R Z6773 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z353,Z4194,Z353,Z353⟩,⟨(R u27 Z1385 27),(R Z5069 u78 78),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2332 45),Z5997,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7000 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z602,Z4614,Z602,Z602⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5206 u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2552 113),Z6202,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3463,(R (R Z7366 u16 16) u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4782,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2028,(R Z5406 u84 84),Z2028,Z2028⟩,⟨Z2736,(R Z6534 u94 94),Z2736,Z2736⟩,⟨Z3758,(R Z7601 u94 94),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33386 ok33386)
