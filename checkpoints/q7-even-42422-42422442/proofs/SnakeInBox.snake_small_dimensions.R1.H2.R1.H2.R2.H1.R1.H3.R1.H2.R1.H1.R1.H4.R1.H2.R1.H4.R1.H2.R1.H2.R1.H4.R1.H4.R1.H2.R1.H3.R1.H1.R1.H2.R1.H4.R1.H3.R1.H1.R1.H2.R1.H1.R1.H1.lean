import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s39608 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 12348522552) (lf 57349)) (node (lf 1053944578863022218) (lf 900814494077878302) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510062301381) (lf 9150512902146787754038) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 7231916385199915925512) (lf 1941613) (lf 1941613))) (node (node (lf 4899282953) (lf 3408241) (lf 4899282953) (lf 4899282953)) (node (lf 93696104703966975552176150) (lf 9298239963929923944478) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002017000365523092) (lf 9298167925027583557696) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587504) (lf 97866064740366) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1237015) (lf 138551552344104) (lf 1237015) (lf 1237015)) (node (lf 35738356211743) (lf 12483657786) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389402717) (lf 950356287928270862) (lf 8389402717) (lf 8389402717)) (node (lf 136905775456441) (lf 1044932980823097394) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 123708011454623) (lf 1135009371618508858) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893181639) (lf 138550948364346) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 127557509644348) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 8560118003799113007142) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335435) (lf 3457357) (lf 12751192124) (lf 1335435)) (node (lf 1450033) (lf 138549069316126) (lf 1450033) (lf 1450033)) (node (lf 61028197523471) (lf 9298023806540972556346) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 107761266884616) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476787339) (lf 3506553) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925142) (lf 900819985864507432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023635) (lf 9150512914241415659596) (lf 2023635) (lf 2023635)) (node (lf 68727597867109) (lf 134149948997646) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1261056275651919880) (lf 136350985551907) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 35738356228145) (lf 1116992774689718326) (lf 35738356228145) (lf 35738356228145)) (node (lf 778271) (lf 1098994317488193556) (lf 778271) (lf 778271)) (node (lf 16980599019) (lf 12751994942) (lf 16980599019) (lf 16980599019))) (node (node (lf 11611185285) (lf 1116998271643877440) (lf 11611185285) (lf 11611185285)) (node (lf 114912455614661) (lf 113263388508236) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 134154580263028) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 1044928579018129450) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 129755526299716) (lf 9463472261)) (node (lf 11289920813158002606098) (lf 8264979101420431556638) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132505178595533) (lf 8265096210403906191418) (lf 132505178595533) (lf 132505178595533)) (node (lf 1648379043718709326) (lf 936842190377009164) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 2080497671) (lf 819744752982736926) (lf 2080497671) (lf 2080497671)) (node (lf 16711622839) (lf 1135009369000722472) (lf 16711622839) (lf 16711622839)) (node (lf 991321) (lf 9150593983432754987092) (lf 991321) (lf 991321)) (node (lf 16712114405) (lf 11007164452) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550660251) (lf 16644595832) (lf 12550660251) (lf 12550660251)) (node (lf 565315) (lf 927853684967718988) (lf 565315) (lf 565315)) (node (lf 942187) (lf 1062965521677123622) (lf 942187) (lf 942187)) (node (lf 139105000128748) (lf 8560036937906308562980) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 22542605918217) (lf 1135019269370642508) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 136354475212896) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807456308923179341512744) (lf 936826796945555464) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522857) (lf 11811651632) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 9597689991) (lf 9597689991)) (node (lf 16443187349) (lf 9298059819944828796958) (lf 16443187349) (lf 16443187349)) (node (lf 679955) (lf 7600977398250670227520) (lf 679955) (lf 679955)) (node (lf 1657386792662171752) (lf 134149814779916) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 149536802717704) (lf 1597480) (lf 149536802717704) (lf 149536802717704)) (node (lf 102816351084699) (lf 1008918473160097832) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007643) (lf 1062965519663857672) (lf 1007643) (lf 1007643)) (node (lf 2023667) (lf 855777398426681386) (lf 2023667) (lf 2023667))) (node (node (lf 1302559) (lf 1116999922186387510) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 109963377180726) (lf 125908377215173) (lf 125908377215173)) (node (lf 8929278100447367282850) (lf 1044951123972915250) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 127554355527716) (lf 3260675) (lf 3260675))) (node (node (lf 57727649128457) (lf 1135039060579942512) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634004080183119200394) (lf 7600923349557583544374) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117024664621449416) (lf 10738532360) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3359035) (lf 101167015591986) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 8707746009480191049784) (lf 155659)) (node (lf 95119232770189) (lf 1080958479173025822) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 9150539923744552026166) (lf 121510062301325) (lf 121510062301325)) (node (lf 68727060930661) (lf 97865662087176) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 109960357789828) (lf 3506545) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015777091751) (lf 12482723880) (lf 105015777091751) (lf 105015777091751)) (node (lf 680007) (lf 9150503904843137646664) (lf 680007) (lf 680007)) (node (lf 1085497268139327664) (lf 9002839848374808018958) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2080563219) (lf 100067101294627) (lf 2080563219) (lf 2080563219)) (node (lf 106115691405471) (lf 13825835086) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305045) (lf 950367283044712462) (lf 15101305045) (lf 15101305045)) (node (lf 1121531563521933528) (lf 882806692772347960) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 319523) (lf 900825483422752832) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 116561118134336) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 679996) (lf 16443547813) (lf 16443547813)) (node (lf 3195157) (lf 11140562982) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 15838576700) (lf 7158066364012550996100)) (node (lf 7583834161) (lf 7527091324072197799966) (lf 7583834161) (lf 7583834161)) (node (lf 12322920488879339913230) (lf 9150485882748046737466) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104127590573) (lf 129751499767816) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515577) (lf 1008906378532012072) (lf 1515577) (lf 1515577)) (node (lf 2023575) (lf 8855446073854818779212) (lf 2023575) (lf 2023575)) (node (lf 13724936103172250681444) (lf 1062937482922655764) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1261056277933621256) (lf 12215148598) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1441187619047669808) (lf 927843789363068986) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457348696) (lf 14161281084) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2056379) (lf 1704096) (lf 2056379) (lf 2056379))) (node (node (lf 10847144912192706764834) (lf 954873083104755784) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 128106595147913) (lf 136353133035596) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 1062977069569114216) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 8707718980185845383210) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 1071984268622545000) (lf 10000375941)) (node (lf 16308953267) (lf 7379562407478526738462) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 8855446063959214129210) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192090831) (lf 97865930522636) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 86871016292486) (lf 864780749256523806) (lf 86871016292486) (lf 86871016292486)) (node (lf 1531963) (lf 954868679756480552) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 9150666047623862812768) (lf 15101272265) (lf 15101272265)) (node (lf 16980549845) (lf 828753601639153702) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805797005) (lf 878304194132918326) (lf 10805797005) (lf 10805797005)) (node (lf 1630403) (lf 1008919577772163150) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 14161362986) (lf 1990885) (lf 1990885)) (node (lf 139104597410012) (lf 93469494558756) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 57727649128487) (lf 1008922877850550356) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443753096) (lf 138555109113976) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803303) (lf 81372987424776) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260715) (lf 1044949474571255856) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10134610055) (lf 3342697) (lf 10134610055) (lf 10134610055)) (node (lf 134152768077972) (lf 9150503881753393463326) (lf 134152768077972) (lf 134152768077972)) (node (lf 1728659) (lf 9298077853035035983936) (lf 1728659) (lf 1728659)) (node (lf 1657386792527921200) (lf 801728704132038670) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 12013707411) (lf 102265520603176) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998078618) (lf 1008919572671741992) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056413) (lf 950350790235832332) (lf 2056413) (lf 2056413)) (node (lf 16577781943) (lf 801737501433020464) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551960982613777367054) (lf 900822184887795747) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125908377182341) (lf 123157516910646) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258181) (lf 116010825252920) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 765703200144965670) (lf 3326211) (lf 3326211))) (node (node (lf 1400875) (lf 837756396002148382) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 9150449851752004452406) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 90169080578056) (lf 7449960491) (lf 7449960491)) (node (lf 3277117) (lf 104465550524466) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204357) (lf 3408201) (lf 13960151096) (lf 1204357)) (node (lf 130304007577765) (lf 102265185058846) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629901) (lf 9298167919530025418806) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429788191944845590604) (lf 114358336585736) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1006739467) (lf 3228021) (lf 1006739467) (lf 1006739467)) (node (lf 135802102669479) (lf 13825065000) (lf 135802102669479) (lf 135802102669479)) (node (lf 581655) (lf 8855392028460266979400) (lf 581655) (lf 581655)) (node (lf 16846348531) (lf 936856484162600974) (lf 16846348531) (lf 16846348531))) (node (node (lf 10671546503) (lf 107214867365946) (lf 10671546503) (lf 10671546503)) (node (lf 12953575583) (lf 16644407416) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 950350790772703252) (lf 14832804045) (lf 14832804045)) (node (lf 1121531562716496056) (lf 12349341752) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1368227) (lf 927847087293972544) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 138551351017536) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 14161526846) (lf 7986815079) (lf 7986815079)) (node (lf 3375385) (lf 13960003622) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 13960200254) (lf 2483101701)) (node (lf 16107577516) (lf 8855256897381701435422) (lf 16107577516) (lf 16107577516)) (node (lf 131405532717199) (lf 8265060181606887161914) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855504637150434525356) (lf 936826797213990924) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13758472331) (lf 3473789) (lf 13758472331) (lf 13758472331)) (node (lf 3825655849) (lf 864793387331960872) (lf 3825655849) (lf 3825655849)) (node (lf 5973385289) (lf 9298239989218691383372) (lf 5973385289) (lf 5973385289)) (node (lf 16712114419) (lf 127553281785876) (lf 16712114419) (lf 16712114419))) (node (node (lf 3959676955) (lf 13087801408) (lf 3959676955) (lf 3959676955)) (node (lf 106115691323553) (lf 1116994973712973882) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709823844560) (lf 14161313828) (lf 123709823844560) (lf 123709823844560)) (node (lf 68727329366077) (lf 15570567272) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 127005875298439) (lf 1117002671837872200) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107668906181) (lf 131955220676686) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 15839420524) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 127554758180906) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 15973613678) (lf 13221666949)) (node (lf 12416606373) (lf 8265006123018195828766) (lf 12416606373) (lf 12416606373)) (node (lf 8855446076609906966728) (lf 9298239979323086733370) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16040943823) (lf 101164465455116) (lf 16040943823) (lf 16040943823))) (node (node (lf 113260302033030) (lf 954870333990141982) (lf 113260302033030) (lf 113260302033030)) (node (lf 33539064487963) (lf 1135012667535654952) (lf 33539064487963) (lf 33539064487963)) (node (lf 761931) (lf 950336496316022792) (lf 761931) (lf 761931)) (node (lf 8121147507) (lf 1044926383753330726) (lf 8121147507) (lf 8121147507))) (node (node (lf 14832377997) (lf 900827140072210486) (lf 14832377997) (lf 14832377997)) (node (lf 46734143692805) (lf 1117009267364134996) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990887) (lf 950367285326413872) (lf 1990887) (lf 1990887)) (node (lf 16779231470) (lf 801730897652367396) (lf 16779231470) (lf 16779231470))) (node (node (lf 31339370061861) (lf 1080987066810892384) (lf 31339370061861) (lf 31339370061861)) (node (lf 5167996939) (lf 7600896327959819272246) (lf 5167996939) (lf 5167996939)) (node (lf 132506789388489) (lf 801728703729385480) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162419) (lf 127555160834096) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13356032135) (lf 3260781) (lf 13356032135) (lf 13356032135)) (node (lf 31339772796967) (lf 9298086841542593069086) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 9150512907644345892928) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074449) (lf 1098966279539032078) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5704425477) (lf 109962102112296) (lf 5704425477) (lf 5704425477)) (node (lf 68723839311931) (lf 1117009263874179112) (lf 68723839311931) (lf 68723839311931)) (node (lf 1728667) (lf 116007872462860) (lf 1728667) (lf 1728667)) (node (lf 66528306077753) (lf 1044931881311469616) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 105014166282383) (lf 918841538850160698) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412670170696942895236) (lf 105565599039546) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 1062950674377629752) (lf 7315693605) (lf 7315693605)) (node (lf 3547567) (lf 93469628776486) (lf 3547567) (lf 3547567))) (node (node (lf 10994736881380117200906) (lf 954849988058611742) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12249124504285601153036) (lf 8855337975369133785142) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906726091) (lf 8560036922513145774088) (lf 15906726091) (lf 15906726091)) (node (lf 3350935) (lf 129754318340146) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3539273) (lf 130854232637496) (lf 1204359)) (node (lf 1062946280693907620) (lf 116558836432926) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132620) (lf 7600923351756606799930) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 104462731952136) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10403029131) (lf 3408249) (lf 10403029131) (lf 10403029131)) (node (lf 135801968418983) (lf 16643981352) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777863) (lf 9298167929425630068808) (lf 1777863) (lf 1777863)) (node (lf 2007157) (lf 13959806990) (lf 2007157) (lf 2007157))) (node (node (lf 3825393685) (lf 123156845822019) (lf 3825393685) (lf 3825393685)) (node (lf 12819292319) (lf 927841590339813430) (lf 12819292319) (lf 12819292319)) (node (lf 1810637) (lf 116008409333780) (lf 1810637) (lf 1810637)) (node (lf 8389615723) (lf 127554087092284) (lf 8389615723) (lf 8389615723))) (node (node (lf 1315073083908046852) (lf 1080969471201902627) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12101460469257547055112) (lf 123158724870216) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7449927719) (lf 1098994320709419076) (lf 7449927719) (lf 7449927719)) (node (lf 3490073) (lf 8707664936990316838954) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 134153170223166) (lf 4630618117)) (node (lf 32439284424723) (lf 7379535385880762466334) (lf 32439284424723) (lf 32439284424723)) (node (lf 1071971074416623758) (lf 7822347331036307374138) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129856929871) (lf 1044923083876270092) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 13758734477) (lf 107212987236382) (lf 13758734477) (lf 13758734477)) (node (lf 66524816023593) (lf 954865381221548072) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120967257) (lf 9150593980134220103758) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028069) (lf 792723705108496420) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269899) (lf 14228676692) (lf 1269899) (lf 1269899)) (node (lf 106115624272032) (lf 954873083708735560) (lf 106115624272032) (lf 106115624272032)) (node (lf 123709555343520) (lf 116009617293350) (lf 123709555343520) (lf 123709555343520)) (node (lf 14020088513050138345532) (lf 15973220462) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1035927981061849222) (lf 1008918479804039244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311039013001) (lf 131955623329876) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642281) (lf 76974940848136) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227943) (lf 936849889374437424) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 9003083094431732973676) (lf 2617319431)) (node (lf 16443138213) (lf 7822320294045380313118) (lf 16443138213) (lf 16443138213)) (node (lf 1080987069898670280) (lf 7822320312737077985344) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946281) (lf 104463000387596) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3288440841) (lf 1116999920575774750) (lf 3288440841) (lf 3288440841)) (node (lf 94905178124558541550600218) (lf 1008916274136809512) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 680011) (lf 950357387037261832) (lf 680011) (lf 680011)) (node (lf 16712130803) (lf 792727003643379754) (lf 16712130803) (lf 16712130803))) (node (node (lf 120957017735316) (lf 1008906383028650038) (lf 120957017735316) (lf 120957017735316)) (node (lf 97926681115943859833552900) (lf 1135030262943416416) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 950360688390766642) (lf 1925315) (lf 1925315)) (node (lf 137455464202430) (lf 11006345252) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 57728185999397) (lf 1135030262339436640) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772262603) (lf 9150422830154240180278) (lf 15772262603) (lf 15772262603)) (node (lf 1117024664621465828) (lf 114359947821064) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309875) (lf 134152230699056) (lf 3309875) (lf 3309875)))) (node (node (node (lf 73733) (lf 3285391) (lf 73733) (lf 73733)) (node (lf 34638307581975) (lf 8855446048566051340318) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406084) (lf 9150539929242110165056) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856689) (lf 936845489046159374) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1220741) (lf 123158389325864) (lf 1220741) (lf 1220741)) (node (lf 173731159212093) (lf 1117024657037197352) (lf 173731159212093) (lf 173731159212093)) (node (lf 1126020867216195738) (lf 1062965519932293132) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 113643491687329514818043960) (lf 11812470832) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 855771900802187406) (lf 1008908582051905594) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 6912811079) (lf 116560715481146) (lf 6912811079) (lf 6912811079)) (node (lf 15906709733) (lf 14161477688) (lf 15906709733) (lf 15906709733)) (node (lf 3326221) (lf 8560090982201348735014) (lf 3326221) (lf 3326221))) (node (node (lf 837764100167843978) (lf 1134993975837786142) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082829) (lf 8855355989767643299894) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 93467615510536) (lf 16040943787) (lf 16040943787)) (node (lf 3473729) (lf 882806686598266936) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 7231979461982978293816) (lf 90117)) (node (lf 97318390292645) (lf 918828892587393054) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 9298086854736732602422) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930667) (lf 8560081958509419560968) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9195012228) (lf 3441009) (lf 9195012228) (lf 9195012228)) (node (lf 93696104730989123407757334) (lf 9298275992726942973982) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729159) (lf 9150666030031676768320) (lf 729159) (lf 729159)) (node (lf 8892402629997261095088) (lf 828740400788733966) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 253975) (lf 1409059) (lf 253975) (lf 253975)) (node (lf 34638576148511) (lf 12886310976) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820749) (lf 950357387439915022) (lf 6241820749) (lf 6241820749)) (node (lf 136905641238713) (lf 11946688562) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15101075617) (lf 1135014320964337722) (lf 15101075617) (lf 15101075617)) (node (lf 15503794375) (lf 109964048269376) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 129756532932668) (lf 15906676933) (lf 15906676933)) (node (lf 3490065) (lf 101166210285606) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597579) (lf 3490125) (lf 13153894460) (lf 1597579)) (node (lf 4362477609) (lf 6863008537417445982238) (lf 4362477609) (lf 4362477609)) (node (lf 12322920488879339946054) (lf 7527172404258653405242) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104396091565) (lf 1044949471886901256) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624270987) (lf 3539321) (lf 13624270987) (lf 13624270987)) (node (lf 9076626847213796245654) (lf 918834384642424872) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728663) (lf 9298086866831360507980) (lf 1728663) (lf 1728663)) (node (lf 68727597867093) (lf 747685509006147604) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1261056277933637652) (lf 136350985904248) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 35738222010417) (lf 1135007173199233078) (lf 35738222010417) (lf 35738222010417)) (node (lf 1843297) (lf 14161182740) (lf 1843297) (lf 1843297)) (node (lf 16980598971) (lf 13154648132) (lf 16980598971) (lf 16980598971))) (node (node (lf 15369347237) (lf 1135012667535654947) (lf 15369347237) (lf 15369347237)) (node (lf 128106595147973) (lf 116561923440716) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 134154378182751) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 1062942977796046890) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 130855037943876) (lf 10000343173)) (node (lf 11289920815357025861650) (lf 8855274911780210950174) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085573321) (lf 8855392020763685584954) (lf 123709085573321) (lf 123709085573321)) (node (lf 1648379043718676558) (lf 936845488911941644) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 5301854223) (lf 878301993499017246) (lf 5301854223) (lf 5301854223)) (node (lf 136902151184567) (lf 900825483422728232) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272277) (lf 9150666041026793046100) (lf 15101272277) (lf 15101272277)) (node (lf 16712114389) (lf 765703206855852070) (lf 16712114389) (lf 16712114389))) (node (node (lf 12550627475) (lf 16912769148) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 1008918478260535372) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1098994318696153126) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105000128732) (lf 91270471270436) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 57727112241189) (lf 1080977171206242382) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 138553498501216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751456828358694338600) (lf 8559928836122088685576) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162411) (lf 8560145030894435418160) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 10134560903) (lf 10134560903)) (node (lf 16443023509) (lf 7600977379558972555294) (lf 16443023509) (lf 16443023509)) (node (lf 1745107) (lf 8265060184905422045248) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510992432) (lf 738678309348737038) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 149536802701320) (lf 100059182333987) (lf 149536802701320) (lf 149536802701320)) (node (lf 138001260109995) (lf 1080976068271767592) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608356753915930) (lf 1098994316682887176) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577880247) (lf 1044928582776586282) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551960965571011592206) (lf 1135014320695902262) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111478853765) (lf 112162400469046) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 1062965522482430002) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 129753378816036) (lf 3285391) (lf 3285391))) (node (node (lf 57728185999369) (lf 1135043458626453624) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 7822284278442500816950) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 6125057697579801018376) (lf 7449976939) (lf 7449976939)) (node (lf 3178813) (lf 1062947375842558002) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 107764488110136) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 1116987276192055326) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 9298113876334496874550) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930637) (lf 936849886690082824) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13422895238) (lf 3539313) (lf 13422895238) (lf 13422895238)) (node (lf 105015777091735) (lf 12885426216) (lf 105015777091735) (lf 105015777091735)) (node (lf 974931) (lf 9298077857433082495048) (lf 974931) (lf 974931)) (node (lf 7852679219) (lf 101164599672846) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691241495) (lf 100067102187574) (lf 3691241495) (lf 3691241495)) (node (lf 12953575611) (lf 14228488276) (lf 12953575611) (lf 12953575611)) (node (lf 15101305037) (lf 1044951121556996110) (lf 15101305037) (lf 15101305037)) (node (lf 1121531563521933496) (lf 1044936279357980728) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 352291) (lf 900827140743299136) (lf 352291) (lf 352291)) (node (lf 8486430125394151096454) (lf 123158187999296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 1728572) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 8560145025396877279270) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3457359) (lf 15972810812) (lf 1089541)) (node (lf 1369155863667154984) (lf 7600878300367170224158) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 131405666967755) (lf 9298059835337991585850) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307497500845) (lf 130851011411976) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 35737953558569) (lf 1080963973643681832) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108004269683425430) (lf 9150593979034708475980) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 13724936101522781798484) (lf 10738630676) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269787) (lf 13087719478) (lf 1269787) (lf 1269787)) (node (lf 1441187618913452080) (lf 954865387127341114) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 193520556818520) (lf 129756533358700) (lf 193520556818520) (lf 193520556818520)) (node (lf 16846315707) (lf 1062977066146562152) (lf 16846315707) (lf 16846315707))) (node (node (lf 10847144904496058220550) (lf 954873085252239432) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 119311039013061) (lf 138552156323916) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781927) (lf 1099005866588143720) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 104465013653546) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 15570960488) (lf 11074117765)) (node (lf 12550824083) (lf 7527136360068471586846) (lf 12550824083) (lf 12550824083)) (node (lf 132505178579145) (lf 9150593969139103825978) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194343) (lf 828739301277106188) (lf 16175194343) (lf 16175194343))) (node (node (lf 927828394254614662) (lf 900827138461597726) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638710399027) (lf 1008911876090232872) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711950553) (lf 9298240000213807661152) (lf 16711950553) (lf 16711950553)) (node (lf 16443547861) (lf 91270203015206) (lf 16443547861) (lf 16443547861))) (node (node (lf 10403094669) (lf 864791194952532022) (lf 10403094669) (lf 10403094669)) (node (lf 1663171) (lf 1117005968829251662) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 950357389721616432) (lf 1876163) (lf 1876163)) (node (lf 16846348479) (lf 7010555471708161441828) (lf 16846348479) (lf 16846348479))) (node (node (lf 31338833174537) (lf 1080980471888609364) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 7084387493895012302902) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 738678308946083848) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309867) (lf 1062963873080770608) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (node (lf 134152365310100) (lf 9298077834343338311710) (lf 134152365310100) (lf 134152365310100)) (node (lf 1744981) (lf 7822347334334842257472) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 828750301896310798) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 107214866432040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998013082) (lf 1135020364117164072) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810587) (lf 950356287794053132) (lf 1810587) (lf 1810587)) (node (lf 2039929) (lf 828759099197292592) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572064459407374) (lf 900822190994817082) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670172896167502018) (lf 131953610063926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 950367285863284792) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 7010528451209908797478) (lf 3350935) (lf 3350935))) (node (node (lf 1342104577679573002) (lf 864777994169024542) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 12249124504285601153092) (lf 9298023804341949300790) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7181262891) (lf 6494001586253917896712) (lf 7181262891) (lf 7181262891)) (node (lf 3162431) (lf 107764085456946) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 8707908139066776682552) (lf 1335429)) (node (lf 130304007577741) (lf 105563719991326) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 9298239977124063477814) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091627) (lf 1098953083654209544) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2885787659) (lf 3309941) (lf 2885787659) (lf 2885787659)) (node (lf 105015642841255) (lf 14227767336) (lf 105015642841255) (lf 105015642841255)) (node (lf 974871) (lf 9298113886230101524552) (lf 974871) (lf 974871)) (node (lf 16577880243) (lf 107761669537806) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282224791) (lf 112161730093132) (lf 12282224791) (lf 12282224791)) (node (lf 105015911309471) (lf 16912842876) (lf 105015911309471) (lf 105015911309471)) (node (lf 16980353237) (lf 950356288330924052) (lf 16980353237) (lf 16980353237)) (node (lf 1121530463204868280) (lf 104464342564924) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1400995) (lf 927848738507571264) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 112163608428616) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 116012436979780) (lf 7047274567) (lf 7047274567)) (node (lf 3408153) (lf 127554489745446) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 127556100358206) (lf 4630585349)) (node (lf 131954281685164) (lf 9150404802561591132190) (lf 131954281685164) (lf 131954281685164)) (node (lf 1071971074416656582) (lf 8855355991966666555450) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9298240007368015970476) (lf 78074720927756) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112711552835723) (lf 3506557) (lf 112711552835723) (lf 112711552835723)) (node (lf 66524279136297) (lf 900822184887795752) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901717) (lf 9298276018015710412876) (lf 8120901717) (lf 8120901717)) (node (lf 139104664576213) (lf 129752305074196) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3959644171) (lf 13423370312) (lf 3959644171) (lf 3959644171)) (node (lf 106115288670369) (lf 1135009372222488634) (lf 106115288670369) (lf 106115288670369)) (node (lf 1013430876934635680) (lf 950356289538883622) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 14020088513050675347548) (lf 1071986464424575084) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 100066766635142) (lf 1135017070347386952) (lf 100066766635142) (lf 100066766635142)) (node (lf 119310502109321) (lf 136353267253326) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642343) (lf 15973638254) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326245) (lf 134151828045866) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 129757942218856) (lf 13221798021)) (node (lf 12416606357) (lf 8855301933377975222302) (lf 12416606357) (lf 12416606357)) (node (lf 1008921229322191048) (lf 9298276008120105762874) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16040911055) (lf 114358605021196) (lf 16040911055) (lf 16040911055))) (node (node (lf 1006739465) (lf 1008895937332641822) (lf 1006739465) (lf 1006739465)) (node (lf 67624059232307) (lf 918844280247222312) (lf 67624059232307) (lf 67624059232307)) (node (lf 1007709) (lf 950340894362599432) (lf 1007709) (lf 1007709)) (node (lf 8121147495) (lf 1062940782262845478) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832279693) (lf 918834390481076278) (lf 14832279693) (lf 14832279693)) (node (lf 55531042086981) (lf 1135023665873649748) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892547) (lf 1062965522348212272) (lf 1892547) (lf 1892547)) (node (lf 16779231422) (lf 7010564478907416199204) (lf 16779231422) (lf 16779231422))) (node (node (lf 26940786647049) (lf 1080987068958376032) (lf 26940786647049) (lf 26940786647049)) (node (lf 7181295691) (lf 7822257256844736544822) (lf 7181295691) (lf 7181295691)) (node (lf 136904835899593) (lf 828750301493657608) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195187) (lf 129754184122416) (lf 3195187) (lf 3195187)))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34638441930791) (lf 8265096195010743402526) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632852) (lf 9298086860234290741312) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074417) (lf 10738581518) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1243039678052057092) (lf 109964249595944) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 173727132655674) (lf 1080987063388209192) (lf 173727132655674) (lf 173727132655674)) (node (lf 2056395) (lf 950367282910494732) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466164312) (lf 1062946279820984368) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014031999119) (lf 927843788759089210) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670172895966150788) (lf 109963645616186) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 1062965522885083192) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 6789194543922755797030) (lf 3178765) (lf 3178765))) (node (node (lf 102815948431499) (lf 1008893184392364062) (lf 102815948431499) (lf 102815948431499)) (node (lf 12249124504285601103884) (lf 9150485880549023481910) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15906726059) (lf 91268592222216) (lf 15906726059) (lf 15906726059)) (node (lf 3375425) (lf 130853829984306) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3293515) (lf 134152767569976) (lf 1335431)) (node (lf 1062946280693907596) (lf 123155906297886) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854107422429315212) (lf 7822284280641524072506) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091621) (lf 936856483759947784) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476770955) (lf 3424633) (lf 11476770955) (lf 11476770955)) (node (lf 135802505322663) (lf 16912449576) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023641) (lf 9298239987019668127816) (lf 2023641) (lf 2023641)) (node (lf 68727597867123) (lf 9003056021156922195982) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3825393673) (lf 123158389948512) (lf 3825393673) (lf 3825393673)) (node (lf 864796144299327646) (lf 954863188104085558) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 2072797) (lf 116012436586516) (lf 2072797) (lf 2072797)) (node (lf 8389615675) (lf 134151156957244) (lf 8389615675) (lf 8389615675))) (node (node (lf 1315106069458231330) (lf 1080969474624847936) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 99135754527523827993837576) (lf 131954818023496) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7986798631) (lf 14161576004) (lf 7986798631) (lf 7986798631)) (node (lf 3522841) (lf 97867943788586) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 1044949475913433156) (lf 2483200005)) (node (lf 63225878470707) (lf 7527109338470707314718) (lf 63225878470707) (lf 63225878470707)) (node (lf 1071970524325265550) (lf 8855364999165921312826) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13503521126143666995278) (lf 10738565132) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 918828891447050372) (lf 94568940027934) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8120705081) (lf 1008908577555300392) (lf 8120705081) (lf 8120705081)) (node (lf 794713) (lf 9298167932724164952142) (lf 794713) (lf 794713)) (node (lf 139104933028053) (lf 828752502127525924) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1532059) (lf 15033720928) (lf 1532059) (lf 1532059)) (node (lf 106115624206496) (lf 1008916279237279816) (lf 106115624206496) (lf 106115624206496)) (node (lf 843877) (lf 950367284655325222) (lf 843877) (lf 843877)) (node (lf 14020088509751603462204) (lf 16375873652) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1035927981061849222) (lf 1080976073842098252) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035209) (lf 136353669906516) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129453998121) (lf 720654014831771656) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326247) (lf 8560118009296671146032) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764803079) (lf 3228003) (lf 130857722298476) (lf 4764803079)) (node (lf 16443138197) (lf 8265042151815214858270) (lf 16443138197) (lf 16443138197)) (node (lf 1080987069898653896) (lf 8855337980866691924032) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946225) (lf 13959790604) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 149534520999944) (lf 1134996726899245086) (lf 149534520999944) (lf 149534520999944)) (node (lf 105015911276715) (lf 1080973869248479272) (lf 105015911276715) (lf 105015911276715)) (node (lf 679963) (lf 950360685572194312) (lf 679963) (lf 679963)) (node (lf 2040055) (lf 801734202898137130) (lf 2040055) (lf 2040055))) (node (node (lf 120957017735308) (lf 1008913531129298998) (lf 120957017735308) (lf 120957017735308)) (node (lf 117111747322053) (lf 1135043457082949752) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 116010422599730) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 8560145024297365651492) (lf 3162371) (lf 3162371))) (node (node (lf 57727112224777) (lf 1135030264486920288) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 9297996782744185028662) (lf 13758980235) (lf 13758980235)) (node (lf 1080992019110461640) (lf 1044923083607834632) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3359031) (lf 828760191998033970) (lf 3359031) (lf 3359031)))) (node (node (node (lf 335881) (lf 3309935) (lf 335881) (lf 335881)) (node (lf 93694038668630720082395158) (lf 9150593953745941037086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8117540287063797563540) (lf 9298113881832055013440) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057660081) (lf 8707655914397899292686) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14295408773) (lf 131952334995496) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 1135039055815114792) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 1098994316951322636) (lf 1810525) (lf 1810525)) (node (lf 13872496543862660726840) (lf 828760198708920370) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 855771350710796430) (lf 1008913531397734458) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 6912860231) (lf 123157785346106) (lf 6912860231) (lf 6912860231)) (node (lf 16443580645) (lf 116011227922492) (lf 16443580645) (lf 16443580645)) (node (lf 3375377) (lf 97867675353126) (lf 3375377) (lf 3375377))) (node (node (lf 1053944578930204834) (lf 11544018974) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130305886871749) (lf 9150503894947532996662) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 6567833598545164107784) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 114361557811256) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 9002866893062316474424) (lf 155653)) (node (lf 97318390292621) (lf 954857689606422558) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 8265096208204882935862) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722712141) (lf 96766150443016) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 109960357789828) (lf 3457393) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015777091763) (lf 1409064) (lf 105015777091763) (lf 105015777091763)) (node (lf 974937) (lf 9298239982621621616704) (lf 974937) (lf 974937)) (node (lf 1085498367919390896) (lf 7231952417295469838350) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 188423) (lf 1409187) (lf 188423) (lf 188423)) (node (lf 1432179870104240182) (lf 13423181896) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 8389369941) (lf 950360685974847502) (lf 8389369941) (lf 8389369941)) (node (lf 136905641107641) (lf 101165807665208) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 123158188531870) (lf 900825483422728227) (lf 123158188531870) (lf 123158188531870)) (node (lf 13490512007) (lf 112163071557696) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 130856044576828) (lf 15906676901) (lf 15906676901)) (node (lf 3522833) (lf 855775192826740774) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3359055) (lf 1703996) (lf 1335443)) (node (lf 62126769446953) (lf 7084369466302363254814) (lf 62126769446953) (lf 62126769446953)) (node (lf 12322848423038629232654) (lf 7822320309438543102010) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 132507057627309) (lf 13959757832) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11476885643) (lf 3187075) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651826838) (lf 927841584031383592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023623) (lf 8265096220299510841420) (lf 2023623) (lf 2023623)) (node (lf 66528306045013) (lf 792721505279934484) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10330573028832359645192) (lf 136350985551939) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1441187619047702584) (lf 900822191598796858) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348696) (lf 116010289201200) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2056435) (lf 127557308776552) (lf 2056435) (lf 2056435))) (node (node (lf 1026915284114751620) (lf 1135012667535679552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 123158993305676) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 1704019) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 11408998442) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074084997) (lf 3539291) (lf 134153572876356) (lf 11074084997)) (node (lf 12550856883) (lf 9150422816960100646942) (lf 12550856883) (lf 12550856883)) (node (lf 132505178595529) (lf 9150539925943575281722) (lf 132505178595529) (lf 132505178595529)) (node (lf 1648378493627318350) (lf 96766418878476) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 113810124955787) (lf 837759151492251678) (lf 113810124955787) (lf 113810124955787)) (node (lf 16711688377) (lf 918839882200645672) (lf 16711688377) (lf 16711688377)) (node (lf 14564368585) (lf 9298239993616737894484) (lf 14564368585) (lf 14564368585)) (node (lf 139104664461525) (lf 792724804620124198) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12550627467) (lf 16913031292) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 1117004869317623884) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 14161330214) (lf 1892581) (lf 1892581)) (node (lf 139105000063196) (lf 6567806592340562624548) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 31339370061863) (lf 1080977173353726030) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262138234951729288) (lf 136355548954736) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487591464) (lf 78074452492296) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3195179) (lf 104465416306736) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208302727) (lf 3228009) (lf 11208302727) (lf 11208302727)) (node (lf 101167016476820) (lf 8265060166213724373022) (lf 101167016476820) (lf 101167016476820)) (node (lf 1728707) (lf 8855355995265201438784) (lf 1728707) (lf 1728707)) (node (lf 1657386792662171696) (lf 765699907113009166) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 3422724115) (lf 100066497314856) (lf 3422724115) (lf 3422724115)) (node (lf 855786745484361882) (lf 1117004865827602472) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810643) (lf 14161084424) (lf 1810643) (lf 1810643)) (node (lf 2023655) (lf 1098971778305130538) (lf 2023655) (lf 2023655))) (node (node (lf 10551960982613777399830) (lf 864793393975787578) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907571875973) (lf 113261912113206) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315726437) (lf 1098994319501459506) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 130852890460196) (lf 3293443) (lf 3293443))) (node (node (lf 89464347790445215167578120) (lf 10603528222) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 59928551710789) (lf 8265006136212335362102) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742795) (lf 6493992579054663139336) (lf 7315742795) (lf 7315742795)) (node (lf 3195197) (lf 11945869362) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 1044949475108126776) (lf 1106053)) (node (lf 130303739125901) (lf 1135001674701570078) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629957) (lf 8855446061760190873654) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788193594314408036) (lf 8560117987306438590472) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13422895236) (lf 3424627) (lf 13422895236) (lf 13422895236)) (node (lf 135802505339063) (lf 13422362664) (lf 135802505339063) (lf 135802505339063)) (node (lf 679959) (lf 9298086864632337252424) (lf 679959) (lf 679959)) (node (lf 111830139851395719213236274) (lf 9529950222) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10671546515) (lf 107214598930486) (lf 10671546515) (lf 10671546515)) (node (lf 106115691372703) (lf 15033794656) (lf 106115691372703) (lf 106115691372703)) (node (lf 16980386013) (lf 1098994317085540366) (lf 16980386013) (lf 16980386013)) (node (lf 1121531563521802424) (lf 1062950677867495480) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 417827) (lf 918839882200670272) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 131954281152576) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 778300) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 104464745218086) (lf 3293461) (lf 3293461)))) (node (node (node (lf 872488965) (lf 3539279) (lf 16375513148) (lf 872488965)) (node (lf 132504104607917) (lf 7822239229252087496734) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912858300559) (lf 7600977394952135344186) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127393965) (lf 134149546344456) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1207006482449645572) (lf 3416479) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 4362543159) (lf 1116992771199516712) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 9298167931624653324364) (lf 1777753) (lf 1777753)) (node (lf 139104933028083) (lf 96766955749396) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2080595987) (lf 12483584058) (lf 2080595987) (lf 2080595987)) (node (lf 106115691389105) (lf 1008908582655885370) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709890896033) (lf 1310803) (lf 123709890896033) (lf 123709890896033)) (node (lf 16846250171) (lf 1071984265401319528) (lf 16846250171) (lf 16846250171))) (node (node (lf 88859811120682653817520134) (lf 1008916280780783688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035269) (lf 116562057658446) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 15570985064) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 107763548586026) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 1071986467645800556) (lf 13221601413)) (node (lf 16308986035) (lf 7600923336363444011038) (lf 16308986035) (lf 16308986035)) (node (lf 132506252353741) (lf 9298167921729048674362) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192058063) (lf 936849886958518284) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113259295359110) (lf 918823944785068062) (lf 113259295359110) (lf 113259295359110)) (node (lf 34638710399019) (lf 1080969471201902632) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711885001) (lf 9298276029010826690656) (lf 16711885001) (lf 16711885001)) (node (lf 9298276040563618513108) (lf 882796797167697958) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10805747853) (lf 878307492667850806) (lf 10805747853) (lf 10805747853)) (node (lf 1613893) (lf 1008922876307046484) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 950360688256548912) (lf 1876131) (lf 1876131)) (node (lf 16846282943) (lf 8560081973902582349860) (lf 16846282943) (lf 16846282943))) (node (node (lf 57728185999399) (lf 1117009268907638868) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302231115) (lf 7379535399074901999670) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 765699906710355976) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326251) (lf 1071971072335527984) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355835527) (lf 3195245) (lf 13355835527) (lf 13355835527)) (node (lf 134152767963284) (lf 7822347315643144585246) (lf 134152767963284) (lf 134152767963284)) (node (lf 64327135043605) (lf 8265069192104676802624) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 87970460172302) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220629) (lf 105557411561507) (lf 1220629) (lf 1220629)) (node (lf 1126002723126591642) (lf 1008922871206674472) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728715) (lf 950357387305697292) (lf 1728715) (lf 1728715)) (node (lf 66528440393833) (lf 96767761154096) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88521357582479) (lf 900827140340645946) (lf 88521357582479) (lf 88521357582479)) (node (lf 7822338331541218279556) (lf 136351656640566) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852630117) (lf 116012436881464) (lf 7852630117) (lf 7852630117)) (node (lf 3482023) (lf 7231889380094826070054) (lf 3482023) (lf 3482023))) (node (node (lf 1342130966965346338) (lf 900806791724859422) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 12249052438445024641036) (lf 7822320307239519846454) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040960235) (lf 6567788562548890320904) (lf 16040960235) (lf 16040960235)) (node (lf 3211583) (lf 13960101938) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 127555697705016) (lf 1597573)) (node (lf 130303739076749) (lf 109961766567966) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 9298276005921082507318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873069) (lf 9127297032) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2885804043) (lf 3252619) (lf 2885804043) (lf 2885804043)) (node (lf 105015642841239) (lf 15033172008) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038938879508502) (lf 8855446071655795523656) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315699) (lf 1044949472289554446) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 123156845821987) (lf 12282159239) (lf 12282159239)) (node (lf 12819325111) (lf 837769597792239670) (lf 12819325111) (lf 12819325111)) (node (lf 1810645) (lf 950357387842568212) (lf 1810645) (lf 1810645)) (node (lf 2056315) (lf 107762877497404) (lf 2056315) (lf 2056315))) (node (node (lf 1466531) (lf 1008911880586788928) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 113263120072776) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 1044951125180874820) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 130853024677926) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3473749) (lf 129755123646526) (lf 1409392645)) (node (lf 16107700401) (lf 9297978755151535980574) (lf 16107700401) (lf 16107700401)) (node (lf 936862535504150670) (lf 9150503897146556252218) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9298240007367613317292) (lf 6493920523659648335884) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11610988677) (lf 3539325) (lf 11610988677) (lf 11610988677)) (node (lf 8120639543) (lf 918836583665713192) (lf 8120639543) (lf 8120639543)) (node (lf 729173) (lf 9150539936938691559502) (lf 729173) (lf 729173)) (node (lf 16980549875) (lf 134150351650836) (lf 16980549875) (lf 16980549875))) (node (node (lf 1302683) (lf 13691805772) (lf 1302683) (lf 1302683)) (node (lf 869299194036617376) (lf 918844286689706056) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709823844512) (lf 950357389050527782) (lf 123709823844512) (lf 123709823844512)) (node (lf 14020088513050675347516) (lf 1099008062188847212) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 126456052375714) (lf 927853686511222860) (lf 126456052375714) (lf 126456052375714)) (node (lf 128106595131529) (lf 138552290541646) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642341) (lf 16376291444) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162407) (lf 97868346441776) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3539297) (lf 130857453863016) (lf 1105927)) (node (lf 16443187379) (lf 9150449838557864919070) (lf 16443187379) (lf 16443187379)) (node (lf 1080978823360118984) (lf 7527172407557188288576) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1080995317913796814) (lf 9395732492) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3288457229) (lf 1008913529518686238) (lf 3288457229) (lf 3288457229)) (node (lf 34638576115755) (lf 927851479636181032) (lf 34638576115755) (lf 34638576115755)) (node (lf 761883) (lf 950350789967396872) (lf 761883) (lf 761883)) (node (lf 8121147447) (lf 1098969579281874982) (lf 8121147447) (lf 8121147447))) (node (node (lf 87971266199692) (lf 918841538581725238) (lf 87971266199692) (lf 87971266199692)) (node (lf 97926681079912863791333380) (lf 1080987067414872160) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 1098994319367241776) (lf 1892515) (lf 1892515)) (node (lf 16779165886) (lf 97867541135396) (lf 16779165886) (lf 16779165886))) (node (node (lf 57727649128485) (lf 1117015863829921888) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291179273090748661770) (lf 8264979114614571089974) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803273) (lf 87970057519112) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227955) (lf 9003083061446384140336) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (node (lf 34638307680295) (lf 8855392005370522796062) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771141) (lf 8265096213702441074752) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507191877809) (lf 90169483231246) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220755) (lf 112163272884264) (lf 1220755) (lf 1220755)) (node (lf 1423205656265465914) (lf 1117015860944044072) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1663131) (lf 116012436520972) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466164280) (lf 1071953479075741744) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 720663361889681550) (lf 954865381221548067) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1630279) (lf 112162668904506) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 1071972722139840568) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 8560081975002093977638) (lf 3244301) (lf 3244301))) (node (node (lf 129205167038635) (lf 1080950779504033822) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082885) (lf 9298059833138968330294) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846282987) (lf 6494019600652427411464) (lf 16846282987) (lf 16846282987)) (node (lf 3408193) (lf 134152364916786) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 1044939574134423612) (lf 1597575)) (node (lf 1062944631225090188) (lf 131951999451166) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898083468) (lf 8855301948771138011194) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057823949) (lf 8560172030501967134728) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 7010591510958326464662) (lf 837769590141796392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777815) (lf 9298276015816687157320) (lf 1777815) (lf 1777815)) (node (lf 66528306159701) (lf 127552879132686) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3825377289) (lf 131952939393136) (lf 3825377289) (lf 3825377289)) (node (lf 1581121) (lf 1008906383632629814) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 1044951121959649300) (lf 794719) (lf 794719)) (node (lf 2072827) (lf 1310780) (lf 2072827) (lf 2072827))) (node (node (lf 10773348921001831055364) (lf 1080969471201927232) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12101532535098123534344) (lf 136352864600136) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 6912794663) (lf 129756533751916) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 8707691958588081111082) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 13960249412) (lf 4630683653)) (node (lf 11289668611578869858322) (lf 7600896314765679738910) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 114912858317001) (lf 9150512904345811009594) (lf 114912858317001) (lf 114912858317001)) (node (lf 1648379043718709350) (lf 90169349013516) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 1171471) (lf 107213927727134) (lf 1171471) (lf 1171471)) (node (lf 8120639529) (lf 1080966172666970152) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 9150666037728258162766) (lf 8120901705) (lf 8120901705)) (node (lf 16980582645) (lf 90170691387428) (lf 16980582645) (lf 16980582645))) (node (node (lf 10671579283) (lf 15033983072) (lf 10671579283) (lf 10671579283)) (node (lf 106115221553312) (lf 1080973873275338824) (lf 106115221553312) (lf 106115221553312)) (node (lf 876645) (lf 116012436733990) (lf 876645) (lf 876645)) (node (lf 139105067245805) (lf 6272640672762163413028) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 26940786663461) (lf 1117004870861127756) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906121) (lf 138552693194836) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500509225) (lf 6051171642093026263048) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424553) (lf 101166881374256) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 134156257230956) (lf 2617368583)) (node (lf 12416491669) (lf 8855337962174994251806) (lf 12416491669) (lf 12416491669)) (node (lf 696403) (lf 9150485886046581620800) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 127552744914956) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1225005487863463944) (lf 1135014319085289502) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 105015911211163) (lf 1117002666804314152) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007691) (lf 116007604027400) (lf 1007691) (lf 1007691)) (node (lf 16712130791) (lf 828755800662409258) (lf 16712130791) (lf 16712130791))) (node (node (lf 120956615032972) (lf 1080963977066709046) (lf 120956615032972) (lf 120956615032972)) (node (lf 125907840344261) (lf 102266795671606) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 950367285460631602) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 104464611000356) (lf 3227907) (lf 3227907))) (node (node (lf 31339370061833) (lf 1117024659922944112) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772278987) (lf 7379562420672666271798) (lf 15772278987) (lf 15772278987)) (node (lf 1117020816129425608) (lf 1062937482117349384) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424567) (lf 7010591508201761865778) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598025) (lf 3342703) (lf 598025) (lf 598025)) (node (lf 93696104730989123407855654) (lf 9298167906335885885470) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406036) (lf 8855446067257749012544) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132506789224625) (lf 96766553096206) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1745045) (lf 131954482479144) (lf 1745045) (lf 1745045)) (node (lf 35738356244535) (lf 1135043453861691432) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 14161117196) (lf 6510321749) (lf 6510321749)) (node (lf 13872496542763149099064) (lf 97867272781874) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12953329823) (lf 1080971125435793466) (lf 12953329823) (lf 12953329823)) (node (lf 5302181895) (lf 131953878499386) (lf 5302181895) (lf 5302181895)) (node (lf 15638241477) (lf 116011630624828) (lf 15638241477) (lf 15638241477)) (node (lf 3408145) (lf 828753594928267302) (lf 3408145) (lf 3408145))) (node (node (lf 1053936882281627786) (lf 819749700785061918) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 112713566560397) (lf 9298077847537477845046) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 6789194527430081380360) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 1062950674377441336) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 104465953177656) (lf 90119)) (node (lf 130304007577771) (lf 1008900885134966814) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960662733) (lf 8855392018564662329398) (lf 130306960662733) (lf 130306960662733)) (node (lf 68726792478797) (lf 8560090965708674318344) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 109960357789828) (lf 3482023) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107957927) (lf 12214255656) (lf 101717107957927) (lf 101717107957927)) (node (lf 729111) (lf 9298276011418640646208) (lf 729111) (lf 729111)) (node (lf 1085498367650955440) (lf 936849887092736014) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 450583) (lf 1597612) (lf 450583) (lf 450583)) (node (lf 106115691405495) (lf 13691617356) (lf 106115691405495) (lf 106115691405495)) (node (lf 8389369933) (lf 116008006680590) (lf 8389369933) (lf 8389369933)) (node (lf 136904835801273) (lf 855785095008075832) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 303139) (lf 900825489529700416) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 113262583201856) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 134154579509308) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 1044926379994873894) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3408207) (lf 15570108476) (lf 1597587)) (node (lf 7583703081) (lf 7379517371482252951582) (lf 7583703081) (lf 7583703081)) (node (lf 12322920488879339945998) (lf 8855337977568157040698) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104127590605) (lf 127552476479496) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624500363) (lf 3219847) (lf 13624500363) (lf 13624500363)) (node (lf 9076653868811560468630) (lf 954863182198259752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1630359) (lf 9298113888429124780108) (lf 1630359) (lf 1630359)) (node (lf 68727329300565) (lf 1044923084413141012) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1261056277933637640) (lf 136352529481848) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1441187619047702576) (lf 918836590108311610) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348696) (lf 116010826072120) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2056427) (lf 129756332032108) (lf 2056427) (lf 2056427))) (node (node (lf 10846928731713944436742) (lf 918844288233209928) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 114912455614601) (lf 131955086458956) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 1728720) (lf 16577847527) (lf 16577847527)) (node (lf 3522847) (lf 8560145027595900534826) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 1062977069367787624) (lf 13221568645)) (node (lf 12282388627) (lf 9297996769550045495326) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353743) (lf 9298113878533520130106) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194347) (lf 6789203536828359393292) (lf 16175194347) (lf 16175194347))) (node (node (lf 113810124955783) (lf 878304192522305566) (lf 113810124955783) (lf 113810124955783)) (node (lf 136352328261814) (lf 927847081589604392) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711885013) (lf 9298276022413756923988) (lf 16711885013) (lf 16711885013)) (node (lf 16980549861) (lf 801732003874881574) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805797013) (lf 837769597188259894) (lf 10805797013) (lf 10805797013)) (node (lf 1614019) (lf 1135019267827138636) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 116012436766762) (lf 1925349) (lf 1925349)) (node (lf 1139548161054703836) (lf 765702100633337892) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 26940786663433) (lf 1135020366734786638) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769480) (lf 138554572243056) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205353373736) (lf 666607515668217864) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3244331) (lf 107763951239216) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 13355786375) (lf 13355786375)) (node (lf 134152768077988) (lf 8855355976573503766558) (lf 134152768077988) (lf 134152768077988)) (node (lf 1990867) (lf 9150503900445091135552) (lf 1990867) (lf 1990867)) (node (lf 1657386792662138928) (lf 792721504877281294) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10134659219) (lf 107214597963816) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078634) (lf 1135019264605519912) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810635) (lf 950340894631034892) (lf 1810635) (lf 1810635)) (node (lf 2023607) (lf 11409817642) (lf 2023607) (lf 2023607))) (node (node (lf 10551960982613777399822) (lf 878307492936286266) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377247941) (lf 116560447045686) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 14161428530) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 134151425392676) (lf 3318163) (lf 3318163))) (node (node (lf 89464347826477860678565896) (lf 819741997224230942) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 42336231399437) (lf 8855301946572114755638) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 8560027915313891016712) (lf 7315742763) (lf 7315742763)) (node (lf 3244349) (lf 8707718984583891894322) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1138821) (lf 3375433) (lf 1062963873617641528) (lf 1138821)) (node (lf 97318390243469) (lf 100066161770526) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 9150593966940080570422) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429734148749317144652) (lf 101164197019656) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1138699) (lf 3178869) (lf 1138699) (lf 1138699)) (node (lf 101717107859607) (lf 13690830888) (lf 101717107859607) (lf 101717107859607)) (node (lf 974919) (lf 8265096218100487585864) (lf 974919) (lf 974919)) (node (lf 16443662515) (lf 104463134605326) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 102266125443130) (lf 12282159251) (lf 12282159251)) (node (lf 12953575607) (lf 16107536496) (lf 12953575607) (lf 12953575607)) (node (lf 1843421) (lf 14161133582) (lf 1843421) (lf 1843421)) (node (lf 9187586568371679461560) (lf 1098979474886524984) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1351843) (lf 927847081589604387) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 136352327729216) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 116012436930622) (lf 7449944167) (lf 7449944167)) (node (lf 3326229) (lf 8560172046994641551398) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 8560172060188781084734) (lf 1409359877)) (node (lf 12886352044) (lf 8264961087021922041886) (lf 12886352044) (lf 12886352044)) (node (lf 131405666967695) (lf 7822338323837052616762) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298240007368016167116) (lf 720654015100207116) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11610988683) (lf 3441021) (lf 11610988683) (lf 11610988683)) (node (lf 66524816023607) (lf 1135007169977434152) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288981) (lf 9150666036628746534988) (lf 6510288981) (lf 6510288981)) (node (lf 136905641320661) (lf 9932603412) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 2080595979) (lf 13087752250) (lf 2080595979) (lf 2080595979)) (node (lf 106115691389089) (lf 1080966176693944378) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709622460577) (lf 1728672) (lf 123709622460577) (lf 123709622460577)) (node (lf 2072701) (lf 1099005863165591656) (lf 2072701) (lf 2072701))) (node (node (lf 10847144912192639614982) (lf 1080973874818842696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455598217) (lf 123159127523406) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 1099008065611399276) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260709) (lf 13960036394) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074183301) (lf 3473761) (lf 15839395948) (lf 11074183301)) (node (lf 8929061901273685835922) (lf 7822284265248361283614) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132506252353737) (lf 9150666026733141884986) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194319) (lf 8707691942095406694412) (lf 16175194319) (lf 16175194319))) (node (node (lf 113260302033034) (lf 918841536971112478) (lf 113260302033034) (lf 113260302033034)) (node (lf 33539064487979) (lf 1116998268757737512) (lf 33539064487979) (lf 33539064487979)) (node (lf 1117015867454554312) (lf 9298276037806919712880) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2023543) (lf 114360350670886) (lf 2023543) (lf 2023543))) (node (node (lf 14832378005) (lf 900819991971561526) (lf 14832378005) (lf 14832378005)) (node (lf 46734412161093) (lf 1080980470345105492) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 116010288382000) (lf 1925351) (lf 1925351)) (node (lf 16577847487) (lf 96768029491236) (lf 16577847487) (lf 16577847487))) (node (node (lf 57727112241161) (lf 1135023667417153620) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181279307) (lf 7527109351664846848054) (lf 7181279307) (lf 7181279307)) (node (lf 136905372803301) (lf 792721504474628104) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211569) (lf 13960085552) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 9150512888952648220702) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 8855365002464456196160) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107185) (lf 855771899660582926) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5704425491) (lf 105564055535656) (lf 5704425491) (lf 5704425491)) (node (lf 9224227823600260169882) (lf 1080980466318344232) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056403) (lf 950360685840629772) (lf 2056403) (lf 2056403)) (node (lf 66528440295481) (lf 882802294725836848) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 105014166282391) (lf 918836589504331834) (lf 105014166282391) (lf 105014166282391)) (node (lf 8412634141899923931268) (lf 138550679928886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 1044951124375568440) (lf 7315693637) (lf 7315693637)) (node (lf 3514795) (lf 8560054953404329705510) (lf 3514795) (lf 3514795))) (node (node (lf 1342130965958639626) (lf 918821190502776862) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 12249124496039062568972) (lf 8265042165009354391606) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16846266603) (lf 6789149491433807593480) (lf 16846266603) (lf 16846266603)) (node (lf 3244351) (lf 127555295051826) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1138823) (lf 3490121) (lf 129754720993336) (lf 1138823)) (node (lf 792728653582860428) (lf 112160789856286) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707800064226900869260) (lf 7379562422871689527354) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639725) (lf 9002866866674037407752) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9597722763) (lf 3375481) (lf 9597722763) (lf 9597722763)) (node (lf 135802505322675) (lf 16107044904) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777875) (lf 9150593976835685220424) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 1062963870799069198) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 819742003734659206) (lf 123156846370912) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819325087) (lf 918834391085056054) (lf 12819325087) (lf 12819325087)) (node (lf 16980353229) (lf 950360686377500692) (lf 16980353229) (lf 16980353229)) (node (lf 8389615731) (lf 13959954492) (lf 8389615731) (lf 8389615731))) (node (node (lf 1351717) (lf 1008913531800387648) (lf 1351717) (lf 1351717)) (node (lf 12101532535098123534404) (lf 116561655005256) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7449927751) (lf 1062965523690389572) (lf 7449927751) (lf 7449927751)) (node (lf 3473689) (lf 96768432144426) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 130854635290686) (lf 2483134469)) (node (lf 1466419) (lf 7084387480700872769566) (lf 1466419) (lf 1466419)) (node (lf 1071971074416656526) (lf 9298077849736501100602) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1957999) (lf 792721504743063564) (lf 1957999) (lf 1957999))) (node (node (lf 13758472325) (lf 3383707) (lf 13758472325) (lf 13758472325)) (node (lf 4362543145) (lf 927843783054671912) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 9298113889528636407886) (lf 6510288969) (lf 6510288969)) (node (lf 16443662549) (lf 747687708834709540) (lf 16443662549) (lf 16443662549))) (node (node (lf 1269907) (lf 13826023502) (lf 1269907) (lf 1269907)) (node (lf 106115624272048) (lf 927851485944463432) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709823778976) (lf 950360687585460262) (lf 123709823778976) (lf 123709823778976)) (node (lf 14020088513050675216444) (lf 15839002732) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 126455045701766) (lf 954875284275494988) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107668971721) (lf 123159530176596) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642313) (lf 720652915320127496) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211559) (lf 828759092486406192) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006706695) (lf 3162467) (lf 134155988795496) (lf 1006706695)) (node (lf 12013838485) (lf 9298023791147809767454) (lf 12013838485) (lf 12013838485)) (node (lf 1080987069898670284) (lf 7600959383852160712768) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1974385) (lf 936853185493450764) (lf 1974385) (lf 1974385))) (node (node (lf 3288457225) (lf 1080971123556745246) (lf 3288457225) (lf 3288457225)) (node (lf 94905178124558541550665754) (lf 954873077803057192) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778315) (lf 950356287525617672) (lf 778315) (lf 778315)) (node (lf 7986798647) (lf 11141382182) (lf 7986798647) (lf 7986798647))) (node (node (lf 990879889287708812) (lf 954870335600754742) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 97926681115941660810297348) (lf 1117015864433901664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 14161412144) (lf 1990891) (lf 1990891)) (node (lf 16510730430) (lf 101166076067876) (lf 16510730430) (lf 16510730430))) (node (node (lf 31338833158153) (lf 1117015865977405536) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893214411) (lf 8855274924974350483510) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063176) (lf 882793497022201864) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3277107) (lf 130853695766576) (lf 3277107) (lf 3277107)))) (node (node (node (lf 73735) (lf 3162479) (lf 73735) (lf 73735)) (node (lf 30239992635415) (lf 9298113863140357341214) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470204565) (lf 8855392024062220468288) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 936842190511226894) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14295408787) (lf 116561319460904) (lf 14295408787) (lf 14295408787)) (node (lf 173731159187514) (lf 1135030259721961512) (lf 173731159187514) (lf 173731159187514)) (node (lf 2056347) (lf 1044951121422778380) (lf 2056347) (lf 2056347)) (node (lf 13872496543863466033208) (lf 1098975076840013872) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 855771900802187414) (lf 954870335869190202) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 5302198343) (lf 113262180548666) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 1098994319904112696) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 96768163708966) (lf 3293453) (lf 3293453))) (node (node (lf 129204227498123) (lf 1116979577059868702) (lf 129204227498123) (lf 129204227498123)) (node (lf 130306155323595) (lf 8265060179407863906358) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 9002776794681489833992) (lf 16040943819) (lf 16040943819)) (node (lf 3440961) (lf 855785088431390776) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204363) (lf 3440973) (lf 1062953972912341052) (lf 1204363)) (node (lf 1062946280693858444) (lf 136350046027806) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695823) (lf 9150449853951027707962) (lf 1695823) (lf 1695823)) (node (lf 132507057823917) (lf 9002893888271801679880) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10403045515) (lf 3473785) (lf 10403045515) (lf 10403045515)) (node (lf 9076653869361651925158) (lf 864791188308672552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728711) (lf 8265069198701746569292) (lf 1728711) (lf 1728711)) (node (lf 68727329415253) (lf 129751902421006) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1261038683465875464) (lf 131954482970736) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 35738356260913) (lf 1080963977670688822) (lf 35738356260913) (lf 35738356260913)) (node (lf 778319) (lf 1062965520469164052) (lf 778319) (lf 778319)) (node (lf 16980599027) (lf 1098982773421408318) (lf 16980599027) (lf 16980599027))) (node (node (lf 1315106069256880132) (lf 1080971125838446656) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12101532535098123517960) (lf 138551887888456) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040927463) (lf 129756331606111) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 101166478721066) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 127556503011396) (lf 4630814725)) (node (lf 11289920815357227327522) (lf 7822257243650597011486) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123709085573325) (lf 9298086856935755857978) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503521126143666995278) (lf 91268860657676) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 2080497675) (lf 13087522846) (lf 2080497675) (lf 2080497675)) (node (lf 12953526455) (lf 1116994970222805032) (lf 12953526455) (lf 12953526455)) (node (lf 729161) (lf 8855446078252865290324) (lf 729161) (lf 729161)) (node (lf 136905641205973) (lf 1044925284241702948) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10671579275) (lf 16107724912) (lf 10671579275) (lf 10671579275)) (node (lf 1597507) (lf 1135017068803883080) (lf 1597507) (lf 1597507)) (node (lf 876647) (lf 1044951123167608870) (lf 876647) (lf 876647)) (node (lf 1139548161054703836) (lf 6494001601647080685604) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 31338833174565) (lf 1135019267223158860) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769540) (lf 131956428636256) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487820872) (lf 6124958618387998687240) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457321) (lf 114361020940336) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4765048839) (lf 3342691) (lf 4765048839) (lf 4765048839)) (node (lf 16443187365) (lf 9150485867354883948574) (lf 16443187365) (lf 16443187365)) (node (lf 942163) (lf 9298059838636526469184) (lf 942163) (lf 942163)) (node (lf 62129722695729) (lf 129751768203276) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 149536802717708) (lf 1335336) (lf 149536802717708) (lf 149536802717708)) (node (lf 138001528610987) (lf 1135017065582231592) (lf 138001528610987) (lf 138001528610987)) (node (lf 614427) (lf 950367282642059272) (lf 614427) (lf 614427)) (node (lf 16712130743) (lf 93469226270762) (lf 16712130743) (lf 16712130743))) (node (node (lf 120957017686156) (lf 1080971125167358006) (lf 120957017686156) (lf 120957017686156)) (node (lf 112713432342661) (lf 105565330604086) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 116012436832306) (lf 1990819) (lf 1990819)) (node (lf 3252619) (lf 13959987236) (lf 3252619) (lf 3252619))) (node (node (lf 57728186064937) (lf 1117024662070427760) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893197963) (lf 7527136373262611120182) (lf 13893197963) (lf 13893197963)) (node (lf 1117024664621465800) (lf 1098966279136378888) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3506487) (lf 8707691962986127622194) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4899282953) (lf 3375473) (lf 4899282953) (lf 4899282953)) (node (lf 93696104730989123407855638) (lf 9150666011339979096094) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9002984002601856041108) (lf 9150593972437638709312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919587536) (lf 6789203537927871021070) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14295408773) (lf 136352529055784) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244511) (lf 12215222326) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321741) (lf 950340894765252622) (lf 6510321741) (lf 6510321741)) (node (lf 136905775554745) (lf 855781796473192498) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15100813471) (lf 1116994973108994106) (lf 15100813471) (lf 15100813471)) (node (lf 98531217785703672605851654) (lf 136351925076026) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 14161674300) (lf 15638241445) (lf 15638241445)) (node (lf 3440913) (lf 936849888703348774) (lf 3440913) (lf 3440913))) (node (node (lf 8633913990596238000266) (lf 837764099294576670) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886871693) (lf 8265069186607118663734) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 792708305234821128) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3547567) (lf 1098979471933276216) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p39608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22dc429879d10a2059426a85288d531aa43f388951121475e0818165233214928eac3d723a7193c21951cd820e0c0c8e651d182fa473e188906aa33346643ce51cd8976147409891b702c9472e39387250ac143e623390f88f4b1e948c98326a3931ca418b8758a38f118c288847ca38b118c23e51c386b611e28e0c10b22f546fe2318478a37b214c42851bb8a361cfa8dcc2c10e1946de83e8122a36b040c8bd51b380fa03848d8c0bd235f04d40bd51ad822202361c284aa8117022c006808ca2c3173c8b051098b3e15e488451ab8d621b042b051a98f3a22dc4249064a34f091417251a58e360bc439b51a38a361d128d0c24505d1467e3a8919d8c8e192c2b0519b820605928ccc8b710910c36186811302ed45be25a845d22dd465e8368325232b21448c9c8530ff5464626685d50e21463e2659186a31b145c3108744a317020c1e251898626044c8385187830645e28c2c8b70fe60c928c1c50f216146061c083c6a2ff427439b517d915a22aa8bdc52105fe04c40b251798a1e14d28bbc39f106320c48bac8ad102120ce44e8832a2e71174257847322e34284836516f88e6048c8b6c831115a1e4a8b5c7290db645a61858752a2cf132c8ac51658b3e1d428b1c7370a52427684e88aaa2c31b6c2e485610e4e191c3a8515f818603828aec4630d7e17d42b046b98d5a1ae42b0515b90a61e928acc50d0a69455e03a80e0a2ab214442988a0a2a71e7445b87f2a2a31b6c36184c70e19067601f819ca29f131428a847aa29b14441ad847aa2970aec2608126a2930f7c84645ad813643222d5c5ad0b5612aa8a3c729228b1b9c3a941b9832216b40dc51438ab6153c03281b6a283228489fc8530f3144f63e887a8a27715e42ec51398af218c20ffc5f3013608340ff40a5814a13e2881c00d01751eb688187aca26f133425551358be607ea899c6db0e1d44c62f4912a8f8b169486547b580ba061c3da81ab0a7614fc0cd912322551ed60c387b50f6e229445387a90f8a066c29e912aa25f01a4255476f8932126c3b747e990f21fa2896c71d0e8544ae04a81eea253065414981b4a24f02840fe51258a361d0a891c7c30f51201e42388068823431c3d4419f830e067a1ffc3ff082213e2890c3fd09f1447e2ca85c2a23b179c308511b865a08d288cc20503fd443e32c910ea22f0d042368356a22b06542a78557037600641275113832a005c00f81bb0aa2093a888c1870aea066a887c5e30c1944363d688950fce0bca885c6570c5d442633585daa1d700dc853c1870ad6067a0dcc07103711c4e02890a68e171c2c24d871290cb22544324143828a050c014431f83160b3418f90eaa20f1f1c3af90c48eb71d6c005510582860ba2881c8950fcd05ce0b980c8a20317ec27c4373868e103c1b9440d868215cc236835887f710341fd84f88fa322943e8479b824e1dc63b8879aa1ff13cc20c48938d5603cc3b38892a1fb1f5444a87c68e831d042748748a1f70d1c1b950f98e4a1a5a43ac59f0bb51dae3b58874a18f22943da47b981260fa486381f08ebf1d7c3dc485f8a861dac42f50f78bce07b287ac62f21e717bc2f884f8a1c31edc45387c4834b063c87981a50a8a151c87050f3801a003c0db854f03f9223e3e888a5111d43c63f182f2a1df17cc0fe47d781ca08f23b1c7630fad43b609d82e8a1d7024c17981eb21d31f0c3f150e7831e0692872c7c30ee5438e1a380530b160dba3c6c34700a6162c1b847678ece1e323e1c8a50f851f4e3db88a70fa543860db801703f9107624e82a4882f10742738416a1bf428c0ae50dd8c22436e05688730eef211c3bb50d9898a435e28a847ca1ab1dd4402c8951009434e04980aca1a3063c029858b0349433e43790cd912a1eb2865c06b036d216e3af885b0a8543262fc81fca18f183c3e188a510d518d628484c30a6518ce31985470c6943160c5805d0355430e3bd80d1916e1e72067c0cf002e034253fca7f018632f2860c0590b2a06aa85fcafb15f21a8c57750bd827242ee05384f8a173028c27c50b7814217cc10050b58652226c44e87f68edf14bc3a884f3086517862f089ed14be16e452e476d913e22843b6876f102a1e641ce8491024942ce44388148bc317844fb85b713e917862dd85bd14fd177e2f085450bbd379e0e481bd1bcd42c62658534a15f10fc1eb8434a15b04d40ba43b187620e8c25550ab8bf21952854c5fb03f90f26396872b0ac104fe83b817b027e00a21e1c3c909320f0a853c34708ee161c1b945f58bee17d427c50a587ba13e42fa843aa14704dc09c8028a143212c2e3c8ad106117162e3853b0b89427e09f80a8a13b22b4425509b879a0fb284cc3df0875425e255874b09f142562648443211a139c2985093862e2dca848c38107ae10f421a508f870210e2846c381088610d2845c7290ea9422622490878a1614c2842c7230e8d420e6f58dfd039a380a840c5f9040141fe093907d8f3a22dc3c842e783f207f409d85fb0bfa13e2172c2e709ee0b9283dc5e70c1941e62c785e90c7d41de086813d02f541d62bd85d68c4f189c2b050738c2e18a42b05071828205da837c4c1056a1bda834c30120d141b628e84af09fa14a2835c13502ed41a60858164a0cf13fc1f650658a3a12ec295506389fe418628e85258976149204cc099013a13e282fc1870339) (q (ReplayFast.packedGroup 6 0x214c3c1481790a6205a3aec8950eb920f6453883c9007229c40147e5914e1f923c4c8a70f111eae45387aa908f229c4364821910e20823c0c8870f011efe44387be8d1b22743464495913a12523dec89d0f79207644e889a901722b4405480d915a20723f8c8b710191f8645b87e08ed31fc43b448458fe221f2421c7f110d120263f8880887ab211c1ea437f908e0dfa3c5c8790f15150e45285428eb722943ad4841914a21da3f5c8a50fd51a36446868c8a87215c2a1483f90ba150a41ec8590a85138e42284e29037210c271480d907e138a405c84109c5125641e849487ab206c1ea437f90160dfa3b4c80d06fd002e3b4800a8ec31d84005475d8eba002a975c595035b06240d645278a3a149a974c10b02cb14840b251c3898a14448e1506f8daa41ba834c52120d1453e231914e881b00f42065131831644c2893c193224d432e0c890ca8b5b064c2d650b7832642da854c193215142060c9908086d70d1c1b54371868e0dc234bc4670d2d03ae23480ea837706440dd41f9832607e20dbc191036d06d60c881b4836706440d9448188c6120223dc46308f511fe231847e87c30d2c1f0436d868e0db21b7c34706dd0e2e1a4838a8403064c10041fb832607ea0fec19303f9093e0ca824ea553132495452478626491a186c17d06194b9e38e924ca5cb0c3c91a50f98dc243e20ffc19303fd1f160c887c4834b080c0d2508989924222971c00f01954b8626685d50e1d4b7e39387250c9645848d5870aa5bb1b7c8c852db8156038a96cc1350632044c0bd447d898e11f296bc2fb233511f628a846301fa11f296ac34f07314b4e3058e28a5a3049c967c07b15094b360b184df084911f6361847ca597041c964c4bb0a4b14742928126a58f12ec961906ca58b0f5c20c47958a3a047c292c795113a213429252c38f362152960c5d50e114afe28d86bd22594af60208082a57715ec36685518aa217628b2c6e522c91b1636286b323394ae638e9282a56f1d249588744a56b1c743a8871d0a361d243a192b38d6a46721cdc5bd073548be28a846301fa48ba958c61324311d2630d86c70e914abe2ef9014a55b0e0425552ab838e3df21d4c3a909554aa628584490a6549ce1138666902749cc40952a59166208e4298822a2eb20dc459485186ee426c1cc9175103920562bf85da8f331c3438886b122c111e628e852510a22134429889d11421e5493e439b88c6020426082bd254a124c24781270f2e1e644438853102a22841cd86fd069a1a6423c52a7910e123c40a839ca4fb130415e80810b7a49f2294c51d0a514a9623184c1057a16f495186fb0922227c450888710a620543cc839b023e0d34076847aa547130415e80810b7a4a8609391410df54a7e384873f0b621804331519b8a42466a94ec6cf0c6e1d4294dd1e3024d4a6607691c48f3b121c3ce52978e421c7c2b0529589ee1d1a949c89d10254a468f2811ea51f1e5444e87f706494a36286920ca4fb49f409347d5912a1f52945d1550df546e636f86bd23714a26373831a85670acc943c6d50df54a162d886f8a5070c648a2528181560fc293fc825101d11c622e8470a4531484914479d8a420ca43f987f7116e22743ce889b02ca49f624986faa4f717b490c5279869e40fa93bc66924eb226c939c89d110549c61558225065149be36d870c8ecb002c4238764a3af14848eb50c983264322936c103024549ae03d8126a4d3078c6f4526788ba03b423952658702474a931d0b30f2d20de4298836a4c3177c79847858ffe1e1292fc11f24bb478c3bf4825916e209292dc7230d7a1d0a92cc043010543be39191a08253064c877411f8252121c08f5257a3c61fda8e1c46323854536231914ca4ab0ddc1ce525390aa49463fe832a910b221c442524f893a12a4386524d8db61d4a841cf7503c6420a847c445211d22ae0838281039e049a14fc29f1155454e17f8103064a454c8bd524ba2fa1fd291dc4c12475492691186f6a3bb03b409040ff81fe4772923c113248b05040bd5243894e1294150524187ae13e291fc26d050e09aa91ec2bb064948ee09191410ded0a7e4568898853b0a74254829ea47316dc91bd1f70de548d63739204a46713a427582e8a46311743518472a45f1b2423e522d85e20c928a3c315228d48ae089831920d548a60b291530651489e21780cea44b196439952238b8e22628b1c51d097214048b150d988c643628e7c50f239e127429a522188ba0d3c23747db916e1f6a90fc8990ded487628e889b113a2134295521b8276481a41dc8b71076125290cc6e10dca158290bc17d239e0c448e0c4a90ea5461618091852381485611b827ea4274194908d1950651435e23190d6a41f1a6437b520d889e482e2648530a4130b1c78851858f3a0bc48c247fd8ffe1ff28c9c85105e2464a903c51b02b120ae443882aa40b1c743a9520380fa049a900c6c90a261d0a8ffc3d7086541c618b9070a3fb12f42db86fa861b04d418651fb88ce13e28fcc5a50bb547de247839ca3eb1b7c38651f38a16113429851f1892204828f7c07d0241149e25b8526a3db12a48f5c30920e11e9e3ff87a6a3d313dc3a147dd913a1f728f3c12323cb21348f1c89d0f29478636e86d90ac1477e28791c4a3bb03dc01451db8a361c8c3a15193a3260c928ecc8ad11561ce2448c7f30ff6) (ReplayFast.packedGroup 6 0x4ebc542873100f640941dd8e1496870ad49a7916f20de01e4077889711320344406917d283a1d8405e80c3168642445a44b19817a030c8488b18a82f24843b08b45282e5076a0e81688ec3182c39d873309c2137438d816307e20bcc04880c10ec15086282941ba8362a12a0fc17d14155076181816309c2502aa0dc07b259222dc081941982fa27f2a0bc0bd018642445a554158186036aa09c0c302c5504628c84f8a81f0c3c8e58752a81745f42e3850508de11cc39b8733007a0bcc30586090fce20141aa52d1896a12ec5a64b2385522c8c5a6906502fa213450291e302064b42591d40f05520afc5918a851142502c8de86a320da2c7403d934e96470aa415f8a850b721bf415986a31645503e15482c516ae2d440be8a0b0206503696792c6a8172c8c5ac8107281301ec963540780f622daa02c19f280720243d9540180f6140445b53ff9f8e11b475653fd8ca619442b053fb8b060dba9fcc8a90e654fde061932ea7eb11bc99083f2a7e7140c84d932108dd4fc638d87f0a7df018406653ed869a106a9dbd3b702c54fae2c3836aa7d30f6c20d53e78f4e228a9f2d1bd0a514f8e40e86f6a7c31ca43ac53dfa73e05728eac44123a94f761c08432a7b713741f853d9903a4a4c8b9538b8c164e2c1f553d791664f568de9060a7a7193c3a852b18c364ac29e8c3cd0fe11b6636c8696a79f01341b653cd89ea10629e5c37708454f2627e84af069e4c6a9e3c3710b0610629e2c51b240d4f0e03581baa40f4a5490353c1a1460562443c377110d48de542807f0b7a48da3ccc6db0f314efe38e93bd8db61d42995d293103a4caa9ddc58b21f54ee6415884ea76f124421253b5860604c497453b38852109c24893b189be058a9d7c5b10cd24eb61138a84a75717b431853a9869e21429d3c4a508754d0e03e9342a74b0d341f65177869e140c8bb8470a747492423952ed80fa4bb29d0d1e70a514e7e026836ea2eb45d4399539d8206030c090939ba3c64d429ccc49325914e5e287815aa72b12a40bb5393889e143c2648532a61f044c987539186ee030c9a8938fa5260e728f8c39f073a11b48f8538d87e24e2e26e8732a71309840ac47618fd21d829c3d29b26a14d2e25f869909020d341cf934b07314e162488126a70711bc4199350a70313cc20d537f808e02129bec6e706321d62907d20f23894dee38a9370a6db04ec391936ca6f3018404253778206221e0618886a6eb0c5c9b9c7290ea54c7e09d8729263d4dc63a9875105f618dc0b4842726df20ac3d1408d80d202329b6c7450e8613e42c085f10c61499e34c9266a6d7180405583f2a6d3131407e914ca6cf124c37b46e38b620f12124c6e304921a5a9b2c09901754d8e261922e9137130c44d536187ba1924219535f85d20b943969126a6bb178c2b285c10c1e211e4238862a6b70b8c27c5359a66645049435357808602129aac72909f120c61cf8247906211ba087c10f048d4cd60589334a6a7028486453518f4220a4443534fa6664504837534d8c121cca9a5c49126931bc40935347a4321d42976c5b725d94d162488398a5db0e7c1ce834d0922123c09086f301da4bb29a1c4bb0b6e0e7c1ce8491091e048423686f2a683180433252998d324a62218c5f508620f82943c2b5250d4cfe08983190dce0a9299ec4c5245d4cee31b8758a6730d3c99353378db61c4299ac3db08294cce08382b5024d4cc618c817aa65f0ddc212483d907a218a996c04706d94cae3519238912b045444a5329899614c2993c4fd0d46428683690a108dd4c96424932381a2058a990c82110694c7e3a8842b09f14c7605e8426a63711c42e3884b0a514c6607e86cca62f043401453158c161992989c5b10e1d091e12380eaa623161c1b7530f863205da986c76d0df54c2e911846ea61302f4983c3770851487e25a86a30a0a11cc8b785c70926487a1c8c6d5096a1174351850520de225c44c883b0b8e0e442375305879a1092981c4df08494c062b5905ea5ff13f435192fd8a52428423952fb821a03aa97cc48121c609b297bc2d30fe14bd638e8754a5e71d9441f52f18afa0dba8b9d1730de54bbe2db839ea21f2074887915d069a4bb634c84808f0f1d6c3c352cd8d4641ba965c12724cb478c89a5173891e0e5a8aec5b70df944d6426852aa257058c88cc0d1109214aa887d293103a16dc1cb848f0df543de38e87508d8b1b143a84423879a108a860c05106dd379e2be836a916f0ac496548ad8086011c23d48ab822a229e03384aa914b0d9c8df489d8706158244dc5090a612256087802891230ac4455488d8d5e4572443c51f25991ee62b787b890fb1474448476d897e1db2173c19305cd21e627e917290ef1114932419d8aee0672436c565221d21a60c9913490bb064c88c4859831244aa42bc1c71bcd1f5e0c687d690a7073c86047ff831643da0b3c52102cd069e0c481a68a5714742954241831a090211fc18d047d090e0c68242847b063411e41ab831206aa0d7c189035d06a60c481a883df062c0f741eb831607aa0f8c18b03e107b60c581ec86ab0d041aa435786820d5a1acc34106b1066e0c3819a884b147c212447388ba11ca237c45d08dd05ae290816a82c714840b141698a4205a2214c51f0851108e28f8422884f147c2134199830e06623e0c7ff0f81206e429881a8f07))) (q (ReplayFast.packedGroup 6 0x382968c0a100514b3e2bc8740a5670c44973529b90be01dc005526b8c160fc22a1c5431001281616582f48c132c0c0c18608922f4dbc21446098c122c0c50292e5122d466615e926aa3231a6440e906e96ab026c0fe4b29888210da48ec0652579245ea11851b0e3a1d142c0891d12362d5448b92b125661d4248ecb0b25a22d5ca11851b0e3a1d142c0817d0d6a247417d8b29117622f45048b4ba562467a594cb292879247628d871d0e8a1d5448e8b4b0cde0cda48fc04721f5247648e891f24f52d5ea11851b0e3a1d142c0813b0616422c17592050bda064c250921916a30d2c27c4b4d80f64772502ca0525a22c345858b1316221a8c542807b057a4b3a1c7c45d0a0a0ad436a807d0d46049c3c88793227e20ec2e388a108de0e3c37c4b3da59a45548364b3b80fe0382594c0d110922d5a590c8550f0a0382502cb0302fa4b443048a0505860c3c59089fb16161b6c3a987250eae45ac59d8b2916ad2cee48d8b55122e46748b08b398d821c2a594c1030eae2124426885501a2478c3c28b290262058c0618b3700fa048407692da966f2cf43278b36965320940688b25165e221c3278b2896431b6c16184cd2322247448f942e940b2c0c0be92d10c122c8459c8a07140a506450084fd00fa22dc5424b39960645ac59d8b53169a2ce458d8b2b0a022d449da4b3b96762bfa5abc4fd0a512cee581916b02062d5c9da87a101a2478c424906d167601f48b7812696af2cb4836884901a250ca5a8c0d11092149a590c6db02fa4b445ab8b21140e282427e8b5096af1b6c5a98b4d169e14045a8d41b23212c8636d8b2116322c7a590c10322d61b6c1629191165e4ed454287a100f60ac494d4b1da33241b258cc2c523211826581818316064b443048b1916422cec58e807d257e50a45ab4b219632182458192e525a24afca11869916422d4459c8b1b00fa4d3a590d06d1092502c0688b21283d2c6658c8b0ca85f0b0ca1754358d464d3a58ccb030c122c64267943b286950f68cd8131160150ee1618657061e50e61188336a86b2c0c0be86091632133ca1a8a051636419442480d1276a45ac59554359606182458c9435099d50de1798738a86b41b442480d122d650cc0be89faa5b71d4c19b84e909ee088496d815ca8672bfca18d3b5160150be36f926f061e1c443a987570d8250b62cf91caa68712a40bd4b19963218249a18b531672140423c8a84a6871824836884d103a4a4c8f19343160950ae03e94298b6e4d6258cc6091631509e16194178ea61d5c93787110e4e1c949d7c59f0af6158258ccb0316322c4418786e70cae0b0c388870d0eae167c2bd85da96332c0c588817d22d6419442480d11632281458d93b516552c6627e941702062c64098816506062bfa58cd16b16322c52481c3030262212406892e88c132c0c3048903275e2c3258ed2e516394ebe26693af20ca4b94a05c84d103a212406894230d3241bca139418a75f507c832884901a22c82506c5fd014e07f2481cb0d25a218242668b0b160605f4836884d103a2c44481940b1419240e836884b22fa203442480d109fa0e340818b130d464c9c48192fe8c1318249d78b02a1df050487753b18ed2002a9d7d3b1161a5094585871d0a361d1430092e520da2124426884f01a2207444293af284e5064837941ea84f4b94590906f15fd2c86972892712462c8493d82fb06164ba40988b30a4f7508c38e851b0e8a1604902927b0ea94ebe9d79336a84b1a64a11c71d2249506e154941aa7630cbc38e92050eaa1b9437093b11236245c28d87450e8650862c0941d8bda15829d8c32f0e3a4b9c97291250d322d2c58d8b5120ca47d68aa906e96970aa427e941a8c1318245854b4980f60af496446098c122c4a591c83f100e0d52304c60916191d860078760924b0914490c72905d1246603d8b43057a2284484d13f024d1d8628c80b121bd1826484850516064b44591906d1096213442a884f0b8e20743c28885124211bc239803d0c121d849d8941e8ec31414836884b0b8e11cc077846f007a0d048be880d109203441c681030ec118261c686df0e224ebc542860b0c12246486a835492434b4459186990d4624848fa941e924341b4427888510aa1e1442691e325a22c8c5a486a31242249408186990cae2a14113807b01c2048405e80bf0186030407680f101de11b43ae8b4b04da1dd484890d1123218cca11540b8d464ec65a18a84a59f41b4426881d0dee124c9634b43857a16e437e4919844e01ec07080e3012202b2481c341007a03bc3b0d40b02c602f4061876112322c1a3b0c9030ec124668488b08922b030c9d884269213141458192d116460e34484891512322c740be8107140e50749678b4316ad4b3e54282b120224b3c70783bb266d507634c86a324de2d5a484c50516062424a0bd419163345bca0d4909a0da212c8be85c7101a2124068850516064b44591838d02065074a10846f08e60d0401e80ef282e24243b08b171632058ca05c4e10262502aa0bc50520da212c2e3847301de11bc01e83410206213440e917d101a2124068838d259a505aa10c6a3164245bca1054238c164102a0ec10320da213c442884b22fa171c406884901a214145818b4908de11cc1a0803d01de506c8b789090ec245ac58b8b15163204c40b1516f85622a125a4c6990e16) (q (ReplayFast.packedGroup 6 0x481438e87550bda08dc17280030dca1b84973866f0c62189c89d8fa08c4f243c48886269eb71c748d14f4b863a182419d453d8e3a14f48d14f3d859e2cba29ec71d0eaa14f43378003046138d64eb85b713592816a6c950c92c3006c00e92188a7b4814001831d0e3a0cec29e87550bda25842c2950521cd258671a8a848a7b1d142898608800b16148734003a40a1b9437086cf094a126c38e875525ce4b94397831d0a361d143a185ed0c5218b431186c92a0a43eca8d913b0006064c103907306760cdc15480050a7a09d44b08a051c6b070c0e48f4a940b007447e88ff0b6e462c47949619f863d6c80e902f037a15dca37453d92ae255428189610306256a002d2e5240a1b84372871d0a361d1429e92e70c4644ec3a1951b0c5218b436487550bda541487d872f063a00147c58f8f1f0e3d0401f85772a3e2812002c71d0a361d0c3a28003040e0cdc13092050dca1b8410692e50a7a546c397831d1e8600143d787e905f23e22002c56b033e066c01d803703aa38d2001d2e5240a1b84372871d0a361d1429e92e70c4644ec3a1951b0c5218b436487550bda541487d872f063a000c0028f6f1ed63da479e95211ed9001611b82e50e8a00147d582752a460b2c7a381c311ca239c8394005846e0b947d38fa12a49000e11b82e525ca481437086e50e3a146c3a2853d25ce188c89d87432a3618a431686c90eaa17b4a8290fb0e5e0c74002952700060bd617a8f5a80071cbca9482cf0006542ca915529aa4e4082002d52900093e1616782d51f0954a67c48f43000715ac00140059f1e3e1c0028f4085eb407481780058aee000e16782f5000a1f9c3f190cd0f86067c00181f0aa4f0b54a92c2752a47251c4a490728a7b06440dd801d20e500162a0853d059e0bd43f390cd0faa067c0028242aa430b2c17a856b007e547e3f3951da19a067aa8dc21104be0cdaa8cc2cf1f552586473895f2a0e2582a8bc2d505963e927d0d51705aa0b2c7d05517a03a0b3c7d355158f0a2152a89c43f0a61544696785d8aa1f063c0c98f48aa1b17e40fd550b9eba09d47a1550984ea3e0a79fc1cf1e7d541e25c85b9251614a2a82c013002a4862a81c5a92785540628484c30a694d7e0a0935ea97b05f4a5e54ff897214a2362c6c50e8953f621394fb89a214a2a7cc7550eae1b948e554f789fe14a2a7ac0c7018a00a2a79c0d71ce553c605e810102e953be25d807d0a56479499954ed909a418aa75c8670b8153a60058356a9cf1a242178680907b20f42e054e58aa6156432a54e38a8e1952a70c515237d1e1e017919b02d2136c097812d00ae125407983430f0d4a6640e91e32531453626291c3229a1a64076944ca9bf06240c68280a9bb22143325475a8ea212aa6dc515291d536617282e9028a07f2a6bc5010a511e2e3c580f289b31e8c41587a10a421362a6ac4c10b6e01f40939263073d13660618377092a136421254d3a3c60ddca68c0c326a1533e2608122a99b1304a1554cb8276056a94cc4c120de4a64091544d8daa51329afd35f02f1483e27484eb05d546de36a84c1276a04c43d091b7103a03b490754c9865e3be2a63c5ab0375531683b94c502f604fc27a8389086953162538111086a0f7c01454c3898a4532075c0eb00515306188833aa97f0124026847aa97b04d40ad46c58e3a4ac436254bba4321d5a0afc51520d6528c09a849d022205e40ab847b012e0134014415582aa13ac0af54b98e361cdaa5bc097019920fe222864f0d0d0f3e26c83cd079e20ec41f805b06fd52d61f883f3079e150c1ab54b39f9e036472d51698e5245a2a58c5c1295f210c3d954ad826a14640ac54ab9dd23bb41678ed8a5d305040bc4b1d963a4ba2a54c56b20be10440d552fd89fa4bf2a53c17d29494e8627e84af27414beea018354827b04f497d54a58a365282a51c10d20d5528609a81588c4f17b4313549f8c5a1d12a4ec62d0835526e2178456a9330f3421354978c461d129f1d3e30f41525639182e8a92713cc3aa545d820e517298bc111262d4e5627584e906224e54a48c3110ea5245e3518916a897142ca2552498c161c6c39c5045869e1a8c8224917a49211ba0b5c91702d5523e09d8158a7eb140c1a793f49037206c4594e7181ae39c28dbc10b236e4ba29cec3772739523636a9450a9171c9c3ac5489a19a1dd2a43c217216e087aa42c0e7022d520e08191b72335520602890faa8ff01f4964539d80fa4e72a3ec50308e551ee2d185a1095551e627e8472a8ef12ec6605475901a0fc2a39c50307e24c8423952cf8af64b3aa38c18b033951be0cd87ad05f151b68f39062a8d7041c09154698a064e8aa33c34f08e1519637b91550a51518e35193a2a8c3130440e91e30df6124c09150a985d242a4172545f801e07f2a2ec1031465516e1a793f2a8b302540f55457888e14daa2ac20d0251514e0fa8560a8a312cca27c6a30a0a4e8aa26c1072475512e22685369ccf132429a4e2f872a3c8a6ddce2f1b76036473354498602042c43e8324a88f04ec49051f5a3ea14a207dc36301f6453aa22c76b0c1d4b7616192dca8870af403d811ea883145c3108412a87f478ca1ec84d20d950ee35186f6a86713342ea83bea5bf1b6c3a992df0ead50a683e93b4a83f45f43cf541b801e0212a0cc6370ea9002e404800aa8170f9c3f852db80f6) (ReplayFast.packedGroup 6 0x1a8c97f80ed2b51578628a813b2bbf03f40ac55dd8992110c29955db8a0e0d3c48b55d98e2a4ceaaebc50f098603f48e2558f8a06519aa9cc11101ce00a2a89c1912a7114f6373853ca493141c9245199898246629a7c4c1269d4ce625b9338968713045a1535989824d62051c4e7014545de2589176a2bb12dc8ae46f989821be2a3bc5f32b1d0bd62b582f4a6671304a3b5327895e4c9a492c31512494a1e26092868d1b1304999445f88be1a321eac34507a91da61a1876886ff0d0c1bf44778b0e11da335c59f0cd53e16285951287bf0f7c7c255d58a36532aa0bc0a103f14cd628c9334a1df132c937419d862643ba0c3c18703394c6e25784fd2635473e2619416830306048e755d38a1a4ca2ae8c7232401573e3d28166ab9b149cae5c84f2b93221433455c78dca1b848e5919d0ea9571606885210e3645ec098848d0fe1570e2318515086313e4051c0a30861570613682650d1e1b3237cc6d5056a1be2adfc3472b7b1454addc0fd08f556e61e6932eab6f1b6c25555b585e24922ad9c9312b630bf44954e4b9ffa392c1f48ff8ab5f1af43a055ad897612d44e455ab8a36056aad4c5070e6613741f895a781560552ad2c13b06162482ad1c0b90835568630586a320b9567e8be8732ab3b130c28491bea40f1a8c82b50458a961574366834713be26ec4d789e1208a272a4e6c4b1097a27328bac6a322e9412628d80fd0d92481a823d0471f92196c8244f4d89ee05627a0c0c9087538d627f8f68965738d44e9485796563d3442b8f4103a637c2acdc07b25910b7616e84f8ab333d1410c55978a360d2c232959582761c8c27c5441868e0d2ca2055938e3a0d2c232851b026a13e2a3ac4ff079a51d48364f7586960d248e94f4d9656380c7a681c11ee950ce1a383492865564628a847aab1f081c318558d861e093a42ec09b10b9562e15d94ce902749544098668ab133e3c31785ef0ea145d6282917508e5505e284847a88ef11dc1b8473b89961b6ca0b47358e6a134c39d558781862c2297fc4b925fd561688c8168ab07030c0b4558189a613848eb490f921e099a1b9c04d0b060dcaabfcacf15921a8c568557d928625142b0557b84ae0ba2abcc19503260bb2a2ac09b28a955de34b85608bff17fc2b048538312214a449c68b112555d643e8328800b012c00255738a8e439aab8c57f2adf012c873556da4a641b2ab5c5e903d955a62d281b4aacf1a2c12155658b4a0a240da55638262466aab0c57f2abf0114873555d90822182aadc3bb010d55663f387d5047d555e0578028a247448c0cf55558b4a01940dd55538bce07baaa8c06501054a8608192a0aa9f44f40cf554d859e07c487482f6aa9716a40da554980d606caaa3c0c3170d55162f1860eaa870994104815caa731694a9c554180ca06daa9fc065036554f6032953b8b4a06da97bc2d125ed54e60db801d0ac154de0d882a2aa6b0164a8f55338a8e0802a98c0652a5f16a40db552d812a07ba0d6c059035954ae2f481eeaa531974a93c58f0b81549602e951eaa47019401455218ebe06aaa8fc5990355546e0618b76aa2f195c7c755118c321582a85c0a12101541612e815ca9b3030c54854b181862a92a37c5c128cb210c3dd53f58b52432a13ec037033109ee13e849304f54f66133847704c94b3e018905ea4f717cc1039126a34715c480e918ba19e183a817c58f0ad652c480ec03720bd3f0e1d790e28a7714ec29f860e9f4f024c0f74fa1818644640b34f8f8bda18ba7c5c06326ad3e1e26385130d7646fa1c3c64d070e10ca7c2c0c5213d3de61da857d008e0dc27b7c4b127e93db62bc85810e113dae25b94d69ea712dc2954f518a3202e40ae4f4b897a16dc9ec4f4583f6080404d821e9e7f011c2be83b506dd3cce2f98585041618c2796c5b90b6e2b626f1cf331dea197c79640038e3a000c8d14627849e09aa001c0030e3a189c93d92050dca129424d92e71bc637b47a28755242e3cfa7a2c71d0eaa19bc3118f4a9e7f0d1c00a834b0ab2008c00e866b0106195406483c508b610d2703c201042d37b638e92008007189c93d8559004618b40fe862d0005379625c8de50a5537ae442884e8007189c93d9205004e1b84972800316ae093a6f2d4dd109d000e313927b00060b944888f9b1fca0b347f44de383064562313c193031e4814372871d0eaa4b9c313866b2a221d14339851304323d2a502c38d0bad189e0018193032a0b940c788df140a3d44313892c940b004c0c881950036020c5024b2f8b06161c3a04b2b965607540e481e11bc52cae59581db038637aa595cf3f1bc9281650281db038637b2502cf790382381a487c0e9049d189e7a982cd1e890bd60e1819a80071c743aa8f5b0bda0bd40018237240a1b949728a050c4e06d44874627846e1c743aa80031eb617b49008f4b140a0b9433792050dca1b8436792e70c4e2cc45938b2b165e18c428186c70b0a1d0c133850d05522cb4a838a849ed312e4a32490f9f0a3dac1658f6885eb1c7417a91a28a7b251c4a4921885eb4814372871d0eaa4b9c335920500061c743aa85ed05ea09d411b92e725ca2814172853d1f422c5229ec2752a2e2a744a3894917b24ac42dc8bd685eb14f417a8f5a8cd719ac89d42f58e3a1d542f69201000608dc397831d1e96281448792cf0b0a160c17a8fa6921f)))) (q (q (ReplayFast.packedGroup 6 0x13fc25c8529109a478c42480d120cf2d2c08191991a8e363e17d956316b92d2e46088c3146a1d2628d94230e3a1d2435a8b4b0e89351e0018aae997f28c427f84b90a52212441280d118fb0c2c5ab908b146a18dc3278103122a300a518ca3117e32d74b0e8a0e946313fc25c8529109a207435186f7055218244e8c22d133b0c2c19b419d9462274463e819d18b62674a778be6933b316c03e899918ee03f427f8c5b00fa266463b8515022612e429488550f0a04d40ae80ab01b602f49984999897213fc294884d23c64a4c5eb834f23e20e6437884912591067651889d118fa12e40ce8be7056a2664076963c9333041c15a86d5071a12e427f851d1332267409a85291092212c426963d101a2074964928720de159c34c90d918ee117459e869d08da20ec64285930a360f3c0ae80ab20cd067651889d118fa13fc25c85291096171c09a8bf101da03f463b923128fa321434c851b033a307408983e3063205ec373871d0eb21d1ca4d8431216e32566a38d8f059a35fa5f8ca3113a22fc463b84630a2a03ec2628135021e267c4cd8b0302ba02bc01486e723592fc6518811313a231f425c84ff026a2fc4642851b02ba02ac29488550f0a0c640bd80bd01b601ec5664bf194622744351811318fa12e427f813507c614a4993884d069a20745f886f7090a1b3c24985b1259201d418c87570786526c0bd4bf1857a2b324e8c30d13a22fc46068c9509820ad49d080ed061a303436a80fd2c4a32fc6658503284a4e8a9d0c30d181a1b540be8135294a332caed93a1197d2fc6aab93c917e203f4a265557a7922fc4b1d53c997e24f240be813502b21454a26d4ef19214f260be830d026a301c9d0c51502b12fc6186944d01da4f249d08bf0a89b0c340be94a5289a53bc186817d294a513459e8c9aa89b11ac25c84ff2c361a8c60949d1a89a555c65f80fd13a2274c0be831102bd555e1868c0d0daa0ad426085032aae03b4b1293a3284a332aaabc30d181a1b5415a8503098227444e9817d026a0f8ca52815902aa332c2748917069a05f409a831123a2528c0bc849d094e12a408880970eb200a4a4d9634a89b555ca26963b2c8303b425c963f856a58f6083946cac770c3407e8c06a89b555ca268699061a4364603869921b205f4a5284ff0dd6501c85f5557a89a1a8c34c955701da58ec9d0c2b5020e4e82b1dc30d2846304ab1cc1352c7641aaaabd44d0d460c340be94a5182613fca038afaa89b0c34aab9639289958ee0bc80972a715136186817d026a056407680fd180e0ad4a2656398a2a58dc6035557897213fcaab94a701da11cc2e3884b29ed555e1869557182658de83788a1237a418ab1ac0410781555e25c84ff061a05f4294884b0b8e48c407691d10222043427f84b90a52213440e815520de25744af8b1f1fc6555ab19c185243528c65188b8cac63126c9b9562f914246f4a7b562d8b065202b0dcc0717ae2fc2b0ac34f207942860328086872f45f42e3850709661a8c2379615072d2f5e1a790a09463586cb168a3114f22f5c15f84c10a0e0f8c294884d103a478c4fa82bd0982466403d8493023e1bdc07686990d4629d428a91c4ac5b29e45eb8507020e0ad426086eb0a522cf44268a75103a145494392992c5713142f0561bac362efab14c75909e610de21b843b0702116ab13cf8f291618bab12c0ed01fa514465f56238e5242ec175562180fa4d2ab0fc34d09012b6e03e8adaac37586c5eb561d8a0e12e4294845d264e1a8cb0b561b8a0e12e42949613909a478c0819199152d4716b0991c4ac33466455e5617909645f442485210a0e04c438d87f12c2b0f943995613898a4be2b08d3fd27c12f5e5eb8bc6ac1f438c2405191831e09925ebcbd714f213fc8c892e5146146462608529232221325ebd2e516ae2f5c6248c0d276a1e848c8d19128452f5e831942300061a6417d8bd6ac1b146c07e86c925f12f5e424884d01a22074ab1906f17ad582e9369609a3ca4182b03c6010d321d1a9e0cfe32781581614f8484a79f22143fc4fa9a79e3ea41b6560385e2454ab00d455040a3f4a925d24b064d57fe34c86a32bae2de2aecc60b0a0e220c45793152bb21cca8c0c4c90886460294ec7f70ff2207444286f7253a19923cec13105fe1e749ed55fd84462a12afdc3cd0186058c9b78424a4ef49dc37d55f985e24924afbd24b065557ce180810305764d3c8378897114603443fe95f2abeb040c15d87df0fb644fc8ad87f3229657ce0b480d7065156ee2838103112e226445080d1101a45f489f87332296138426980d302c54f6e09882ff2451134e26993daa5430bfc081956320fa452a80fc50f098656ea7fec4c105761bea7f3c4c125413b767838f05059a3b727efc29f0e653e767fe8f9d059e3f7a7f1c0b51f5303e40aa4fa3827202bc0ad4f999f323ea47f382cf203d3e667f18fa305963e627f1c2d5059a3f8aaf8c34908ca12aa985c4b32615402e805901707d23942af7c19503220a8aaf6c3c7078215f487d55eb80c257a602080869a0b3ebc7f682cf20491bf609b8195049e157485146f59a0a12aa1cbc45d0a06202a123c4bd0a0e0d3c3518247072d121637a84850df9579e2db9176a6174c2c37e53f182624fc28bac4b322e9579613682650d1e093a9e2c8c1118600a29b5d3c526d60552af1d17d101a) (q (ReplayFast.packedGroup 6 0x143c0c1939301160afc998c3e30a6a126c29b80bb00961d4c3a8832d0ce2552c7efc8571509323e19e86750ea12d2e09891f6933314849f846c5896612f46474393833a0e4c24586c5133212e4076963f01fa3f7c9728b4a9fbf4cc451a4999ac822662503c07b13e1266607680fd26624bfc51646c5933203b426086d5056a281c53e88d511a6508c362869928d229ca503c2b50daa03b4a2880fd14e5266651782bf133a281a245c39301da122c4cc810b20c60ad48f294ce93330e4c24589992c76122c1c9899901da0ad408586d5299e48ec3c8869901a2508c9da8c4c93331b5407682b528a203f45db448b872606744cc848a9a8f3f7c37b4bf1813602ea4ccc4b901da418c42691e324da0af44cc8bf1228e0c2c6a354a583e60baa4ccc4b901da418c42691e324da21240688bf11332363c15e8d4697e312e40769063109a478c93682bd1096171c27f9231133203f45534999a0c612e4076884d23c649b415480fd17e1122e0ce848b228e2da2245c99916d10e4e1c9848b143551363518ea08917122c1c9819d294a5134b1dcb571785513615a813b07c60c2c8fa9169288e193c25080cf289a14545db8baf0d46030c75082551d1558d628a960fa1b2583ab17d19915d958962c086cca94b5294b0e8c4d12f625e43a4561d86060ad4260810b0daa4ed43d0881d23c61f74943906f024e0a0c34c81cf28462bdab0dc2b50daa20743ee906f04fe1a6411b8268907f193c41f5543a8522bdaa52d4a516f553ae03d8abaa94b1c6c0988303056a130408585210daa0f8c58693b50f3e1e841cb881d23c61f74943906f024e09fc1418699046e073c1358aed0342068c28a90d906de1202a14d42923314e8e1978f1c8d8b146c3629422a6171c743a2448b872606741f1848b145e419c15f930aa68f145427c530ba94a0af44f951f786ee57ea245c393033a122c8fb52b78b7a140c1a7930a96930f345a451f7a3ee0f8c8338999857e529415f82bd133147de5f78103098201f447281270f2e42cc55485bd23ee4a8a245c393033a122c95b82bf07c6419ca5282bd25ca2bda95bcc110a36040c4ac895b0e3a4adc9d1874517fe4ac45a4c0c326e1122e1c9819d07c62d2424586990d46436460282bf20ce5292245d34709160afca52c30f0dce4f248038757200208b4a868f9f059a2cb2245c507020613042908bd502621c6c9d18aa923321e443b887f11146122c37b53a387960f3443b8bfea68f040c26083e320ce2aa48cc877111461bdc367916896930af41548393033a23944ccd4a52791239615e8aa880b7164c02d837f29d50e4e472819d16920e4c831884d23c61a34a77807b13d9224628a84808727418c426881d20de1a64a1184b90daa0ad4943810b23c6049c42480d1276a1f6c28e934708ba1a8c4cc84950616511c1c9823711222b7a9a3d063109a20748378699109203449da93a321ae126c8b494ef16e52d26472819d2a862d2241fc877107e13cc1ee85d1268d47d6185908a9693041c15a84b909fe47d4b17928720de16c434c90d91692146c3a1874109ee18040ae80ab06e614a4425884d101a478c34694cf00ea0f0c22283f307e211b41e68a6c9693041c27f8b4913f147d625c84ff23ea041c27f86990d4643645a489f0aa87418c426881d250e41bc34c90d909721a6442691e3109203449da87db02164e8c35195432846555e8cc8ac0aa871b548ed830b288e08dc4488a9aa74712e415a884d23c649b434686d5021621243ed94df01a24ed4412851d0f0e0bec5bc908b0c6e193c48a8baca5f301f4649523780fa2fd2518c07d17991b1638e86c4933b08b49e448e5833a23944ce8a310a2a0f8c9d182bf25f21a6427f84b90a522134949881d28fa08b491b8a00a8fb0afc9e4c30f066d4e8e27f8a2708f2279a4ceca31229e436435b86cb267a1314adf851508c64e8c34c84ff118228d4831884b22fa27f4116899d14461c6c3998601233a1a141d6868091cb067451893c911ca0c3c831884d23c6040c8cc947d294b08b4542547d857e0cdaa12c6150ac12396a3e84b909fe14a442691e31092034428a83e30972040c8cc94a525f21b2c35b88e511ce363cae39424a94b0aa4093807d154151f628a846307c604eca26c30b0e52422cb1184f90c8e193c1f053c99462131486c914f2b7e1b2c35b93a32791043e09b810ea7470afc18793a2a79328c48a790d90d6e1b2c26295bf0a2a118c27f84b90a52213440e884901a21a644ce93c905521bdc36794259b1e1d5c494919ca793363c9d1c337045a43441328195233a571c3ab499d82760c2ca23825506161ca44ce962321160bac11690c89333266461553a189d20c2c3aa833b241e08b42d6499980fa2662518ca3126630afc5f8cbf1235b0c3c19c5067857e0c1c8d682bf060e419a8d6c13b048a48ccaa182e4a0cf04ec122923305ca09940ae809b18fb012c05d4bf1857e0c3c19b822d0c1128c683384b909fe14a442691e3146246b425c84ff0a5221348f1881d109220940688c7d0d461bdc154833906162fc2518ca3120cf124c367933098fb31f4833533189fe12e4294884d23c64664424882501a245a49988d8f13cd4cc63ab86370c9e279c48a8aa4a56f193c38e92b70ea128c627f84b90a5221348f18a31235b28b465fc10323322a9a518ca31197e) (ReplayFast.packedGroup 6 0x406a2abc0fb07260c7c7f080ed066a08842ab485d82761ca417545578982141c78788e50dce595491888332bb10c7e7f080fb0726182c32b872f07c61bacb128261063e0c3cb27431f8a0e03ec1c9860b0dd60f8c3978fe10cae589495d826104b6155c38980ed0a420cd4a23901302621c6c7cc91750e66217457688a9057a0c7a809cabb0b720af480945f18b0617c43174fe181fa03ea7efc4bd24713a8601f857706ae201c3d8905e992317cc3174c078af2175c5a7c54f0c5d0e4e076872f063a058437583930306143c07e8b4f05523f7c2608ea10d4642fc15f8c070daa399c7f08c90a07317cc10050099bc253cc77c4fe18b7a02049864fdf863a05841c98183272603f40458ea10d463ece6f08f3580fa01ec56b4ea1863a05841c981831e6a3cea5a7c0fd1e6a0c740b083930a1e060c39786eb169e35c47338339061e3cec35190bf180e324408186d5254535c6116833c969f03f479a831d02c20e4c0c18d7106720c3c58f8ea10d462d3a750c2b5203535c679a831d02c20e4c287818328ae14dc19e867b0cfa35c475086f1204e3cf639890529d43058406795871d413cd618e81610726143c0c1872f07c61bac38980fd0aae096c1308e6706720c3c1858f351e7a3e8c10092bb01163c0c7738f231e3a3cc46f082cf072a309a79ec1fb1e7a0ad458f4f3da0023f8479e8f9e9e6b060c19c830f0a1e14d4256849b0a6e0cf4733850728ae19d411687511ae213dc0ad80ab056a0af45508aa7154a3ad603e93a89c9f126c24e82a09ae3058406795871d15323e081923a8c4f030c212431fa01235c4a058e4e81f71cbc1f18c8f063e060c287948f1d6a03ec305815502b204dc7d982bf1e6a3cdc9f882150c4d3cd60c1872f0c663cda793c061010531f63058f3481f73ad418f81830a1e523c07d8c8f0e5e0f8c3758fdf02aa056427b82bf0a6e14d473390450932126c24e85df0ea61d44196954b18fa3f8c22a808b085e01cc9e086fd031e09aa63ec1390e5e0f8c3198c7d1e4d3fc618791449fbf3ad418f8fb38a1e060c0ac813902aa0f8c136804b17aa083c05d4eb5863e060c287948f01f6323c39783e30dd658940ac84f702723ad415f825f25763eca2abc5470aae1b327d9c50f030614d4733849b0ea23c9c19687529e4f4204aa5821901163f7a75ac31f030603ec0aa8bd51d6a3c362c4820f2add3ad628781830dd61cbc0ac8137291e57041328549049e3986187818306712f560c1833c863f03ec64785070e5e0c740b083e30916182c7868f2717aa0aa41978333266241748168fd9207218cc9f882bf1d6a08541058e61063e3eca75ad02d1d6a3d9c135803b1fe20b24b1e4ff1849e006400880831c5a074c55486d52c752f56793831d02c2122c30580fb191e141c39783e317aa09b47f89469842218ca5eac33704da2f547f8d05d1fe2405a5eac72f0dd616143178f8f0a9e44ecb2388e520ce2f543518bb69fe31a8cb2a4f279e1a0c740b0848b0c1603ec647872f07c61bacb128f27065e0afc12a9029206a511c7f84f2781f6323c18e816109161bac1f1872f2c4a51a2786c31d02c2122c30580fb191e0f8c7868f271e764cc63518aed057e16e403d935918093c9e39786eb2c4a3cda786c3e3191e03ec18e81610916182c79393311e6a1a8c7869655857a2bb2998c72f0c66055410a826c9e4f323c18e8161091603ec0aa83e30dd61cbcb12860b26623c3415a8ea9023a37740208f2707722da469586e71156020ab29c20517e14cc61f19330ac93161c02690faac4b4fc4b1256438b72414a07dc0fb254b060ca804eb38206504a14bc50707e64a943994295852e0a5425540fb8a2a323c18e816107c6122c30580fb2c923acc81496430592523c1998fd32ca23d8c01d963d85e61f9c866963cac870c740b0848b0c160f8c64780fb2c9240a43758f37065e40d415f8ff121b23cb42ef90529fe31a6412a96431fe1592639785152b1a18bc2f785f30be2153c7c7863308c61bac89d84f92ca259241998149042d59260aa96452c91594628a825f2c1d592679c8ef90cba3cc207dc31d02c2122c28a8c8f07c6471436580fb2c9251a2b27c8e5202d51a63059469202d5936373875697ab0bec1878bd50e361cccb25c8a927f30344ab14bd5856a2f524ccc71b13324fe2b24c72f1f1e18bc2a785ef2c920cc43aa56498dd60cdc89d9647061e2392b23cfbd2032197480a5645842618cab21c2cb17aa2aec03d934eac830f8490c9610ac7f089c55d563d844e0662b1dc4c10206351c38d8919157556362c0858309014fc62a485570c5d03ee18e81610916182c28a8c8f0e5e0f8ca6d8159238a1adc07d8155026e4fc47869469857a2a52472c2b511c94fc61098215066a563413240fb8a2a056409c81550c6602ec07d933188b63c9a647c31d02c2195c1c981830a1e4e4c29b85350936056427b8c8f01164fc408586d50306540415f850f02b204e427b8535093a126c24c8537291e515c9c98161266208b43a890810cda552c067821900e6063c12f93c11e761a8c4d592a311ed4cc60c182bf0a1e056409c84f7266205529f8c31d02c2195c1c981830a1e523c0aa815909ee04e49c985370a6a126c64793f1045a022c15f849d0932515c3a890810cda552c067821900e6063c49593c0a7e30c740b086570726))) (q (ReplayFast.packedGroup 6 0x110c14b93dd01565952458c1030a0e04c438d966f1162182cacf566f8a4259ba458c6e70e3604c428381030a1e1ccc45488b101a22214ab1816305f6030cacf8297015603540ae931509ee4ceaacfc50f241a59a463740118e36407c1a395d70d6e1b2c34c80fd0a0e143c1f190e326224e7c9ec800f002600440ae824f09ee1b9c8cf959f05f6558c3cf917d159a59ce3058732ab3f589c3ac908104390e6e80f95d70d6e1b2c34c80fd0a1e0e6cb39920d183a182c413959f183159ce4b283470982143c1f1939f182e057403e84f7269e4e1c5e59671a7fa59ae37387508737575c80f834d0d32130c28381030982143c290816102621c6cb35860b07364834b348c6f2cdf0f3406195fb02c61224b36c80b0f3d0e6e80f83472bae1adc36580fd0986143c1f19311273e004c0ae84f72cda316c1cd8accacdb46743a892890ea959ae28381030e6622a445980d1227e058c09380d3052d59a62879322ab3f143c2619323888614c2413c507020613040618827091e351c37b84e12646225a413c0c3079a141cafd842509c2567c4135665898201f42db812722821212b31c07d17054e1e0818c17183201f40618377270d596663785b718ad42ee85d82e6ac9f1b5415786f6ac6715e42eb47dd857620748f187dd250e41bcac5914b04fe0a0c34580e52cc53c1eb3296590e5e593c15d810301f60584b218f07059258cc07694cf0f22478c3b880d10fb61fdc451919b064a04b417b87e70faa2da436a827f2ace41ba783c2bb0dd6058418d96431e0d599e28d8745256b4ac495a5665a28e5964b278b0d16f6146cb1e82bb02064f6c5df82251529598e12187d310a5598607e9646acb713a4ae85659ac9e03ec0b0965b2cb20614af08bc316d22edcb2fc6a32be5570613685812b81597635187369e0f06141638f06acb7451cb2cd64f057659645bd51d98fea13848ec5659ac062f0ab2bc6e50eb1595627a815cac9f03ec5c556478d96435ab21c30116d158f638e9496ac770d348a746b38e8a1d0c3599072ac6342047f0962f827213e2b0ec69921b157664158834a4eb121493a8660aba313dc0ae55c98576580aac6c54b0aa61762ab7c4f109552d3e2a28b4ea777152c2a985d69e4b177c79252a38a9a15542ec4ad7841e55c2478c52102621c6c1cb466b840e18ca183c061019103ee07d8307254619ac32b850f03060f8c37584c12776456424d84c90a6e1154ab7808b0bbe4b94a11871d0d321ad4363825f0e8a1d4413086010bda055431880ab11e2552c109885691e32b5c7b788f311e24ff2ab7c6570306456426486eb0bbe3cc42db85b91e220ad49728aa0a7e316e479853bb8a1e060c73393f0a4f3014c9dd4b4b8b6e49e2335c66b03062d2c8ac84c9011655bca058adb1bc155be28785370cf64c2a9f8c08b28164fc2a79c66d0ea119ae287818307c61bac5ea8b4b22b2126c264853701164b94a11871d0d6a097c36387450ea219b42f6954b0cd6115431888570ca623f447d9072a81701ec6f053f195be326e03e8de09697143c0c186eb1cce022c5a58afb0bbe4fc464d4b4b8a1e060c29a849b22d2399c04583e328ae2d2c7d48bbd173e0d3c0408e20a7e316f40408e269697040c5608adf16962baa9f3c07b27bf022c6f053a9965e0daa951d2a316ae4a8c97294230d322da44878b7aa0cf01ec7f34c998776177a1f9c137049d0c1e18386992bae0c1c34c851507e64ea484283f301f60c740b0848b060e1a641f184c101fa419c86c8c11285632629d4c3f302760c1c34c83e327510fce183869907e61d04951c0fb17850fce07d83070d3214541f192a307e61d0c27b93a981fa4cc628a848121b256349ef43f3989a0afc1f9530d8a2a120486c81552b1a4e7a978c0fd21b14a8e1f183070d3248ee28a922381fa4712183d2a5060d45d60d981b500de16aa8a2c4c323be4c448e750bf81fa0552809c3af115a0dba0a5c14b09f10c1e07e83069fc3029c1004393831e064c10b4307863a058424580fb060e57441c9430781f60c1c15f8ded189a0fceb0e8c1087df0fbc26883f2860f0c740b0848b0a2a03ec1f18306921f41bc9f393b4860f0c1c1c9c1030982246457b43078d92471207dc0fb060e3f8480981830a1e0e4c2abc30b2c6214d21c9c50f03061a8c1c9860b0cae1bac4878557057e14d473384ad0bbe590c56b45578c16060c28786570dd6155c73385de921f143c0c186a30726195c39783e30dd6243c12e82bf0a6a399c24d84ad0bbe022cac4854515ae16e47b08e27038206d47c94ad795ae50ac553504580f616e49ac490f8726195c1f1872f27e2060c34c833d067251a4187890ea0273f8418386a301f60e4c3058aed0b72040cb178797044e57222f8c5f10b0613e4396862e91cb0eb4978430781f63f8418388e51f33060c79d48e58a1e060c1c9860b0cae1cbc1f186eb2c4a4aec13085579cce0ce480b9053061e16dc2dc82b515410c7e2599230860f3f8407d83930c1603b4283831f028e155c38a871b1f320c1c197825305d10c1e28380ed0c16155c38d8f990e2a051c39783e3060e406c8a388e4860f195c375962504b60ba4183964e863f141c07d80ed07263f8430585570e363e6418f830b04a6511a7ccc4c118822aec91892231685155e8ba873315da22bc40e8b42863f0c7c2ab830f11ca) (q (ReplayFast.packedGroup 6 0x2d2e5b08b6516ce0f3406195db0d9e4dc25a4c2bb09822e6c5dc8b6b178e1b54aed4b378c162c4a4e2c4c323bd270e19492572b152666264838108860f024c9d5f313170aec08184c10a421b5418087dd25f257d43d0828304fe41a40b4805d0d16136c09680c301ae090c8a593590fb21e442ca837f10750e6e008813b0a1e0e6c26487291332264c8a391db0e8a14c434c86010886262c2878b5f0daa41bc6478b89170e22640768503079a2034940815c93272664008839b228e262c4c9499f901a45f49c649938a1e48348a38b8d027613044cf86d51712264c5c8499f820613045f58be30d46246454f4999a6c600441cd84c90a1e48341f18999171a04ec80f80fd069a05744c580ab02062d7c94c881f07de182c5c8499ba02e580412a82ec9333143c09d872908c613e426486e7062a59a43ac962305d617e41f0439b8022451c1cd898b857a0ad454f439b873600448a383e3027622744c58b829327140c30586a328c61bdc6a380ed1132057440680ab09a5262e08188f1098250ac5f1439b802204ec3949579228e0f8c44e81030982143c4cc8993056a0e6c5f38be317d60d3c4c585030d462f424ccc729228e565cb3391db18b62f9c34c807d269d264e28784c107c6004409d889d228e264c0818b830a0604ec260850f133202ac0ae80ed28ce45b4a674999869e140c26089990daa576c642876f10a301f44288c7293330d3c5f38beb13161a8c9f94993820631dc62c807d0ede049ca698c6a913b03f444e498b8ede451c5f0489d8a1e057429ec4c3297e45121cdd14717b900462878011073622744c5871d0e861d1434c85810c021c7415d84c1045257cc94e832905f648143aa85ed0a791ace94b86b29317262c9468b7c9317143c9b1871d0e861a645be876f233e140c5bc489d87360aec08193db045222724a6c699121d2276081839b22f61e8440e879f101a4a8403a82bb27b604c400884c10a1e2534264928d01b21c7429891250e8a110c34c86c70d6a180437b848507de1b3c24785b1069a1d44afd83c50bda270c4e2889c929b0e6c15d810322f61e8440e92a102620044260850f00fa1c7489286990dee1b3c24787512bf62cdcb1e8b9a87370e6c4a682bd156125361cd896512ce004408184c10a1e4d8c60d894d183a23c460b84c90e3a14c4892874508861ad44cd8c18929b306c1f1928d182e4ea41a79387088e40f21cdc0110206143c0988999056a4d8c38e87430e8a1b1c35a898b07361324298844313262f844a5894d13370f3406193710dca41cc58149938e3a040c3738b49170d0e6e32b871d0e8a18043a18699056a040c1f193a907361154298849b240a1d4417d86372ac61e8c4428661169259621cdc4c107362f745f185b700fa0d3c28188308737195c38e86eb0dce48143a882fb0ca6558c2eb87a1103a4a4c1cd8b4b1705262e287871d0e861ad436387451336264c1e680c323ee4dc44c586e7251a2f9a4c9c71d18de26444c9966693371dbc5f3899f133659c24ccc1310022040c260850f0e3a449434c8999256a1324298844312322b1c06195fb02c6123c9f152b58982599448c8ac293331c7489286990a1e1d1408184c11332049c8cc807d13164a34566499989821e443b880d11146558c37b82fb0d9e48124c5c98b130e4ad462d48f1869e5352408c811101a4daa008c011133223c45c052f98576040cacf5237869e311a478c2bb02060bfc8bd93db25421e7c3d0880d0b8e20748f194cf11e246de1148bc6991b08a457d48f181da04c428783e3241a1dbc47892f90a0646dc23680d900fa426c64651b78a06040c26086f708de123c1a795fb191923c6287920d2bae407c26191b72c8e451435b8347246e4e7c00988f0933300444cc9310a707132428793c102b20e1408a956ea6234c4415d96032bfe4e0aacfc6d506021f74a68c7f706514e0e15d81032c0613045be891915114c4615d96030a0e040c287920d0ede467c3518c2518724a9e03e80c306ee4e6c8a5519f820613045bb8b7316f2030c1a7837727052f461bb846f106653424ccc2bb2c06575c80f84c301fa1a6436586b7133259a45e8860b104e2dda5e8d5d7203e03f436586b71332143c90688b0946302bc44a49998d3257cc15d834707c64c449cf800d001e004c02389990576040cb018b7d2cca2dca4ccd6030a1e05843b780cb13322f445188fdf818637124ccc50f11e31b9cae8919e91630aecb018b7c802300445c84793a186037a008c1030982143c0088793241a22c460d8c1d0d46246455848b18a1e4834283810302621c6cb378b8908ba1a8c478879f02c602f45c38507211a0f2c4cc860b17191e4e28381030982143c3c98c1b182e1a8c03e834f08de20c441785b701a2209460e88870ede30623c9c50f0f260af44588ac90d4623c444c8811170601f47ef8b8c9163040c283871b026259bc3b78b868f27040c26088b10ede1e4c3518c5918ee3f9e03e85b7024e3f9c95387968f27040c260959f11e21e4cb318126ab3f3164b328c769163040c283871b026259bc2608c6b18ae23c403e8793024d1dbe327844728ae1dbc298439b98b231dc14bc07d1fbd00461cd82bd1562575c80f86cb0d6e0e6c15e82b516060aa41a683470d3203f426185070206143c098871b00224834b3788b112962f9c5f0860b27fa) (ReplayFast.packedGroup 6 0x9045c0846b05fe0904081956325424f6c3d080d1103a2124831878705b22b9a3c3c1e10102121434c942a871f14141b3c6a323490b666968a848213042425c94d710aa1ff4426881d10921f6c06886d5055e0c0408587df27ee41a414186fb065205a434d812d00ba16540e482430fa606aa084d185021109063c3838f06ce090415d95e101f60b6458d80ed243e2eda58dc0fb2bc2523c28c965f19490b66af08c0517ee487c28c8f2484830d9c3c382410972535c426884901a21f6c58d84b90206478c15d812724da148436a8301167a0b6258dc2bb0972535c42691e324da03b4a47851909ce578425c94d7109a2074424882501a22d9c5b186a326721bdc5b0848f10ee4ddc5b243678f0e0d9c25c94d7109a0aecb018b5d0fc3040c36a83010fb91e1e8a387870982040c15d94d7109a478cb01919915111e1e8a383678576580c1c78b7a85af1b2c1b38480821312e4a6b884b22fa21243f080d10a0204c417f82f10211090618e86eb05ae090216cd4df0f0d0b5e375826f05ae11ac3518f3b0576580c90f8f1101e2095412f92bb1e063b047988b1b0fad0b5e16b82d9071e0aec08184c12c0643f428c8c4129ae21348f194cf01da45b48cc8ab8a2db1baca61910f0bbe45b47984c418dd6310455d80fd0b72530c93050fd8576580c87e8c49157a03f4a61850108f2309a696c0b902a930be076946085b31bac1c782d908d61a8c79d96251e6e0b5c61782bb0206580c61892c700f62ad2617c6a3096634b430580fb29ae4c9c426961723c6040cb0c42d985b21bac18e824085b30b5c1c782d924120aec260960318621404a6b8ab5109a11e42dc881d1846121434c92f1185d4826ae48c3285b30b5c16c90fd0c163cdc78e82f10dce56242bc93f1157143f6ae48c4285b30b5c16c860b1e6e03ec07e84b929ae4c344258699101a45f4ad442d98a0e03ec07e84b929ae213440e91e30576040cb01914b1e22594455e8ec108f2076c613961d09090b5e375831d228e090615d920882131c6c8d295c522f60b640b382d70e721a6c2f28109012a43f412052a7985e30e44138c24a28b1ff41934b2784520c9a58dc56b2a9d1dbe3058b1e871f0e3ca25876f071d22c60678e728edf1dbc58d82bb2c0622c459382bb0d46580c081966525522dca593d2a90dd630942db8b2696371dbc28582bb254e451c8a28103057604ec114815902b603b405c94cf23c61fdc194830116354f9e2bb819ea54f0aec2858bb9228b487c792c0ed291d2c9e9538f25087e30e23b7c635203e03f42028154871f4a7459393932a0234bc287876f0a6a126c8a293e70576130429081032c062f3c617838f18454f9e394813b0ea2056c27c8647270702641f05145a28e0aecb0193e715692c9e94e8b270576580c8a29383179e597c61753838a1e04ec0ac80ed243e2e8a8a2d6032bae578434c95f3179d2c9e15d86e7228e4a740819603186625bc4b89145185e1a8c90f80ed2cca2c9c611514592e225bc07e9145164f4e0c593514581fa45147f18b26ab0701ac0645181869e46049e547a58f4a0592ab7c4b929ad0c7e282831ea9ab088c19554d3893e13e2a33c5052349518e15d9482a8930aec8a95185855e46129e0c2f10e36492c39b515b8452030cae747df8daa042c13f87df237a456c9e0542b973e2eac8e18bbca7ef593c44b88a101a246f49e0d06927531354294538d97562c4c9c3c13b26d7146405c815aa6cf189405c8418a6b321143d952a782064a9a928d25111454c8e4128914a623121c9b350fda1fa07ba95ac2ff17014a7629180faa51b040c0b1528182620bfc7d051f78572088c19451df85f60ca2783c3011e0d467e25c82af28914606aec9156a2e70d3c8ab4be78a060d3c2db8be6a2db2acc2dc8c26a2af12cc281846e96972d2c27c50b5977e193c5d750959c8a38140698e7c9e0f042cac14d4784122fc2647c223152931be373831527c11e7611285b905721e72635c51b18392f9e25e8be698b716b41754c598a0e469260ec13b02b903ee07d80111e0d2046076869910213066264932297cf11bc41a85c7216622648b94be18b7212125e8d0b50ded2d2e394962305d62d262fe83e0966f08a4195448d81860f34283852102620bfc38d81672cde1e7c246880a9337143c3b749938c6e4f82478c34d203d227605e9156904f0f349fb439b82762272008c50f07c61304008813b07360aec39488f1241a209cacb8b492af2476c3a286990c02160430b9219240a0bec5a58229253a0ca2413c8f100220e6c5e88be105920e344c982290576143c9068729027605841f18b3716de182c4cd8b670d46487cadd8485104e03b42d88b6502ba460405783072129266e09d850f08c6575c80f80fd0be2266c0ae4be1a28e004259bc3e30c6608cc59b8fd297a30e6c28788f1241a0e3400882c9228e264c5b548f187360aec008810311e2451c8ed86992be62d2cb328b609697476c34c95f30e5204ecabc9597228e599c5b54b49a3b61ca428787450b0218c49b685ed131712843a848f187360aec008813b0592040c1f1889d228e262c11492f916c223c45b3498b8022451c1f1813b113a1ca41cd82c90206143c5a4876f13162e7c5da8b6f01860ddc36a83010fba4d424c5c2bb020613045a586d5060257cc3ee898b0d461e8441488871759))))) (q (q (q (ReplayFast.packedGroup 6 0x1edc3dd878901e61184096883b02c6030c3b447ed8d4612e4a6b884d23c632fa3f5c30502761ca418582eb0a321f963aa875309421b9492090aa8e6b030c9d9469b860a040c832884d23c646645ab8a9a8cc34664557437d8a2a59621bdc5190276118cb2c80fd224212021a1c2bd2a0d0c1618283432352558c17d9065109a478c081919900062a6a1a1c85b063a148c0b0834309162e9a1a1c3050262040c25c94d7109203440b1884d23c64664280884b22fa213c442880d23ae0c0c17d871b06f6216c29183430e66182c5474343817a466434c86a30686182c1be86372c52129421d84e7079613d41f880ab01a647740ae437d8c164c5433080d72691043e07a810e86872a8c31c8ba2860b148c42d834306f64194182884d103a0df48378b5d25ca2e021bec85b06f6148c1a183050d32508c832884d23c6040caab4343863a05841be43058972535c426881d109645f4280841f063a0d0c34d906f16ea182c39987352b020c143f590f08d37040c25c94d7109a478c8cc881d1096203442487db0a021a8c34d86a10fca53bc36a9287056a1a342d994df00f2034c55a860b07de0d04a5a47e58d461a6454e82bf24762de21a1c1030972535c42691e32332212c8be884901a21404290816902c6136c097812d0fca21348f1881d10921f6c25c94ef0daa4a1c15a868d107616cca6f807700f20d0c9d847e5863a0c143f687e5156a1384305943686f7216c1bd84b90a562124068884d23c604c4081919929b2058a31cc2bf24750dee18e852302c20dec1bec48b18650dee25c852b109a20741bd8b8125ca508c34c8f4086f7140425c852b109a478c949881d109645f4424882501a20c741be923916ee030c1bd8b7286fb140425c852b109a478c949881d109645f4424882501a20c7434c86a306fa30e4061837a86fb040c8cc86a3254e14549b4437b8206058c270837b0e66182c6169377122a123c912437b8206058c096812f02d21a64351869b0d4230e49bb891506860df41bd86390fde4bc44ba4c39a5e230e242dd18d2c26216c25c852b10920344098884d23c6040c8cc8163017a030c5489091153612e4295884d23c64664949881d26822a3491cc07d24714d068cc85190d462a34b108a9292d30f5c21e94fb083218dc9a0485b863a216cb388b81020612e4295884d23c64a4c40e851916e601f42db8121073a4cac076848f12d22de2b38c3d7020612e4295884901a210f484894fb2ce202f431b8163025613542708b81097214ac4278885109645f428c831d0c1202e47a8841901da18048c287330de2198242dcb81097214ac42691e3103a212c8be8849104a0344280885b16ed4da65599621157125a69a586f290b7040c0619377110e24540b181690686123c1be837b0c721384097812d244a1a8c34d86a10fde25d49b489688fdf216c97987ef00f21a3418256778a3202e4315821f0b16106ab10c0fd2c41489691286f2ac2712e4b09852aabb3068c10f54fb87ae10f49ee52b196fa4ed45b5518d89724b94a1180030d320bec2958849109a034440e95631e8341bc5ae4b4180fa03824dac7a301a220ac42494fb08490e1e1c383c8922713cc20c844b0c3713dc27995d902b9184e00182fb0972558c068884929ee000cb1e871d231a1d140b0861327a62d02309c6130c3658f4252874f12c2244c958802306963d044da51fb8ea21d4c31b82fb29fa059c26a84df0a524ee421343c98ac20f248fd56758dce0c3c3ab48778c9e20fc43b8331292559c628c835b2986053420a565fa3aa1294b2f93d2a9fb1e8c068882b109253f2b2fc4412cbd59a662384fd2b362b02b2fc4f30c9e0e1c43b875706621a14343861d0bb9596607e8c1c98272abc2dc8c12ac8f16dcae65633a8f61762b0cc5b90565585e38e918cac17543477355c7ab8e1d4ab00c58321f557fe09d9578abeb3b040de8ed6abe700c4aedc57120bd41d68b2963320ea1cfaaecc41b08ef014423b55d1a90649b426a960890e30bdc3f48870ab9f21143dd55c586ee3d4c4248825084556ee07d8ae0a7cb4f943fd55a9a5ee09faacfc30116b955ce6f58666aa9f456424d9204a87f03b4a41543d838e54d2986c19503260b92824c0fd0d924c34824543b89d21d4aa15c37707314fde2c18581237d4fc6b12821ea78f20b43d38162a387530c13091c2a74b0f349d2538d8606475a99cd33911414e2e28084b902c2122c3058529133e212a99cd1bd2add498627a815aa46f040c83f8162a25f01b489751d78a02475a904c3cb08314616280960aa2db018401450fd896650ea834c6a317cd3c96283938a988312f4aed4b33985648dc61b47dfa78e1052120c2bb04810b6617a841125d509063ef824102064f6a120c2d9048246dca25831d0446004457347e18602042c91447df85b21f7c3f0852301f609049c647e184820c745ed80110a1e30dc12087e10f4241a4095815b01722cca3efd1470fbd0b661208bc305b23102653d11927693296025809b041255cc0fe4c418972310488c91b4988309045c08b6f2bc21f84a1e8bbc9637030c5da42d9a28e0b6458d82bb01da12e41208c4102620bfca414c41988e50fc9364b1b85b209043ef82ff2ac60344424906d20c62d4c6968ca68fbf09045c042d981fa0aec16c47938f26059a3e9c2ff09721e1e88c956285b3) (q (ReplayFast.packedGroup 6 0x44ac0b08523030a12ec081848b083a1e8406891e3109226d45b28bb5061e4164575872d18052ed626686db0eae1d4c39386550b9a0b143884b65899a034442486db018653f48fd85290c6e1c9439385010eae0cbc38885d30b9a55f24dac41d01a2212425d89b50a5214045da49b581a221244da85290a022e7a20ec48b22561b6c0b08523030a040c173932302624ed4ab1816305f6030c3ab87530e4e2d9432a82c30b3e16a420e8710891712ec0b08523030a44ac58c848b01a22124294850108fa324a245c1610a46061489586db02060b9c9918131276a058c061848b16c92c6636d8b18a6472ddc08180c302c605a426a82fb20c21d5c4248637264544ae25d8103274e04c49d893ad212202f489553ada74e04c4081830520ca212406893aca7634e9c18293b101a22124830850117914ec625d8103276a558c17d8b9d00fa2f245b685010dce1d4c27b8527109a478c09080ed1ea22c429d6d34102c54e9e173830516fd4e2e9d38756992703444248c93136a41b465b4c93a0da324a4dac0c313694dbeb2d9124a6d301ec559534985520ca29a0c0c3176525a606f80ab12d148c606192310a561354268848302ce4dbc3134427890e109a981c4d520c1109e06193c7084d4bc6061923120c20bec424875901a22094977c63727654a9e3a982fb018647ec243848326e2137c0b55145a28a21524dac37713694a56312841aa46348c483052658c4a112c20c523b82763d4291cd06d2463455c42452258b7657328f3d1e720c947fe2e687109cf347940904e319c62036473c4add80fa2b728cfc2ab06511f968de94d685cf05842918185061604ec39482eb0a321f9409d872906160bacabc85191652571c8b487550c3a128442d962305ce08b4aec51918a0213f4663472d80f61cb28c2c4c7238d3f5625d9184916f146409080ed02ba3d4405593ad01c5020604088b68e5b0ac409346498e5a19247ea518d803a008c1a480c90869455e41280d1018605a40b38491260542ee0818168a0b312eca6b4fd587ae1104a6991fe9f430bfc5ba4f41a2ae581c1f547eb90aa1ff425c82af06021fac8cf4f33869e4bba65fc04b1a8d328e0698e1899171ca409d82eb217616b425093e08fd747dc3f5445f846e117a322c6990c89316e1578301065130e61ed80a896a318b410e4b2988ca2d42552c10305764f6a550c5010e71138632784e092eb189420c496f8452591a48ac2b917c121ee20d841707ae1162310c6210896104a43bc37f02b9216e09d80b918b51fbe0ca91908fdb18b43a347eb8daa042c424884d01a21f6c40e93b502d20a0c37d82f700ba1654a9087e688c31b2423047b789fa11ba3c4c2ff2b3d1da62348467049d19862368c0a860b058429183050309184eafe832889c30f5c59444dd8186209406884e109ba4eda245c30f0dce1d5c3258753057e4f24116866f0cea1da2182c523063a058418286570916198428d871d16ae585c309897112de599a309c00305f612e40988fa10c251986291831d02c20c1432b848b0cc2040c25c8bab29ae21348f19199151d19861828523063a058432b848b0f12198408184b90dd6597c3f594d71092213406891e323321edc17d830b2a3605a23dbc5190f6e2a223f5c161060a148c18e865709161e2433081030fd60c2c5c047eb8a321edc3f64661826219843f591d706062d8a3f5c4b917fa53bc3f547ed89724994aab47eb826227044df8bfd19160c0c43b8fa119451986098810309721bacb2f866129ae475c424884d060603448f18163233252c2330c4b90a56040c424884d01a2478c9da86608f6f04ec3949169288e0bac25090bb0c4a08b405c8f5104ae087a3c4c305061e1b9c3ab864b0ea6148c18e81610cae122c15f93c9045a19bc33a8b070ed313cc274841308320d1c868814d04da09942c3819523951c6603e92ca8de7022c2ef88568d3712e42db852b109a30bc8874645869a3c921bfc51906fd118628c862d252a3d421bfc4f50292106a182c4b90d36535c426881d060a0c7429181610fd61184837837f0916451c5fc437f89720c14394830b0d36535c426881d08c219143f5813b05d6511cabc824d06fe118c28a923b09f2588c365834b0bfa59021bfc3050616451c25c84610d36535c426881d0e52191483787eb23c6040c8cc884f110a1bcc1bf8aa68de708843aa8637262a2a8a322c2a90dee1b3c3a9437f8d36140425c94d71096171c91880ed08ba1184426881d252648e483787eb23c6040c8cc88550f0a45f44248305061614843c493e10d9e1bdc379883b023a16cc3b4865d244a038438c80c3018219141bf887a8ed3118425c869b29ae213440e83050616040c8f191990fd641bc3c493e10d9e1bcca23914702761ca41758b57063a1bac30487690f6e09649f847b784da3f54799865f20b11e261859447049a451c25c94d710922094068813b0e5255e45ab831d0dd618dc48a86090ed21e24ae0821e8f13068c55288e727f91da618e852301564e2c55144618fd612e434d94d7109a478c0819199063a148c0b0846109162b8a230c3050616511c11b869b08c21a643f584b929ae21348f181032332451c3f68515247603f415490d9221e2a82230c6a3020612e4a6b884d23c6207442487db01a21484a7786d5056a4a1c3468281230a214c2d9807700f2) (ReplayFast.packedGroup 6 0x2c4426085a116261434a808e6716162c1428185b7069e01f48bb883110223cca2d0cb0f160e1cbc2d05697961e2c1c8b38b130b4318cc3058f3687631684a3d83b106e2131c2ef51378bb6176436f9136ad2b40047ac81bf1f115a4e33994fca0ff01ec25a907f2ac5529e07694a69e7b3cf482b5691807e50141aa54a58052050ca524831869e20c20b5c377018605aa9d9d43527655a3e33894fcad1b05c406741ad806206b4b45c41120bd5a262b8901caa731c7428d813502fe456424b849b093a1d4421890aca78f05040bb91dd01f24f1ca9c815b0142483ab43c30902fa0ce23f2c7e511655a16188817d026a5a0e9ca81592d0352f4b3fc0f9278d56be31195aea4b7143492d567d80e206dab3dc4cb2cf3143c0bf8534acbf0c64b2f5671a3561c22a3cc10328f153f68b0872527794f9628084bb27ca53f2b33c3050481597e0898b3aacb319a444491bd0a554a5e3a1870b0e1a168494b5647820e0ad40915343a6861d62b20c7650f9558e636085790e1558a65d686e727ea0a9a591c3411645441e8838858ac471b6c3ab45ff88ca119c27684ef0bfd58862be8370aa5b179ca9656138f861ffa0dcc49d051e06e276fcee11e260b2c16a8ede9dc30b2c1678ee0ac17024cb03c5e703e10ef61de83a8837306e40dd806f095553661da94d8a837005ca0d55df9df239cc06a8e3aabb3005c0078082ab9b196caa255b5852255523c5c78b0f5d567e38383b70bbd563e2ba803b20bd55e63dd87cd2aaf06ac00381eeaa43044c5d6951b89ee05eaa7ec2ad0fd951ae156946aa9b315f42ee5203897e480aa69c07d27bd52d605c94bca9630c44001548580c252da7d4c3e308d60d3c7d48dd6a8ff03e405a815ca8f304c43d254478382074c7bb54399c2a0e548115437899a132c22d43dd87ba10eaa1ac223044e2e32a13c019003e0332a07c65d0cbe416a89dcb4f22754fc64fc89f50c1627ba9f0c5b915714f4e831919baa2a037a75dd19b1d754f267e7865d20954d9e28c83d708824d9a9e3c14d2c714ede0508200a7672a5c1148a8aa763003c06653ad862e05045a5c72916954ea62189342890f121c248839ca74f05f49d3411b897e124408d839ca74f04d49b6c5152bbd4ce6588873513f54cae09a8b28a64712e4295530389820aec37b52ef861e1b9c2639426a563193c9df52998996143c298523183aa40728fdc05d03553aee75c8ebb03be3afa8eec13502f1466e8cd81d503a23c2a8cdcef103b23baa895c71d0a1a1d0a2fdc5fb03f5446628d90a98e461d124b4d091017a08a44b44bad8dce1d625bbd1470dce08042fd8750885305fc9c9442789162124981842682d3455c214884902d12cee0bf906a93031ca43a84929851206ca45bc02d0aca0fa4452c39506a9223616d90808fdb0bf491647eb8452494c8304735860a1cd458187ed160257848a38b0b15fe41b408487ea8e6b0c1439a8b012bc22c2c5ab914716262cf457f473582621cd457f8303121e475c34c942316251fb63e98b028e6b1cd49728b128e6b0c14098852323ae0bec39a86a30dce2c2c3a9851501fa3d3239acb0d0fda1cd44fd47ed85f641ac0898aff267241ba39ac2fb0e360b241818aff22c61b9c166960b0ead1afe8c78b108543045415046bb827602c405c90a882cf04c417f81668d7314643f644e186364b9a268c5d30b9a472a0b4c16902ce121c9d4448b904a034439a448384462cea214c7a329fa20ac2418428884f418429584d1084d107606180d1104a455c17d92ef0ead0d768ab88492461023617381610a3244ac36d808d0e3a4b9c3a193bd0e8a0bec35d86370bda4a9c1ae8653083a0f5c848843d231a1ae400d80210191107625d911905ce44ac36d852302c2061404692e50e3a4ef497382fb0a321d0c35d8637254e0d7425d919b2ac6135445b852886bb0d74068884920da2eb21aed56316ed02360b0912b0db6040c25d841d07ae122c84894fb087a133405e8653231a02343a982fb2b090236277808d0192008499a835d2395122e25d848b09c20bec3c3461b80d25212270c4bb0a56107489586db0a4605840c287570ca61d4c24583d70206212442680d123c64ed444684e10a321afc18e86090a3202e4b3b862b0666106c30d857d0e151afe35f88a489c313dc25d84e1239522360ca819112520b0c14e44e19266241c03e91dd1ea1122e0b08523030a44ac20e848b020612ec17384e105f60c3c4c0888d0a5126062808b80916f148c0b081852256122c08184bb05ce2236424884d10aa03448f1878523362dcc958812b00fa22da270c1610a460614895841d09161b6c17385190ea61d5c27b87250e4e194c270850109fa26044c18c47111a472c452c4c7114944ae895852302c2061400182fb09761e1c9d346fd82761bf2051c4f50145445625794788f6f12bc3db46c589721b12889c4b12b1d3f862fe8fe089af0a4c16d9113222a08021e7c4d7079d47c615a9298a29b12fc8f8510f897a443a48cc4c11231324e258932a976b146c9b64391820e0e425b2c2b522992ce62599434906312c44184aeb8dce503a3dcc18b0f7126d628395b489c3040c17385190a4624bc270892d0ac22ce42bc857d10f602e4a1c44e1855251fcacd8ab289171b6c8ea84e10c9e4f4c24c834907121d5c39280c9065e00848b08710883b))) (q (ReplayFast.packedGroup 6 0x3d444e083cd25ee09ec0e38900a61359ec98455ada5ce05bc8b35309ae1e4c24ac989cea6132724ad686db27ca535c4ab884902265be49418319104a133427b964d135605ec31b9308ae1f131cadf570d8e52143c09d8b28ae170334856570982260c64b83c0cd235d51062269440ae0b43f435188992e0745f4a33570182822ca22abc1830aad5bfe26595f0adfb05f41888338adf71b7cb7cc1132be1433e27784aa8c87178c2b8860d219e4b3a320c6410a7e190ab73c1032dcd509630f9424adef143429856f5908a1f32b79c567072a445ab78c4cb0e115bbe101955e9f4f179c7d356ed8a32056ab75c0d51d1936de06a8db6adbb097c384550f8a1e14da6e8cdcd1ba20b3c6ea53b1801a4ec2881c097220652da93fc377069e0f34a15927f0849534e03d807d1519534608382b5299e4794a7f485f8312166442f53cf831e06547aa818f1eb20b3ca8751f183a23dda5adc10716b541d69e786648fbb1f743fb4b5b80fa12fc1568b59a9a2049a5a9c71d20e9227e03e85b723fa227c45090b3227e121a38fc6b50e3d2d1e18786e705865b743a9478789761e1a59fc01116b22cfc5ad847d16a641b442691e32daa2a1259fc01116b2041ca778b3f29a62d4c5b284c5168e418c426851523e1534e0088b59281b0ad4083940c8aaf143c2ab5413871a534a8c3c4c721ad0bbe63783150e5205049239353048a0bba40dc81b249120f605e82fb23b91a762878e668823104496744db8d4a1a7441e44d98992461a24ac4d9092a136ca0951ef897e47bab74c3192c994e6e061837702064e6c90156e7897e01f49c8491f8b0e247ab72c3bb08b55b8e07695a6914b00cc4524aeb861e59343258aeaadc3007401381172be15b7e18782a4adbb1b6c26684d10e2150b636d9623285a1d4a75bceb703aa3b42b6dc1d31d6d5b66144954aadaf01441b656d589765b4e083872cada305f419d56cf836a552c37290f6ad9b11149ee56cb865e000a91bc07b026248dab64d1e528d55b1e2f6866f0c61239620288e4ad8b12ac14894c6a6cb16549b256c38b1e5b062e08861218e214a9b2c5c128ca4312890c04d22424d92b5fc18b012a015c3ad56bd908218ea88bc03d222d5aee0318082aacf0394ab356b9809a0dbc86c90faa27319e489c53fb808e4feab5bcf310de23c42b5ac38d0109026631986310a361c8404c56b388da00f4449c0e51125467e111919e9fcf040c26082bb1fcd1f7636a87dc890f121c90156678e5e599ab58c10723e15abea018186ad5b1314045535780d6033294dc0792535055e9ab80850082055ab55d31709555aa609882f10f495a9e28d963caa2b545424154fd8db653f438456a5855e1fb2b51d0ad003a008c0664d339a9a352c1388d32ad43353c3988d548e3f1c7c124410580ae0414090569f8db64dca9adc4c70d860b1493742e185c24d6ab4ec2bb2622562ab4dd257023d524e36d9374a717524c9c551858d8646129a5c22301c1046e9a580ed023e0484378811aa8b712f4351945aad3351ec2ed5697a3364182b40c07d01c559c607e90d6a9ab207487e45f78bee0f82a68d1e329a152f615b94d4981b040c15b907e963f04c48eb4aab83060cea4afc4cd0e2125764af895d062205f48358aab262e3f8c58f4aab862205f4835810123ba060404b94bd02aa1464555415fad02057a5fcc4cd25592aae6068bf920c621348f184bb01da048403d8aaaa96b1464a5a549d8a2e5272b2bc51924c2106ab19c57f2c65580e0ca8191053922962b488a4ab970504394831705d5555e2cc85e92aad561e86387c3218a14fc42c50439c5641541ca90429b8337041ca8e90a76706d4aa59656a63f0c5c9735291860a03ea92ac5790c5d475611495cb20c1244e05c8912a3734a4429451818b7249ca86ac0210199419e83380ab0a06182c87e86a3133e2262833d45101da0552799c927048222f2632c22718c939eeafe8b02961b38dc0698dce8f131e245078b0985fa2842418d0d501591afe9c184f8813f027c09a80ca8b432dc4509830316bd14e62dc82bd20cd08ce58680118a72004458884cb0b424a64287817f13f61afc57f883116262c0c18082ad2c062c045818907120a1b6c4c08e7b161e08cc1148d5706524c7c3f99157161139ee36d968f0c8e192cb38483180222c44408c6bd22551afe0088b110dbe14e40bf89fb02064a6428785a1099611f48dc82c116162c4c3868711096a141434c85b10d7e2c1403e939110622c1c21f8b088d7f2c4c4fd920d0886112458782330c66033cac38b072766182c73d45a18d7e004629c81830b422c0c15d85390a1e05fc90689fb160a040c0089203160e1e448f980d1104a126444391d51611168629c85a1160e00440bf89fa8b432c0c58786eb21122c142db82330452177c7e845398a724aa42858b05097e168458785350a6e132c21f807d16222c242db837724aa203c068882526ee27ec0c08b03046608a477c45a1a89614e629c9183162114e6a808b0b160e16849c98b05069e12d44088b130d4645cc4178835104a42cc8c084e91e6614e424d87510c6e193c9e58b089e67111c7995181aa022c2c58385a127262c141a784b528ae3cce584807d285520462d09393160a54045858b070a1a4564a2b871d0a6e126c584875129e618dc39f8699230116865838b0f2d2e) (q (ReplayFast.packedGroup 6 0x24c400a80270046007425c86e30a56212442580d122fa46d49e2959312c61c6c178850106ce1cdc34c895685a30bf415786d50972147c19f852b1092213442a87db103a478c3fe964f0df65a941928567020e1a34a3594df050609fc017859505a60b4444984db08ba13f41e987f08f171314a7046e38dc61fec8de93228dc70abc17e83292d4a088cafe96a712011b161a3801506920074264844f25b9189e03a86e2853f0a7c87e4451868e0d2c4b18955293a243204fc78b013e03f4289834708271b24240409f91b2189c04f84511362058c9dd8347082626bc4e589bb069e40ec2de88fc88272364313809f08a226c40b193bb12660d1c2db903b126a0d3c49c409f926e24c446c878b13621b1404f959313924a04468409f8f1624c446c89b1126e027c4d69593136e232a04fc78b013e13f4ac989310c4e23643c589b1126e027c3628517068e0d2c22c84130c024a044b788d6813f1e2c28b88d902c6189c9dd8b2b2b261c7446a8b29126e007404f845901863a524d8c16312811e2e46c81630c4e4eec498878b137a27044d889e3139e16ec47f49cf85e2409a4e0c55d0a9623640b189310c4e1e2c36693bb13822cac4ed9207139127062ae854b11b2058c49886270f1626f436693bb068e27044d989cf0b6e41b481f9057109a11b415d9460938324c431388d90f161b142808529109645f48d286a3127126f64ef89d313c2272c83686a32e06212a3c5c93f02c60d1c1a5878b13ae26c44f18f6b0e360bc4280884b22fa26d439c89bd0c02144422c84128f1711ac0b193bb068e0aec28a89c10e360bc407e84810d3236943c590149b4b458c59549c18576276c34d89b28f1727041a3903f0aba152c98c825504be3ac47f78f61007a03943c5819e93830d1c81f85730aee415c12f8f6090371c6c28f83cd10352546156920291b3189c498816311b226c44d789512b26232c4d5c229154925464d884c1132e26cc4d595c90d46519c46588af02fe48ac40e964f12a123663138023003a369400e8163126e008c0658015003a02149dd88d900fa3f7a46cc8d911ae01f42db8e268c4f24c40b1893700460074313923d1c46032c4e089cdad4e00424e0c55d0a96265c36689cd002a007404283471382236497b807d0206030c2268dc12721270600a801d010a0aec4e095c911a201f43518e2c9383005400e8085068e273c77f939b11ba05fca258dd7069e270297bc377137a1cb446c523d8c4e24c40b189b10a46388c46580fb134e5104ae489b29c47008c00e8da582fe59e424e970a8c4f24c40b189370c4e26c44d689b71196058c4d8959313660bc438d834722c61a643518891135526de25c92808c4f388c4db893707c624c40b18453096e53dc4248825279618dcadc88550ffa212c8be84ff079a0ddc6d289450e360bc439b89410d32251435180bd0c4e5a941a389571e2622444684957868e22444ab4da59282157401384b729ee212441283cd279618dc42a87fd09fe0b2428f871d1b4a1d54b3582fb049e3fb497b923c936f24dc711893102c6008c00e949108a63d4c425917d136e2704ac988cf0196030c74c49b78e360bc428089b70e6d52463f68906936f1a641a389bd0d4626dc448c0fd1121388e711891b93721fb448d4e2382c60f8c22989d7002a154c2a5801d0bba23e404385bd00fe388a983d5bf13914b7604183c0a567030c91bc4c1057a48da94ac4c52b7d3c4e18c9520932f130cadf47ed8a320d1c1a580b925291cb609881032bf5058e3f689311e26058c39686db058a154c00e81b72dbe2514470940112551cb600a801d0e5a021436d85530a9612744cb92b30e22176c3388e2500fa01ec47952b3803a009c161811724e70c4400e80232e111cb636d84cd2be21cb44cbc027003a59d43ab8311022d1cb636d84cd2be249cca7241638db65a8c3f682c9126e00542ae8027003a265c0b18311292213dc396824f0106256c2a9801d11f206ec03d8df31c3209d47045273899a0d1c00a83490baa5aec1e2472d80460074089816b819a05ea0b1c6db11aa04c4061810302c61e848f1816b0c6e59d44ad96e1095a1cb447c416b91aa040c09880c302c61e8c442882b02d60b0c98389ad099a4b7438889d311f216c4939416b91aa040c098895b2dc20c0c0b54f138db65a8c3f6893725ce4efc17d86371e26265c97292b312b62354b708107026205ae266816b13593c4e9df86370e3a1b6c3f689371e2624c497292b309fe00540138023003a4a9cb88d3c5280e22e2789d3bf29ca585c49a495d861a25725ebc4af17ad3bfe03e89b29dc33c4c7708efeae1f04c4759570982fa03348ee5707a9ca4efab51c7ed231e24c2b37c1032cdd56c608996a2ab5b1b6cad696fea16742cca154e2f899647ca59fce2f1e611fb63f68b3f2b6224dc011801d01960bc40618e8cab631fb445f530982622c7259fd2bf0fda237417f847d139e303448047ed8fda2cfcac9919712c52cfe3f6967b167e5c1c1788937261241b442a87fd064a465cad85707856e239c8cbc319004600740899706967f008c00e970912b51fb649b9309055a2cfc17884b50fda1fd43fb917d23c6519ca35846d068e408a59fc2fd055a041cb3d8937261212d422e851f2b2604d44ed92c709fa41b48cb8849109a21543ed91e30ffa2cfca35832901da) (ReplayFast.packedGroup 6 0x5a425c9647061a2522228c699068e1e2a04fc02702d212e40448937068e0d2404f89670576114436280750e6e14a442688b90d321e4c4bb84c5078a11fc2d88c2e8f27027c044896702d222e43518792917305a425c80890e6e14a4426881d2c9e465c4a446c58d8a1cde28087928d8b0aec25c83470a5246e442680ed103a478c8a7914b12ee124c87e879288a3259c15d896d1ea621348f19293103a0ddc25c807d0e320e6408f931108da25dc28a811a813f027c169c4a926e9009e16981690112231c46a959711ba140425c8529109a207400a80270046007409d845111a24b3449293c488a304ec1a584650a2a4d52169c0892e1a231a0b4c089125e5c340b4893c85a30f349b8416988a2250404489370e6e0b4436282d30c6e05a421388c682d318dc49b86db26e60bec0b488cf11ba52649dc905885a70b4c20e88c685a70b4c20ec6db13010b4e36d841d10920b4a168c8b9003a008c0658523011224dc1a3834911b2114c26685d5078a01d436282d11195122e42a878501b50b461a38f872b2e25dc836884910aa122c3c2863701c20884168891091b30d1c7c394331196030c748959712e225dc1a7896c9197565c46348b9ae0e148c22b801d0046032c49b80890ab2152c31788b90db61ca43628e971196235c4dd84ff25e1232e465835d084e0bec4c948cb919e182c46e48b98a96156431789711306231c4be80c30c163a5a39bc73712811e4eac989828e6f0224a49892e8dc713341e2462180460074184817d0c411b1606188be8c4303349744451853e0f4e044892e85a70d1c82c906d13063e1c4bb429f8e520d2c232813b282105ae03d934a82c7050439483172685027e0a08023003a0c5c0b540899362027c0b18937053e022416983d30a1e060c29a849b0a6e512c00a802308a208b433a80bb0ea2138e27b815a88a300742a981830592114418781bb004e1574127854b132e1b3436284c128960cf42ee84e304ba055405592b30c41189e081907e8c4323cc47b88f528b62402271c015003a0214135885701da4e7447944518a1e060c29a849b0a6e1d5c33a8aaa87a70f4c14f808901f6246a169c3d301120a7c04f80fb05a6585c4dc42d3802a007436281832896021464d89a685a3188c340408981120a7c04f893705a20a7c0b08937004600741698305067f032c0618e7285a70224169829f02c6276c0b089370aba008c2a9854b003a032c0618e9d1d32175c1db95bf0d9a51344e442d381120a7c49b82d3067e16e447c83d3926e0a7c991884901a25c3a19fc13113a627848eb8501060641845b588490dce1072169c089053e027c49b82d185a25c3c3d0942325ca207434c906f12b50b4609893231092034496b80028113027c0b189970aba152c16986cd05a2265c0c1850f068e005400e8f231cce4eec79880891bc23cd41ca86a313650b4e04f81830ab2154c8ac849b0c410b467cc809e853f0a7c168809f02c60b4c39b88dc85a722f400a80270046007411687ed119e141c16988d528fa5c42169c72f068e00542ae854b003a1b144cb88cb010a2344366834f00fa1a8c70f42d1813e0b440c088be85a3027c14f88d511ae22e499182bd0b7212e400a802700460074426881d2c321bec9e2849325ca2374280959a853f49cc04fc2d105a626c404f8931126e0a7c19f816105fe0f4c06181670f4e04c417f851f068e0d2426489ab0dce1304950810328c601d407683c1239e11244e589bb08ba140c1e6937b09c50cfe14f82d31362027c0b1833f09921144ad892a922b2233c46b85590aba152c4cb88dd0d9a18bc46886a318f9114604f833f053e0b4c4d8816302fe1b9c2ac855321121144310c65521ed114646788d70ab215742a5899711ba1b3431795a111a10cfe14f82d1232e235214fc2d105a626c404f8931126e0a7c1a383490186059c3d080d1103a1fcc19f8b6b13a61b5415796a50992278438e84c12542449403a8699250a0f1219fc0c302ce03443f9813105fe456c07d822905e21e4c62d80ab08a10a7e16882d31362027c4988015004e008c00e829f16d64f144ad817f255208a44aa82bb2bf21b8a14fc2d105a626c404f8931068e1b54157833f11ae274c0bf92a91376188480f8507053e272a19fc931013e26c416882fd055e1b5426d87f7103a478c31388d92b26276c19f90fd095a4c1a46cc4c92cf1189e1a3834911aa132494386270d19136e114832885a30b4c4d8809f126224dc26d82d08fd708a4157832885a312e4295884901a246d425c852b10aa1ff41c682bb0fd61b8c17e919f065208a416846e3802a009c011801d0dc51fae178850127ca1fac5b546e3a78a564c4b144db936212e4498852b109203448da84da8c43235cac989e089b7465c45f42d389b6465c16944db926226c426d87d30a46061426d89311362058c04f84b90a56212c8be8621119e13fc3718737ad4e22f2310c347069614643f686211e651b8e46e8367252a234226dc09f0d8a24f21e9c09f07a613144e4893111aa303447c43d3926226c415d89370046007437396f92be223540c280cb05fe030c735828b1cdd0b4e4d8809f12620b4c362895b05760f4a14fc29f06cd0f4e260834706960cfc4ed851b0c4226e4260833f13b603ecac988d4867f1b541a396a50fee2074b2790fd0d321e2c4e442d39362)))) (q (q (ReplayFast.packedGroup 6 0x24cc2a58945053e2504070893d0972140429488550f0a120c470454bab261186013801506960d241b3c023003a0324327843a853f009c00a92b1002a009c070893d06960d24011801d128a193c21d841d2c4603244978319062224ac9f289308213245c00a40e1804e266c00a40858d4645ca00ac02701c2005449a843f0a1614dc01380e1002a24d421f817f11e500560708109002a25040bf89a6802b24fc14f89450c16152c2ac83e30c5e04240708015003a1b6cb7f83671266021403e8e2886cf009c1a3834b004642344cc816d060d0a7e08480e1127e009c1a3850d0e3a2ca4095829f0db64efcae984cb2b5a3e1c97396ff0c6e110c45f893905f604044998503096205941a7879f0f46171c442846f0d3243bc94f96cb12f90a7e0708109127e154c2a5894106ce24e423096f709920a7a230c10912820d9c49c80e1127e009c2a9854b08860a7e49985d70b6e0d3c14f436781c2143438e8b29068e051c8e7429f868e40fa084c0e1127e009c1a38015003a04248b3850d22b22504aee84c316a624cc49c85b7069e021403e8e1c8213038449f8027128a04244a0850f132e577449c9069126504268c180e1927e009c1a5834901c2042414f8367126a116c230843286cf03841b3829f8aa6152c49f893d01c204244998f53109e221442691e32526207442480d1004e0d2c1a48023003a22fc06488f3087618dc14f89450f3a22744a085d70b6e199c4d789410b6e25142ae854b12721b343518c9301ae3a6a44ec601053e251436d916b125e4ed44958983061e50ea3cec93d1ea62124068829f128a0d24013834b003a008c064899308751186a5889450c16264a084c93f135a04221b3d4b5120d04260708023003a04241b380c8821324f4070893f004e424449a90631092213c0688885053e04244a24367927a0c344959065109a478cb6a88e0853f2d5ca5892e5125e22fc9da892a8213009c1a583490876424431b93151269038614f80e1021224ba14fc93d06ce24cc7a988550f0a0384497897d053e02f45a0429f804e0d2c1a48435053e116a1b3c0e1125e24f4498897d127e133423e893920da13f442a884f0f0a221449e80272b2e25141b389350a3225a21b3c027068e0d2c1a4860b262a475431b85b1087622741e240e1927a03844a0836720ca13344be8931127e008c00e88550ffa118406496fb125656cc93888e088c3213c44288550ffa212c8be84cd127e009c1a585590aba0d242a9854b0876424431b89350cce26d42d8957d266e4b9c15491de86cf03844a0893d126225f449f85530a9615642ae802706960d244998f5310962154427917d0ffa1e144428367127213f4230957d0f3a10ec21a863708b61c7433285170c021d123cec0bd11a22382230c93105e20c9c17d95b305fe22fc08991b286cf24f41a38f87098e251428089b5234a24d434c8511237d038649e897d127e009c1a3834b06924c8c42a884f0f0a22141b3893908c210d421980bd0c6e038433380750b6216dc1e1893286cf154c2a58559127e157449e89312646212c8be84fd06ce55f4ac988bf0f3a2382230c55d0a9615642a9893f126226c4abe890708c24cf422d49b1927a4c8c42691e325262074425917d0a020d9c38d82f1127226bc39c4109927a24c44a09323109a2074acb89450e52451c49586d502120abc45f90fd2e02145449c49af8982009c3058935087a14449768932932718dc49e85011326213c4428665135b089c47049a7a52222fa4c9d0611279260e1a583470c1624d4ad1890692fb24c4114893e90db025c2179356908f15942c7886d108e17023c4c675293506e625481b88b431e242d047358e6a08ca38cc4bf0e3123e628288f8918f00fc46349778982591a4b8c1831ae125be2b996b292db12fc9ce496789fe501a4b1c3092da1256e1808b0892af4cf4b06495589fe2f5a3b0c0230ec10d662bb835892931b6cb7849378ae6445a492c50d28ad23ce1a588f284831cbc12040a389da028a002c2150009246e0538b48922f3dd401343cf8a063d021a2c345079d2446083961a920317e4b1848fd897651b247cc4b3122d23d625d95d08ec300843b047b98bce1ee2479d18d004d118607e846091bb12ec936453d8a1214f246cc0fd2ca10d6601f835891a3545429348cf84521f8419484d527aa1fea465c5190a2a43ea463c57725f6061a45cd3ff1fb11e4e3c988b92106077c0ee8df091731e4c6f78f7303c23e023c9c7931172071c0e48e0c91731e4c6fe81cf1f751e4e0e281cd0396380a3c5c4f9094605da39bcde30e6e196c32e8f2a8e6f3bcc32c8ef08c4329cc53e86a314f5154652b8a4f0d4629521e9c5490aa105a62f482cf03d9022683884a92391009e04483d3004e05a431080fb053e26e2310d70d07a50cfe22b8f28813f126c87b408982d2009c182802702c224dc011801d067d009e0b480890c42130404f897b004e04d4287817f26561cdc4b382bb0e3a4c3c4c18997129225dc36a944f01da056239bc0270112027c310818112f51886b86809f127911468e782612b39027e013809f02d20224228862112da0c34a7789488d8b1b54083883a88a318840b4808908a21b144c1929512ee0c3459e89488d8b1b1499e89768d8b12e4a5392fc88a302240b4845112ee1a8c4c194a7011225dc836884d23c6) (q (ReplayFast.packedGroup 6 0x193c0138560823712f408d52f9ab924be204cc0af01310ec62a283b09f534c349e34dd7871a3ea26ddc1cf2d85244e27489128d8b13043624c0d85fe30326dbc58f1bad2c366dd8b0d01ae36da97bc229143920ae41595b8a5e303546e252ed849604f296ecfc501aa3a3a64ecc9d298632ca96bc8730c1d4b0617f87a4874b0e9404352b385165a6216fc6db09963db416f52b180f6374a467c2ad0602233a950c07b056e049a94fc67520494a5632793bca51f1b7c160870ea50b118c9fb90f488ff10d4013436186c211fa703c6191c0d49fe258927e92eb142c4ba52818a3e4f42933d26704cd49f60fa81f30ac200a43749536a4e7497c1525271893a12a43845267a4ce099292fc4ab0b5659f2929d3130cd149162be85daa11f193c847523d8c6e5372910c62b2a21481e1148bc4a16f0c6485b51f1a6ea47c48df51f58a1610fc96250b7822642dc92351f18dca42aa8efc75523b71c9c9db51d5a1ee185c90c51bf862e422a8dcc7570eaa12a4a8d45cfa6ea0c5c25492448b933b1477881cf1b9d0d9e1a5836684930b0438585c90b9e45848e58248a2ff45fca6b51b3a3964ef28d2c2fd16f93df67ed8f7d04ea3fda8ced16509de51ea39fc50d277e1c7435e894922121cfa8cdc2ad251e51aa4bac44d12e9465e92f80da9ffb1e0c45048198b7246642498ffc8f371e6c40c5195891e4e3a159c1e10565463682289f0a2e71b6c8b6cf6d2b11459e9f08c42a2c7478cb69515b89e613d417451598b3e1c42595cb2b2b8d45567e08331204145163048338a10712e48415125885e05ea83fd07f20c1445e18c8b2b2505443611683368a2f145c316930aa20b4554b2750e18116383a85bc2450e5258a2853d19909260d0a84ec6db0eb14236202821ea10714ac8ca84da85a70b4c8384e6f8e52050418b93751cde422a83fc2292289415e1149252a09308a4b54503f8a1a14da81dc91b053d0d66b5783589fdf060ca254fdf9c2a3d640ed90269f7713ac17645af8932126c2d74f998e460bb27c3c1bd1f053e060df91f09eeb092c8824f73a8be439a3cec5030f391a26342859f0d113dae08192c69e8315fc2c294e69e6b57d477c429b85360a4c34b95129e670d3c1f74f23a9663892781c22101ae38c277fc19906693bf60cc8a849d5704ec175495f8db6257a04fc09f22b106660cc8a950d3a022ca698de0833308b454b819906720c2c1878eab1dfe0344424905926463bf454d4eff95124ed45434eab845a06647888f1d06720c2c188822113d23aac4fc90590e36213c4428eff0d321cc433485b10de21c2c4fb4eff93f24164425917d0a021ccc9f88d2d01da03f443c89f09d5706647f1833906160c3c18894231d56146c8248699261627c443c821101da006277ed2bf15313b8603e89ec96432c848324edfa3364192150c29d0b520a8276dc0612bb2033237ec19d15c5006613295e502b2006437e4eaba6d613dc275949e854306d40db86e705412d267708edf16920b3476d4199865a3c8478e82bf063a2a1c77e89e506062a248fa954b1dae09d4781825304a23aac760803b221a066277ec8df002a5a12758c6d51ff93a6e12686969d2f14049eb89b49d2b559c42982808917122c83641fda0c6040c99241fba3c624440768976828b07f450681fb028a13e2748c2b7153d39be25093a89c4710c40bd4e1f899a1b6c9604e1d8a3642126fec4bf2526478c9c2839882130c5c0844df180c210bc6e04def8cb255126f1c56f00720d526ebc65926b9370605080cc953f370454f82b5159d370615682bb155936962b581db20bd36763ba90cd214d364e04981c105b9335e28b84189927131c1b84c7d83262234abb4c2f898e12aa5ebc28b095505ce03481728bb315fc2ec4b53896a4cca5a4cedf1df92c268108b091fc92cae3928727233a52ea584c2d51f490d9e1a48367004d278e098938c93c3427439949df82de0c6a45fc8bf1b39276e16490b6931713bc4c549d3875e4cb24e5c9cb1b51273e68f8daf08da365a4e5cdaf0de235ca4e4c65b0bc60fa430749c18e6236aa4dec4ed08c6139493c878d075a10624c9c1c9132511962338465275d26ee3e195528aeb15d40cf49b988ce1194a1048458bd254ac32e858f0f9a211431e49b78f8e1f54ab341eb8f8607aa4d9d5670ec61f240f548e191c235324d8c1cb05b926be3988cdc90cf0adc5ef453b900e21cc433853b0b8126b60e28271153d269ea3792ea932f02ac49a49938b2a47ea4c1c0472c0125f62b581c30b2a17024b4c3bb011525161c6808a928319c4a4d493f8af219dc2ed49338b3e24ca49cc2892a7d24d627884e502b924ce23384650af25072498c04100ca556a497c5ed0ca924ae32b8234924319cc11a4917894213bc3a9490780821194234809722d923ce68c811d19b92386689811d19ad23462cc95252b9e18fa45fc3e91b25227623193468f3b12c4910466785160a34867455d903a478c93e4553ad1a154c4cd855c8baf59ac18d455d82e20cc40c245598a3210622a9c3310469152e00b80210046025c86f41ad8b3206b2241d1db0e2631aa230c1a721c21ffa16fc50b0a1a3e3a16ec5e92a6a43840f7429f85be0b72084c141124103869fe93be802b118400a80270c9e038449883110eae12a48e840e18692009c1a580150c9e10ec05e8109088a) (ReplayFast.packedGroup 6 0xde4b5e51e98b3e2052824c8b71f824d7472a483190620d5245bc08b1caa309c82486570736148c812867d0cea40ac45b841f08a522de2f190270b1e385445b902321c63d647ef95f32d7a1ea245bc5e30b1e22dcb5e8800a34f0554a3482630a3647a4ad550778126024483b8fa4984f0e6c2918c26a2db160c9cf512587d240944b1c3af20451d168158d931f11177670a8f591fbe07042bc91f91f1110860e1902687cf40ac6f88e8c8737108428783e70e8a48340458e150736258c7e085dd1509258e9aa822e8bbb362c0e981c703ba07847ac8f892002409cab485a50afe0a3c14885dd0996497a1cdc3e708421d141cd8fc11e3a143c906808b1c2a05fc8128447019e1ee606b8e8c8737258c287920d0116195c1649029073644947d287b91c2a3d647ef81c103ae3e2480095692aca469a892c203224a3f7a1cdd0290a1e48340458e150cae0b241cd8fa522da1ee610790e31caa1ee4811516da0523e942f3850f241a022c70a82c91eb257cc3d487c303d90e6e814850f241a04ec10182051eb239540ae95f30f62201c8929027116e408c1cd96d6a24b19f48124e7b9d5e053478e47458e8a08c47e093551cf5440e903808b224a38523a2d1031f8249243a2916ca493481c1148a96a40f0c74a1a47458a1e132426c8c192cf21d128dcc0d91ca944961148adaa207143c11a918f09b2060c0cc808b0bbe532c1078fdea09340a44b1c67b204923467c485e311a11d1606791551d1910861f39147084116761c684528843167421083e720920c240be968712c64774116874526be094ca47815509ce483c881809721925b32824cb8b08420f9ca4990488b3b0f9c2ce8420a11f034c72a459da04a46fca4d85ce80bf167402f81aaa0ef49ec746442187ce10849a24c8f8c9e107256cc42f2155108650d916b18b10f9e1f3907708411d160458e1500f62b622dfc0411e4d10861f38421061a4b64b748b8b204a1e242df44218e8a0f9c78e817d171610840b891b9204110860be8b8b084216fe6478fc088432e2c110842116f62e648928b6888433a345c5908f071a088432b8d891b1a2dec5b48baf05fa0c9c81287f30cf619d433e90292056409c2f185650842163c362863d2aba16fa892c2fd16b51d161f3874520ef05fc78e4745a40e0f9c81287450db6362c22d9437255a044c78e816f02da41da3a2d025026a1d1408996e9063244923a2c745249146e69898b68a0ef40848d791b920ee12a408886530ea606ec3928f89049e4ccc7f25249a0922e2a903c45720491d160be8f1c87cf0f9c3a2934523b3143c906916d8116534c70a4ee180f63b828aad547142541267488fa1858e400260fd5bb15e92c665fb80fb181d1d163a2918f07ce1d1478e8b19183e114c8124c1f8c9e588c17d9155265a022c70a81dd15b301f456c4745a6aa0f9c50d916d183e1d145e04c1f8cae59d432780cf216a3a323a2c0fb183d0f9e1f392bf0e892c9e09892c08e8b0f9c824934523b2481c78e8745178a51249488c328e8b143438e87451f4248d4b3582fb0c6e2c9a903c3e720924d148ec8b8501f62e3a8ecca130e3a3e8491a966b0c6e287417d850d0e3a1d14593cb270ff2221430082290cc945b661880fb1895455ea988f8898b331645d25049a6aa41228a9c5f31fc202960528200a0930f9c50d92bf28461a649728c59186232ac4878bf69f4316849284c5981f62f0261dc22118750f9e1f38f1c987719a42dc819887cf30ec1f38183143530ee1f38f1d03062f0c5df8ba501f6182c8148bc10db656247b694372049307e60f8bf6984f116c8124c1f86060ad4996481b8d4658123d2c9b5283e46d21f3cf1d268a0f9c3d292f7103529262b5968a903708d47e047a5903603ec3d28bc71492294e17f8b7c9493143c5248a53056e2af2529c103064a1fcc3fb915723c630ec9018c19184d29260819153236a5aa4154879f22fa3164903869921dd1e9640d87a5256a29245c047a58c1640a48b687a505fe2dfa3d2c5070c16040c1148b2723b21e9240dcba71f42206c61b8a49845251e240dcb75020641221f3d3450a1e36246c68c1f14a64d5c5258a57146e40a4283871b24924094454852f26f604ac0a4881b0fe2395452683e70886408c524858306de01f40238e14a6f7294c9ab90291b1643cc87a928524aa160481689490aa1307e9a28b8501f62e3460f8b9105f6182c8148b8f09961b6c7b69626983f2e44305902926f6307c8b6c6db099645b29bdd64b24914d7606c8e1498cb319456253579496182c52b535583063c729a5c1312cd944067f09100a68f40047ac969503ae54c470a5345830a3c72872d0e52a5547be03e84bf2526478c8f74c1b9836307c3518c20a687071c7a1533384ea2da2996d00127464082995c3cb27d94c9644f84932cc947be9a291eea34b46945b553238daa0abc37d50b5818642d298cc5e900b216640d595cf0c794c4e17e8b7aa61f0abc8415251863640823ddc6d5055e2f4215cc85f0f75089611282b8922b15dc82f42b98572494448a482b90561e8a423c659108d244e3128912a40f481c5c753078b3218fa97ed5970e9137be2b28dee9d230c74748454b801e152a0dcc4a3037136960188da49bc70fa46f14e9b8e563a6a494c06b125148c62b592308ec3005c3b048e5809a239297dc64b0c8e))) (q (ReplayFast.packedGroup 6 0x1eac0c340339eb23f0447290230aee148c33b845b071a074c30080ab259e3a8446387a909fa41b43e1884b01ae203474683f10b560f44815952b28aa3e92005c1b30736002c0208033010e083caec80ba810f3d6404385231eb24094148c119204e070c48e8f8883a30a442554087a052148c81280412ca63e942b885e70232409c043838d075e408c924818720561ecc4218844810f046481380412ca63e9422d86752056163caf580871d1a01948838f88823319f4b7240338366002c814839b0a463f0408c8033204a01046c58d471f4a074481381c903be3e24800806506f35aec04383a707725b120e8c5e707760de422d84532bd6019432b8671083e3a347c4902b2a5a5bd498340338a4640947e0804120523f0c811856f1a8e3e94019838d077625048138e8d0cbe54b49b287c71f1221942e0858d2a8100ce0208d471f4a3f04814845b08a6107c25b8e8d03a254b481386810f8e19343af803283a3195c1bc867100ca234481541199f82002c0d98d8b1eb204640e881d5037a40048138f8900ca5554ada828f077a57a21bcc0412ab504668148fc11eb2002c1cd808b204a0e342b88d891b1a0ebc1dd9023204e061c750865f0f6612bc836876b1086212442685c10b8a207429f85910b26183441d92ff023243f2019c9932a823e22017d0a11f11002e0d98e1506f2012c017820f15ae409c31d81cf03c63c3486890e71f12400481690230a8a0694128825d068200cc8658fa51fca3abc746818b012a0394b798057001518ee1078a84805f06cc1bc8e1507363f0431d81e103ba409c800857f04ba094412f8eaf1fca40b4b5c802f01ca408c23680f300fe1e3c40489368c77148c31d90251f8238543a2838d0f72250681490270aca3f0432f804b012e02ec1048fa50bce22dc7c4886d20561a04a94858f08ae218420f96bc916f16542e088432af11d167e087451c2918ee81490251f8238543dc85231c2a012c04b8941017640ac1048fa5116e196c98c43799c2a40a40d9839b1eb215c41bc8fc103a657cc3d988430c760e3406b8e8d1b76409c32f952912fa40ac7c4886d204936ee81280d71d1a148c4a0902b03a657cc06b8e8d0f52431ca1e88b78f8a3e2231dce15073606cc1bc8523204a18ec7e0874588b6114ca7387b88c770e6c7ac8fc103a640a4af990250f52431c291845b0ce240aca1e8f8901ae22da1bcd0291eb215c470a8523204a06e4af987450f521ecc472804d0f86210442190272ca63e941bc838d108a40ac3c4952d1d190de62f390250a46116c22986570cea107c815858f0c7506e67ac8e151b163f7c0e081d70cfa3e24800845708b61694acf81b907020de425547458e8a02d454248458cb2549a3a2d023204a148c70a8571030e1ecc421874508b60e3475087a9068200c4b298fa520da21543c282210156037cb5f80ef1cf51d1632b867d0cea409c81583952a4d0de6148917483670de40d990231b76385472a90490366408c3a28053108a160c10890e68e8b395470a884520923d6472a87451c29423e0698e8c908b06cc8118379108a36ee1d79024960f070c4be94af2d1121168148e551c2a41240d990231caa0de4422858b00a6232c93c818f1c2a0d1c1c6839b0a4640941d690270aca423c7468789205619646dd8f8900d603f486f48459c2a41247ac8e15071a0e6c2919025075a409c7ef80d31d1a1e248158659205d06ce1bc8b070366494472a8fc1224a40a481283bb204e0e6c29192ad1f4a024c06a8e8d0b56211481552ad8b0a01148d3c20b21cd44961c691250ade378c403883101aa21cc81280931d1a469c7d2525183662c1c92890290b0a0844aaf5251960e0de41c68e55224a40941dd90271bc6201c439856f0736148c4188def012240ac3c48e8ca3f3080c9a941b3960e39541bc838d0736148c7ac857723f240a40d98fc1204a0eec813923103aa1ecc42180d5176b54a4746902b0b5719b4a4d41b39caa0de458391f9205241dc7ac839b0a46362c812867b07760ee48138bb51f4a492481592511b16018495681d9038640047c490cb03660a3c2d552ad8bd2061c3d4925f8f8607ba928d02b0aee395401c91239d1a448c89852498f1254c47468f890386481eac387a9030d2ed61038bb50cd520c601c8830a3f33d642bb8039071a50146f151a7877637c48138def20552c1e72a8e15160e412606c8fc0984f432c7464b079c2a362c6138b0704221614812867b28d218c48d3851b0bde43cc3a1814704be3abc08e9000960f309c72a803906f20e3481483e91bc620243bc80ad01263e941018b06984f385472a8379071a3d6461390290e8b1d148124bb5976a21a23a2d0770736148c3a290271b4a1ea43e180d31d1a1e2493d902b2a563e923a2c67b0736148c2bc94771f4a034c22b8e8d085e1f143a24c279eb238541f488c71fbe07044e4cf8901a622de3e28e8c86f3395445b8fc120920de4811804716690de682488b71f8239544e48378966b0354320d3791d190de6613865706f239541cd8523033e1ea442090250cda114c815841f0c81067e7ac85770072067a1bcce55209222dc1bc8fc113935bac25bc04526f10de66138e55116e412403a839b043e40a41f48fc1166a12dc32b90250ade148c22980d51ea6107c746884d085e539c949902b0b62178c4e4839d10d6) (q (ReplayFast.packedGroup 6 0x21cc3bb886f100a21ac86388a52046067c4298f88833f001c00583e3034a43447d2820f1caa024c01680ac813b40ac00583e31bde21cc3bb886f219a21ac3e18f591b4a385404e8fa522623a340d5819f1ca906ae01b90d2833f0184a5b94fb2bd5027600583e31bde21bc8668f591b4a3854432886b218e196404e8f89038625f4a928187071a3a34811806126fd02767ac8da51c2a001c8a1802f21d63952017c20516a90046814902b000e002c1f1801115ae15fc72a802f1c2a5bbc7d280932a561f2c3bb80ad0072408c018c3b5011500be0038ad71caa40ac00583e3005a00bc2bf85e3034a080c7c490e7150a43440c48599009e072c8118eaf20020d042b7825f04a240b47f2840d0d16150a017cfa50126009e05689bb0ee5004681480111c2a25a481240119eb215c481580111caa00bc4e440118ae240ac0088fa5004e3e24017c0590382166420881aa804f00c42b887c522450046003820500223e240e08a848023026c003820500162a140fc956903ae400414482870d75001e8128027000e0044022800b08163954201902300723f041f1802f205600cc8138569013a3e9404980ad10621dd41c6875f2a623e244c98640813b0044017902b004e002c2058e55041a3f02017c027000e161400880450016102c72a8403204600e41f1802f234e3e92017c09321ca02b2003c0270016102c72a84032046001c3ba90cd033d001e003902b004e002c2058e550806408c01c80111f820f8c06a80ad1d1a024c6f88fa4800f009c005840b1eb23954201902300723f041f18007204e075432e9231118e1ec43d5838d0eee1f3c06a80ad1d1a024c7d285f30456449c3129102800f009c005840b1eb23954201902300723f041f1819f0f521ec4863877701aa02b474680070f8a3e240de951e804f4094814809d204e15947e0865f004e004400583e3036639540f7902b2a623e240e48595005e3e94106cdf12dd507be814800b0022009c04e81b31caa07bc7e090270cbe0f8c2f1858f1bde21ac86387c3108208347c481c91326555c98381ab1d1a3e9420f80551b81083602290a083df00447e0912512c506ce814902707c606cc2b28fc10cbe0f8ca988f89039216540178fa5041216b20d9d029204e3f04815858f0bc6197c6f7886b108218f208cc0452aa10276013818f0022002c2bf9561013a086c08c859f006617e420b83471ef253642b086af230a131c8f0825d0e19046604e8027002215fc022800b1b16046434284171ef20ed42ed85df07623e2c8c241199f82027472a8011004e01141dd8b34813b0044013809d2ac100ce1dd8032804f009c812402f8bce5114abc4027a0523f047ac800b07c6009c72a821f006e00bc7c48119204e197c0ea923123461ec42f185e70eee40ac7d280ad011e4322017c0371f8215c4008800b07c606f4aed87a90f661f0c3b58fa7005d0466a9e8010805f0354ae683e71f49009e8148fc11eb215c4008800b07c601042029023007e009c813865f03aa576c46387a90f660e34863876b1bde183c81585e71f4a37c47468993005d009e7ac803f20523f042b885b112623e240de95db118e0d643d487b30962431c3b595cd2056009c10c8a84804f01d46c48d8d013637c4746805d23f6017c0d3859b073a203c41d827904ee40844468fe48023004470a8fc1004e409205dd0910ca9009e005840b2371004670a8fc12372409481480111c2a3f0400583e3080a408c2b78027204e197c0f094390a762292013cfc1205202ec815818f0afe167c1fc84050812362c06b8f1d1d1a10bc013837f239613e205dc405204615bc1f195cd10d621bc86387c3100a50f44528f89204e1694ab882091f4a54b461340119c2a3f040058011237202662059024802338547e091b9204a002c1f18fc120523d642b88e150062074caed87b30ed6573481587b1100e1ea43e1840520460d54452838d204e026404e80111d1a54b42d68fa4802310bc0088458813b02e400540998cae19c430785e32055021e1d690e2806719c48f4400b873606cc0058033000a3d62019d025010e084c01980410176025c746809d2ca63e942918d8b0cf6046414880992c8a115c8138b2f086e408ca98803f1f12165452490c4810f00140198087204906e60ea80018ad616544be886110c6431c3d581ab0002417a043cf591f82010430080ab0a46021c81381d5041a2fc405d8fa5011e06e4815866d2756116c3198b2f071a07ba106c523010e409c0ea8601015608347d281b9205619b4a4d845b1d1a0e341d7809503df408ca388ea1118e1ea427e906d0f86212c0f7880d0bd60fc20dcc087204e15ac0ea81b9071a0ebca94902310c61eaca3841b9810e409c32e81d508a64fec20f902320f24d64a3840878cee5b92019cd8b0066021c0258585204a0266109867b013202ea043d0251eb200cc10985230cf606e422b96450a36021cb63858122590ef66f594f6810f3854b22851b077a409c10980870b022cbc8168743204613cc21b809701760124757958f28065bca043d6450a36084c6c580870c610ef61098d8b2272021e87981491e3900ce019804b042a3f0470a80bb012e1ee2019d0251c2a3f047ac85230066409c043838d1b4a15ac0e987b31086035c5da40879eb215ac70a8fc103a6116c336902b22da408ca1c952910c6) (ReplayFast.packedGroup 6 0x4a4c8f1811b052d214e162830f2c0650ba2d6c0c300f616b2404ce4510123f4a420c2a12ce9206e9f58de70e1520566cd8db107d233f23cdc4bf0f3650aa407d2f11b7120261f48fc6900b12d48b147c5838637ca28fc51f0f891f3e25f807d25a91ee6ace89c5069a03b43dc942a892b0ddc25e852102161b5424a93508f8b0ddc362478f80fa12fc15d878e8f73498c08f46ef86ee147c260810301864e6cb7393510dde12523c7cb37113e16dc8ca87f680cf019c85745dd8a0a17723c5d70f2186457a3b6d5ef2a4606ca3a2d1410249007609a8745003a055a3a2c13502ae506c006801b00c208c2383c4c105760e3cb8288b309262422380cbdf05622b1235dc2bd05622fa2357c81b0bb51a566e78ef103b63ae2337c5b700fa1db48fe464da6a64ba2320cc6f248e18dc98e463f856e4ac231ecc2929863112146c28d17ad18ee44186688c67140c84d40a3826a1ca418b80890f16028c8ee4631950203ec65845eb82062c9a059c3db016625d22eec5071745176e282965c8b5b370c6df81c31b7911fe72080d31ced0a3e10590d0810313fc04040eb815e428c0a680ea83a30a3c0e8434b8e9a09e21a4c349069611fa2d5c42d1235166e28d95948b23146c20fc41f02a915c60be81548a8718a48ea441f82ba04d40c240718afe55a42d2953b00e2107a02cc0591dd914fea3292ea8a7b0e3422d453b80c6229a1d4c7010e0e5aec1d4808a89d70ccc11a44c789d243fa25bc4e9270110de27593cc883f01bc89b440f8b52552c20781b688231334045440f802e451c840440d9a7235a41388d5a881323cc6b4440780fa2b4a1f3d0db1bdd0f46160870a87631b7c277808301161334455439ba116477a1bccb1b14410dbe2318c2e86b305242fa822a868f0fa441840a5923640ec05242e3a86a2a5a148c7612476080213cc29f120109de23e927884634c5c856417ba62e05ea115c1512706002a02cc0591cd908360a6853c83f30b8c34a824e83df0eb41b841b3912a0a8a0d3c0b92ae105ce0508172833f49e41d6889a830f12d42818eb4828b1364045412982e2061205dcd871afa11b468c40998f86555a02cc0d71ba900ce032804106f100be1c68454804f15c48c595f280230e341b7400b82a2052427c4007800e0044013800b042200ca005c011000e009c0058f59005e016470a95311f12070c81391090776409202ccf590bda19bc03a81c11fbe17747c4859f0f8a02ea017cf59204a009c008800700160f8c6c584030816101c8118e55005e3e940d59489030d00be2f6820710d21ca40a24027a04a004400380991c2a01640059029004e409c0178e5507c619d4094819f1d1a3e9404895530f961ddc869803912c6022a0cfc203046104a62178eda8133009c81380991f12002c0038011205200bc72a908f000e00440059029004e409c0178e55005a01641f191f91f4a434c3ba875f10a502660058007002240a40139027005e39549fa908e80b3009c81380111eb201647ef81c322ad01660058007002240a40139027005e395401b83e32d121ec43bb81ab015a3e94047809121023a348128675244e2b642d39374805f00bc7ac820f00674a7c118402f80663854a988f89038654c47c48595005e3e942f391071d1a018409494b680670f8c6d287b1100e229481184052049009e8148011000e002c339859f01323e2402c8e55033e20540198007002215fc0f78fa50126002c1f1802d004d067e003801101323e2402c8673033e0874118419f81323e240d38f590382385400580070022016472a8037268e167c33983e3215606cc74690910122176c056857d0eea067c81141b3a1560f5c0308ad9014208d4064841906664e520d3c00b000e004404c8f8900b239542cf86732052069c7ac857f102a07bc7d281b30067385401983b5082d06ce00583e3005a06cc3ba90d283df080c2fc8f7283670e344028de320460eb481241a78016001c00880991f12016472a859f0ce640a41f180372d121ec43bb81ab015a3e9404890ab1d1a04a6217902480b3167c339902915ae3d640178fa50bce01640e08e150b7e3a3442c87c70252067e01f81ee80b32b5c7ac802f1f4a15c42cf867300b23a34ac387a92be6061c70a8129a0460ed4922405995ae3d643398129200201642df8e1480b34b3c3d490c700b104a611a83331df9016602c8f1d0aa6408413981a6805f17e401740998022167c00386730016362caa581b7002e01c403791370afe451c840823101720872008c0070022026410890250cf608c204ccf590022002c1f181f9204e15ac0948fa5033e3e240e180991caa06aca44901c833f00440d98e15205617a4003800b07c6247472a9077033d06ce00583e31b4a1ec43bb88070356229410641299eb207e40d9812900210836811840f1ca904a67ac902700160f8ca2a81291caa023c01b8d9d015907e67ac81b30022001c33c823083df43349f341b3802240ac003800b07c6084c1038e551f4a41dc2f4819f8356497c3b9409d8a324902008d02b2052178c003800b07c60044813858f0cb237bc435886f0f862104402809d033e38540d98f8903de3e94898952b0c7e3a34049841f00c252dc72a41efadde080c2c4858b150a40b481181cd081a400412e8eae836701140d28fa522623c9c746419f813a40ac00583e31bde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0e36a850113c6541c0ce86d086670ccc17382a916da0d0c57e8a8318a60e5c663434385520b9c1a183330a6e1d144fb807b09b2022c2ef85e11c4d1d1619982e705521d1457c8c4f072e330a3a2c2a905ce0d0c19985370306041c3a28abf15e24ed425a87a123c61a7456e81268e8b0b9c19982a9068614dc28781830e8a17745918c45174601ec098871b2cde32d4aee93de9647060c15484d9011601ec1cb87df9852375c61a474585ce0ccc15483430a6e060c7f1850f020e02e4696936b255203b409584f500f61f7c21f8745188a32d4113878a8e8b12d4092879101a20e5c7598c3c8a6f330457a8c4b072e29ea199c34305ce0aa429b8b6b066628d44f38a23145a302438d85b90d46141490f848501da2264696917d2ce628a2199c53716d60d0c07d833301da1d145578c1118262ff41138b22954f177c6a3474581f62dac1548745243e301455382270b722c8e6a381831cf50cce07d833318222ff40c18d2c866703ec5b587451a5a060c1998aa917c230123a2c10315462e8c318c6a3123114de1a182a9164618c408384c118122cd4076853717ae27e403d87448a6f1b54154853728a229cc53a92a90cde2962604c183066629e44f98a7d17c229ca59acd2d1d2a14de154853714ea29e44fa8a670d464adc26c8a5c8a6f177426086d5055214dc4f88dbf174514de38d86d505521a8c87e889922fa1ccc9f8860b0b72299403d850f0a6a14dc0a28b348c632c8c15481310606130431880b9121e50fc696490f86060cbc19993b51cb239043d091e301b21a32318c0fb0daa2e8c48786310a722b9a487c6a3121d2f861138df2966b567c7134b238daa0b9c1548b231482290c5238a3f030651440768d2d20ce28ea591c6d505ce0aa407d86d116462cd4a2880ed1a5a060ca758b38966b2b0429c8c5096472ae429c8c428da32ad429c8c3286870b9c15483430da1238e6298fd514891b468c8852316a614a4424884d01a2478c32686d118122ab47468a328da34ed4b6989f686870b9c154852316a60d0a1cbc3030c4d0d0e7368b6b1d420e5c51a89e700f614049cc8342872f0e5c5578e8d18150e5e098871b0a02535c425884d103a0e5c6c48aa6872f45f4280851d0d4643f490f9327072e2cd42888be10e66457436886d301e217944718b229d432a745e98a231d1b040ca044e6d8daa39b47468ca71d2b27e48228a809d1b329c7468b3d14e93a368c685010daa1a8c7b44e6d9cda535c426881d21fa459c37d4e7ba552177a736cac11cda314273ccb690606286a733c25f2b311bce28682c5057e000cb6596cf22560cb4733825f0de539dea8c8fe89cdb12e42dc928b0a551efe3df87969c8353247e24df38d4616e47ec92bb1fa1379e83291e5214d25eeb6a91e52add25e68f294d68d2b25e44bd8b2a83a71a540e98dcb03c23afa173cb5705cd370e75181c91d4d155e6f38dc3288e4d0a173c55705cd36fe1138dbe9be33f1470c80d91cb137267168e2108da37226f3cdc31bd206f46f94dc39c0a511c7a7449588064232218c0c309290c2690c937285cf0b9c00a830885cf0b14218851905ce316450d4dbf8b72182c93b443186160afc09d947f058a4c3417387292b4a45a43aa802316524ecc7ba825304aa126c25484a1094a00a47a89671086201cc03a8c5914f629f45178b3914e5367653e8cad01f6333260fcc1f13e523fe4b38cb091ef01ec06d48e791ce23dc59e88fe85cf3674173430982fa3f8c8f584a7094612748f68309261a3ea4b5580af0ae136760be82d285cf0afc17344fb820636ec5d542e78552367427d8a35155e040c1738bfd1b7713fcacd48a7ac12237227dcd9d027656941298f5109f627e44b38a6a89f745ac5e48305291e13ec4534d9d858a36745438dbb065e140415495a526e6095424d86cf2ce236f4a2e959a9b7b55bc182884d29aa28b26ddc501055257846dd8d89146536ee280956f109a20748f1807b2332149424990fd1459367616482a91b3a500454c4d9d820e12ec18e86d52ade212442687db103a478c83786fb299e049c00382f312821f9a6c6c30b067507562808d888047008c00b800f003e30ba0e9c69503aa074c6ed4d8980f614926a3cf3106663f42173c2e7270d31f619a82fb23ad30be98694a48a4b12ec0818524984f12ec0818e7920c12fc65218a45214e27a25ecd5730a512f5e5408a35150658644fc4bb5832a063c9334b5586a61a943db4b358d4e4d32597c22715152c9e81882cd1f5d2c6e0ca818f04cd2b5e32c8fcc949306542a6818f0abe1b3413349d39bc23be406c8e3a939301ec1138b2084d30b1c13449bb86220cda4b1c0ed2c3d25063ea875f1d290ace34692870566073c7bb42b385661a32326cbd92daa2afa139d01104e640c2044c0890c9a572a000c1c30001242680989d286930d24a6246bb856e1aea422c5651089067e0cf90e291e7064c93e48d18bf231f200cd48f00311f7608387dc85370a6cab441ad838206b2455c4c52d61229ea038a9a914b262c27c48a39bfa213244fc2fd16d121be360942c90d311b4777486583264b4409f48598a0245fa3f2c5010fc9092616086e70492493caf747e58fca52e23e0c7c11145202e17e82af0649144622e850510150b5e34c82d686c3077c0e28ed085af13141b042978a220b5a08dc07d103a) (q (ReplayFast.packedGroup 6 0x283c59e8a070d1907565a981d514422dbc15a8ca717024e1c6c684fb0331075629c8b530a02535c424884d109e03448f1888503aa155c3a28b6a8aaf20740a282b5167a07ec8378f0514ea0bec3988c3b066907568f18145020607548cc8199066a36346c741d5828a0ad40fd81d505f63bfa29cc1451ae114de30589e129ed14868808200871314849a59562827f14dc2538389027d14de84c843b09ea05ea26cc1fb1099108e36e84cd23fd0cb6196933e867739e45bd432d98de4fd492341d79ec240540eb8e2685cf051411689ba85af05144e842b38bbe38320dfced71d8206fc7884247839a3b120c0cfb5059e3e5a0a2c145296206020a2c1810a360514a4b8721045a0b9c3118e670e8107f627f84fd174505960ce8a66828b060495f81810a365b2c7d182e72616185c100942304aa07f40b2869d028a534c6e841658302146ca1196cb271204ac00182fb25ca091c1598a2f1552059460742b3848e0604a1186c916a607f41738699055214dc50d86d527c64ed2123c18128465b2c97296cf04be000c19682471e6a2a1a123c18128461b245a981fd0a365b2c9c4812b0d32145c1548247143e287436a8e35208a27ba123c00305f6145c9da80d1109253dc58e8ba283fb0604a1186b50a364c2c31486992d96145c97282e7055207f481f86f30d3a027c22a88eb11d24ff20fecb5d16f62dfc36a84b9243a1bda0c0c181045a07f40be94c083fb0b140c0824703fa08b417382a915fa2b044fc82bf02062abc26093b50f4203448f1884924062b7c26c8af7060a53dc2b88ae6848f07f40c0822d05ce0aa412381830a1e515c9c98fef254a2aac17d89e5056604c438d85dd0206558c3d091e324062b4cb378ad485672adc9cd8ab2848f0afc12389f713ce27cc59e956f13e253bc4268515115627b2123c2bf05ce0aa45448131048e2aa457a83030982520c0768c1f0dfa34b2123c2bf048e1bf41828ae5155a240c8314247845a0cec17d8b1e83fb0b1415481fd048e060c1598a83199a040c0468dbb19650ace12381fd0302195c1738a2103060c1462692370a7242d4b3a8c10848f07f45108bc905ce060411681fd06762e0417d813102c907f61598183048e060415486fd05ae07f45348a7b20c619346dd88492cea124441286370c9e108c53741fd8302091c15982d70dfa0cbc0c1871b045a0aa409881fd13ae32ac4ea8507165659bc2a28cb90c9e4e2c41f96751e824f0c045855683fb1a54b3a86370c9e109c9a081fd19410b5e37e832f0306195c1548725057e286c28084b929ae213440e91e308f25b548cc9443144e23044618493262203b459582d71b791c961829291246e02f406190b52716327a37ec32f045a0b9c05c87ed0c4a0e4c10d8b2b1fc259da34acba90c9b51746dd41658206466483e8164856706041168571057e091c154833b05f60acc50f813123ae01ec6f0814517810ace326807b0566286c0a28de0856701ec25c956f1bc22134a9f881d23c60acc507464d86760bec58f80fb0c9a4a943138ba28c9b03ec5d24571817234b4312825d043d091e0c082bf045a0b9c154824703060cbc2b883330172189410f81a30d2915c625d94d7109a478c32683052daa288a123c57116f6143ca2b93931fde54040a28247188a01ec3ef42478da228ec51e8a39147e0ddc2de82468da303ec5ba45718a0212eca6b884d23c601ecb6a852514450cce62586d1148106061628333030215c454c83330ae252d437e895d1992259c65746fd866615c418894b502fa0b9c8ee80bd0dfa05f483584a923ba528c18692170eae1c948ed949b049e341237ec9c9189515c619981810ae22a6c2b88333296a0c744bc88fe8ae30ccc0c0833302fa3f8c9d394b512f60c34154831d0dfa239c188857091cf2aa45708aed0daa419a2b8c17d20d6044408094a305ce0c344fa8b53055214ac473884d23c6533c0768571015e00a40ca8193169127d654e8abb167a2ae24bdc33303020ccca5a93a7063a25e44ae819d174601ec59c4979866652d40be8fe30b7201ec113817d12f20cb48ee906b1e4e127425184a70952389471384572b1a4a8c06296aa92f33f3c7e88c991c090cce15f8332921f12ec03d92ca91ff067465848e394fa03ec65646d181f630c231ec07b15b50d0e280897917e10cce1a183330c7a517436892a5181d1b4660a82a90a02566c556463d86664a941a1863d14f62a0c280940713ed18f61738343020e0ccc154863d199a314c8e693b501da1e8406891e31092480c8318c9c8c7b0b9c1a1810706660aa431e89e3178118f62358c4b189e238c25d80ed29ae1c64425863d185220348be8c35229e191486c434386664a941a18b6b0da228bc51a90650a0221348f18745a14e279a368c34316de0d0c5b5833305521b4458c8aa9238616e41138aa68da3040c280959b150d0d0e19992a506850e5e5218f2514750d0e1a183970d3729e482289f2872f0d0c083833305ce0e5c5799429189114e6083954318990e5e07e86d505ce0e5c05c91c31a5a177c796890f2c7e351a1cbc539183d0d0e199834305520e5c540897b13e90e5e07e83970bc3213483243978982145440e910f20de5864b0e89ec86870b9c18e83050982145415480fd1a5a0d0c37e869b0a56212442680d12d624ed42628ab286870d0c47f86d50a71) (ReplayFast.packedGroup 6 0x6fa046c145011a39840ea408d811a07541868a2102ca0e740ea4165811a075418682e702ca0a8446a88d3168e116c0458ee11c490a86150816485cf12ec2808165011a07541868145061e588c150924d066e18dc27484f7044251fc29483b1109e22141a188d705cd05960b281d5061a023450f42e7828a0754187924d2c0613a427b947f07622d1c22d863d1c4908b605a8a30811b07540a2899d05ce08b404681d5061e493427484f728fe0ec400a8a9510a601eca1b8e2485cf08b4150c51903aa05141879623249a0a8427b82e6845b02340b28bc0811b0c0c11681d5028a0c74187839d2c4649348a88337067218dc27484f704420234420947f03fa0ec48308007109e0be444287e7219a2f1c0fe84bb17b219942d8895f0e16116c1c4825900f657cc7af430382ca2f24116c50103aa0514187839d2c0608b4b11924d066e18dc27484f704422104a3f83b105ce4184427888506862a5c00a807b168e0c0a1a1c4bb0a024c545ec85b112be0e2403d840685cf51fc23e814501723d4412d926f0e161334b10910910f508b60ea8165061e1404830884d23c608b4427888510aa1e141ce86e7178a2a6425d810300f6089c09080e301da2ea405593152cb64cea116c4bb020602e40468155169a08b20b2c16505ce07541ce8ccb061a238c53e8145228e313457b8227057a01ec91b878b1c1e02f465d909101150b9e0ea830d05ce0594182839d15020d9c53584ff06850d9e0ea830d060a0e74540848914ee13f41a1cde713f1067615e9311233105961b386eb03aa0c3418e839d02ca06741a18a650a0e182c8a383330e360e7c31c8699072d0e7e3758621072f1ccc457881d09f50d0e0ea830d0dd60d9c0b2831d073a067408183970c721a641a1439783aa0b9c1b38165061a0c741ce819d0dd64a440818ba30d460d0e48c8c1e82cb07541ce836705ce0c3418e84b90a020c14a6b884b109a45f440e84d902ca0d0c07e86390d322d0c1cb871b0aae1cca1cbc3050a2a12e4a6b884b22fa2034426839f2c760e5a1a1c31d03aa0c341b3839d05ce0c140b284d906861c6c25c94d7109a478c425917d0a02429c2ab87330d4627c22abc39d27e113668a381d486cf075424481d5073a0d9c05c82e70dd60c345a9914709b229e4520862114e61c6c19d889909f72d0c4f944d983aa0d9c1ce8103177e2edc3188a9486771a8c28285190b8e45f419d436783aa0d9c244c0fd0172596c7f8439f9472046c521436783aa451c1b3839d828a26721b3c1d5061a0b9c05c84b929ae21348f183050a020d0c38d836714ea429c4f843678972535c425917d0b8e140428c86a306770cec18f434389720b9c18286eb03aa0c341a1433b88de1ccc076834d0c0221da0cec19d19510b9e0ea8145235907560ea82e70676463c0c1869d28262fca19dc14503aa25c41738b6b028a25c48c781830d3a066415e85b9255d0b9e0ea8183028a1a74173819885af3cccb719112856703c4077875c845b051477f41d5845a2da40ea822d028a5bf450d916b028a5bf419d847d0aae1e848f18a952da612d45db422d85662dbc0a281d52dfa0acc5078501150e05148b596fd08fa418442480d109762d9c42585c7176a0b5c03d808b0a4a309c6f080ed011a206c6e486b107122dac116836722c238140ef8e268713195c181c45b1c490b5e36d84cd12be5b843868d8f10dd0ace15981d508fa0514b7e82d714ee41b442691e32daa27e216bc1d522d60acc25d82d685cf0ac403d90e085af329c5c042b383aa12ec8b581452dfa535c42691e32daa279425d94d7109a478cb6a89e3151106660a28199067907ee84a880f01ae036471941d583aa4e9c0fd424d817213ec7a841fb83f6075428a81450566275c6078ccd14f627541268c4b060604c49da871b0f3e1e848be929323c603f416b8cab238a141cb3786990d6e1b2c65c873327fa18043058cc9045a20fc3408c970b6201f425f839f073a0f94244838885af03f460794c3192e12fc16b42b383f6075412684bb056630545418ca718a50ace0fd81d516da093450f89e316fd093607e81450fde1454231813b2b4a1ca4185885d247651fc126824b165207d48e28b4b185e1b2c4b0961083f707549d381d503f60b9c517814501f62fdc07e94c317de01f43778bff1552022c9b382bd0b7a0aca173c1fb143607540fd814501f603f42b88b7b06064ed448887a083f707ec50781fb03aa14540a2830501fa3f8c0aa815900322dbc095820f18f907ee25c81d5028a07ec173864d221a0bec26c94d68c9b12e428a94d7109a2074b58962b250d0b9e25c851529de298426296b1226907ee15a8145060a3c420eac1d503f62f0216bd6d315e907ee0ea8145149207ec0be94b506220b9c8e88fe323ba0cd4a51849d0946129c088819922ea020c49e94f508ae57b42ef82bd1efe40340e78e0a83f707545b481d517860754326814505ae0cec0fd87a10aad1936310934f0c4701ec4f94557aac62dea16bc2d70d3603ec2ab80ed0ae348ec5d24557856a1b54a288bb689f7189421b41d5828a07540be813506220b9c8e881791fc60cd403480bd0332020c03d89c91ba60ac44ae41d583aa2db40ea8b53232214a442691e32daa2a620eac1d5060a13ec51a8a77020e0ad4963853980f627e227dc1d5060a2d4ca6b884d23c6))) (q (ReplayFast.packedGroup 6 0x5ea3a0c01523651cee00a88f28e6b00549104543802a150a392c015222d1c8600a91e08dfb005446846f7802a2caa070c01501c11bce00a94248dbb0054a1646b3802a4c5a34dc01529f91a5600a96928cbb0054b4744d1802a13421e4c01507910e1e00a83868c9b00543a4463d802a59fa31cc015112918c600a873a8c4b005496f4621802a4ff2309c0150f31182600a91aa81ff005407f45fb802a45822f5c0152431164600a90de8ae300548514561802a41ca2abc0150ac100a600a802885af20342e382d683af075c2ab81d903b6383a2abd2691ead14de53980fb1981050e00a84a300d2050c85c80288a27005425596ab02da427a05bc0b1016e13ee00a931720d5136610790d089a71e0c06e4367832606541b34489ad4e022222dd0570a55104e4a383bd8dce06440ca831902260a9a1c9c7292bfd0e2633d821486cf05047cc4347829a0d0e1c9808884330864044433d8e4657fa19ac0150376005c0358230863b3e8c04443118a1e05fca50430f8a8a538a186c01503264b42185c0150e8258e428684cb252d02e605c8088858b189404442c3877a4c5215fd36701110a5e09a817f272d09ee17d87530dce1682119d5af0111086e10d8088845f07f4830420984120b92001c003011108762059086842b0874044412389724414ab7411b85fa1faa044c11b228e022208dc08902462c0c9728b13061a08bc45d88bd042a14549778a0b057e03f408d8a0915d60a5c36591c4823708cc07e85150976535c425917d101a213408d8b05298643648a78645140508561178b01046612ec044812316064b9458994d710aa1e1442585c7061e0c345858609057e0d9c19a8a0b0442085418f8edd01da04741c4422f8112048c581830f0686005448292ef05864512091cb010466048c0c4c103235245ea091c9fb01122c04091818925722c4a0c4c2330a020bc483f8189161d05f68c994d68247048c17f8b0082470bec09189fb011205f40c4c23309764ae458994d7109645f417887e50d320c74291801504922c441c7822f161505f60448b0f05f608cc08991af017a2724542412393fe022409188550f0a044c8d780bd068d048e83282328113022457f812302fa06220c6c0d72b0906261198523030a2c0c4ad831b1e4105f60918aff01122c0c0be830113f505f60be8b13046612eca6b808915fe2c0c15688550ffa184a0bec2330a460224091818516062bfc156851b2baa486c64580ed05f623d44fd415fad9241b2091c13501122c0c57f82ad0246057c589959302fa2c0448282fd065208a43a48b0e82fb1c7428d808916062bfc11984bb0a461fdc3fd91e3237a51ac83680ed1616164423191210825057e581823327ca2c02091c13504661ca4ae58a0d113a2c2c836884d23c6116a086c189031a09ea044c0890e6a048a044c12302fa022411984bb021a057ca068b0a82bf048c11984bb011205f4086815f058a1314a778a00858b14540918233097602240be810d2d622134ab7848882bf08cc25d91d12962127458994d7167a213458585152d61043611989fd162a474418894b1021a4774589941729ae1c6c5a4884b049e4e9c8be868f16161a8c2ed8ee5059a3c7a091c17d0616048c4fe890d121604d4188968282470c2c0be812326b614545058923124e0c440af412384662c2c83688550f0a0c2c0be812301da055405584d3058a3c4419e811d0442038a269c233141652b45a289671509048e119906d109a478c08384bb22de048a185c08915fe0c2c585823308fa2cc44f184899bda2c4a185c233061641b20bec08902fa2bfc11984bb0a560c2e42480d1286105f60be831d0c120c2c9ad8a0a86171454119830513fa53bc50084c516ca5ac4a768a0281130c7411984bb09a602240be860913fa14545ab916b1626282ca6b94ef109a22ac500408981122d5c2448b128113134c8b5830b0112282a269c161046645ac99c44898466122407692ff2bc22c2a244c2330976535c425880d29b6523c0aa8b0b0a3202ac59e86a3162e4e845b5876f09a6101a22dca8504665b5457f4407895e13f429b43b1915e0e3a1cfc7f301a246d43ee439d85e217aa1c4d5a701c50d9e581847d22890bbe34c873124a508be0898b03026a145423180fd02ba0d9c34c889121b20d34890804d05de1c7418c8b13235e4de4542822f04460e241ce8b2c87130bc4a698dfe86cf0e241b38890873b2c9415d839780fa228c7a94367826a03f428a815d08c6448438e836687131b241b3cb13046655bc426881d23c606745424347950a57f496d42f984420be482343438e6a2c4219cc0b916a10cde0c994528667389c0e08f9286634f2482843039f922b5c7e542f98cba4132173ce8701aa3932150ceeb03c2374a10ad50d0bf62eb20eac4e724c106fe703821e833309b43a0821526dd060e36e915882cb15bc1a3408d8a261aca001c003257e02320a2c29304cd000e04692e5000605f40b24003828a000c507414582ca060c04685172962000ca118699143e41bc45091bd1436418c50b4003800606640b2808d0a2e060c58c40038332000c0b281831781000e0cc8165011a0514001851706622f545ab816128462534199419982ca0c145b68165060a02340a28b570006145c17d895716fe4c245dd4165811a4b940a2833d2d9e066428d930b0422) (q (ReplayFast.packedGroup 6 0x242c83d886b0f8654b4684890710020f02485c22910a3089c568480188d2127c24b890709660f1466f8d3b0ce2242a05dc935071a214468c80bb126e20043e18d7f11ce35240c78463093e125c00180050346360c46a952d0ce2341c48383c490a315cc49a88e71a92012c0c784ef09ca000c00281a310a21d1c4e7846d0e62179c486890719fe54b43e6876b0c1a197c68d83bb1a392436234849f092e0f141e08cd30ce2035c67f84b31a22242e0e38c8d15a1239e2cc8cbe90a324d4025838d031e118c2348003000a32940d188e7120e23546d383bb10a224160328903815e00a2428cd490cae36c44288d0e91cf000c231849f092e0f141e0867111ab2354111822718ed2356564822915dd22f644c83e9116f36643988d7c913333c43988cfa8ce319c42e585fe82cb024c0b2488d9b3236bc2b78daf0cbe3434428c5e709e21394a9687cd0ed6183447988d103924d922ccc18f09e213b4233849f0942128c2728497000602e420d87350fbe0974131825710a20f1438781190b31214625084a30b4a17342ccc2a30d7635e20d7c599035d20e629d8082906b35cc0e68d408cff128c24f84690cfd20be0aa96ed008615c2415c63d06210e261c48216904319f433b821e8f73076c698464989765b2482c423da58a192411e4771855a4842392c63705851be688993211e650ae6b4d8328835f0ae40d7468f8abe239a303c7271179147e7a282188a070ef4392403f807e4f9a259c19111a908b60c9822c89630cf497e4447832a1a3c2ab4429897e1ee21acc15106b10a0e0e488b681d702d40754085869e12c40428835216620d4410882f104a0d3c281909b01a656e211dc82b217508e661480fb184505de48d82e082af13a47dd412580fa0aec8cb40a382fe5404051850f085200747d940a3824a000c0518157026a05fc2878535093a05dc18880ed085208e418f8833115e0e3c84942398852061e2448b9e82af05fc2878429003a05fc64d41258852143c0bf90b102fe143c00e8c9b1739028e14b80ab0a1e05fc8588429014631740ab8c87024a540463c41578166319c492950118e2061c63c41258a1e05fc85880b30146319c283842918ba26841888297009202ac076813508d6444c1a7836d106a208484d80af18e208c422380c702ae01f470d40a3862203b44288903063e20bc22e84290166028c62a899b2cbe318428f8bde814710a44288903014604941a7842901660c4414b8049120611ac1b6817f0a1e266c446801d1c4104964cd8c5681470c440768903063e171c44c88390ee220bc3ed86a30a0a12cc22e8297015610a40bf850f0166516c1e693f3131226144c3947306a6028cb2f863d0c0e305c5ee82fb0e360ad408386d504fe1be49408125050608ec11c81332535240e0bf813526da2e2247fc13502fe4db2428c85102fe02cca9c950118f5214614b80ab085202cc25988ff120631a44cd8503069e2142481c0b32a7123fea9c8c5e911b01f462b46bb8d762a7a420c10f005119fe0398028889b02e41628416816747cc26484c309363fbc717844d0172210416280b3049a13cc1ec841700a211dc3c69621042a19fc10091470ea60b1c446826691eb2acc56f82f115850b660e182d891e735046a187311a71234627784ed11a227046c048eb9c2a38b43988e2885cf0b9c7dc430d80c20c3244ac8951c49239e3048e9a91af031c0f8461d81f203d40144541821e0b1a1c3c245058d08f61eb861d070d07c607a80f9061900263e187d1047a08fc004854103e1235604b806b0051234e66884f891a336a427c422d8b3e08b22fbc42b0bed019e0308066910f457c3bd80d1104a221a461ca25228e28da45ec5f5277922ee8408b769157413c32d905085170a1414590f9233a1cd236bc0990f510a9e37382a68a6f14dc5d142838dae16541414399909a4a4c424882500fa4cbc1bb932b0731228e3918eaa914315942ca81cf0b8122567818e3101a6390a43dc56f22390c0e359817485f30c0c17c865f208d0dbe390836e90ef098c12c813c8f6f45c43db486f8a2e54e205bc135016e5bb2104c51b0d7a4212044c2090111005600a808883330664044408d811a022219bc337011106fe0df808890cb4994044424d849a0222429d4870111125624a80888047008c04440eb81d60222059c0b30111145e28b808885230a44044473b8e76022239ac7350111150e2a18088908325d4044483fa8fe022240dd36b01111bce3798088901f244c04447fba47602223f6d67701111faeb1e80888fbf3d4404445618ac2022230cc6190111185e30b80888423084404441a183420222107c20f0111084e1098088816b02d4044420b84160222101c2030111081e1038088840b081404441f583ea02220fbc1f7011102be05780888c2b1854044421f843e0222315c62b011118a631480888c3f187c04441a38346022210bc217011107ce0f980888d731ae4044462d8c5a02223d0c5952d810ce619c80888f33451c5b542eb8276486c39195d505d65254a2a825b1c3917662d285d88133431c04c414b82a6052a116c5f90aad005600a822c811b00540464337802a0cda09fc015027d1e0e00a94f4861300541844249802a09223b7c01510c91db600a876c81d700540754749802a53e20d9c01503651d1600a96aa84630054118417b802a) (ReplayFast.packedGroup 6 0xc0f58ca51a9205a416e8ad082d3000c0f581df03ba0b7420481691ac233641dd8d5e881315cc66e83bb1afd0b76191814d1a5107ae16e83231afa33c41f481ea85bb18046348ad103be077416e8cf31b2a337c1dd88be85bb0fa467a8cf70776334211fc0031ad235346b58d771ab21cc40b48d49194a33bc1f48c6903d7088c5734169859e0bdcb0987e282cb015c12b826304ba13bc272872f0e8e082c0028d4902ca35a46ac8cef059e024c17b81eb0fc50596277805704ae098c2728747031e119c2b0825d02ca128425182a3000605a42e686ba82d3000c25084970e1e1aea0b2c4ef00ae098c2728747031e119c2b0849f092e169416e40a9812a000c02b825704c6097423184a10946059415180a91a92082c6c18daf1aa635cc191816925c255fc0ef81dd1b5254f46704169812a02a46a4820b1aa6015c12e8d731b060c8c1318daf0942128c12b81650546000c23181692afe077c2ec8da882d302540548d490416354c02b825d1ae6360c191825702ca128425182a30006098c24b870f0b9a550467081dd151502a625084a300ae097412b8165054609bc04a8263031e355c0548d691aee35cc6ac868b059e17a411f89330ec635d43e481688153015c12b84a1094609740b282a304c6013c24f849708c2360c00282dd03d2128425182a309e213b423485a5219602a43b684088ae7361c23184a1092e1c3c2ff8d8088c312841378003009e118c24b832308c235946b180050ae61c3c6b085ff83be55fa2b9c1e90942128c15184f109da11a42d290cb01521db42b9446186460b3c00490f082cb02540d1800300ae095c131825d031e13c427784630c1e35241768165000a360c6d78d531ae6358c19182cf08c2306c6108bcb1b52173413885ff2a9623ca307c0950006015c12b825d0416360c6a98d731ac60c8c30789ad1a81183e24f84972ad254fc1e245e9893e125c0d083c482cb063c02b825d04c6095c04a8165093e125cab482dc8ae7336406b8d028813337406b8d0685bb04641e241658006128424b81650e1e1aec0e6c4a1092e1c3c27784f103d20bb42318d691a9a35dc6b78d591a6e0b3c0e48ab915821a8c55f416583d2086c001893303660eec0b28cef1ad635dc6ac8d371aea024c1a085730d1617a442f87cd2a5505966bf81cd09de13c40f482ed1a9634cc1678164839b34f419181c5151506ce16e81b31a9e33c469c8cdd039a361216eccef1a9a34dc66d8d75039b024c0e382dc8367000c0e681b319d9073627784f103d20bb416781cd064634cc0b241cd95622f2c699827103ba33520d9cd4b01b233620b2ca9d056e2f2a04ac1a30006015c12b826304ba16641c6818f09e213bc25084a309ca083c10182111a920bb43a3809502ca0a8c05d8d831ae6358c67c8d41059e09c45e78a9d117e072c1dd8ce082cb169449085fe817702ec6be816519e102ee25084a3054602ec0d987310506059467681cd19d10a0e6ae8d3b039b0b3c1388bda836736640b28cfa817733bc0b28d6a812b015c13184ef09ca08443a384f104ae080c1768d49041e09742cc838d036602ec04a41b3893e125c1e280570343019492c40bb8942125c38780bb0316059467d8ced19de33dc44c82cf0de2314a0c5c4a109460a8c24b870f1b3235ac6ae8d3b1b2a1cc413886f1182902ee25084970e1e35f46c38d691b0233c469c83e90de20734572409580ae09746b982571ac6350413884a109460a8c13184970e1e272c6d488351559015e02b825f012a02ec49a8f0d11c1025627884e5012a00140ae409589e2139404a81a11a9102561c680570b1202ec0d9804504b2063c234818b126a3c344838d131aa2352c6a98d0101ca00f41a082cf012a581c3e3875d00aa240a0d9c0031afa353c6c1820f2dde15bc6788d4907d2378c2f3880710e624ac30740bb80ae097c12c838d09e213bc05d81b31a920bb449a8283077635fc6a4825908120b3c6af4409800613bc278825905da097c5b883231ad90a0e002800308120a0c68e8d171a2a0b3c2304283831e241c33886f51aba35846b18d350ad2179c32f82828deb000c24f84a10946125c167875f1a16118437a475f859e000ca2c87c70faa1d7c3eb888d08c2264c69b488d9ade09c469f4671831e0114234890488c30c8c0ef8ab0881336046c1865f0aca179c14181191a7106ce27884e50343239c0ae40bb932e015c12f84f109de13b427280bb11ce068205dc0570176097c20440bb89de13c402b825f132e13b427280bb034333bc673811d11a502ee6a481a1000613bc278805704b20bb412f8497093e0f041e285890b32063c23484a1000a19c405d8097096600a40d9805508c22434446811d1a3d24360018d371ab2071c167890c911b077419186bb159a319435e860b1215118666c8ce119b6335416781c504e2118205dcce501ae343a02bc801017624d44738d55000a36bc0d18d990682348401e804b031e127c24b888d078a0f04671867100ae094408e8d7680af35246c3800309e213bc23482ed1aca0b3c07280571a1a12cc6a181c7121b2ac41148abc80af062c04a952d00ae5902446c801017624d44738d491aaa00141c6818f120e36841dd8dab02322232400c20f126902ee6ab893511ce3524025818f09de127c2728497017635f4001800503461d1c6cb856d0e62)))) (q (q (ReplayFast.packedGroup 6 0x552c26585311316029410c84ef249a05a410f809b04020c5c91386db0e22008407080b50cfd03868c7802509de49344c580a5043205a410f809b04020c5c154807501c208a417140e188c6009446a84ef249a0bec4c58467009600845098103096a049c3c880d1217645543608620814b012c01284cb01c2029410e81ea81c3132c36d8f6d009600840128f8522e61ab407040a589960094025823f0306073410b80a504e217cc0d940a58be645cc38e80a525cd09c60e68217030608fc85880210c625a34138808b03f509c6010863109961b6c388908909a2246c13c93bc839b012c0e682632cb507360e684cb0db61c4401293bd22ca24ba11fc02509d20b7c9de41cd84be012a0c1c4cb009600844c589b90306097c4c584cb009600844dc81830bda00940e681eb8d7a45ca0e6c2170367098414841a582d2147a0c5c50d261505a62fc85ed0431012e0b4804b129200940c5924d277a06cc88491e9043e086416d826b02a60534858418b82d2012c4a480250e521c9c0c584cb09d214c485887270e5213bc0b4804b21de25248958021004a1d3419781cd033e06920e6c32f22e624fc14589df28f506ce01293bd10ea44248f485470a3d069628f831b0afe4aca0cfc16f0a3e51ec2bf87408317588c88491e90a3d05a6877802502d213a427590b082d3446c926416580fa4da208bc0b90835012e8778949004200942e986dd22361b6c01289490ba6173401084d10dba1d0408b84cb225642248b9821b00961a7208bd0ab0dfa02848a4404b804a252401084d121de174c36e832f046a17343a084cb225642248b986db022e08640cf804b00120ea44cc8358822f026c37e4021804a132c0ca818f0326045c844881122e60854010869d029a09aa010d67b0326063c2658025022e4224408917304320884287918f0726306401088c912ca2644477807b0f15008626580251022045c8448193031e45cc10a869d029a1fbc38186c32c92006c10c801301061b8c1ba967b0042143c60c80cb07261a64110819102ca231447485ad12e505960c9819502ca236c4df872d138d05962ee82f11f4a3f9416a93c0822f064c0c7802509961cfc08b8343043208748b94117804a463c11a40258db6132c4cd850f2cf24a64858920d02ca006c2aa8025071605a433a867d277a1d5c99b90cf0cce045a0b4c193031e009400d86db04320d1ca7987ef219e0b0408b416582d2132c8c792992cf2059432e89490d820c6c37b41698e5257fc36d841d0c96191c304868f0bf625220b2c2c10c2502ee4158296815302e414b409581fa1f7a02bc20f08c600243c680570422118c27684e5083620545d140578422015c12b880080af36c427684e508c600243c6820f083613c42778057034a3524176893504c61d1c04a80930152179c6be8d5d116e5532054c263034a352401c83e90152362a04ac46300121e3405d4057812a200427684e508c600243c6820f083613c427782031a920bb4131874700ae02ee6798cf119da22641678b3280af13bc278820305da352425084a300ae0a8c27684e508c600243c6841b0e8e02ec0b28d7d050635aa0b2c4a109460a8c01c83e9015210345fe40bb89de13c410182ed08c600243c680571a9213943a380bb012622f447982dd005a22dc0548165136235a20b2c02d09ca13c41018d4900120e5405488d11afe361433e91e8812b200427684e508c600243c6820f083613bc131874700ae0254131846300121e3427884ef0006080c6a482ed01760d441a78165015233b444c82cf186d059625084a3054635a46ad8d3904e2219c55140a98126434c3b987790f861dacb03887b059e1cc46b2409584c601d407684a109460a8c23180090f1a35f46ae8d991a7635ac0c5873104e2000c2d881eb22ee2fd202bc20f09e21394a82400980ae05940044057812a1cbc004805308c649e40c784a10946125c001805701520dcc1478d4903660ed40b4826304ae1c3c11f81cd05461aea11fc4f108d201940148f27187106ce00480a9051e35242319279031e119c39a840306e6015c278849f092e0f1c49985a50fbe12842518257054606ca054c00908c649e405c8009012a1cbc2c584a1092e26f40b482630e1e08fc054800682d305a400440578012000c231927909da139426c8056847f119c23186cd1b6902a63988db0812b0254004846304c602a20b4c46301510596231927909e209743ef40a9a4f213c43ef409588c6002493c80a9058a13bc35c8003012a46dc42882e28153118c0049279012a13b427280a908320ebc67280d919f902a62318009017249e204ac00309ca0024231927909da355c107805790ca08d2004c4f109de166402b825d04c6095c001809502ca02a411f81691aa2353c6a596a103d60fa46758ca51a920bb41678c2115820bdc15580090fc507ae63482b715cd05a62cc805704ba098c12b809502ca02a411f860109e213940b481eb03be07740e288d111e61694aa082dd935e338a0f5c16902ca02a4001805704ae098c12e859909e213bc23184a103d62b1430588bd159a32949708d4905da55fc5588d87059e35920f5c169071a166402b825d04c6095c04a8165015208fc19183211afa34a46bd856f05ba22f444c8831012208a46bf8d072d1a111457141698b32015c12e826304ae02540b280a9047e) (q (ReplayFast.packedGroup 6 0x2bc270c0b51dbe0cd605e8570815300741c9896a803b0ec42fc8b990152138443784b1003a0bc45cf42c7a4ae25da054c2ad0961007600e84e10bf22e6414b83110c1202bc2878135059202a4112c003125502a66a78fb70a42097410c401d800602a427085f9173221bc287817f003a0a5c188804900160b2411286570962301c5a78213000a0a9c304833510ae0b1c74888f51f6d02a627085f901522e622fcc60909620ec417e84eb8ee24192270c4b107620bf4164837b044a17e45cc930f14be1384530850109d517e6258837b04520ec417e800b14be130408d87bb0fea1a648be912b2bae29841c78a58876308945b0437b896208941bd8b99119e2d821bdc4b104520894005837b0bfe30a45f98131055a1f821bdc4b1044a0b2430782bb06f6136c3ee8b6086f712c4112830116c1089625885fb0c0e0decae4822486f70ec41bd817f0bf10dee30384b1057617ec1bd8b370fee20748f1881913d90ec62fd922b07610dee25882f106f50ec625891470761181e30386130bf22852309c00b2cbe297a303c6070c1f002c5ce46078bf612c45cc86070449182611484b08c0f0bfc58f45fb89622e7c3038b990bf2182495f8a5f031217ea304cb9f0c0e17e450a84b1173e181c5cc87d30449181e38e92b9246a451c17d966b0c6e146c9858601001612c43038a5f04520aec83a84da8c0f002c5ce85ff896226ac5b945fba28e30a22fccb99096208a496c80bd29a62c822f4c2f1000d176606c8e5286171af458d830a8a13056c1098ef88963000c5c14163a28e2e64a498163142a0c041ae8c8f1729058e51387290db6107494a8637254e2e520a1c4b1173e17642848b990286451c3278163239255bc05e849b0d9e21543c285e902d62a1a2f4d56f109a2074157812321fa1a64b388b968bb32854284cb990962599c5cf445389e646ea1fec0b512050ec651c82f11e390c7e00185230309050e0a1820d063e29643518a5b2ade048c4258a2722fa0e3c1bdd14714710c7e00185150286083407e8185083e02e4a47845314720bc478b420d828608345b092d9173202f4ab788550f0a05ac5464225a28e2dca106cb99026a2e54280956f0246212c42a86990d4620343fe96a5041a309428a80fd112205741a680ab0172426c611420d972e1ca418b813508c614541bd8b4a8287083450a831101da0a5c024817f0a1e48ac1128bed129e0c7c0a1883307622f32112c31101da0a5c024817f05761304287948d135220ac0a182fb184a0bc48cd420d844a04ec394889d01fa04ec284819f239e05641fe820c844b23fc51c88ff01fa271434c82f123b2297411289ec8ba704d49be95c325b116b608584bb055a55d2196c0030659168e0838950865b04241c3832c8b333bdc4348ea48b130104022821e87e704ec1f945738c121c2a2b8c13502f515860018a8915360bc4545455b9c3e192c323860889c3000c2704555ad3a1a64278c71d0d7113be00182c689d70bc483f44e397862f1c0598baa89b3262c3a890f30bd50ac68df83170562572a18dc0030635134627484e283df02e440d9657086e15f40f744cb8276053425b957a88ef397c74f80d31c51073e39481ce88cb1284152876888c33f04b758e5487b70f6cb17440b842e102c10c4455827230e2211c19504d5108609a881a881b15ac0e1911e86ff05541bf87de8813556417943ff843e08640d2809b16ed0fe62108f5887cf0c5c0bd43a98d763e821c5c52301f6143c90680b317250d6601b9300846b000c11a4351871a11da197c7311ecd0c8e1ca8fb086130e3486042df8b9e540c8df42ab85564154829865b1fa10b767c38f56856317e418442aba81e3f4c32c865f1fad0a9e2a6855b0c5e07aa0d3d119040e228a07fc31d01fe069a0c1c18319010a8e100908129150a4601b83e6851f12ec8f3428b8972042c180887d233d0a0e2f5875884f300e42b783e921b9045e28c811684e318e4153423f91563f3a115c7bf03cd087617d8bad0b4107ae0c781930431073e8458753039b17b42f541438286039c83841438e520c5c838814323b906ce38f8560834f05540ac94bf0ae1067e2878c1c83070c1452b417382a243cc1ff822a82d3596c87641658bd61d42093c405009a594a070c14d1d81029638882610e11012e33e870a804b038c3c0884f20c500867b08f43039e37a2005d18f0016009411a400b8a1e02940258021099614c4070800b024e05a410c821f0d621b04310851f2d3e40ec1fc829e824f02940058219043e026c36d8981277a1c9c100400b8996012c36d800b04be1c42005c04b0b12008436e870301c2132c29890b1014a009436186b10016155c8b2859f0b4651ec21184f30f1a049c0b9843b08aa069c20d412780961b0c38180210b121ac4265918f014a42c407082630016155c21191650e521b742cf819f09ee51ec2d282fb0316009410d808b002a1f7c0c181652cc631940938e0f25a62dac1588acc824f242c0934165814a062c8c7802502ca08a4093416582ca383c1918e1482cb00940b282f104522dac56d82b12555060e7de8ead023a3812093cb6b198a2a046288afb190a0aac313400b8a9e1c9c303874109ea08b4005821a81c3012c0108025131603842328169001247a2070c04b0db6132c388825f1aae262c052821902d2087c04d8201228e) (ReplayFast.packedGroup 6 0xb7a22cc62d19ad0e361c68458899f0e34267436b871a0daa1b8c38d06e10db61c6836c878f0e342ef401d878e00721dfc3bf00390f061e0801c86c70d8c00e443d887a0072222c44500390eb61d6801c875f0ebc00e435b86b600721afc35f00390e9e1d3801c87470e8c00e43a1874200722eac5d50039172e2e5801c86cb0d9400e45d18ba200722e6c5cd00390ede1db801c876b0ed400e43bb877600721d5c3ab00390ee61dc801c87670ecc00e44c5898a00721c2c38500390e0e1c1801c899b133400e47c580fa45322ffc7c5228e1f1409d82c90016148c50e8b6b0bfe0c0449588fb0fba316c3ef80b901da52341be88669257002c5e247c580162df450e95c917891b1e82c84bb020e0ab496146bd80fa3852168c63928461a6435a86c70d7a1f145df82d10a2e287447dc0fb174d0b460c586170a1a145c38e8a1d13ba32bc2a185eb0c4232f453f810305a11f1638e92010a2e28745e281fd097214a44268855103a1ff4b278b6b228e59ac13d863723ee1f1447d86208f8b109c5d845438a864c2a199c92b1c49008601081db8666076c3e243d587aa4b5a227c44f0039252634c912a8893112400e493f9cb2328c747493d822a00542c846e58dca12aa49bc257120d17fe5b582ad056a17fa499c4032c0124ae82583952079249e20290fa924b414c71483952081110e221801c86434854134423b8186209c9cd823b105a0c843c28b409247484c5df49219d72372c06b8e629227377c7388ef6922338247da80d91c912436950925d02d50dfe05c837e8307060c366485b82a21ca48df8e6f062e216a485cb3f1bc1241e09d82ec920b0b6c1354145836a0a240a24903822649c427748f58d7a49c2371c6e3003923ce6e28e93072a3a72477c61d0b2123b67768dd503c23c621e2c3c5003923a6871933d24f1112e225801c91cf306400e4869845221a22ecce110bb23efa470cdd51b9a37446ed8ddf1bba179c32f860c91b7087c2c088be91ab05544e980431e4e577a264c6210875022e264808a91a716540e194a891a31d140c248cf80364af2464c4e91e99230e99e801c917f087c6488216917b03b40ae48b78422105a38bc0f9008205522adc7170d3e101a106d3bd0c6e156c10645fd826a1ca4ae5889d0bfa4dd424d96610bd50e0608184bb056e55d2151c381003907de15181f7276d22ae18d81cc91332fe400e488d8992007243ec18b0c0244ac34c8bd106521b3c3fc923d21ed21ee905801c90e30c5c05d460d8ada1cc4438860c90eb0644006801700d605ea0e6c18b2256160490281cd25e9092e125826a87530b2428f400380060ea20c1c003030521a60018b2e843b000c10e486780062352432c00311851aee00186ba8a83000c2a0438780060e1a13dc00304f5107e001841e84d3000c134470180061c0242fc00326ad215e001915485c7000c1714129800604a22a8c0030aa1168600185a08baf000c2eb485180064a2241ac0032afd20ce001898e9063000c476482b8006269240ac0031345204e00189909023000c5654801800623223eac00311dd1f3600189948f7f000c5f547a38006252a3c7c00315891e360018c608ee7000c52547718006319a3b6c00317bd1da6001898c8ec7000c631475f800631c23a8c003170d1cfe0018ac68e5b000c5264725800631b238fc00317c51c460018c748dfb000c63c46f5800631ca378c00319011b760018c7a8d9b000c64346b9800631a2356c00313d51a760018ac88d1f000c567467f80062b42338c0031561199e0018b908cbb000c5b8465b80062e12326c0031515192e0018b888c8f000c5c5463980062e32318c00316bd18be0018a548c4f000c528462580062892309c003149d183e0018a128c13000c52b460780062fa22ffc0031905176e0018c7e8abf000c5f244e1858a02cc05c8437042a1564b768fe1056206160018184897b098c0ae44b1899a324a004c46300121e3207fc51501fd0f0e1e1801c884715340c7855f0d9a108a246c003057628da1d8d1f12b950e2e954801c86f7050418991a08473530c00e420dab8a00720c3d3dd0039059e2bf855682c716dc11484bd00fa0aec3c793250e62204a0a1c003171d008e10d82170b0a18ba00ec01d00462dca054c3190582189200ec1630e3612c4178801d0286028c5cc84bb27ca216434c80a9003a2e741248b608153058c00e814301462e642589059109645f438d82f10976216434c93e502ce04d4054820d0bb62e5c5b0851501fa224496c810f02ba01343c1416782c600740a180a3173212c41de93e5129d058e0c3801c82872854054c01d0152050c25881891731050e011896b028619346154143820602a45cc84bb004612c482c884d23c64a8455940a9801602cc29180230472266c5ca800b016612c44e680a9091a572464440a98962266c5ca80c302ce1e8c3c0816b15bd008e01184b1003a050c0548b9c803b00745cd4023803a2e6c307802307162852054c1630961008e18b8729261a02ec00e84b11736050c9268b9c803b12c41d880a9003a1ca430482ad020e17fc5cc84bb0c0e008c1bd828f01da1fec5c984e118d6422c3928b9e89c302ac270437b86f62852303c4b10bfe2e641d882ad0c120bec90945ff803a0dec2ff8317142917fe054837b0176285200ec01d16e517ee0ae85f98156))) (q (ReplayFast.packedGroup 6 0x8e486b9591103e22bc3228a3a82bf1304351895b0f7504ae15d829702fe0c4405580ed12ee1e5c8f187810fee037c41e832880cf019c5bf4095854611148e9406780ce04ac29186d1012a2842095c095142219745bd82bb0206243c544406782562dec05981250a2e019c5c0412b812a04ac0b1812516fe1974147844b2cce1f74126412b812a04ac832884d23c602e4291818502aa03b40af833981a638ea0afc65d0976057a147c523030a197425d807d1ea621348f180b902aa03b40afc11f02420aec0818a448257148c04a818520ca02e442691e3103a2124068865d0a3205540ad80ed02564a345228555148d025620a8487067214641de831901762dec25d92d9017a04d43ef80b9058a0afc076828f29ae025461e83990896057c2268c45069a4c6a04ac65d077a0c6405d8b7b09764b6405e84870672105405c82c5057e04d43ef80ed051e535c42691e3103a0aecb4e944328c21bb404a848c851f146425d865d18a630fc15d828f20ca12444248399104a112c9048424882b0ef418c80bb16f60494832884f110a1052243c3bd063202ec5bd865d090e0494b74822920ca213c4428764890f197424383bd063202ec2448c3716f612eca6b88550f0a4b6405e816b1569121e1de831901762dec25d94f710aa1e14243448d8cba2b0455f8ab90d464c0a243d2d9017a19740b58a88882b1974b7482290ec9104e287844f10f5057e05c815e86bf145407e815c837f1314b3841638cba058c0df8b7b2cce2dfa0dfc06716ea058c29180fb16fd058e32e8413148a058c31d89e880cf197420986570a32019c4628a45091a058c1148533017217843b0815d09ea04dc0df85b700fa19a42438888837f14644468449082a06fc1af80288bc312342f04533845229140c287dd1df23cdc109815480cf197420987c7048214cc11480668a672dec3cc881a80cf1464081897f0a6601f44438c3d087e376405c8067105d14ce44684490a65058e305816316e91f7615d85e181da487c07e8a3e82c702e432e82bb0826058c120815501da487c2f041638cba02e415d860108261f1c0c291f5147a058c2248437082e1f7c1ad80ed243e28fa31dc2290d4216e431d47c78826061432e87c71fce2dfa3e3c5190f43223422485308867188421941bf8dce005c08a8385095600240df4799825613dc13d91d688271b9c1378413063202ec3ab8b7b0976535c42788850eca08a432e476584de104c18c80bb16f64b64a8586370cae17e43328601046a086a3aec4cd0baa0b0499b42d187ae0b42243d13f102e121a1c8c04706d90dd6351845d0daa41bc9a788f9112e01d41c8834d0d8a0dd41e046a58d421dfc441816b230202f431b8f128d4320748f188188c731fac17d887d0249181631b82828bff02cc09241bf846a06fa1d2c53b074a12aa2fdc23511a913c60c2815486734b6409a871d09e21f7c9be950b04c60ce22c9c7df07db05541f3c13503090ae61ca83c485030b1409242698912049202fc05f16f61b1c11bc07b1511048e13786eb0daa048c99186990d4209a411b87a10501017e1f3805e82bf0d6c225841680bf2dec2ca8657020e0ab438c83ed18a6017c623851501fa1314ac890d706b61a6415c405f8daa041c15687190976147422e906d258e057c424884d00f61f6c41d881d2c9e4c8c35285930b82218486387d100be559c14043ed96f611f4b3443e7891216545bd415f895e057a15ccb7b020e0ab438c84c52d62048c4269063186d07b605c8010825b1fdc3fc91e30f02047c1f380e2807b2dec1808229055a0ca43f980d1217603043ed810d0ff21e043fb91e30fea20343ee87e1025e04b426f84d502562d6c0b0826f007a49b415c84b500f2034c0f685fb0172112418d8e5683db0fc41f6856f068253a201ec50f01da057405587df0bf649ac1f883ed01c615bc3028341007a01ec3ae87650f8e1f9c3d881ed20be0bdc7e08205041e3d1a2fdc00b186910e615184388bc342fc51f4595824a08a4275895b024a08a427582fd05f6165449685f88b2b049411484eb05fa0ab4083828f01da04d43ef82fb2cb6057428a851b20ca213c442884d103a2e045ba8b79262a4b3431b909d16fd063609a851b0bf505d626682a30039049631c818d02ea4b6405e8125177e419442a878502d62a5a171c2ad020e01ec1118b5882eb05d431c8b6b055a04948d282e3124505d68a3817489c7165403b807d134d05d60c682c916d605d498f82e30e5e18e41568107024a2efc25d8bc50daa138c5dc906d09fa4b1cab68849109a534417b87db103a1f9c99189412c9d138e28d8125177e041c31c82ad0e321314b5885e082eb04945df8b6b0c722f1c363807b152d049631c818d026a05fc18882972cf259eca8080ed01561274446817500fa02f406d81250efa330c2e39113084232ba1f3c0ab11790b461518434831b18e40c682d1178d06363cc8a1d0206138c5df84bb0bfe451c5b583e7031a1b1a3ccca1d0bfe0c043cc45ff943a294c2718bbf143a2c7c5be44e38c72002c29182d10bfe333c1688a1d01f6138a220c507133d05ce0a48172847b110411e45ad90b60b4a1f3c3010b5905060a083e687ff451c1ff418183023f02433d14711750f6e28c83da839f4c340e745df872621c222ac04d124d02a61de80a8816302c422a42dfa28e) (q (ReplayFast.packedGroup 6 0x3a6ae5803c80db0b240368d8b01d2076c584406d859201b41288fab059e076c7f442519b2203a6050852080db0b2412880a101d201b429040e9814203a43b7825300d61194290425185960b347cd81db84ae085c10a82c5046903160ca8193261a00f458480c502ef0b341658f9a818b06540c9930d007a39dc584406d9ace0b2c6c8403580da46bc01a80c5018e41ac0a7814d1e4e23bc835814d0322063c1a3930d042a08d401e93cf11be19e40ed406da35e235c01ac0fd20d6053c0a68b3b235e04d401a806d04a6096c12b825103e205dc0358497094235e4152870d0d75094610b82150712580433c8f2704a101b607e803520d6053459d91af00da09f4172803d1a0a0b9401e8b090b3a19f41c4825d24f2098c793870b050e1aec9218e4f07890a1e80382cd1f3d09f603691af20d600d41438657029e053459d813503e20c34101927b00aa01ac144859d0cea19f4010828f054209f471f80011cb90a860108f611eaa3d8c7a18de9114209d429f427d84fa1ea486382a120aa416c5838f94854340bca8f8f92851f39647ae9037205e40ca144c0a11b4e39bc290406da35e41ac01a828701fa053c0a68b3b026a0d1c14482e905ca1cac0f8830d00d601b46f8828f043e58043798f230b3a19dc33685af07890a3e48881a304ba098c10583370e761a242ce85cb0f261c2c54386bb2a110a2601e828916123c9c6f882cb12210a2601e80a1061a14846f889110596362a143d427235d00d68d794271676115c8189025050e00d47d74287a35e2cec22b906b029a0c3411a8f2284a3091c1e14177814205dc29042478b3a0cca121c88d09860dc20f1c44b0469078692d803c83bb110c79441d39336049203fc38500e5009e03f8026839708a43a841c98aee5a420e3c21d0bae24fa0dec2ab0d02049208cc6751e510396169803c81370e1429d801c806b0bec166885d007900ce01a80f30066026c0e38ece813703cc072811904ba026c0de403381e6039408c825d013600cc0dec1bd007a09440ab948e837b026c08c80f301ca0944a55403381e6039401a81c700660a847694033806a00cc07980e502320974751809b1d863b2c300821b04be09444728ed51d8e3b342b6873108da0b3c34586ab111e559a08cc0f3006a04640e381dd1d91046607980351d8a072c77540f39e5200cc4b48de081cb03940e081c71d71039601a96db1d89026e12380351e69011629d96b4806b00cca9e80330b4a432c8044033808a00d407281d301e63adc08c858900ca064410c821f013600a4234952f0065046614380e503a600d40798eb7008a24e4072803501e63adc08c823681e707240de8ebe81cb011414480e501e6082c11b8929051d03ce0728289008a03cc39b85a92db24fd411b8ca52a822c32079c0e50512011407988d5194a24e411b40f381ca0a2401a804511da03cc10d8b0d0142552486595830a9e46249db40f3994a097c47081e11e563cbc78082f91dc5039602280350512039412f81e301e609746e1824303923b1c769865f05f2091c76142f9859e179c30642439e563c0446a8ca51dc60b3c4db87fe81cb097c0f180f3000a09746e1820b01ca072471c8ee31e02024c16789b281cb3b1c761868b01ca0b3c12187d10fc6088c179428984a201120f1ced503923cba079cecb03923c6201ac0451de2078c2e48ec503863ae412f8ef7048e3b6414480051c6e097412880931d4a3ba4a5580e5006a559c3ec87770ece02b407983e308d6260c2cc428983863ae41238ed904be3bdc2b38eed1de6179c39882511dd252ac345860d05ee16e435441e39a4a011408c81e3051208dc12381d300ca54bc0198287a8aa2352019c21f006608e2123cca511a9078e08c8eed008a54fcaa5954903a62c3477a8005194a097c779873729563bdc2f1860c8233011414382512a7e074a022c247008a3bc477581e30232373a123c24706c23c2c0e48ec8848f3bc41238eea8543001446a411982323aea022cebb05f2077c15080450392554476442f99d763c2c0ee81c51bb60464768428f800a0464586423985f21a0c092423796920406172803c80cf1754092403d846e2a24033865d007a017e25d8223056e4194909884d10aa0bec8f18785254205ac08091b0807b148c01e847d0cba0adc0c2805f058208e4208863e80bf017c5e98f6b144508e615b86df058218fc693853b0e2e020a033c06716f5057e3ae81248257139cb2a405f807a04ac005805e825700f4095800b16f504ae832884d23c65b543384067801600f632e80670472017c291812b007a0492095c65d0472017c0338b7f253a02cc4cd8413086230b2033c65d16fe0aec033815f02562f6c4a38a230a36122438e886f024a2dec11490652106213417d881d23c60634076969d0d321d1c30086290c2e18146f2412b8cba2dfc02f828f01460494114812a851f197402f815f00ce23144558a4682bf19745bf82bb02be08e402f86d5014602cc4cd8413147628f4620807d147e4d3c34c84288473019c5ae4163815602d405783352d2d057e5bf865d05761304033812502be251c51181350452058c1888b7b21060bec3ef85f9179e596ca0c82c282c719740338b7f057603b490f80fd17a5057e0928b7f0cba017c114812b0bc204945bf865d00be08a4a66888d0256143c0af8a3f2d62) (ReplayFast.packedGroup 6 0xa5c2858449036207bc0c7807b056e383c0418f270a760b9c108823c83df02cc0928229007a27e4552800b15f906c60598125045202e414b8449007a0bc40d8823903de0cac19382ff00160aec4fb4239873a27c20f7c7f522fa171c178871b0172141439c8601086e1f7c07684b508e106c617882b72001010e01680b30b16014c1b8804308fa0f1a021c58b00a60dc402186c30d9200b404d803d128a05dc0d8807d016604944348e02836302cc09289450b7616dc57e868f00fa0bc470a4177816608d2021c58b00a60dc4aeb802d8172091c029858b005a12c404d803d001206c40c2847d026a0dc43ef825d04c6010c0b786db02ed06c6029858b005a12c405c821108fa07bc0aa825d04c644ca0bbc70f074612aa016c0b9013600f411c82510422080c029858b1196107c2c58053119600240c7825d04c6095c07e837104ce131c21b855907b6056c1ec88ef030a0e140bb816f0aa601cc14d801d09361a5c2ab81b10d76383c7fd8f9d08fe00b41678e4684cf162c02980fd06e2078a128c0b9048f08e446a8185026a1f7c0e7817103f508e64a283af00a6020c00483b30a76162c0c788cb047208f620c83d90bd508e60c786190bd5079e0f387c10df5027606781c6813708e404d872900a6162c00480b911961fec09d96ed013a55ec27c83f52d1a225211cc729040624dc3fd409b8e5225141d7809b041e0844101843705da095c3fd409b928a0ebc029808300120ecc1da809b0e5200243fd813b2af60fec3a7823883f3097c12e91c6815b08d40fd4093862a00f2016c1e91c1e00b404980ad05ca00f416782cd1fb902b606981e90c0202ac10d8251048e3bec2a98e7e812700b430081e90156086c7078093047a09d2049cfdb03d20b947fb82d5007900b630081e90156085410d80931c1e00b40fc803d2c16034c3e58777015a0f8c1338e831e0a392c2a99279241e095cb07426783f2582c3e487e905ee1cc480d41f98c0207a4055821b1c1e07e480082cd0e62099a11ec5531e0907e630081e9015608540498e0f005a179c13c81f91ffe3fe42b6827d047a02b213ec60103d202ac10d87790ed6089483d427581a63a0a0fcc2cd0c0207a4055821b1c1e07e4133d00504a3034c74485531e1d07e604982cd0bce09e430081e901560854707856d04a218441f181f90c0207a4055821b1c1e400c784855301a63a12128c2cd0bce024c13c81e90c0202ac10d80d304a23a1480185531e110946049802d10e61ddc05683e30c0207a405581f90429091e39882cf05ee43a4b05423d87c607e693c82572c6907ce2cd803c83e3113c09241799d16035c70740e78662049201ac135020205e40a78177032600d4088811301ce128c0fc90bd0c39073e08080430347173c01e416d869219d409f410182ee00d408881f0808705dc01a811103e20b240808177032618f4021821f04ae068a021c135006a128c253811102da05dc0c9863d059205e40a78043046907060e080068087064c02181fb03e619d40e741f39fc210d20e7d0990a41010e02196b5088a0d22080c03502ee17cc9db813502f2053c0c9863d0201068e23081a30596073a080c5f3276e044c07384a9094e128c24e9153040e07e4080417782da00d408880c50c7a0f7c30e417580da00f20b6c17503e605dc0b682150c3e031437b416d826a05b40bc81f302ea00d425484a7094612740c7804f0a2613cc8e0406d80da2c220b6c1f3006a12a40b684d10ea505de11a817683e705d40a6863d032a08da0bbc035022204d40bb814d0c7a43540bc417782ea085c01a88d502da095c036846082eb00d40888dc1032602ec31e80b7123600d4088811301ce12a425384a3093a04d40bc814f09f207e4080817524b2080c0bb86730ead05de253849d03e61c4c0bb41f3848e0f120bac19308ae40948188e5b1fda3a6416580d3007a389402181f30e8904060c9846103f6068c0e780430596076c3a240b7806a044408980e7094604040ca80b702da18741ed81f9016104060038035018a02dc0b681350a3218f408080b102ea068c0e782cb03b707cc01e41cfa5ba39620d1ce811f6a03547244175806a1274b3c80c5016e05b409a85190c7a068c08080b109460f6c0f98207007a05d425b838d075e070649f82cb1d0239240698e088203031425186b300a2010c0fd8007038201b603681008383148410384b705d1068e01a80c5016e05b431e81110346187428c800f27d24cd433d844b2d6a07ea0d1c035093a031405b816d0c7a044425484a709460144162874502ea0f6c058844b101e5ad40fd82030cfa05de481826682eb146401a84a9094e128c24e8135082e131c02883db05d21d14290818f042903e62ea844502e903d619983c280db05dc73b403581f200d202acfad1e9237e47b881c1118d00d602a91af20d6053409a814f006a03d4036803d018a1e0c1d8405584a2073c8d7906b029a031409a814f01fa00d4036803d03b6028411e9427019a0c3402a806b04fa112c0d184cb043e208433a90428347112c1fa837103461fb42be867520aa36cc81b8f651f2a0b6417082751fe509f60fa80c5082e1064263915b2af60dec12984e10a8a15f42b986bb202109468d781db0c6e0e6a0e7d1af20d6053409a814f006a01b401e862b039d076e01a8135235e41ac0a6814f00da))))) (q (q (q (ReplayFast.packedGroup 6 0x10ec1589080819739d46f480d31c79007e092806900220eb400f8db11b5a197c11a8d56803f00441b2854d0a920ebc09a8069075a0e841d580cb01ee4b642e7803d024e007c057824f03821d3c255816f1bc20ce473941278e8a1d3c0bd40f780220eb4034809c819710bc04ec2350379025e11a821e80d300440348445075e025c1b98933001a003c04e80c90159027604b84032c5a0dcc0088069088a160c002813502ba146c11a88be813717b41ee4097812e004403484450469025e008836308c601a422281250806160c03683ad075e0eac002809728aa145404e842d0136032c259813701ee43d444e873d21ad032e4348f971fa238147a78f771fae1b5c6d2409d8a2a118c8048149245e43d204bc01100d211142018583075e00140fd8853090622fa034c40300220ebc22b867b013a24cc2318011075e100c22b867b013a24cc2c183a10756001406580cf00d2214c46a817102b501a6002801107560ebc1d083ad0b06100c22b867b013a24cc06580cf0c2a195c04b8515026a033435f801b00d601a4897836f0d221bcc37484ef0d763e0c80a8f5703723ef2065c1fb015e40240fd814d02e6032c46887ef08fa13bc14680c4819718542f5874b01890276006800f009a03340fd409ba9361e243368218811f13d4273948108aa0572036c011075a0ebc0028021000a00441d583af07420eb40eb80511b5a1ee4672405183a245d2023c463290224d2008c087000a05e4047859d00a2011c28a8011027601b402680eb0a9a187c2c3821901fa056486b826b0496061424e82db0f0646ba036c005043e30742c18308808f001404d836b0c3e087a008c05102f2001400880eb0a8e187c28f401180a2023c0bc8005043e0e242c186150022011c9db81fa80a3023c0bc867b0cea065c036851500a2161c1a8847501d600440ae965b12120034007813502ed01b6002809b01960852028c19702f2021c04e80c50cea19ec047859d000a118c28a806d042a049c008800f00a20fb429041278a2a151c1b48201276e0c7409f818480db05e44a28515032e00f4043809d018a19d4047859d000a013409380af01d601b42a4856301fa09b48c381ad0a8205b40c241ad818a13ec0ac88c907e60874137923f1eba40dc7c681ad1c3105b63c1816c832f05e433a809d2115056e09d8515183a065c0ad409d82f219ec0478005013a145404d836d06d6085400780510a8e161c4828200813b021c0bc808f0cea071c002809d013603ac2c3847d26da05342a9818504da4b64277409d82ba014407e836c811f05e404380050172100c20083f5092a208433a809d011e071e27b813b026a175a047c0b902b6154c4a280b9000a08541f1815702720a7c290808f00fa06c66dc8de91c520a44715409d81720afc04e815b02ba065e0e78184813b13dc09d8135128a02720bcc087000a14f411a849482af33f467280d31a1d021e002850f010e160c20180eb00220dac14b800f0026014460e965b20720e24017808d1f1e175c3aa408d811a194c2a141399cba3a740698e26810f143c043858706a203ac60e808706a2161c075850f02ba04e4b2d8935000a08541888901043a175c100854f02ae003402381778192071a0abc58706e2004405981250d862814084d035206e196481940eb809a07b2043c0052bae026c10a80870a1e03ac09d81f50e5220fc1b8836d0a8a0fd4059843f0caa2292075c21502ee032e1b6836b001e54ca04dc04d01720db2043c005092a087c026801106da161caeb406381ae389a016c4450249001601682770009014e0ab803c80870c5c01e4009821200f2002c02d24f2162c0298011098a0024465804300c6021c7e18443089e0e8429a80fd062259c435b825911b2001411a80cf03f50016065818f000a083c0a481bd011212ac897893d0135032e188818f0b22083c05780eb002a032c04dc6bb02f23ef2031c0430b16014c465802d24f200442628530808700b493c858b00a6004426296710d6e232c004818f008604d443b835f000a083c1fe80af02220e143a28063011206f43429632811317d42d3855680c700b493c858b00a6004426280430012063cb388877026a0d7c1fe8385015e1d14088820f000a03f4465815904b2236447488e51f86018c8d7874f0379018e10781710966022414e87930d762a1c2b08f7c808700b493c858b00a60044262967104b200240c78185217e03fcaf08ca5041e00f411b8f291f86010c428912e808752ac6e880d700b239941678e68805b00b4285858b00a6090c02181f906e21e82021c02d0086018c05c84490c5a142c22c8437097a114a031c02d008611241c5835b0b16014c12180b3013600f4004818f069a02e414b81b100c61a7433f86ad096a1c6c098800b04561a3c39f833b0f3e3aca031c34d031e014c04d803d005a010c1ad80b90012162c12181b1052e142c22480b3024a065c113807b03ce07bc0318437098e10643ef83d904c6095c390870f0db217342ab40638172162c029802d0486142c04d803d0012063c10582110c321c840318df5112a1764167912f1bf6095c2c8406380a600240418063074907be092822b0471079e03d8227057a16e426081ef0926079a11cc07b044e18bc3c5875e84570b441eb82a31e4e10cc1e9801c83df01ec11382bd0b7208ac8cc41b18172) (q (ReplayFast.packedGroup 6 0x49520d5c6950249069e854803c834b08cc092419ba6ea00f20cbc98100790646842803c831f446401e417b8cae44ea0bcc3c9007905de9b0812482eb4c3401e416fa91e00f20b6c6570cd5059632b8b4e82b731ac01e41578cae58920a3c6572c89051632b92ba8277578401e4139abaa00f209bd21b007904a6923803c824f48cc01e4117a39200f208ac2c903fd03868a3803c81ab422c01e40cb8e4600f2059c729007902c633e8124815b19ec092409d8cea0492030c64f0249015e30f812480ab19dc092404f827600f201cc2450079009e189803c80270b2418d4007800e11244a280128037018497196b48027001c14b843f019e001c05980ac800f004400980072cae084446a4007804e112c003801b0026164c0278185028e073c0b78129016201541dc83a7077600e425586e5024e1b8439a809c807333f468780570071015622580ac8027004c00dc593004e146400880cb030a051c0e7816f0252006c02a40cb8a320044065401b87ee081c00d40cbacae532c18e903880ab045c010c3171fc1006e0fd83b9074e024484b40138816009c0f140078036004c041818f032606440ca802700220f8c065800700aa00841c9803d279e0b3c4638fea8197009c0c78193042a064421e844b00220f8c0038055072600f40708191032a4f3c1678f7b1c1239246c98ff2812333f4687803981aa355a013c9450072009c2fd4039830a04d43ef81cf02e214640088027071a0f5c20d83e303f6084410380cb00fa36e46fc8e21007206ac2bb951d0ee9009e00883e30cae0b141bf9657026e19d433e8185128a073c821892502e2178c09c88f31bde21ac3e19131022a080c0658027036202446dc413780220b141bf9657022e086c7f08185062e073a08acfad064637e2084cfc71c0a0e547e8410190221edc34e4097858a025a07fc3f91f1103de00288b681cf07d401e40e18b3e24ba04bc097082d02de28092250c99025e002821e811f0df401e406f964e001a036c5cb024901a634380e680b30b940ba40478b06118c1b9804680a34bd438e8165067a175a015d6b902b900460088001089e049422183ad075e00ac0bf80cf00b201442318db102ae36b422a8659061e36ca028c05900a20004015817f0022113c0028069063608d41ff4069800200140088449089e110c287805100b240ec11a821880b300440008443005605fc067850f089e11241d783ab00b201a4056405180220004221802b02fe033c287844f08920eb41d783ab000a01442c1805900d224fc0fd806d0b421b9c902962680db069c09d85f080d30dcc0a6814902e6435c39e928480b3118c1b9815680a3245c0bf850f024a014402c813b1695016611a81a480a30424845964d0b4100ae00883ab22f2000200cd1890079000600883a10756000423183632ce211f400f801904aa0144277828d018a02bc1384019800200441d583af074201b41b1835b003e11f407e922f0a2a118c00287ef27b200ac07f8019022a0a54373927280571fbc05781850e8a1acc37381850fde45d435d802b25da0ff403980c7275900ae2b09000803f42fc1f3835e8003007c0c2800108aa158c2a380af01c2007c034806d00220e841d5800500563cdc7608d2f1e763c740cd87310f5e1fa417b82c904023b9c1668f21052a0c6a015c0e1016d00060348005043e0004015823480030014034821f01c2007c0368011075a0e841d783ab0a8a025c32b844500b219d404780cf019611dc0ab8001036e44a402881b500de0a6493940e18b0e11540158097800a01a404b40b780b208d402c806900220eb41d78005092a087c22b826b024a0534804842f0555016600f806900da00441d683af000a111401580cf0a8e158c2c3826b00b202dc07080ca816f09ac07b80b70cea066c3d981851086211479c40f788ee053479b40b7843e05348044059811e087c28f814d05920164489892122221ebc3f482f70e623caa047c65701ed007e034806d00220eb41d78005003e00ac2a385630b0e023c05b40f78cea3d848138f3d20a6389c3219054816f3d8432b819b0f5e1fa48138f3d20a6389c17b86430592415433a851e811f004400f802b06ca161c2b185470a8a195c034806d075a0ebc1d58005011e02dc10f83890cea4edc86580f705b6073c13683870dd6171443187ab03363d8c7ac832f026d03de32b826b020205c47608e3b1e6e2c1c76b40b7800a00441d583ad00d2007c015858706ca15342a38445089602bc1f080b70432147c18b80af039e13ec135826d070e054417084a10e1102de002801107560ebc0368069003e00ac2c38365011e111405580bd08960d3411080df0efa1e04406884f045e2ba4570863315d9023e2a68547026a023c057830302f60534135826d016e033610c82db0a3d02de14286750d3613ba047c5450cae087c33a80cb08ee00040db814510e9000604780011c7d023e583902f1f2900ae00884450896195c034806d075a0ebc002845521f6087c006800f005619d4066813901964c043d9884312fa023c2b585c10b1e416a047c5650b8221142c681b71f29007e09a801107420ebc1d5801f08ae101420083f508421f7c05b817102de055c84b401f80d200441d08005087a007ca40845521f6023c0aa800f002603dc217813f82e21d2209bcf611ec6211c7b240f7842a) (ReplayFast.packedGroup 6 0x20942ae9305005a32ea0bec0d901ae0a9206cc00701ae009c00d88e303fa001c260801b11c614a442480d1030a055405580e1236a29ac29c827081af02c406b80d901c21a8c00d81850482130417887070fca188a06cc01b030a0904a0589f081af035c06c805f1525036682c884b22fa0e3c04e40d7800e177405882bb0982006c06c817d0d4603c404e82f10e361c1c1c797050d5e01f403d88a9116622d424786d30b62209441b87fd08de0cac1a6856901ae0f0c2e0802d10c6200c1aa9305175d05f600d8bb681b3009c05882bb0036487c576807b1b8e0bc404e402781da03640be802700f60a9c15d921f0036061412089f082fb001c07682bb0982006c0be818511c607f43ca8529114e01f44248a6b104a23f47948491005a29c41bc930482fb0a9c06cc0ed0576130400d80d902d2073c17d817d18220b8c57b417d800e0aec0b481fd29a20a820b4c0070036238c0fe94d1114e28d206cc00701da0aec375801b243e03640c285370482192451640d981da0aec90f84c10036073c17d809d05e205f48cd8c0481630aec00d807502d203b408f80b123c61fdc15c82c501b2487c60296a501390b1603a82bb02d203b405882bf80362f0a15cc00700ea0aec0b480ed01621bac00d80271b3a0a9e18c81ce804f0aec076811f23c61fdc06c81cf05f648b40134169854e05a404e80750e0e130400d812b05622bb460282fd05c50ac636382a0854f05a403a82a7013a0aac095c94525b216fc793812b012a4ec2155c2bb0dd6006c60881070d1a1b549a782fd0f221a643ed8320854f05a4152c05f15350a8602f8a8682d3001c03a82bb0dd6006c0c28155015605a46ce81fd0a4a29ac138c025044627e20b4c007003606140aa80ab00ea0aec120816920b2213440e91e32296124c87e8ba3004a088c4f84169800e006c0c2824100ea1bac29b87071672038451740d9800e1bac00d80b1243e14da058c00703fa1e5204ec0e903b6038402182bb0dd609c406a81a300c213bc9f7809c815b3ab43eb8fb48033006401c8129004e0a640b4409d9ca20a6c707807d01b240447de8011016202b404e900b202a405c6db9018853f01f48f18dfd0b46198408f428f8b3a1312140c49f19ca366c15c8dac846f02bc3a2846907f9029636d8709014a1ac4360965b04064ef210ac0070a2a118c37383190ba64b6489781cf2cb6152ca5f884083e3467c54c41d3800e2eaa0cfc00700362c62051c00700363162043c0070a0213fc35c4085816200444a2890a8037021c0cf80c3010a028c0e9828f00fa389400d8e98833f001c28780852652028c0cf877314d209a41478a6b00fa226c8128ba305e20a020cfc007010a028c147807d113638941c896151431021e00380850146074c0438a63051e01f444d8e2514da0e44b0a40878a1e021499481d31766001c0e9852301f62e82042c085033e07c428780a303a601f410a8269001629c4537808701c21b9c38382f114da362c70a84c3115a0112043c1d3010a0854051800b14de09a453881f100fa28ac59c808714d9085600580850a46085407d81d317650856003808503a62e82042c007033e07c40518215010a01f4134800b14d629a411b8ba30e0e0a0659c80e1145108de04381f0810b07c404381f100fa085405181d3046e02141348a7706f249fa042c085033e08ee17880e0846f07c44a28e14810b07c40058215014609a411b8a33146a021c0428a2c810f03f4043423783e201f40cf8215055a041c3cd834d069e407c0518a18842b07c40cf823b000e067c00581f127361bbc15b8ae4833f001c0f880a303a6067c3b9878d0dde002c3b8419f8146074c291819f0e5a03ec005875e833f07c4051819f104e183a0cfc1f1105a1e9c3c2821500fa5c3c0cf421590524a4c0f88377014612fc03e87cf285623c4309419f92da505407680ab033d071678e82f101c903de12d803c810f130c287808708f5025e04b862681731cb4182875e812f001c3b180fb0bb5008601082dd1f7900867c08f4f038a3d0a003c0b9000e0a7c140809701ee085415082370ab200840e742a1853e0a0405c8007086e17fc0c2881a853f001c11288691f9d0a76059804f048a136214dc2b700f6383a14cc171039d049644683be800f02e40034097812e049214ac65729350a4632b853c805f195c017428f8826049207cc0f902490a3632b845685130b2445542878592195c2ca427d8cae0cfa04ac095024909ee2e8812482330464092403d920e00f2106c20d024909e632b88da84ef0b2481c41f7859207da13ac5fd007909c62d6803c84cf177c01e40238cae008a131c32d007902a6054812484bb0b242b04141828200f212bc2df007909461648520849f195c153421d85920872025c04b0249067e0cf803c82d305a401e424da1da00f2051c0a30249092e32b892e8413082401e424985d600f2123c8a3007909161c9803c84870b2413d423d86ce00f211cc33d007908de1268124846b00f432b83b084670924092422f8c8200f2038c65700e108ae32b9172843f0b248a9421b8cae2b62101d2fb0249080632b928483ff46fc01e41f9a16e00f20face6f007907be281812483db532c01e41e7859216820f1ce1d0079075e16493b68383107401e41b9a92600f20dbc2c92a1506d632b90f483635a7c01e41ad8cae))) (q (ReplayFast.packedGroup 6 0x131429d959101123cfc0344057800e009400190651096203403e807b098a1e3c39f93a52b210156003801b00b5007600380250976000434c8003003a1dc45d186c9010e14a4426881d23c601360ce878e803b009400086990006006c831884d103a478c00e801f004f1bf40ce869c803b001c0008003009a01d403e807b005a0a8c0bb80552c9211d435b801d0faa009a02ac0030782131434e404d8156000c0a1802520c621543c280db017a21348f1881d00021a649a7819d25b22a1a025c6cd033a19fa015c007123d009600d80030c8d001636480018006006c13480010de20014388881100f6009401586e706324b6407080a9039e176c09586a31c2e384c16681f71bed00ae00380250002000c00d881100f600143888763030a025c04a89451bad009601280d7128a001c001801b000200143888763069e204403d82690de223ac02b836b1c4100960008003003620442af807b000a1c4413486f11672176a002c025000a01f40df4025800e14541549222800b03f400385150006006c00087cd2c6a09ac240918721ae0d3404b84c5026a4cc40ae802b015601342a38dfd0efe036c07180bd044202bc0668570800309a40018087004a01f40008515000a1e544b18396800b000400282a901fa09b2000c00504d2009400080030976021c294884d00960aa413680ed0161012e003807d00060152002c00704d20094000807d0006021c0028891009601569648397020e01843b6404b800e12ec0018269010e14a442680250002001444880b101da015403e8e2523c64a4c42585c705521aec380804b01f202046e4869c81f3001c001870100fa2a1c38f834f0f3a45340ef8e008163001c03e91e30976000c8f78121023e041c3808061869e1c7a02ac94500490006134802500c201f400d8003128a38940008e21069e224405886dd00aa23aa058c07d128a389c7168269000622441e888350b7a1bf2030c00700060094134808704661dc423c878e804b03e40588003004a02f496c8630804b09a425d8003010e14a405880f910aa1e1400d80ff2456038418c92d925065ba40f782990e4e596c030827b00da02aca42886d000223dc12e802481ff000c058863081f3006c0c28f29005a036445840f380061824b8786f48163035c05840d98006215a06bc6db099a019c38440b18976000c13480870a5221348f196d5016203b4a68868e8163001c13480b12c6a0272058c26f09de09b204ec4bb0006021c294884d23c65b5440e867f0d1e4b3434e4095899a019c947406da04a075c593402784f601b42ab40259c2a409c8118f890ad2138a001c269000e02c403d802708fa000c04a801b003e00940c2809d05e202d406b89d9199a0aac08792d9025608547128783051d035e00d8025030a017c0584025800e006c013801f015602c4111807b08fa000c04a813b26da232401982f1026a04646ce821d004a0e0453540b18006009c00d80b102764db4178813515ee06244fc40b1804e000c04e82f115350276122809c80070254013801b08fa3c740018185077a085409586bd0989027600d82750309025607e802680b700442ce84c52b79009e00380b1097607f4294884d23c6025402d8027013a28d408192a1150d027604a8027054202c2013c007016207f402d8027013a2bf415b807b00be1494541409d80360272058c09500b6009c00d8c11199a0276054815f030a504a04ac05b057e001c083805b097607f4294884d23c64a8454d405b813a009c02d809515310276013805b012a041c156809d27ca1b1c38c807501f2001c12280b3151e0834548409d804e016c04a809c8147061477c409d80362a5204ac09500f61b1c00d80a301622edc17e84b505c5025603d86c70129016e00385dd004e006c02d8a87056e01ec04e8c0f0a4a0ac4519409d800e016c543807b056e177404e86db014606ac05882f11c2a40044a2953f099a5b7407f40b1803606e40e081850231028e111807b003603cc7e0818505e206e204eca8700f60adc00d89590a4a017c460405b8476009c02d809520b221543fe94bd1531025600d8bc080b7006c05481851e39009e058805b01ae1bac0b58027012a2a1c82c884d103a21243ed82bb0982041ca7781230d8d0256058805b0dd6035c0b5801b012a0364051809d1435036636a82bb00365c14576409580b6035c15d86eb0036067c6028a2f013a0bc41c788b50ffa227c192405b800e1bac05880d702d62b9c00384c101b207f4294884d103a212c4068849104a034406b80270576006c04a818502d20554055805b213605c46058a3508da4ddc247930282e30aec06b8169109a207442480d120de11b47838a7682d713bc14d405b82fa006c0c28f29005a035c538805b0516300a04ac0d902fa1bac01384230162017c0b5805b00c2025401682a302ee10e42798f2902e20a0c3ac827b093600720bec007098207f4294884d103a035c15d829f26221c620b5c0d9177a001c1e684c103fa14a442a87fd1092147406b845d013a0a843ed82bb020e1b5417e95a91015016e00384c103fa14a442691e3103a212c2e388490a3a035c65b8c0308ba2d54a778eb10d8a016c34640d9800e035c01386eb0036367404e82ab00f62bda06bc0070162130400d80d701b205f457b8cad00f64b6405e816b121a38943bd877f0922) (q (ReplayFast.packedGroup 6 0x36e00582ad0a1e062c314810b02024f6c3008101053a18dc033888b0ffa316c00e40b78e3a146c08981352dd24b6418c81ef036e09e464a404782c6056a001c003008e4afc07f80c101c20624002805f01b5011e0058002800302dc0004007800e011a13cc007052a000211fc23f000109d635080008397072c0004271a4d60002136c00705220002017c001000e00ba135c001000e0a32134c28700010976000800704f9093e000800704f109362ad80008047001c011800084970004003824e848b21a40004241acb2000211dc24b000108d620380008237046c000423385860002115c2ef000108a66f38000844f2f640004225846a0002111c007183d086e4e48000842b001c2ee420d8cde0002101c0070b5501c603880008403089400041fd800e217c00041f9800e08ac00041f7843600020fac7a5000107be0038e2283d70004003820083bf411400041d7800e07d20e0ce97000106d60008007036906fe26d8000835b41a400041ab800e06b400041a5800e17da0bdc001000e05ea0cfd619000105b6000800702d90596000800702c906365f3800082fb49d40004177800e59220b8c0072661055e00381570001051e0038147000105aeaf38000828b05140004169a62a00020afc9b5000104ce7a58000826300040039516825f3794000412ba3fa0002093d4cd0001048e48c80008243443c000411f8b6a000208cc5b30001043e1138000820308a400040ff800e2ff207cc65f000103ce305800081e3180c00040ef800e442c00040db800e2b9a06cc0070f1d035e0038caa819f001c65940c1800e32b205fc007145102c60038ba28153001c3b940a5800e29a204ec007119902560038bfa8113001c3b84087800e1db2042c0070ed10206003876280ef198c00040678cca0002030c5b70001016e0038ae080af19a40004055800e2a3a025c0070cb500160038a6a8007001c002800317f603840038cb3257229a49b18ba3181a2b92001c00105760014114800302fe0c4409a829701da073c05582fb09b61fdc3fc91e30f02562ca7880de80070004003800504520094025800314d5012e00084c1057608a4070871d048621f2012c00716c500160038005004a2ff45fb8bfb009612ec2958185145221348f18054804b001c5d5801d098200940c2804d0a5621348f1801f00ab0aec3e988dd01da04da026c007174900960038001051a5ba421792d8800b001c00082291e520014012818500960c641de81cf009a32ac0c68cb2809b001c000818525b20c64b74822905761304352804d195a116c07081b7164d013600381850632073c1de818d15c1012e003800104522ff44a98bf717f60aec84182fb005b073c0c64025800e00040028229004a2ff44a98bfb039a0aec260802c804b0074003800109820aec794822902fe00945359235005b0bec43e4025800208a4001401f800e285a00ec007175100160038005257e2ff4535965f195a017c573401b800e2e9402f8a8e800b3ca40b0800b0309000e55280e08003000c00d801d030a000434c8025000a12ec025936d09ea007c055850129ae212c8be871b0e66180435b86cb10aa1e14794801100aa56f4016849900fa021406d81eb017a1322025c003003600740c2813a8007001c012801b003a061400086990006012c3b9861312aa3ca401680d9003a000c0258613004a006c0c280010d3221e40768155015612ec00294d710aa1e1447b86ac8097009425d800529ae21240688003009604c4b87871b251a02fc32580010d32009400285010976535c425917d0e6614743db85110ade17941f283d48097001c01284bb000a535c42480d100021a64001804b05f60d748eb9581217604bc42c80c1009a196c01280010d321edc1a08879003600740c2800312aa3ca4179802d0fce20cc159404b80960136001864a8097001c01284bb000a535c42691e3003600740c280010d32000c43c80ed1192093401c804b0eda5b543c7404b804a000434c801b003a061443c80ed1192093412a815501562554794802d019e0364245811d1cd5001600d801d030a009400086990006012c83180051092213442a8f2901a220943c28269102a20ac30486dd10f21edc077895501da03c41a9802d02aa1bd407980ab24725054759842709ba4ddca3a816f05f601dc09785e30b2e123c093845f25e5012e003800304d21ae2002c003000a199a013c4c52b21007600380030036007401380010d321e3c3ea847d02021a741a784cd00ce1b0435880a50db6080c05780b50e82262c1c18744804f009425d8003003a06940438529109a478cb6a86310152007601280010d32000c00e906d109a20748f182690096009400e906d109a20748f1826908d6027402680010d321edc013835312aa21543c2884b22fa0d0443c80f101de212427e845d0a3a000c02b871b0e660f941f487f102664b6405e848b11ee01dc08e868f10621d6c87e848510c21b4c2e04057804a0074836884d103a478c134846b013a07e4026c0010d32000c543819d0c0d009e012801d20da21348f1881d000e000434c8003009a1dc200ec02500021a64001801d20ca213440e91e3004e0094001801b20ca21543c28001003e03f436586b70d9202ac04380b500aa015c0718221000e02ac0018025010e015c28a8463026a389446789450106) (ReplayFast.packedGroup 6 0x3cdc0bd96b68073008401b8039007603cc397804f252201047888f291e6e0044022802b8a2a005c0154045857a1a72020c50729fe212c07995e28077050c01cc02120c621543fe803900760c040f8403b81c22db401cd667004300dc01c803b004212e40228101008208ca022c1ff044a068c12b80e1008603a432981f71f2209cc31840218076141c01c94ff109645f4079871b02be1ccc3518699026a0084325403b8a0e00e4a7f884d103a212c8be84b901e6183c08082330c6e00ec399964f0e2a59ac507403b807212e401b860f01e6040412085b1030a5ada01cca1f20c6212c427917d110a00e40af8142807303cc0a18101008900de01b872f00a600ec079809700b2050c39780150552192c28394ff109a207442580f3049a1a8c97f90fd205a110407686d5015610240aa8ff5060a00e431240598e5e013c00a802080a71cbc01b801500a60164351814280b31cbc00a80370286192c28380f3055259c428a80fd098a016404b813500410166a7f81211099014e38d850701e61ccc45991bd0c8e53dc83694ff095a59c437e403b806e00ec00a80f3026a008402985db0e221a8c82e8fd902da03a2029c03b01e6418c4278885008b019c020c63703fd00ee00a80f3026a00841548101021e00ec38d8811106a08d434e403b8202141c0a186470c961a8c7b486cf0335008607e802102e2413a01bc507055200dc0e0810120c2215442787fd110a0ca40b482fb0c6e035201bc101006e03845b4803b030a010c06a81070c6e05a4444913f09de11f45db8a95096a4a8201dc0e116d20404154813b01ca2edc50d964306521fdc4028a94806f040415482f12bee057a015d4e12b3a09b4262402784a6014a00ac201002a15ec015826104be0954127803700761adc28a804128aa04c4013801680830864010822d047d00ee00a802b028900de00a802b028a143c12f824f002a00ac231845111ca18d40a48017043202bc12880e109dd009e0e38058804309b40088026802f16040ab84630369005601580370a8213bc130831104aa097c00b803b0042017400a82010302086401e85810bde03ba00ac26f040a38147e88f4f002a369489e80ac802b08140c98115037a0ff400a840f036e01f403f403b8a1e055429a9501111a05dc485403784be00ac2778541040200dc1228ef8806f061409a82010496093c0a8824507fa3f3c6ab826b04da031c15190a5025200c41d44017805600dc00b86e709dd00de01596ad0116055c26783b92096413c07c82011f9d005e01b804104be00ac27788390106118c00b81570402219c10c403784be0172015c6c10d86097c3818261005600ec100824f02ee03d401b83110a1e460c0a481b5037a489c02240638886061a01dc02b0dfe1c1412f803b00bb0804127403b808220e2015c6c304be0b0438182610e0a1bac6988dad1a4600ec02e802b1b36018c48a89350f6624744218d45128a1032031cdad1a62070ca9f8d4480bb0a040bb8934806f00dc07a404581ea01140058078808b042449288f301f2018a01bc26d00f100c62c080ee80430404087868f01b24a443564019843218047cb8f4f015601d47bb80210f6a3f3c06e80190f0a0bd444587a90132019a00cc0ab1fa200c47e380751e9e24c402b8f770042222490384d2801f081c2d8806900223f1c1058f4f0ad63f5c2c794551c8a00dc7e08d57001e01947bb81c306b21ea43d787b10f66431c3f488071086549473e82030142276c0f9824f1fb20bdc00c826d02120a5c183401986ae1a8c2e1400f840e3f041058f4f0b6201a46ab94550032003c05080a71cfa577c0fd8091087612642528045054500661038fc104163d3c2d8806928aa09dc00c81d5040639f40fd8129030a251402e4019840e3f5c13b826f0b1e082c7a794551c8a00dc6ab81f3049e3f642ba87a9218e00647bb81c303510066103945504ee355c0f98165003255040fd4019a8aa028403589db00320322032c5b1040e01a46ab8065040601ac4ed81bb03e60592048c02f00ba09aa032c20728aa54fc0fd405da8aa081c0328f7700ba391401b88d280cb14bc29680bd0022515410582070b6202440fd8e45074e00dc06f824f0e7a1cbc85e80d700ca3ef206bc56b03b2035c3d6905e80cb01940e894c711ea13ba06fcfc70ad63f642ba87b1100e0d5c0d088b881b71d341a590bd0349035e13b82f6819f0a8c09240c582023ed2060c0c5039901e6135801105461b8a02dc2a304d500d628d8f5b0a86180431b8066801300144378bc100121c7409a82fd00060404157811b0daa1fdc40e812b0fe61f6c08691e30fea171c406851b020e13044bb812d250e41bc13f896f00f2046408f868b11260d141e74009800a040411e800901d2010c437803503b62f040ad80ab016a51540a081e3017a1a6406f8ffd20dd0016001810109fe016c00282fb05fa011e0ba81cf008d016e0018101000a0bec17e8301143e0abc36a8e350d3205d438e82472376039c3008629050618dc0974005820213aa001c003000a074c02d810109d60276180801e80b709a40808043047a00b2002c0050006030402d92bf01ad016e0ef805a800b002c06d80030202143c15680cf000a027405281cd098218e2067c00b000621bc1888267019e03b4163811a81b7000c18081010016036c067839f18b5)))) (q (q (ReplayFast.packedGroup 6 0x7e95f8006802b001c95f80150026001c36d801f0bda045c291826d063e3ca200fc00309fe0054293884f110a004c00386db0c0200c48c3801f02aa0c7c08b8637048a019a00fc00309fe0054293884b101a004c30080ab1e66192a00ac013000e13340fc4013802a014c0278015003e056428a80ab0026192c333800320c6212c40680f308820fbc2368ea8803f000c05980ab002a004c27f90631096203433380f304e234ac1e5814a802b148c00381b90309004e1048007800600540a18007003e12e418294f71096171c02280410a3604dc0c880ed00261a6488a88c30c950116001801f0a46008433380030c02050c00f84b929ee212c4068015060a13fc003813901560fc41e58d2f03e5007e001814301f60052003c01502c20104003801f0316025a00fc0450286007c00a4007808a050c00a801f0006010400380ab0c02011400a8161012e44ac34c8f6f00965404325404b8006011400380ab0c02010400a8161012e44ac34c8f6f0c5203ac0a691cf0c95001e0018143002a001c9488154800f01140a18015000e007e18280138a46007a003c601028601140308041002a058400380970096553c04f95010c6e194c009804d00ee08841a181b2809b000c44082d70c95012e020801502c21c740228629012e44ac30b860102860184003804b0442090c028863700ee4fe443f404b8a360d1c2a186b50c4101160208045002a058438e82430f0d011628d801502c2001c47380968083000c0a18015253a000c0108666802b00540a14017910a00d200ac0150c1e000c01080170de212e427f94ff109a2074003802f0f7e067c33f402f81c25ba418c92d90ca210bc0364017802e001a00dc135008603a40e7945502b9005e001871d0a3604d40eb8f5b0e864a0c34c80170f9a58dc3d140178c2e18a438e87430a86194c4dc844709f2087c2158d04802b01040178865000e012c221888d008200bc31780450c12013c28782b5002a005c0f5801b0aa2368c1ba4015808218bc15a80070096110c446802f008a07f43048d9f201e0dd400a95d70c25012e020802f0c5e03840938624808b2004287818b2256150c300869910ca239c31b82b500c205f2017c003008218bc01784c3111a006c0d6818d12921822020c00706220a5c437817f2cbe03b405581dd01fa000c02086cd0dfa03cc37c4041800601f40b5871f056a1b54106402f8006143c003862f100200bc0c5912b2dee18a434c8443011a063400d402f800618bc40080070c1207f4283871b005e154439988b3115e44fc40e819d0d5900be00185072b7a5984aeb86b7069a1a643108733116622bc411813300820faa016c003079a00b2003c02f0c1e000c003852301f6050a017c0072cf205fc446802f2a1d00b6061810326e1001e323826b1e52000c831884d23c62074022813509fe09ac01680210c62199c0a181270a361c74837928729a21a3434c85b101da01d48dd815d0786001c0b94045800609743079291028500b6001802104ba011437a88130e4a02e418c81cb005901160018021008a025c37880b704c5011600183cd04ba00848318849104a01140c1831925b25ba4117826b036e01ba022c25d01c202dc0c240418796018a01cc26d00b500de794802b84da22641354025840209147e7401f84da3ca200dc0030dfa4a7430940038096006c001401d8576270a00dc025003e00ac00e801a804b00e400e816103090076005801d007205fc0208037004a011407080be808b13040158039020205fc04e87ba804b00ac080804101c24be401240418bd200aa01cc02b0072011402080ed02aa05bc17881011dda3ca4107801104da3af40e48f148083010400f802b009a3f5415b8054809b00e40264045808a014e10088d4808b145405884e9007200ac0a981011e520044136820100663bbc7768599118e0bc475c8ca504b200f2020c1c5005500ee1008eec807300e401d8f288073002c015803905e25404058872f02020e7405282bb0d46400400a8f1a807700ac0089501016200e41788215052e0c440e780ab02020bec9e08f151dda0c9c353820f0ff23af43c096812d2100e600595010a1e05bc07680b10056038401c921f003900e615d82ad012900ae015800b0072010401d80a88083002c044831111fe597c07680b1291a021a01dc02b011200dc081812301b100e6015800b01120af406c40378d321a8caeb80b08057020401b847d016241b442585c700721a6488a80ed0056021c01d80d88073020401b850101b200e401d9407010d00ee087808108fa02c483688550f0a086c03d80bd01c64b6405584f080730364040803708fa02c4836884d23c6212c2e384af0a0203b423980392daa0f44043402b8102416442691e3005500e623e80b101da4c6c836884f110a21348f192930f7a1a9c34f84af0a0202142d887c52d220364087821b00f6501c02b822703ca041407881ae806f0204280808904520362015d6d501b1008601b802b0e5e008480082f11e2203cc80b81011f7a08440a3808f2b82053c0eb8184804300e40158021055a303c2f480e080730aec015c0210bb600dc01d8039005500ee079901700730af4408402b812e04d43979011002200ac2ed872f0e22055c351901a804300e40e0814300721c6c01080370a0e03cca7f884b22fa1ccc94880f30e5e) (q (ReplayFast.packedGroup 5 0xadc000402385760002010c2ad0001007e17e80008037001c4a1401586520002009c007179100460038b6e801f001c510400d8002000c0128011002a040410088090c0200347e8824b00260a8c77c801f0046006c007401f8a8e17b409f809a8037000c0038001004a110c08086370036019a00ac0250886080400a80010202028a00ac201002a00bc000810109de1aec7de4015815e080412580b50d66000426681010546355cadb400d8402000400a81011c8a02bc1258013004a0eec1518021001a0444063857100e6009cab2802b003e00a2015c2a3004a0eec00980c7022201cc125857f00e2119c27684c88053092c00985710432135c1324021816a004c12580250546110c1db8015004202f4013813500521acc2b88237046211a409e947b02a2429434981ab02ce0332013c049029a08c2010c0010006001c08093d3178500560008025075a16c40808443015608040108601002a37ac02b40218002000c0808808802b000c0038014803f026c0d540138402004a00dc889237a00568318bc28027009422180071536061401940078002000c0798007020208047e940078006000439781650026001c00a8637026208ec2c085830af2002cace801f0036110c0808169035a222450f913f0b4607d40708b6c8037004c005959d003e006c067401f8006004c2918007143203ec5dd401bac2a000a00ac2010002040400a85790b0616147e082f100361ea43e18fd72ad63e5c0078fd080373f1c01f8f4e802b1cbc07785ef002a0004009850f0e5e03bc02790f3020208046ab401580060004080800705e2057c10e924a8027000400980070202061401d40138026001c0c240138006000417880210db6065c31b81b105f603cc397810102d2222c3fe801500263cda00ac00102024d22009d6390261001e001800101e6040409a80070a1e05fc2848f36800f00042f4800303720082000c245000e4afc333801b000e004c00a86df0e36009c000801f20c9000600180f3000e000426640278582001a00fc00301e613fc425884f22fa2214399822b1541006e003800b0c8d005600a80070c96002c323906d095e21348f1864d2da618c200ac47d000d004e003800b0c8e03840098523004e006c0c28013004e005400f802b0356001c01880b30a4607b4a2a803d1e52094c13684cd2265009e00a801f002600ac0d580070db600c429184e5029e054c46a8207004e44cc24e80368057004c00a80070db617b408b804109ca053c291800704ba3ca401c802b0c360f72020c013002a013c00386db0bda045c8798041042605341228d248083148c0c281ec806302cc01880e701ed) (ReplayFast.packedGroup 4 0x4002801304b644aa009c24500133f040068009059e004600080070a863f3c6ab80db1f2d003600080c10009002e000830b0009001e002850d000100160008007000a003405b92bf001500360708004801700e40148a1f04522792002c001000e419442a87fd0016061495f8005004600dc17d81e704920002002c001000a2db2005c00b007a00ec5434007800200449738013001a001c5b4400d8002004c00892e7030a005c0068248802f303c0198a2e801b007c00640138002004497380e1016e2f040198a1a80230004008809306324afc009800100220c6495f82fb004600dc3fb803f0445004e1228a7b020600c401382228023000417d800d00224afc607401180020bec0068959048a008c01b80170ff100361228021002a1fe4442893b0019003e0008025009e08e428d818f0a8618a430b842b0ca605e2006c001048a00d2005c00100520914021804680030004005826d0049002e0068001848a148c00d800b002600cc00783112cbe02ec076801105f6041c000400d84020034122826b1f9d000600e8000801303140004007800e00240004005800e0014000403f84ea000201ec05f000100ee1348000807306240004037837e0002001d29d000500ce07d800280634f6c000402fa4520002015c3f1000500a627f8002804f))) (q (ReplayFast.packedGroup 2 0xb46004011800e040c1228015005e1fcc3fa812d09aa137c068880d2176034c0154009840200140008011001209140098017001a0a240008ead050a0a4c7de8199023a09647028019042d0046122801700220032004c245002e0022008c1e90021005e0ca81930301004e1228013032a064c1a394aa8027) (q (ReplayFast.packedGroup 1 0x40048239001a0bec12280150ff2221401a80008007001c00280010006002411c804f0196003417d81e1034e1804314861700220084070800f0bd6) (ReplayFast.packedGroup 0 0x1800510de0002001c0090006001c15480230042002c0708a32800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39608 : (runProg 6 (evenMask 217) (s39608,get4 s39608 0) p39608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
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
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6667 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h23 h40 h64 h76 h78 h84 h87 h90 h94 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s39608 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u1 Z3 1)⟩,⟨(R Z1094 u87 87),(R Z5213 u22 22),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1980,Z5690,Z1980,Z1980⟩,⟨Z2734,Z6822,Z2734,Z2734⟩⟩,⟨⟨(R u12 Z161 12),Z3827,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1384,Z5308,Z1384,Z1384⟩,⟨Z2206,Z5781,Z2206,Z2206⟩,⟨(R Z2888 u128 128),(R (R Z7127 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z512,(R Z4308 u84 84),Z512,Z512⟩,⟨Z1578,(R (R (R Z5420 u22 22) u23 23) u87 87),Z1578,Z1578⟩,⟨(R u45 Z2332 45),Z6122,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3087,(R Z7348 u16 16),Z3087,Z3087⟩⟩,⟨⟨Z813,Z4546,Z813,Z813⟩,⟨(R u107 Z1815 107),(R (R Z5540 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),(R Z6582 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3395,Z7526,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,(R (R (R Z7775 u64 64) u94 94) u128 128),(R u65 Z29 65)⟩,⟨Z1201,(R (R Z5233 u23 23) u87 87),Z1201,Z1201⟩,⟨Z2015,Z5715,Z2015,Z2015⟩,⟨Z2774,(R (R Z6868 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z232 65),Z3863,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1409,(R Z5354 u84 84),Z1409,Z1409⟩,⟨(R u107 Z2233 107),Z5820,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2957,(R (R Z7172 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4357 u22 22),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1630,(R Z5451 u22 22),Z1630,Z1630⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6226,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3139 109),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u90 Z926 90),Z4578,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1864,(R (R Z5559 u23 23) u87 87),Z1864,Z1864⟩,⟨(R u113 Z2603 113),(R Z6666 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3463,(R Z7600 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R (R Z7829 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R Z1278 u26 26),Z5263,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2078,Z5738,Z2078,Z2078⟩,⟨(R (R Z2811 u23 23) u63 63),(R Z6965 u40 40),(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩⟩,⟨⟨(R u8 Z305 8),Z4206,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u90 Z1443 90),(R Z5371 u84 84),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z5854,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u90 Z2987 90),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4412 u23 23) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5481 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2499 49),Z6386,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7406,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z992,Z4644,Z992,Z992⟩,⟨Z1885,(R (R Z5578 u23 23) u87 87),Z1885,Z1885⟩,⟨Z2651,(R Z6742 u40 40),Z2651,Z2651⟩,⟨Z3515,(R (R (R Z7659 u64 64) u94 94) u128 128),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1349 90),Z5283,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5761,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7036 u64 64) u128 128),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R Z4260 u23 23) u84 84) u87 87),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1509,(R Z5392 u84 84),Z1509,Z1509⟩,⟨(R u45 Z2311 45),Z6014,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7324 u16 16),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z724,Z4504,Z724,Z724⟩,⟨Z1771,(R (R Z5523 u23 23) u87 87),Z1771,Z1771⟩,⟨(R u113 Z2521 113),Z6514,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3323,(R (R Z7482 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z1008,Z4716,Z1008,Z1008⟩,⟨Z1939,Z5665,Z1939,Z1939⟩,⟨(R Z2680 u84 84),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3589,(R (R Z7696 u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,Z7750,(R u1 Z12 1)⟩,⟨Z1127,(R Z5218 u22 22),Z1127,Z1127⟩,⟨Z1984,Z5695,Z1984,Z1984⟩,⟨Z2745,(R (R Z6838 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3831,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1391,(R (R (R Z5329 u23 23) u84 84) u87 87),Z1391,Z1391⟩,⟨(R u43 Z2216 43),Z5793,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2892 u128 128),Z7135,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4321 u22 22),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1601,(R (R (R Z5424 u22 22) u23 23) u87 87),Z1601,Z1601⟩,⟨(R u109 Z2356 109),Z6142,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3099 u128 128),(R Z7355 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4555,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1828 107),(R (R Z5545 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),(R (R (R Z6597 u64 64) u94 94) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3413,(R (R (R Z7538 u64 64) u94 94) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,(R (R (R Z7793 u64 64) u94 94) u128 128),(R u65 Z34 65)⟩,⟨(R u8 Z1221 8),Z5250,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2021 u40 40),Z5722,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2778,(R (R Z6880 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z244,Z3873,Z244,Z244⟩,⟨Z1413,(R Z5358 u84 84),Z1413,Z1413⟩,⟨(R u107 Z2240 107),Z5828,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2968 u26 26),(R Z7184 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4374 u23 23) u87 87),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5457 u22 22),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6258 u16 16) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R (R (R (R Z7387 u16 16) u40 40) u64 64) u128 128),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R Z958 u23 23),Z4598,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1873,(R (R Z5563 u23 23) u87 87),Z1873,Z1873⟩,⟨(R u113 Z2614 113),Z6674,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3488,Z7608,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R Z7834 u40 40),(R u65 Z66 65)⟩,⟨(R u90 Z1284 90),Z5268,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2086,Z5743,Z2086,Z2086⟩,⟨Z2816,(R (R Z6991 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4214,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1466,(R Z5376 u84 84),Z1466,Z1466⟩,⟨(R u107 Z2273 107),Z5863,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2991 90),(R Z7310 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u78 Z699 78),Z4472,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5489 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3210 u94 94) u128 128),(R (R Z7422 u64 64) u128 128),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨Z996,Z4676,Z996,Z996⟩,⟨Z1889,(R (R Z5584 u23 23) u87 87),Z1889,Z1889⟩,⟨Z2659,(R (R Z6763 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3522,(R Z7673 u40 40),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5289,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5766,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7057 u16 16),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4270 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1515 u94 94),(R Z5398 u84 84),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2316 109),Z6046,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3045 107),(R Z7332 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z749 u16 16),Z4517,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1777,(R (R Z5527 u23 23) u87 87),Z1777,Z1777⟩,⟨(R u49 Z2525 49),(R Z6534 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3327,(R Z7492 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z1042,(R Z5197 u84 84),Z1042,Z1042⟩,⟨Z1962,Z5669,Z1962,Z1962⟩,⟨(R u49 Z2694 49),(R (R Z6792 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3602,(R (R Z7711 u64 64) u128 128),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3653,(R (R (R Z7758 u40 40) u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1134,(R (R Z5224 u23 23) u87 87),Z1134,Z1134⟩,⟨Z1989,Z5700,Z1989,Z1989⟩,⟨(R Z2759 u22 22),(R (R Z6850 u40 40) u94 94),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u1 Z195 1),Z3845,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1395,(R (R (R Z5333 u23 23) u84 84) u87 87),Z1395,Z1395⟩,⟨(R u43 Z2223 43),Z5803,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2930 113),(R Z7152 u40 40),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4328 u22 22),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u127 Z1608 127),(R (R (R Z5428 u22 22) u23 23) u87 87),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u109 Z2360 109),Z6178,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3103 u128 128),(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4562,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1841,(R (R Z5549 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u49 Z2577 49),(R (R Z6626 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3432,(R (R (R Z7556 u40 40) u64 64) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R (R (R Z7807 u40 40) u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),Z5254,(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z2038,Z5727,Z2038,Z2038⟩,⟨Z2783,(R Z6895 u40 40),Z2783,Z2783⟩⟩,⟨⟨(R u78 Z282 78),Z3877,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u12 Z1421 12),(R Z5363 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u43 Z2244 43),Z5833,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u90 Z2976 90),(R (R Z7286 u64 64) u128 128),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4384 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1659,(R Z5461 u22 22),Z1659,Z1659⟩,⟨(R (R Z2482 u111 111) u128 128),(R (R Z6346 u64 64) u128 128),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨Z3176,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨Z982,Z4612,Z982,Z982⟩,⟨Z1877,(R (R Z5568 u23 23) u87 87),Z1877,Z1877⟩,⟨Z2628,(R (R Z6698 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3495,(R (R Z7626 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R (R (R Z7841 u40 40) u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u90 Z1335 90),Z5272,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2096,Z5748,Z2096,Z2096⟩,⟨(R u127 Z2827 127),(R (R Z7000 u64 64) u128 128),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4232,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1472,(R Z5380 u84 84),Z1472,Z1472⟩,⟨(R u45 Z2299 45),Z5954,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3002 43),(R Z7315 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u78 Z712 78),Z4480,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1746,(R Z5496 u22 22),Z1746,Z1746⟩,⟨(R u113 Z2512 113),Z6466,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R u127 (R Z3258 u111 111) 127) u128 128),(R Z7435 u94 94),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩,⟨⟨Z1000,Z4694,Z1000,Z1000⟩,⟨(R u45 Z1899 45),Z5656,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2666,(R Z6768 u16 16),Z2666,Z2666⟩,⟨Z3553,(R (R Z7681 u64 64) u128 128),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3814,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1362,Z5296,Z1362,Z1362⟩,⟨Z2177,Z5771,Z2177,Z2177⟩,⟨Z2872,(R Z7066 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u12 Z474 12),(R Z4278 u84 84),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1523,(R Z5405 u84 84),Z1523,Z1523⟩,⟨(R u109 Z2324 109),(R Z6066 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3067,(R Z7338 u16 16),Z3067,Z3067⟩⟩,⟨⟨Z758,Z4524,Z758,Z758⟩,⟨Z1781,(R (R Z5532 u23 23) u87 87),Z1781,Z1781⟩,⟨(R u49 Z2529 49),Z6553,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3339,(R (R Z7500 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R Z1067 u22 22),(R Z5202 u84 84),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R Z1967 u40 40),Z5676,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2713 113),Z6801,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3613,(R (R Z7729 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3660,(R (R Z7767 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z1143 u94 94),(R (R Z5229 u23 23) u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1993,Z5710,Z1993,Z1993⟩,⟨Z2770,(R (R Z6862 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z225 65),Z3859,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1401,(R (R (R Z5337 u23 23) u84 84) u87 87),Z1401,Z1401⟩,⟨(R u107 Z2228 107),Z5809,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2946,(R (R (R Z7162 u40 40) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z568 12),(R Z4351 u22 22),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u127 Z1617 127),(R Z5447 u22 22),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6198 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u45 Z3113 45),(R (R Z7365 u16 16) u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4573,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R Z1859 u40 40),(R (R Z5554 u23 23) u87 87),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u49 Z2588 49),Z6646,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3437,Z7584,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R (R Z7817 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1266,Z5259,Z1266,Z1266⟩,⟨(R Z2047 u111 111),Z5732,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2790,(R Z6927 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R u78 Z293 78),(R Z4192 u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1431,(R Z5367 u84 84),Z1431,Z1431⟩,⟨(R u43 Z2248 43),Z5844,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2983,(R Z7295 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4400 u23 23) u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1674 u94 94) u128 128),(R Z5475 u22 22),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R (R Z2486 u111 111) u128 128),(R Z6366 u94 94),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,⟨(R Z3182 u64 64),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z986 u84 84),Z4632,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1881,(R (R Z5573 u23 23) u87 87),Z1881,Z1881⟩,⟨Z2646,(R (R Z6730 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3501,(R Z7646 u40 40),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,Z7849,(R u1 Z91 1)⟩,⟨(R u90 Z1342 90),Z5279,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2100 u72 72),Z5755,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2841,(R (R Z7015 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z365 8),Z4244,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1490,(R Z5385 u84 84),Z1490,Z1490⟩,⟨(R u45 Z2306 45),Z5986,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3028 107),(R Z7320 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4494,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1756,(R Z5501 u22 22),Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z6494,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R (R Z7460 u64 64) u94 94) u128 128),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z1004,Z4702,Z1004,Z1004⟩,⟨(R u109 Z1924 109),Z5660,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2676 u84 84),(R (R Z6773 u16 16) u40 40),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3560,(R (R Z7687 u64 64) u128 128),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3823,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1377,Z5303,Z1377,Z1377⟩,⟨Z2202,Z5776,Z2202,Z2202⟩,⟨Z2879,(R Z7112 u40 40),Z2879,Z2879⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4296 u84 84),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5412 u84 84),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6086,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3076,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R Z774 u111 111),Z4534,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u43 Z1792 43),(R (R Z5536 u23 23) u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2549 113),(R (R Z6566 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3380,Z7517,Z3380,Z3380⟩⟩,⟨⟨(R Z1089 u87 87),(R Z5206 u84 84),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1973,Z5683,Z1973,Z1973⟩,⟨(R u113 Z2720 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3617,(R Z7734 u94 94),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,Z7741,(R u1 Z4 1)⟩,⟨Z1122,(R Z5214 u22 22),Z1122,Z1122⟩,⟨Z1981,Z5691,Z1981,Z1981⟩,⟨Z2736,Z6824,Z2736,Z2736⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3828,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1385,Z5310,Z1385,Z1385⟩,⟨(R u43 Z2212 43),Z5783,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2889,(R Z7128 u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R (R Z4313 u22 22) u23 23) u87 87),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1584,(R (R (R Z5421 u22 22) u23 23) u87 87),Z1584,Z1584⟩,⟨(R u45 Z2334 45),Z6126,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3093,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u78 Z819 78),Z4548,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u107 Z1818 107),(R (R Z5542 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),(R Z6586 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3397,(R (R Z7530 u64 64) u128 128),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,(R (R (R Z7781 u64 64) u94 94) u128 128),(R u65 Z30 65)⟩,⟨(R u8 Z1218 8),Z5247,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2017 u40 40),Z5717,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2775,(R Z6869 u40 40),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z233 65),Z3864,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1410,(R Z5355 u84 84),Z1410,Z1410⟩,⟨(R u107 Z2234 107),Z5821,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2958,(R Z7174 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4358 u22 22),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1636,(R Z5452 u22 22),Z1636,Z1636⟩,⟨Z2435,(R (R Z6230 u64 64) u128 128),Z2435,Z2435⟩,⟨(R u109 Z3141 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u90 Z927 90),Z4581,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1866,(R (R Z5560 u23 23) u87 87),Z1866,Z1866⟩,⟨(R u113 Z2604 113),(R Z6667 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3464,(R Z7601 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R (R Z7831 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R Z1279 u26 26),Z5264,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2080,Z5739,Z2080,Z2080⟩,⟨(R (R Z2812 u23 23) u63 63),(R Z6976 u40 40),(R (R Z2812 u23 23) u63 63),(R (R Z2812 u23 23) u63 63)⟩⟩,⟨⟨(R u8 Z309 8),Z4208,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1446,(R Z5373 u84 84),Z1446,Z1446⟩,⟨(R u107 Z2269 107),Z5857,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2988 90),(R Z7307 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4414 u23 23) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5483 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2505 49),Z6394,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z7410 u64 64) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z993,Z4658,Z993,Z993⟩,⟨Z1886,(R (R Z5579 u23 23) u87 87),Z1886,Z1886⟩,⟨Z2652,Z6743,Z2652,Z2652⟩,⟨Z3517,Z7662,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1353 90),Z5285,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5763,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2863 u40 40),(R Z7053 u16 16),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z4265 u84 84),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1510,(R Z5393 u84 84),Z1510,Z1510⟩,⟨(R u45 Z2312 45),Z6022,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3041 107),(R Z7327 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z746 u16 16),Z4508,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1772,(R (R Z5524 u23 23) u87 87),Z1772,Z1772⟩,⟨Z2522,Z6518,Z2522,Z2522⟩,⟨Z3324,(R (R Z7485 u64 64) u128 128),Z3324,Z3324⟩⟩,⟨⟨Z1009,Z4724,Z1009,Z1009⟩,⟨Z1943,Z5666,Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z6779,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3598,(R Z7701 u94 94),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R (R Z7753 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1128,(R Z5219 u22 22),Z1128,Z1128⟩,⟨Z1985,Z5696,Z1985,Z1985⟩,⟨Z2748,(R Z6842 u40 40),Z2748,Z2748⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3832,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1392,(R (R (R Z5330 u23 23) u84 84) u87 87),Z1392,Z1392⟩,⟨(R u43 Z2217 43),Z5794,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u49 Z2902 49),(R (R Z7136 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4322 u22 22),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u127 Z1602 127),(R (R (R Z5425 u22 22) u23 23) u87 87),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 Z2357 109),Z6150,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3100 u128 128),(R Z7357 u16 16),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4556,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1833,(R (R Z5546 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R (R (R Z6598 u64 64) u94 94) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3417,Z7541,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3684,(R (R (R Z7795 u64 64) u94 94) u128 128),Z35⟩,⟨(R (R Z1223 u22 22) u23 23),Z5251,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2025,Z5723,Z2025,Z2025⟩,⟨Z2779,(R (R Z6882 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨Z1418,(R Z5359 u84 84),Z1418,Z1418⟩,⟨(R (R u107 Z2241 107) u111 111),Z5829,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R Z2971 u26 26),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z618,(R (R Z4376 u23 23) u87 87),Z618,Z618⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5458 u22 22),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6278 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u109 Z3150 109),(R Z7388 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z959 u23 23),Z4600,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1874,(R (R Z5564 u23 23) u87 87),Z1874,Z1874⟩,⟨(R u113 Z2616 113),Z6682,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3489,(R (R Z7611 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R (R (R Z7836 u40 40) u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u90 Z1286 90),Z5269,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2087,Z5744,Z2087,Z2087⟩,⟨(R u127 Z2818 127),(R Z6992 u94 94),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R Z348 u72 72),Z4220,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1467,(R Z5377 u84 84),Z1467,Z1467⟩,⟨(R u107 Z2274 107),Z5864,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2992 90),(R (R Z7311 u16 16) u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u78 Z702 78),Z4474,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5491 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),Z6450,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u127 Z3250 127),Z7426,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z997,Z4680,Z997,Z997⟩,⟨Z1890,Z5653,Z1890,Z1890⟩,⟨Z2660,(R Z6764 u16 16),Z2660,Z2660⟩,⟨Z3524,(R Z7674 u40 40),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5290,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2155,Z5768,Z2155,Z2155⟩,⟨Z2867,(R Z7058 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z455,(R Z4272 u84 84),Z455,Z455⟩,⟨(R Z1516 u94 94),(R Z5401 u84 84),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2317 109),Z6054,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3052,(R Z7333 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z750,Z4518,Z750,Z750⟩,⟨Z1778,(R (R Z5528 u23 23) u87 87),Z1778,Z1778⟩,⟨(R u49 Z2526 49),Z6542,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3328,Z7493,Z3328,Z3328⟩⟩,⟨⟨(R (R Z1063 u22 22) u23 23),(R Z5198 u84 84),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R Z1964 u40 40),Z5670,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u49 Z2700 49),Z6794,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3606,(R (R Z7717 u64 64) u128 128),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,Z7759,(R u65 Z22 65)⟩,⟨Z1137,(R (R Z5225 u23 23) u87 87),Z1137,Z1137⟩,⟨Z1990,Z5703,Z1990,Z1990⟩,⟨Z2762,(R Z6854 u94 94),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z200 1),Z3848,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1397,(R (R (R Z5334 u23 23) u84 84) u87 87),Z1397,Z1397⟩,⟨(R u43 Z2224 43),Z5805,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2934 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4338 u22 22),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1610,(R (R (R Z5429 u22 22) u23 23) u87 87),Z1610,Z1610⟩,⟨(R u109 Z2361 109),Z6186,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3104 u128 128),(R (R Z7362 u16 16) u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4564,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1847,(R (R Z5551 u23 23) u87 87),Z1847,Z1847⟩,⟨(R u49 Z2578 49),(R Z6630 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3433,(R (R Z7560 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R (R Z7811 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5255,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R Z2043 u111 111),Z5728,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2784,(R (R Z6900 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨Z283,Z3878,Z283,Z283⟩,⟨Z1422,(R Z5364 u84 84),Z1422,Z1422⟩,⟨(R u43 Z2245 43),Z5835,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2978,(R (R Z7289 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u45 Z638 45),(R (R Z4388 u23 23) u87 87),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1668,(R Z5462 u22 22),Z1668,Z1668⟩,⟨(R Z2483 u111 111),Z6354,(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨(R Z3179 u64 64),(R Z7392 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z4616,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1878,(R (R Z5569 u23 23) u87 87),Z1878,Z1878⟩,⟨Z2633,(R (R Z6706 u64 64) u128 128),Z2633,Z2633⟩,⟨Z3496,(R (R Z7632 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R (R Z7845 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u90 Z1336 90),Z5273,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2097 u72 72),Z5750,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u127 Z2830 127),(R (R Z7003 u40 40) u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u8 Z354 8),Z4234,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1473,(R Z5382 u84 84),Z1473,Z1473⟩,⟨(R u45 Z2300 45),Z5962,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3007 43),(R Z7316 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u78 Z715 78),Z4482,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1748,(R Z5497 u22 22),Z1748,Z1748⟩,⟨(R u113 Z2513 113),Z6478,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R u127 (R Z3260 u111 111) 127) u128 128),Z7436,(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩,⟨⟨Z1001,Z4696,Z1001,Z1001⟩,⟨(R u45 Z1904 45),Z5657,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2668,(R Z6769 u16 16),Z2668,Z2668⟩,⟨Z3555,(R (R Z7684 u64 64) u128 128),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z139,Z3816,Z139,Z139⟩,⟨Z1365,Z5298,Z1365,Z1365⟩,⟨Z2178,Z5772,Z2178,Z2178⟩,⟨Z2873,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4280 u84 84),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5408 u84 84),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2325 109),Z6074,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3073 u64 64),(R Z7339 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z767,Z4526,Z767,Z767⟩,⟨Z1782,(R (R Z5533 u23 23) u87 87),Z1782,Z1782⟩,⟨(R u49 Z2530 49),Z6554,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3372,Z7502,Z3372,Z3372⟩⟩,⟨⟨Z1076,(R Z5203 u84 84),Z1076,Z1076⟩,⟨(R Z1969 u40 40),Z5677,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u113 Z2714 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3614,(R (R Z7731 u64 64) u128 128),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3668,(R (R Z7768 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R Z1145 u94 94),(R (R Z5230 u23 23) u87 87),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1994,Z5711,Z1994,Z1994⟩,⟨Z2771,(R Z6863 u40 40),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z226 65),Z3860,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1404,(R (R (R Z5338 u23 23) u84 84) u87 87),Z1404,Z1404⟩,⟨(R u107 Z2229 107),Z5812,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2947,Z7165,Z2947,Z2947⟩⟩,⟨⟨(R u12 Z573 12),(R Z4352 u22 22),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R Z1619 u87 87),(R Z5448 u22 22),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6210 u40 40),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u45 Z3115 45),(R (R Z7368 u16 16) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4574,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1861,(R (R Z5555 u23 23) u87 87),Z1861,Z1861⟩,⟨(R u49 Z2590 49),(R (R Z6650 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3439,(R (R Z7587 u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R Z7818 u40 40),(R u1 Z43 1)⟩,⟨Z1267,Z5260,Z1267,Z1267⟩,⟨(R Z2048 u111 111),Z5734,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R Z2808 u63 63),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4194 u22 22),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u12 Z1432 12),(R Z5368 u84 84),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z5845,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2984,(R Z7297 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4402 u23 23) u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z5476 u22 22),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2490 49),Z6374,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3184 u64 64),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z988 u87 87),Z4636,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1882,(R (R Z5574 u23 23) u87 87),Z1882,Z1882⟩,⟨Z2647,(R Z6732 u16 16),Z2647,Z2647⟩,⟨Z3506,Z7647,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,(R (R Z7850 u64 64) u128 128),(R u1 Z92 1)⟩,⟨(R u90 Z1343 90),Z5280,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z2101 u72 72),Z5757,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2844,(R (R (R Z7026 u40 40) u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4246,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1503,(R Z5386 u84 84),Z1503,Z1503⟩,⟨(R u45 Z2308 45),Z5990,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z7321 u16 16),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z4496,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1768,(R Z5506 u22 22),Z1768,Z1768⟩,⟨(R u113 Z2517 113),(R Z6498 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3317,Z7463,Z3317,Z3317⟩⟩,⟨⟨Z1005,Z4704,Z1005,Z1005⟩,⟨(R u109 Z1925 109),Z5661,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2677 u84 84),(R Z6774 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3572,(R Z7688 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3824,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1381,Z5304,Z1381,Z1381⟩,⟨Z2203,Z5777,Z2203,Z2203⟩,⟨Z2882,Z7114,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z503 78),(R Z4298 u84 84),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1572,(R Z5413 u84 84),Z1572,Z1572⟩,⟨Z2329,Z6094,Z2329,Z2329⟩,⟨(R Z3077 u64 64),(R Z7343 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z776 u111 111),Z4536,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u43 Z1801 43),(R (R Z5537 u23 23) u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2550 113),(R Z6570 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3392,(R (R Z7521 u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨(R Z1090 u87 87),(R (R (R Z5208 u22 22) u23 23) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1975,Z5684,Z1975,Z1975⟩,⟨(R u113 Z2725 113),Z6818,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3618,(R (R Z7735 u40 40) u94 94),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,Z7746,(R u1 Z5 1)⟩,⟨Z1124,(R Z5216 u22 22),Z1124,Z1124⟩,⟨Z1982,Z5693,Z1982,Z1982⟩,⟨Z2737,(R (R Z6828 u64 64) u128 128),Z2737,Z2737⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3829,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1387,(R (R (R (R Z5313 u22 22) u23 23) u84 84) u87 87),Z1387,Z1387⟩,⟨(R u43 Z2213 43),Z5784,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2890 u128 128),Z7130,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R (R (R Z4314 u22 22) u23 23) u87 87),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R (R Z1594 u23 23) u63 63),(R (R (R Z5422 u22 22) u23 23) u87 87),(R (R Z1594 u23 23) u63 63),(R (R Z1594 u23 23) u63 63)⟩,⟨(R u45 Z2335 45),Z6130,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3094,(R (R Z7353 u16 16) u94 94),Z3094,Z3094⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z4553,(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨(R u107 Z1819 107),(R (R Z5543 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),(R Z6590 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3399,(R Z7531 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,(R (R (R (R Z7786 u40 40) u64 64) u94 94) u128 128),(R u65 Z31 65)⟩,⟨Z1219,Z5248,Z1219,Z1219⟩,⟨(R Z2018 u40 40),Z5719,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2776,(R (R (R Z6873 u40 40) u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z237 65),Z3866,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1411,(R Z5356 u84 84),Z1411,Z1411⟩,⟨(R u107 Z2238 107),Z5823,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2960,(R Z7176 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R u12 Z589 12),(R Z4359 u22 22),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5455 u22 22),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6246 u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R (R Z7383 u16 16) u40 40),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R Z932 u84 84),Z4583,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1867,(R (R Z5561 u23 23) u87 87),Z1867,Z1867⟩,⟨(R u113 Z2605 113),(R (R (R Z6669 u40 40) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3465,(R (R (R Z7604 u64 64) u94 94) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,(R (R Z7832 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R u90 Z1281 90),Z5265,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2081,Z5740,Z2081,Z2081⟩,⟨(R (R Z2813 u23 23) u63 63),(R (R Z6981 u64 64) u128 128),(R (R Z2813 u23 23) u63 63),(R (R Z2813 u23 23) u63 63)⟩⟩,⟨⟨Z341,Z4210,Z341,Z341⟩,⟨(R u90 Z1452 90),(R Z5374 u84 84),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2270 107),Z5858,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2989,(R Z7308 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4416 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5485 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z6398 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7412,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z994,Z4660,Z994,Z994⟩,⟨Z1887,(R (R Z5581 u23 23) u87 87),Z1887,Z1887⟩,⟨Z2653,(R (R Z6747 u64 64) u128 128),Z2653,Z2653⟩,⟨Z3519,(R (R Z7666 u64 64) u128 128),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3795,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5287,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5764,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7055 u16 16),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4266 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1513 u94 94),(R Z5394 u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2314 109),(R (R Z6026 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7330 u16 16),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R Z747 u16 16),Z4514,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1773,(R (R Z5525 u23 23) u87 87),Z1773,Z1773⟩,⟨(R u49 Z2523 49),Z6526,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3325,(R (R Z7487 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z1012,(R (R (R Z5194 u23 23) u84 84) u87 87),Z1012,Z1012⟩,⟨Z1949,Z5667,Z1949,Z1949⟩,⟨(R u49 Z2687 49),Z6781,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3599,(R (R (R Z7704 u64 64) u94 94) u128 128),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R Z7754 u40 40),(R u65 Z19 65)⟩,⟨Z1131,(R Z5220 u22 22),Z1131,Z1131⟩,⟨Z1986,Z5698,Z1986,Z1986⟩,⟨(R Z2756 u22 22),Z6843,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3837,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1393,(R (R (R Z5331 u23 23) u84 84) u87 87),Z1393,Z1393⟩,⟨(R u43 Z2218 43),Z5800,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2916,(R (R (R Z7144 u64 64) u94 94) u128 128),Z2916,Z2916⟩⟩,⟨⟨(R u107 Z551 107),(R Z4324 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1604,(R (R (R Z5426 u22 22) u23 23) u87 87),Z1604,Z1604⟩,⟨(R u109 Z2358 109),Z6162,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3101 u128 128),(R Z7358 u16 16),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4559,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,(R (R Z5547 u23 23) u87 87),Z1837,Z1837⟩,⟨Z2575,(R (R (R Z6599 u64 64) u94 94) u128 128),Z2575,Z2575⟩,⟨Z3418,(R (R Z7545 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,(R (R (R Z7796 u64 64) u94 94) u128 128),(R u1 Z36 1)⟩,⟨Z1242,Z5252,Z1242,Z1242⟩,⟨Z2026,Z5725,Z2026,Z2026⟩,⟨Z2780,(R (R Z6883 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3875,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u12 Z1419 12),(R Z5360 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2242,Z5830,Z2242,Z2242⟩,⟨Z2973,(R (R Z7237 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4378 u23 23) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1656,(R Z5459 u22 22),Z1656,Z1656⟩,⟨Z2476,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2476,Z2476⟩,⟨(R u109 Z3151 109),(R Z7389 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z960,Z4604,Z960,Z960⟩,⟨Z1875,(R (R Z5566 u23 23) u87 87),Z1875,Z1875⟩,⟨(R u113 Z2617 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3491,(R (R Z7617 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R Z7837 u40 40),(R u65 Z68 65)⟩,⟨(R u90 Z1287 90),Z5270,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2089,Z5745,Z2089,Z2089⟩,⟨Z2819,(R Z6995 u40 40),Z2819,Z2819⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4222,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1468,(R Z5378 u84 84),Z1468,Z1468⟩,⟨(R u107 Z2276 107),Z5866,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2993,(R Z7313 u16 16),Z2993,Z2993⟩⟩,⟨⟨(R u78 Z708 78),Z4476,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1731,(R Z5494 u22 22),Z1731,Z1731⟩,⟨(R u113 Z2510 113),Z6454,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u127 Z3252 127),Z7429,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z998,Z4684,Z998,Z998⟩,⟨(R u45 Z1892 45),Z5654,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2662,(R Z6766 u16 16),Z2662,Z2662⟩,⟨Z3525,(R Z7675 u40 40),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5292,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2175,Z5769,Z2175,Z2175⟩,⟨Z2869,(R (R Z7059 u16 16) u94 94),Z2869,Z2869⟩⟩,⟨⟨Z459,(R Z4273 u84 84),Z459,Z459⟩,⟨(R Z1517 u94 94),(R Z5403 u84 84),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2322 109),Z6058,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3054,(R (R Z7334 u16 16) u94 94),Z3054,Z3054⟩⟩,⟨⟨Z755,Z4520,Z755,Z755⟩,⟨Z1779,(R (R Z5529 u23 23) u87 87),Z1779,Z1779⟩,⟨(R u49 Z2527 49),(R Z6546 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3335,Z7494,Z3335,Z3335⟩⟩,⟨⟨(R (R Z1064 u22 22) u23 23),(R Z5199 u84 84),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R Z1965 u40 40),Z5674,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2708 113),Z6795,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3608,(R (R (R Z7722 u40 40) u64 64) u128 128),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,(R (R Z7762 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1140,(R (R Z5226 u23 23) u87 87),Z1140,Z1140⟩,⟨Z1991,Z5705,Z1991,Z1991⟩,⟨Z2764,(R (R (R Z6855 u64 64) u94 94) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z206 1),Z3854,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1398,(R (R (R Z5335 u23 23) u84 84) u87 87),Z1398,Z1398⟩,⟨(R u43 Z2225 43),Z5807,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2937 113),(R Z7158 u40 40),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4349 u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u127 Z1611 127),(R Z5443 u22 22),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6190,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3105,(R (R Z7363 u16 16) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4570,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1853,(R (R Z5552 u23 23) u87 87),Z1853,Z1853⟩,⟨(R u49 Z2579 49),Z6634,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3434,(R (R Z7565 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,(R (R Z7814 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),Z5256,(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨(R Z2044 u111 111),Z5729,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2786,Z6905,Z2786,Z2786⟩⟩,⟨⟨(R u78 Z290 78),Z3879,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u12 Z1423 12),(R Z5365 u84 84),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z5840,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u90 Z2979 90),(R (R Z7292 u64 64) u128 128),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4392 u23 23) u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1672 u94 94),(R Z5473 u22 22),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R (R Z2484 u111 111) u128 128),Z6358,(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,⟨(R Z3180 u64 64),(R Z7393 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z4624,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1879,(R (R Z5570 u23 23) u87 87),Z1879,Z1879⟩,⟨Z2639,(R (R Z6710 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3498,(R (R Z7642 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R (R Z7847 u64 64) u128 128),Z88⟩,⟨(R u90 Z1337 90),Z5274,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2098 u72 72),Z5753,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2836 u87 87),(R (R (R Z7008 u64 64) u94 94) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u8 Z356 8),Z4236,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1477,(R Z5383 u84 84),Z1477,Z1477⟩,⟨(R u45 Z2301 45),Z5974,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3009 43),(R Z7318 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z4484,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1754,(R Z5499 u22 22),Z1754,Z1754⟩,⟨(R u113 Z2514 113),Z6486,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (R Z7443 u64 64) u128 128),(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩,⟨⟨Z1002,Z4698,Z1002,Z1002⟩,⟨Z1913,Z5658,Z1913,Z1913⟩,⟨Z2671,(R (R Z6770 u16 16) u94 94),Z2671,Z2671⟩,⟨Z3557,Z7685,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,⟨Z1371,Z5299,Z1371,Z1371⟩,⟨Z2195,Z5774,Z2195,Z2195⟩,⟨Z2876,(R (R Z7081 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4284 u84 84),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5409 u84 84),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u109 Z2326 109),(R Z6078 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3074 u64 64),(R Z7340 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z772 u111 111),Z4529,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1784,(R (R Z5534 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u49 Z2531 49),Z6558,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3375,Z7507,Z3375,Z3375⟩⟩,⟨⟨Z1077,(R Z5204 u84 84),Z1077,Z1077⟩,⟨Z1970,Z5678,Z1970,Z1970⟩,⟨(R u113 Z2718 113),Z6806,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3615,(R (R Z7732 u64 64) u128 128),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,(R Z7771 u94 94),(R u65 Z27 65)⟩,⟨(R Z1146 u94 94),(R (R Z5231 u23 23) u87 87),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1995,Z5713,Z1995,Z1995⟩,⟨Z2772,Z6864,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1407,(R Z5352 u84 84),Z1407,Z1407⟩,⟨(R u107 Z2230 107),Z5814,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2949,(R (R Z7166 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u12 Z579 12),(R Z4354 u22 22),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1625,(R Z5449 u22 22),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6214,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u127 (R u109 Z3134 109) 127),(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨(R Z906 u22 22),Z4575,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1862 u40 40),(R (R Z5556 u23 23) u87 87),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u49 Z2591 49),(R Z6658 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3460,Z7593,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R (R (R Z7822 u40 40) u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R Z1275 u26 26),Z5261,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2076,Z5735,Z2076,Z2076⟩,⟨(R (R Z2809 u23 23) u63 63),(R (R Z6945 u64 64) u128 128),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨Z300,(R Z4196 u22 22),Z300,Z300⟩,⟨(R u12 Z1433 12),(R Z5369 u84 84),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u43 Z2250 43),Z5847,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2985 90),(R (R Z7298 u16 16) u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4404 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1677 u94 94) u128 128),(R Z5477 u22 22),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u49 Z2491 49),(R Z6378 u40 40),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3189,Z7398,Z3189,Z3189⟩⟩,⟨⟨Z990,Z4640,Z990,Z990⟩,⟨Z1883,(R (R Z5575 u23 23) u87 87),Z1883,Z1883⟩,⟨Z2648,Z6733,Z2648,Z2648⟩,⟨Z3510,(R (R Z7651 u64 64) u128 128),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R (R Z7851 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R u90 Z1347 90),Z5281,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5758,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,(R (R Z7030 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z4248,(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨Z1506,(R Z5387 u84 84),Z1506,Z1506⟩,⟨(R u45 Z2309 45),(R Z5994 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3033 107),(R Z7322 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4498,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1769,(R (R Z5521 u23 23) u87 87),Z1769,Z1769⟩,⟨(R u113 Z2518 113),Z6506,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3321,(R (R Z7467 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z1006,Z4710,Z1006,Z1006⟩,⟨(R u109 Z1930 109),Z5663,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2678 u84 84),(R Z6775 u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3575,Z7689,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3825,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1382,Z5305,Z1382,Z1382⟩,⟨Z2204,Z5779,Z2204,Z2204⟩,⟨Z2885,(R (R Z7117 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4300 u84 84),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1573,(R Z5415 u84 84),Z1573,Z1573⟩,⟨(R u45 Z2330 45),(R (R Z6098 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3078 u64 64),(R (R Z7344 u16 16) u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z806 78),Z4540,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u43 Z1802 43),(R (R Z5538 u23 23) u87 87),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2551 113),(R Z6574 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3393,(R Z7522 u94 94),Z3393,Z3393⟩⟩,⟨⟨(R Z1091 u87 87),(R Z5210 u22 22),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1976,Z5685,Z1976,Z1976⟩,⟨(R u113 Z2726 113),Z6819,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3619,(R Z7737 u94 94),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R (R Z7747 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1125,(R Z5217 u22 22),Z1125,Z1125⟩,⟨Z1983,Z5694,Z1983,Z1983⟩,⟨Z2742,Z6834,Z2742,Z2742⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3830,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1388,(R (R (R Z5328 u23 23) u84 84) u87 87),Z1388,Z1388⟩,⟨(R u43 Z2214 43),Z5786,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2891 u128 128),(R Z7131 u40 40),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R (R (R Z4316 u22 22) u23 23) u87 87),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1599,(R (R (R Z5423 u22 22) u23 23) u87 87),Z1599,Z1599⟩,⟨(R u45 Z2337 45),(R Z6134 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3098,(R Z7354 u16 16),Z3098,Z3098⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4554,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1827 107),(R (R Z5544 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),(R Z6594 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3412,(R Z7534 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,(R (R (R Z7790 u64 64) u94 94) u128 128),(R u65 Z32 65)⟩,⟨(R u8 Z1220 8),Z5249,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2020 u40 40),Z5721,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2777,(R (R Z6877 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1412,(R Z5357 u84 84),Z1412,Z1412⟩,⟨(R u107 Z2239 107),Z5826,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2963,(R Z7183 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4360 u22 22),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5456 u22 22),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6254 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R (R Z7384 u16 16) u40 40),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R Z957 u23 23),Z4592,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1870,(R (R Z5562 u23 23) u87 87),Z1870,Z1870⟩,⟨(R u113 Z2612 113),(R (R (R Z6670 u40 40) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3467,Z7607,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R Z7833 u40 40),(R u65 Z65 65)⟩,⟨(R u90 Z1283 90),Z5266,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2083,Z5741,Z2083,Z2083⟩,⟨(R u127 Z2815 127),Z6982,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z344,Z4212,Z344,Z344⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5375 u84 84),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u107 Z2271 107),Z5860,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2990 90),(R Z7309 u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u78 Z698 78),Z4470,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5486 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6426 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3209 u94 94),(R Z7414 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z995,Z4666,Z995,Z995⟩,⟨Z1888,(R (R Z5582 u23 23) u87 87),Z1888,Z1888⟩,⟨Z2654,(R Z6755 u94 94),Z2654,Z2654⟩,⟨Z3521,(R (R Z7672 u64 64) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5288,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5765,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7056 u16 16),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4268 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1514 u94 94),(R Z5395 u84 84),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2315 109),Z6034,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R Z748 u16 16),Z4516,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1774,(R (R Z5526 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u49 Z2524 49),(R (R Z6530 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R (R Z7488 u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨Z1015,(R Z5196 u84 84),Z1015,Z1015⟩,⟨Z1950,Z5668,Z1950,Z1950⟩,⟨(R u49 Z2688 49),Z6788,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3601,Z7708,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3652,(R Z7755 u40 40),(R u65 Z20 65)⟩,⟨Z1133,(R (R Z5223 u23 23) u87 87),Z1133,Z1133⟩,⟨Z1988,Z5699,Z1988,Z1988⟩,⟨(R Z2757 u22 22),(R (R Z6847 u64 64) u128 128),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z194,Z3842,Z194,Z194⟩,⟨Z1394,(R (R (R Z5332 u23 23) u84 84) u87 87),Z1394,Z1394⟩,⟨(R u43 Z2222 43),Z5802,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2928 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4326 u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u127 Z1605 127),(R (R (R Z5427 u22 22) u23 23) u87 87),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6166 u64 64) u128 128),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3102,(R Z7360 u16 16),Z3102,Z3102⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4561,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1840,(R (R Z5548 u23 23) u87 87),Z1840,Z1840⟩,⟨(R u49 Z2576 49),(R Z6606 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3420,Z7547,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,Z7798,(R u1 Z37 1)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),Z5253,(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨Z2032,Z5726,Z2032,Z2032⟩,⟨Z2781,(R Z6885 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R u78 Z281 78),Z3876,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1420,(R Z5361 u84 84),Z1420,Z1420⟩,⟨(R u43 Z2243 43),Z5832,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2975,(R (R (R Z7264 u64 64) u94 94) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4380 u23 23) u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1657,(R Z5460 u22 22),Z1657,Z1657⟩,⟨Z2479,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2479,Z2479⟩,⟨Z3158,(R Z7390 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R Z962 u23 23),Z4608,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1876,(R (R Z5567 u23 23) u87 87),Z1876,Z1876⟩,⟨Z2626,Z6694,Z2626,Z2626⟩,⟨Z3493,(R (R (R Z7622 u40 40) u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,(R (R (R Z7839 u40 40) u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1306,Z5271,Z1306,Z1306⟩,⟨Z2092,Z5747,Z2092,Z2092⟩,⟨(R u127 Z2821 127),Z6997,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4224,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1471,(R Z5379 u84 84),Z1471,Z1471⟩,⟨(R Z2294 u76 76),Z5869,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2999,(R (R Z7314 u16 16) u40 40),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z710 78),Z4478,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1742,(R Z5495 u22 22),Z1742,Z1742⟩,⟨(R u113 Z2511 113),(R Z6458 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u127 Z3255 127),(R (R Z7433 u64 64) u128 128),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z999,Z4688,Z999,Z999⟩,⟨(R u45 Z1898 45),Z5655,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2665,(R Z6767 u16 16),Z2665,Z2665⟩,⟨Z3546,(R (R (R Z7677 u40 40) u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1360,Z5295,Z1360,Z1360⟩,⟨Z2176,Z5770,Z2176,Z2176⟩,⟨Z2870,(R Z7060 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u12 Z463 12),(R Z4274 u84 84),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1518,(R Z5404 u84 84),Z1518,Z1518⟩,⟨(R u109 Z2323 109),Z6062,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3061,(R Z7336 u16 16),Z3061,Z3061⟩⟩,⟨⟨Z756,Z4522,Z756,Z756⟩,⟨Z1780,(R (R Z5530 u23 23) u87 87),Z1780,Z1780⟩,⟨(R u49 Z2528 49),Z6550,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3337,Z7496,Z3337,Z3337⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z5200 u84 84),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R Z1966 u40 40),Z5675,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u113 Z2712 113),Z6796,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3609,(R (R Z7726 u64 64) u128 128),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3658,(R (R Z7765 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z1142 u94 94),(R (R Z5227 u23 23) u87 87),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1992,Z5708,Z1992,Z1992⟩,⟨Z2769,Z6861,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z221 65),Z3858,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1399,(R (R (R Z5336 u23 23) u84 84) u87 87),Z1399,Z1399⟩,⟨(R u107 Z2226 107),Z5808,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,(R Z7159 u40 40),Z2942,Z2942⟩⟩,⟨⟨(R Z559 u76 76),(R Z4350 u22 22),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u127 Z1614 127),(R Z5446 u22 22),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u109 Z2363 109),Z6194,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 Z3111 45),(R (R (R Z7364 u16 16) u40 40) u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z883,Z4572,Z883,Z883⟩,⟨(R Z1858 u40 40),(R (R Z5553 u23 23) u87 87),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u49 Z2587 49),Z6638,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3436,(R (R Z7577 u64 64) u128 128),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R (R Z7816 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1254,Z5258,Z1254,Z1254⟩,⟨(R Z2046 u111 111),Z5730,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2787,(R Z6920 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z291 78),Z3881,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u12 Z1430 12),(R Z5366 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u43 Z2247 43),Z5841,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2982 90),(R Z7293 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4396 u23 23) u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1673 u94 94) u128 128),(R Z5474 u22 22),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R (R Z2485 u111 111) u128 128),Z6362,(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,⟨(R Z3181 u64 64),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z4628,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1880,(R (R Z5572 u23 23) u87 87),Z1880,Z1880⟩,⟨Z2645,(R Z6715 u16 16),Z2645,Z2645⟩,⟨Z3500,(R Z7643 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R (R Z7848 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u90 Z1341 90),Z5275,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2099 u72 72),Z5754,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2840,(R Z7010 u40 40),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z359 8),Z4240,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1489,(R Z5384 u84 84),Z1489,Z1489⟩,⟨(R u45 Z2303 45),Z5982,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u43 Z3019 43),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u78 Z719 78),Z4492,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1755,(R Z5500 u22 22),Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R (R Z6490 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R Z7452 u64 64) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩,⟨⟨Z1003,Z4700,Z1003,Z1003⟩,⟨(R u109 Z1918 109),Z5659,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2675,(R Z6772 u16 16),Z2675,Z2675⟩,⟨Z3559,(R (R Z7686 u64 64) u128 128),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3818,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1374,Z5301,Z1374,Z1374⟩,⟨Z2201,Z5775,Z2201,Z2201⟩,⟨Z2878,(R Z7101 u40 40),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z492 78),(R Z4292 u84 84),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z5410 u84 84),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2327 109),Z6082,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3075 u64 64),(R Z7341 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z773 u111 111),Z4532,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u43 Z1789 43),(R (R Z5535 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),Z6562,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3378,(R (R Z7511 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z1078,(R Z5205 u84 84),Z1078,Z1078⟩,⟨Z1972,Z5682,Z1972,Z1972⟩,⟨(R u113 Z2719 113),Z6816,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3616,(R Z7733 u94 94),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3674,(R Z7772 u94 94),(R u65 Z28 65)⟩,⟨(R Z1147 u94 94),(R (R Z5232 u23 23) u87 87),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1996,Z5714,Z1996,Z1996⟩,⟨Z2773,Z6867,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z231 65),Z3862,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1408,(R Z5353 u84 84),Z1408,Z1408⟩,⟨(R u107 Z2232 107),Z5818,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2952,(R (R Z7169 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4356 u22 22),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1627,(R Z5450 u22 22),Z1627,Z1627⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6218,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3137 109),(R Z7375 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4576,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R Z1863 u40 40),(R (R Z5557 u23 23) u87 87),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2602 113),(R Z6659 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3462,(R (R Z7596 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R (R Z7826 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R Z1276 u26 26),Z5262,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2077,Z5736,Z2077,Z2077⟩,⟨(R Z2810 u23 23),(R (R Z6958 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4200 u23 23) u87 87),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 Z1440 90),(R Z5370 u84 84),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z5853,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2986,(R Z7302 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4408 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1678,(R Z5479 u22 22),Z1678,Z1678⟩,⟨(R u49 Z2495 49),Z6382,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3205 u128 128),Z7399,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z991,Z4642,Z991,Z991⟩,⟨Z1884,(R (R Z5577 u23 23) u87 87),Z1884,Z1884⟩,⟨Z2649,Z6734,Z2649,Z2649⟩,⟨Z3512,(R (R Z7654 u40 40) u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1348 90),Z5282,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5759,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2853,(R (R Z7033 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R Z4258 u23 23) u84 84) u87 87),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1507,(R Z5388 u84 84),Z1507,Z1507⟩,⟨(R u45 Z2310 45),Z6002,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3035 107),(R (R Z7323 u16 16) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),Z4500,(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨Z1770,(R (R Z5522 u23 23) u87 87),Z1770,Z1770⟩,⟨(R u113 Z2519 113),(R Z6510 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3322,(R (R (R Z7478 u40 40) u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z1007,Z4712,Z1007,Z1007⟩,⟨(R u109 Z1931 109),Z5664,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2679 u84 84),(R Z6777 u16 16),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3578,Z7693,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3826,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1383,Z5307,Z1383,Z1383⟩,⟨Z2205,Z5780,Z2205,Z2205⟩,⟨(R Z2887 u128 128),Z7118,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4304 u84 84),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1575,(R (R (R Z5419 u22 22) u23 23) u87 87),Z1575,Z1575⟩,⟨(R u45 Z2331 45),Z6102,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3082,(R Z7345 u16 16),Z3082,Z3082⟩⟩,⟨⟨(R u78 Z807 78),Z4542,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1807,(R (R Z5539 u23 23) u87 87),Z1807,Z1807⟩,⟨(R u113 Z2552 113),(R (R Z6578 u40 40) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3394,(R Z7525 u40 40),Z3394,Z3394⟩⟩,⟨⟨Z1093,(R Z5211 u22 22),Z1093,Z1093⟩,⟨Z1979,Z5688,Z1979,Z1979⟩,⟨Z2731,(R Z6820 u94 94),Z2731,Z2731⟩,⟨Z3620,(R Z7739 u94 94),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39608 ok39608)
