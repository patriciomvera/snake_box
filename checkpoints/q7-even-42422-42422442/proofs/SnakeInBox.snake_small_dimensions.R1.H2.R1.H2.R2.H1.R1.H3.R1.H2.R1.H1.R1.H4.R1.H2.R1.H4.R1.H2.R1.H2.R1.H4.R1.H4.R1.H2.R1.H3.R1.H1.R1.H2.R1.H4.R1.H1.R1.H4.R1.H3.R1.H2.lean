import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s25489 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087014958) (lf 57349) (lf 57349)) (node (lf 25841409253391) (lf 8855337975369133785142) (lf 25841409253391) (lf 25841409253391)) (node (lf 647241) (lf 8781478919489890746382) (lf 647241) (lf 647241)) (lf 16846315699)) (node (node (lf 2885787659) (lf 1117024659922944112) (lf 2885787659) (lf 2885787659)) (node (lf 105015642841239) (lf 8855392024062220468288) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117012018828214424) (lf 8560118009296671146032) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 16980599027)) (node (node (lf 12282159239) (lf 1116976278525444120) (lf 12282159239) (lf 12282159239)) (node (lf 12953559213) (lf 950360685974847502) (lf 12953559213) (lf 12953559213)) (lf 1892455) (lf 3162411)) (node (node (lf 10847144912192639614982) (lf 1135043457082949752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6912860231) (lf 1153018270757289992) (lf 6912860231) (lf 6912860231)) (lf 130307900154029) (lf 3178869))) (node (node (node (lf 1335435) (lf 102265520914490) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 9150666024534118629430) (lf 1466419) (lf 1466419)) (node (lf 942163) (lf 765703206855852070) (lf 942163) (lf 942163)) (lf 16443662549)) (node (node (lf 918828891447050372) (lf 900803493190025240) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1405189058732695576) (lf 8855365006862502707272) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 6241820749) (lf 1153024870645727282) (lf 6241820749) (lf 6241820749)) (lf 9445872513900345131196)) (node (node (lf 3959644171) (lf 900819992575541302) (lf 3959644171) (lf 3959644171)) (node (lf 4228309039) (lf 950363986388828202) (lf 4228309039) (lf 4228309039)) (lf 1908841) (lf 3350935)) (node (node (lf 11879620745) (lf 1080966172666970158) (lf 11879620745) (lf 11879620745)) (node (lf 110514274869385) (lf 8707502790911056789516) (lf 110514274869385) (lf 110514274869385)) (lf 1957999) (lf 3383707))) (node (node (node (lf 10000375941) (lf 1116999922857476160) (lf 10000375941) (lf 10000375941)) (node (lf 16443187379) (lf 7822338323837052616762) (lf 16443187379) (lf 16443187379)) (node (lf 729111) (lf 140749300826160) (lf 729111) (lf 729111)) (lf 974951)) (node (node (lf 3422724115) (lf 7527109335172172431384) (lf 3422724115) (lf 3422724115)) (node (lf 34638710399027) (lf 954875277631717452) (lf 34638710399027) (lf 34638710399027)) (node (lf 1925349) (lf 1153052362060709992) (lf 1925349) (lf 1925349)) (lf 141304157569216)) (node (node (lf 12751995030) (lf 1135009372222488634) (lf 12751995030) (lf 12751995030)) (node (lf 141300197744801) (lf 140750105501756) (lf 141300197744801) (lf 141300197744801)) (lf 16712016101) (lf 3391829)) (node (node (lf 10994736874783047434250) (lf 1135017065582231598) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8634004080183119200394) (lf 8560081960708442816524) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1974385) (lf 107212585041944))) (node (node (node (lf 11208417415) (lf 1117004870861127756) (lf 11208417415) (lf 11208417415)) (node (lf 846777896962130068) (lf 7527172407557188288576) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 6510288981) (lf 7010555471708161441828) (lf 6510288981) (lf 6510288981)) (lf 141303956283625)) (node (node (lf 14295441557) (lf 7822320290746845429784) (lf 14295441557) (lf 14295441557)) (node (lf 68723839311931) (lf 1080980466318442580) (lf 68723839311931) (lf 68723839311931)) (lf 7047258149) (lf 3293461)) (node (node (lf 160531180961796) (lf 112161729544268) (lf 160531180961796) (lf 160531180961796)) (node (lf 1663171) (lf 6272532570977943535624) (lf 1663171) (lf 1663171)) (lf 16040943819) (lf 3178857)) (node (node (lf 130304007577741) (lf 1135043453861691438) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062970472097415308) (lf 8560027918612425900046) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 141303419363505) (lf 11543511075)))) (node (node (node (node (lf 155659) (lf 136352529055790) (lf 155659) (lf 155659)) (node (lf 61026049777679) (lf 918834385984782390) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510190665) (lf 8707908115977032499214) (lf 6510190665) (lf 6510190665)) (lf 68727329415253)) (node (node (lf 13624254603) (lf 94568200912920) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925142) (lf 1135012667535917120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696388744587329562) (lf 7231979457584931782704) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 16846250171)) (node (node (lf 10330573011789929414664) (lf 9298275989428408090648) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16980091053) (lf 116009886548010) (lf 16980091053) (lf 16980091053)) (lf 7449927719) (lf 3457327)) (node (node (lf 1035927981061849222) (lf 918834384642424878) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512007) (lf 7231979435594699227144) (lf 13490512007) (lf 13490512007)) (lf 139104396091565) (lf 3408249))) (node (node (node (lf 1409359877) (lf 900825489529700416) (lf 1409359877) (lf 1409359877)) (node (lf 11289920815357025861650) (lf 7600923351756606799930) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728659) (lf 792727003643379754) (lf 1728659) (lf 1728659)) (lf 16712114405)) (node (node (lf 13892706439) (lf 83569326538776) (lf 13892706439) (lf 13892706439)) (node (lf 12416639129) (lf 8855392028460266979400) (lf 12416639129) (lf 12416639129)) (node (lf 16980353237) (lf 8560145035292481929272) (lf 16980353237) (lf 16980353237)) (lf 9445872510601273245884)) (node (node (lf 12684894349) (lf 100067101638710) (lf 12684894349) (lf 12684894349)) (node (lf 105565935583414) (lf 1071972721200316458) (lf 105565935583414) (lf 105565935583414)) (lf 13282196226605860044900) (lf 3506497)) (node (node (lf 15637717129) (lf 918839882200645678) (lf 15637717129) (lf 15637717129)) (node (lf 1044953874296258756) (lf 6493992581253686394892) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7449960495) (lf 3506559))) (node (node (node (lf 13221666949) (lf 954873077803057219) (lf 13221666949) (lf 13221666949)) (node (lf 12013838485) (lf 927843784262795322) (lf 12013838485) (lf 12013838485)) (node (lf 1777875) (lf 882806692772347960) (lf 1777875) (lf 1777875)) (lf 16712130743)) (node (node (lf 945853788350218387) (lf 8855274908481676066840) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 67624059232307) (lf 1080976068271931468) (lf 67624059232307) (lf 67624059232307)) (lf 1925351) (lf 3252619)) (node (node (lf 1581217) (lf 954868685662224448) (lf 1581217) (lf 1581217)) (node (lf 141300197695665) (lf 6051162634893771505672) (lf 141300197695665) (lf 141300197695665)) (lf 16712016073) (lf 3318163)) (node (node (lf 1053936882281627786) (lf 1117004865827602478) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5167947789) (lf 1153019370537369612) (lf 5167947789) (lf 5167947789)) (lf 7584211049) (lf 11543273518))) (node (node (node (lf 1677795335) (lf 1080977173353726030) (lf 1677795335) (lf 1677795335)) (node (lf 1098981675520786580) (lf 8855337980866691924032) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 6510288969) (lf 1153025969217847332) (lf 6510288969) (lf 6510288969)) (lf 141303956185273)) (node (node (lf 1745045) (lf 7600977376260437671960) (lf 1745045) (lf 1745045)) (node (lf 12953559227) (lf 9298276022413756923988) (lf 12953559227) (lf 12953559227)) (lf 7852564549) (lf 3490073)) (node (node (lf 1417381) (lf 113261241172046) (lf 1417381) (lf 1417381)) (node (lf 97926681079912863791333380) (lf 8781289765007005958152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9224444023324234301610) (lf 3342697)) (node (node (lf 8707709976289488486564) (lf 837769592691966006) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532717199) (lf 8781397854696597929998) (lf 131405532717199) (lf 131405532717199)) (lf 1153054011731837160) (lf 136350985551907)))) (node (node (node (node (lf 1204357) (lf 927848737836482614) (lf 1204357) (lf 1204357)) (node (lf 62126769446959) (lf 927841585239539766) (lf 62126769446959) (lf 62126769446959)) (node (lf 794701) (lf 1062937482922655764) (lf 794701) (lf 794701)) (lf 68727329300565)) (node (node (lf 909820592747806859) (lf 900814493675225112) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1515577) (lf 7600977402648716738632) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 1153029268558086192) (lf 1728715) (lf 1728715)) (lf 14020088513050675347548)) (node (node (lf 10330573028832560971784) (lf 109962706092078) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356244535) (lf 950352991003951142) (lf 35738356244535) (lf 35738356244535)) (lf 15638257863) (lf 3359031)) (node (node (lf 15637733541) (lf 1080963973643681838) (lf 15637733541) (lf 15637733541)) (node (lf 40136939708425) (lf 1153052355618258952) (lf 40136939708425) (lf 40136939708425)) (lf 130307497500845) (lf 3539321))) (node (node (node (lf 4630618117) (lf 918841539252813888) (lf 4630618117) (lf 4630618117)) (node (lf 12550824083) (lf 9150449853951027707962) (lf 12550824083) (lf 12550824083)) (node (lf 102762089264516544363790356) (lf 1071950180540858410) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16980549845)) (node (node (lf 122893) (lf 7084369463003828371480) (lf 122893) (lf 122893)) (node (lf 12953526425) (lf 1117002666804510792) (lf 12953526425) (lf 12953526425)) (node (lf 2072797) (lf 1153051259596275772) (lf 2072797) (lf 2072797)) (lf 210014640652350)) (node (node (lf 120958896832660) (lf 864793394579767354) (lf 120958896832660) (lf 120958896832660)) (node (lf 35738356228145) (lf 950367285326413872) (lf 35738356228145) (lf 35738356228145)) (lf 132506789404873) (lf 3195205)) (node (node (lf 15637880969) (lf 1080969471201902638) (lf 15637880969) (lf 15637880969)) (node (lf 1044953874296258696) (lf 8781397853597086302220) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 132507192090831) (lf 94568201084952))) (node (node (node (lf 2617319431) (lf 1117002669690388552) (lf 2617319431) (lf 2617319431)) (node (lf 12685090965) (lf 8855392020763685584954) (lf 12685090965) (lf 12685090965)) (node (lf 1728711) (lf 855787294031331388) (lf 1728711) (lf 1728711)) (lf 2039929)) (node (node (lf 1243006692703223812) (lf 7527136356769936703512) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 138001528610995) (lf 9298239989218691383372) (lf 138001528610995) (lf 138001528610995)) (lf 1990891) (lf 3547567)) (node (node (lf 319523) (lf 1135012670757371968) (lf 319523) (lf 319523)) (node (lf 9445602264933595545760) (lf 6936606350433440595976) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8255283307) (lf 3490145)) (node (node (lf 97318390292621) (lf 1080980466318344238) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871693) (lf 1153025967607234572) (lf 130305886871693) (lf 130305886871693)) (lf 62129722695729) (lf 107214598930486))) (node (node (node (lf 13490004103) (lf 1080980469741125716) (lf 13490004103) (lf 13490004103)) (node (lf 34638441930791) (lf 7822338327135587500096) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973286937) (lf 1153052357631524902) (lf 5973286937) (lf 5973286937)) (lf 9445854497302006923448)) (node (node (lf 10268893331) (lf 9150503878454858579992) (lf 10268893331) (lf 10268893331)) (node (lf 1548475) (lf 9298276037806919712880) (lf 1548475) (lf 1548475)) (lf 16443580645) (lf 3227941)) (node (node (lf 11611185285) (lf 1080980470345105492) (lf 11611185285) (lf 11611185285)) (node (lf 125907840344261) (lf 140748226887688) (lf 125907840344261) (lf 125907840344261)) (lf 13429788193594314408036) (lf 3260781)) (node (node (lf 8707709976289488437388) (lf 7527136373262611120182) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130855776895118) (lf 6936768483318561112078) (lf 130855776895118) (lf 130855776895118)) (lf 1153054011731804336) (lf 138550008840227)))) (node (node (node (node (lf 1204359) (lf 900822190994817082) (lf 1204359) (lf 1204359)) (node (lf 16174686381) (lf 9298113876334496874550) (lf 16174686381) (lf 16174686381)) (node (lf 925769) (lf 828752502127525924) (lf 925769) (lf 925769)) (lf 139104933028083)) (node (node (lf 13758472331) (lf 1116987275789402136) (lf 13758472331) (lf 13758472331)) (node (lf 66524816023577) (lf 9150503904843137646664) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810525) (lf 8781713125362212110384) (lf 1810525) (lf 1810525)) (lf 141304224768237)) (node (node (lf 7969822190145161576596) (lf 136350985551918) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4362592311) (lf 950356289807319082) (lf 4362592311) (lf 4362592311)) (lf 16040911015) (lf 3178813)) (node (node (lf 12416508041) (lf 900822184887795758) (lf 12416508041) (lf 12416508041)) (node (lf 57729259970569) (lf 6493893502061884063756) (lf 57729259970569) (lf 57729259970569)) (lf 8855504637150434525356) (lf 3391869))) (node (node (node (lf 9463472261) (lf 105559559266368) (lf 9463472261) (lf 9463472261)) (node (lf 8929061901273685835922) (lf 900822186498523194) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8117540287063797563540) (lf 882802294725836848) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8121147507)) (node (node (lf 3288440841) (lf 8855256894083166552088) (lf 3288440841) (lf 3288440841)) (node (lf 16711622809) (lf 9298276015816687157320) (lf 16711622809) (lf 16711622809)) (node (lf 876647) (lf 1153055657777070142) (lf 876647) (lf 876647)) (lf 141303956250817)) (node (node (lf 12819112087) (lf 954865387127341114) (lf 12819112087) (lf 12819112087)) (node (lf 1441187619047702576) (lf 140751649783858) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15638257865) (lf 3293511)) (node (node (lf 1044936279761125512) (lf 954873077803057198) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15772262603) (lf 1153014972490792972) (lf 15772262603) (lf 15772262603)) (lf 1080995317913796814) (lf 918841536568459288))) (node (node (node (lf 11208302727) (lf 954875282128011340) (lf 11208302727) (lf 11208302727)) (node (lf 16443187349) (lf 1116994970223116346) (lf 16443187349) (lf 16443187349)) (node (lf 1630359) (lf 140750643003460) (lf 1630359) (lf 1630359)) (lf 13872496543862660726840)) (node (node (lf 1220755) (lf 9150449835259330035736) (lf 1220755) (lf 1220755)) (node (lf 1126004373065261234) (lf 1117005965339394126) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 8929278100447367282850) (lf 3178765)) (node (node (lf 1368227) (lf 1080973873275338824) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 1152998479547695112) (lf 565315) (lf 565315)) (lf 16846266603) (lf 3195235)) (node (node (lf 130303739125901) (lf 136347495694382) (lf 130303739125901) (lf 130303739125901)) (node (lf 990904631520952460) (lf 1153052355886694412) (lf 990904631520952460) (lf 990904631520952460)) (lf 141303419363565) (lf 109964250415176))) (node (node (node (lf 13490135177) (lf 131954482479200) (lf 13490135177) (lf 13490135177)) (node (lf 101717107957927) (lf 9298077853035035983936) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368537) (lf 1153025969620500522) (lf 14564368537) (lf 14564368537)) (lf 8389615675)) (node (node (lf 1237139) (lf 8855392002071987912728) (lf 1237139) (lf 1237139)) (node (lf 16980091067) (lf 950352989259120652) (lf 16980091067) (lf 16980091067)) (lf 15906676901) (lf 3162407)) (node (node (lf 56628540203047) (lf 136350985551968) (lf 56628540203047) (lf 56628540203047)) (node (lf 7822338331541218279556) (lf 7010555456314998652936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 132507057873101) (lf 3285391)) (node (node (lf 34637904994343) (lf 9298023804341949300790) (lf 34637904994343) (lf 34637904994343)) (node (lf 6510207053) (lf 8781442890692871716878) (lf 6510207053) (lf 6510207053)) (lf 16577896691) (lf 109964249595950))))) (node (node (node (node (node (lf 90117) (lf 131952334995502) (lf 90117) (lf 90117)) (node (lf 61026049810471) (lf 9150485880549023481910) (lf 61026049810471) (lf 61026049810471)) (node (lf 7584096335) (lf 1153022669206519822) (lf 7584096335) (lf 7584096335)) (lf 9224480056519836713138)) (node (node (lf 2885804043) (lf 1135039058432458864) (lf 2885804043) (lf 2885804043)) (node (lf 135802505322675) (lf 9298113881832055013440) (lf 135802505322675) (lf 135802505322675)) (node (lf 1007709) (lf 8781478938181588418608) (lf 1007709) (lf 1007709)) (lf 16980599019)) (node (node (lf 1253401) (lf 1134990677303361560) (lf 1253401) (lf 1253401)) (node (lf 139101174472877) (lf 950362884998135822) (lf 139101174472877) (lf 139101174472877)) (lf 7449944167) (lf 3195179)) (node (node (lf 12282290311) (lf 837769590141796398) (lf 12282290311) (lf 12282290311)) (node (lf 98531217785703672605851654) (lf 1153019370268934152) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132507057823949) (lf 3309941))) (node (node (node (lf 1597579) (lf 107214866743354) (lf 1597579) (lf 1597579)) (node (lf 11289668611578869858322) (lf 9298239977124063477814) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1745107) (lf 792724804620124198) (lf 1745107) (lf 1745107)) (lf 139104933028069)) (node (node (lf 1171471) (lf 918817891967942680) (lf 1171471) (lf 1171471)) (node (lf 1515703) (lf 9150512912042392404040) (lf 1515703) (lf 1515703)) (node (lf 8389369941) (lf 1153025970157371442) (lf 8389369941) (lf 8389369941)) (lf 9445872513900345000124)) (node (node (lf 10805747853) (lf 918834391085056054) (lf 10805747853) (lf 10805747853)) (node (lf 12953575611) (lf 950367284923760682) (lf 12953575611) (lf 12953575611)) (lf 66527500755017) (lf 3375425)) (node (node (lf 15637815461) (lf 1116994970222805038) (lf 15637815461) (lf 15637815461)) (node (lf 128106595147913) (lf 8781289767206029213708) (lf 128106595147913) (lf 128106595147913)) (lf 7584211023) (lf 3408255))) (node (node (node (lf 11074117765) (lf 918844288233209928) (lf 11074117765) (lf 11074117765)) (node (lf 12685041829) (lf 918836585008037946) (lf 12685041829) (lf 12685041829)) (node (lf 974919) (lf 846774597218435122) (lf 974919) (lf 974919)) (lf 974903)) (node (node (lf 10134659219) (lf 7600896311467144855576) (lf 10134659219) (lf 10134659219)) (node (lf 34638710399019) (lf 8855392030659290234956) (lf 34638710399019) (lf 34638710399019)) (node (lf 1990885) (lf 1153052362329145452) (lf 1990885) (lf 1990885)) (lf 141303889133760)) (node (node (lf 12751995022) (lf 900825490133680192) (lf 12751995022) (lf 12751995022)) (node (lf 141300197728441) (lf 140751649865788) (lf 141300197728441) (lf 141300197728441)) (lf 136905372803273) (lf 3359063)) (node (node (lf 102815948431499) (lf 954875276826345518) (lf 102815948431499) (lf 102815948431499)) (node (lf 1679437) (lf 8707655913298387664908) (lf 1679437) (lf 1679437)) (lf 62129856946281) (lf 1116982327987077144))) (node (node (node (lf 13356032135) (lf 1135019269370642508) (lf 13356032135) (lf 13356032135)) (node (lf 1098981675520901284) (lf 7600959383852160712768) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 5973385289) (lf 1153018272636338212) (lf 5973385289) (lf 5973385289)) (lf 141303956283609)) (node (node (lf 10268876933) (lf 900803494800850968) (lf 10268876933) (lf 10268876933)) (node (lf 173727132655674) (lf 1117009263874277460) (lf 173727132655674) (lf 173727132655674)) (lf 7852630117) (lf 3375385)) (node (node (lf 160535408844834) (lf 1080976072298594380) (lf 160535408844834) (lf 160535408844834)) (node (lf 1613893) (lf 6493893499862860808200) (lf 1613893) (lf 1613893)) (lf 16040943787) (lf 3211625)) (node (node (lf 103915460010125) (lf 7084387493895012302902) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731087) (lf 8781388847497343172622) (lf 7449731087) (lf 7449731087)) (lf 141303419347177) (lf 11544060000)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138549404860462) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943850287122169870) (lf 8855355989767643299894) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7583932489) (lf 8781695092272004923406) (lf 7583932489) (lf 7583932489)) (lf 68727597867109)) (node (node (lf 11476787339) (lf 819749700382408728) (lf 11476787339) (lf 11476787339)) (node (lf 9076626847213796245654) (lf 9150666030031676768320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 8560145030894435418160) (lf 1810643) (lf 1810643)) (lf 1135045111048913082)) (node (node (lf 10330573028832560988180) (lf 100067101294638) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2072765) (lf 950352990869733412) (lf 2072765) (lf 2072765)) (lf 6912794663) (lf 3162419)) (node (node (lf 11879637157) (lf 927841584031383598) (lf 11879637157) (lf 11879637157)) (node (lf 15503843527) (lf 8560145008904202862600) (lf 15503843527) (lf 15503843527)) (lf 132507057627309) (lf 3424633))) (node (node (node (lf 2483101701) (lf 900825483422752832) (lf 2483101701) (lf 2483101701)) (node (lf 12550856883) (lf 7822284280641524072506) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 801734202898137130) (lf 1744981) (lf 1744981)) (lf 16712114389)) (node (node (lf 113259295359110) (lf 1080947480969199640) (lf 113259295359110) (lf 113259295359110)) (node (lf 16711622839) (lf 9150539933640156676168) (lf 16711622839) (lf 16711622839)) (node (lf 1810645) (lf 1153025970828460092) (lf 1810645) (lf 1810645)) (lf 210014909153390)) (node (node (lf 14832377997) (lf 1080963977670688822) (lf 14832377997) (lf 14832377997)) (node (lf 1581121) (lf 1098994318964588586) (lf 1581121) (lf 1581121)) (lf 13282160193960349040712) (lf 3522881)) (node (node (lf 12416589961) (lf 927847081589604398) (lf 12416589961) (lf 12416589961)) (node (lf 972888033719779464) (lf 8781388846397831544844) (lf 972888033719779464) (lf 972888033719779464)) (lf 7449927727) (lf 3539327))) (node (node (node (lf 13221798021) (lf 954873085252239432) (lf 13221798021) (lf 13221798021)) (node (lf 16443138213) (lf 8855364999165921312826) (lf 16443138213) (lf 16443138213)) (node (lf 1777863) (lf 1062950677867495480) (lf 1777863) (lf 1777863)) (lf 16577880247)) (node (node (lf 1220629) (lf 9150422813661565763608) (lf 1220629) (lf 1220629)) (node (lf 34638576115755) (lf 1117004865827766348) (lf 34638576115755) (lf 34638576115755)) (lf 1990887) (lf 3293443)) (node (node (lf 12953329817) (lf 105564659777600) (lf 12953329817) (lf 12953329817)) (node (lf 141300197630113) (lf 6124949611188743929864) (lf 141300197630113) (lf 141300197630113)) (lf 9150666052579048063176) (lf 3375457)) (node (node (lf 8633913990596238000266) (lf 954876376337989678) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7315496973) (lf 1153022669072302092) (lf 7315496973) (lf 7315496973)) (lf 62129856913457) (lf 100067101294627))) (node (node (node (lf 4899151881) (lf 1117005970372755534) (lf 4899151881) (lf 4899151881)) (node (lf 1499191) (lf 9150485886046581620800) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 1153052357497307172) (lf 8120967257) (lf 8120967257)) (lf 9445854497302812360888)) (node (node (lf 14295408773) (lf 7822338305145354944536) (lf 14295408773) (lf 14295408773)) (node (lf 106115557187757) (lf 1117024657037197408) (lf 106115557187757) (lf 106115557187757)) (lf 7852564517) (lf 3522841)) (node (node (lf 15369347237) (lf 1117005968829251662) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115941660810297348) (lf 1152999579059339272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1941613) (lf 3178861)) (node (node (lf 8707655931444491223180) (lf 8855274924974350483510) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405532684431) (lf 8560054940210190172174) (lf 131405532684431) (lf 131405532684431)) (lf 9445818464107210014896) (lf 136350985904248)))) (node (node (node (node (lf 1335429) (lf 100066497658934) (lf 1335429) (lf 1335429)) (node (lf 7583703087) (lf 8855364996966898057270) (lf 7583703087) (lf 7583703087)) (node (lf 925773) (lf 7010555462912068419604) (lf 925773) (lf 925773)) (lf 13724918087124272316500)) (node (node (lf 1155085) (lf 954857689203769368) (lf 1155085) (lf 1155085)) (node (lf 35737953558553) (lf 7822338331533634011208) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056403) (lf 8707908134668730171440) (lf 2056403) (lf 2056403)) (lf 14020088513050675216444)) (node (node (lf 101715631349897) (lf 116559775957038) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738356244527) (lf 950356289538883622) (lf 35738356244527) (lf 35738356244527)) (lf 15638257831) (lf 3424567)) (node (node (lf 12416589991) (lf 1116992771199516718) (lf 12416589991) (lf 12416589991)) (node (lf 57729259986953) (lf 6051171644292049518604) (lf 57729259986953) (lf 57729259986953)) (lf 139104127393965) (lf 3187075))) (node (node (node (lf 2483200005) (lf 927848738507571264) (lf 2483200005) (lf 2483200005)) (node (lf 16308986035) (lf 9298023806540972556346) (lf 16308986035) (lf 16308986035)) (node (lf 102762974726248130400632852) (lf 140748898172970) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443547861)) (node (node (lf 3288457225) (lf 7379517368183718068248) (lf 3288457225) (lf 3288457225)) (node (lf 16711688377) (lf 1135017065582428232) (lf 16711688377) (lf 16711688377)) (node (lf 193520556802136) (lf 1153052359107919932) (lf 193520556802136) (lf 193520556802136)) (lf 141304224751857)) (node (node (lf 120958896832652) (lf 900822191598796858) (lf 120958896832652) (lf 120958896832652)) (node (lf 35738222010417) (lf 1044951123838697520) (lf 35738222010417) (lf 35738222010417)) (lf 16175145191) (lf 3227973)) (node (node (lf 828759099600830600) (lf 1135012667535654958) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1044953874296242312) (lf 1153012773467504652) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 132507192058063) (lf 89620398587928))) (node (node (node (lf 2617368583) (lf 1135017068199903304) (lf 2617368583) (lf 2617368583)) (node (lf 16443220153) (lf 9150539925943575281722) (lf 16443220153) (lf 16443220153)) (node (lf 2023635) (lf 1044938478381236284) (lf 2023635) (lf 2023635)) (lf 66528306077753)) (node (node (lf 1243039678052057092) (lf 7822284261949826400280) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 138001528610987) (lf 9298276018015710412876) (lf 138001528610987) (lf 138001528610987)) (lf 1925315) (lf 3178761)) (node (node (lf 352291) (lf 918844286689706056) (lf 352291) (lf 352291)) (node (lf 9445602264933595480224) (lf 8559919828922833928200) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 7315742763) (lf 3514795)) (node (node (lf 130304007577771) (lf 1117009263874179118) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886822541) (lf 8707908114877520871436) (lf 130305886822541) (lf 130305886822541)) (lf 7584194609) (lf 107214867365946))) (node (node (node (lf 10268778629) (lf 1080980471888609364) (lf 10268778629) (lf 10268778629)) (node (lf 93696104730989123407855638) (lf 918839883542921280) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901657) (lf 1153018273038991402) (lf 8120901657) (lf 8120901657)) (lf 9445854496202495295672)) (node (node (lf 1253527) (lf 9298077831044803428376) (lf 1253527) (lf 1253527)) (node (lf 16980091067) (lf 950352988990685192) (lf 16980091067) (lf 16980091067)) (lf 15638241477) (lf 3260709)) (node (node (lf 15369347237) (lf 1117009267364134996) (lf 15369347237) (lf 15369347237)) (node (lf 117111478853765) (lf 1153012773199069192) (lf 117111478853765) (lf 117111478853765)) (lf 13429734148749317144652) (lf 3342701)) (node (node (lf 26941189349415) (lf 7822284278442500816950) (lf 26941189349415) (lf 26941189349415)) (node (lf 130855776862350) (lf 7231916388498450808846) (lf 130855776862350) (lf 130855776862350)) (lf 1153054011597586608) (lf 138550009159804)))) (node (node (node (node (lf 1335431) (lf 918836589504331834) (lf 1335431) (lf 1335431)) (node (lf 132504104607917) (lf 1080963973644025910) (lf 132504104607917) (lf 132504104607917)) (node (lf 925793) (lf 846766900637040676) (lf 925793) (lf 925793)) (lf 16712114419)) (node (node (lf 11610988677) (lf 1135001674298916888) (lf 11610988677) (lf 11610988677)) (node (lf 1405158271937331224) (lf 9298077857433082495048) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6510321749) (lf 1153051258790969392) (lf 6510321749) (lf 6510321749)) (lf 139105067245805)) (node (node (lf 7969822186296669536392) (lf 138550008840238) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362592303) (lf 950357389318963242) (lf 4362592303) (lf 4362592303)) (lf 16577781927) (lf 3195197)) (node (node (lf 15637880999) (lf 918836583665713198) (lf 15637880999) (lf 15637880999)) (node (lf 7047159881) (lf 6789041407241773760524) (lf 7047159881) (lf 7047159881)) (lf 9298240007368015970476) (lf 3416479))) (node (node (node (lf 10000343173) (lf 107215269396544) (lf 10000343173) (lf 10000343173)) (node (lf 12685090995) (lf 8855337977568157040698) (lf 12685090995) (lf 12685090995)) (node (lf 9003002018649834406036) (lf 1044931881311469616) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 991351)) (node (node (lf 106505) (lf 9150404799263056248856) (lf 106505) (lf 106505)) (node (lf 16711688377) (lf 7822347340931912024140) (lf 16711688377) (lf 16711688377)) (node (lf 942183) (lf 1153055658179723332) (lf 942183) (lf 942183)) (lf 141304157634800)) (node (node (lf 12819112079) (lf 102266124894266) (lf 12819112079) (lf 12819112079)) (node (lf 1441187619047669808) (lf 950363987596787772) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 136905372803301) (lf 3342663)) (node (node (lf 1044936280432230536) (lf 109957605818414) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13758980235) (lf 6789194529629104635916) (lf 13758980235) (lf 13758980235)) (lf 131957436268750) (lf 927848735823216664))) (node (node (node (lf 13355786375) (lf 954875284275494988) (lf 13355786375) (lf 13355786375)) (node (lf 12684927125) (lf 1135009369001033786) (lf 12684927125) (lf 12684927125)) (node (lf 2023575) (lf 140753058922600) (lf 2023575) (lf 2023575)) (lf 141303956300021)) (node (node (lf 14295408787) (lf 9298023787849274884120) (lf 14295408787) (lf 14295408787)) (node (lf 1126004373065261226) (lf 1135020364117311566) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 7315726437) (lf 3244301)) (node (node (lf 1400995) (lf 1117002670294368328) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 720654014831771656) (lf 581699) (lf 581699)) (lf 15906726091) (lf 3228003)) (node (node (lf 97318390243469) (lf 138546787385390) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062962225558880396) (lf 792721504877281294) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 132507192107185) (lf 113262785298510))) (node (node (node (lf 900803497552822404) (lf 136350381572192) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015777091751) (lf 927847082797678656) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885001) (lf 1153052357899960362) (lf 16711885001) (lf 16711885001)) (lf 1007731)) (node (node (lf 12282159251) (lf 9150539907251877609496) (lf 12282159251) (lf 12282159251)) (node (lf 12953559213) (lf 140751649472524) (lf 12953559213) (lf 12953559213)) (lf 16443547845) (lf 3211559)) (node (node (lf 10846928735012479320070) (lf 138550008840288) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412634141899923931268) (lf 7231916385199915925512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132507057873069) (lf 3342703)) (node (node (lf 26941189316623) (lf 7527172402059630149686) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583948877) (lf 1153018271159943182) (lf 7583948877) (lf 7583948877)) (lf 16846332147) (lf 112163272884270))))) (node (node (node (node (node (lf 90119) (lf 131954482479150) (lf 90119) (lf 90119)) (node (lf 61026049810447) (lf 9298059833138968330294) (lf 61026049810447) (lf 61026049810447)) (node (lf 794703) (lf 1153024868229808142) (lf 794703) (lf 794703)) (lf 2007157)) (node (node (lf 9597722763) (lf 1135039060579942512) (lf 9597722763) (lf 9597722763)) (node (lf 7010591510958326464662) (lf 1080969471202164800) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007699) (lf 1153022671488221232) (lf 1007699) (lf 1007699)) (lf 16980598971)) (node (node (lf 31337759285257) (lf 9150666008041444212760) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980123837) (lf 140751649488910) (lf 16980123837) (lf 16980123837)) (lf 7047274567) (lf 3244331)) (node (node (lf 15503646887) (lf 864791188308672558) (lf 15503646887) (lf 15503646887)) (node (lf 13893181639) (lf 1153022668803866632) (lf 13893181639) (lf 13893181639)) (lf 132507057823917) (lf 3252619))) (node (node (node (lf 1597587) (lf 1080966176089964602) (lf 1597587) (lf 1597587)) (node (lf 11289920815357227327522) (lf 7379562422871689527354) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1728707) (lf 1071947981517602854) (lf 1728707) (lf 1728707)) (lf 139104933028053)) (node (node (lf 5301985295) (lf 927825091356901400) (lf 5301985295) (lf 5301985295)) (node (lf 12416639129) (lf 9298086864632337252424) (lf 12416639129) (lf 12416639129)) (node (lf 8389369933) (lf 8560136028093227171896) (lf 8389369933) (lf 8389369933)) (lf 9445872513899808129212)) (node (node (lf 12684894357) (lf 927841590339813430) (lf 12684894357) (lf 12684894357)) (node (lf 12953575607) (lf 1044951123436044330) (lf 12953575607) (lf 12953575607)) (lf 66527500738633) (lf 3408193)) (node (node (lf 12416491657) (lf 1135009369000722478) (lf 12416491657) (lf 12416491657)) (node (lf 119310502109321) (lf 1152999579327774732) (lf 119310502109321) (lf 119310502109321)) (lf 7584210991) (lf 3441023))) (node (node (node (lf 13221601413) (lf 927851487487967304) (lf 13221601413) (lf 13221601413)) (node (lf 12685041813) (lf 8855355991966666555450) (lf 12685041813) (lf 12685041813)) (node (lf 974871) (lf 855781796473192498) (lf 974871) (lf 974871)) (lf 16712130803)) (node (node (lf 12013707411) (lf 7822257240352062128152) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 9150539935839179931724) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 1153055660864077932) (lf 1876163) (lf 1876163)) (lf 1157563659344281792)) (node (node (lf 12751913102) (lf 918839888643194944) (lf 12751913102) (lf 12751913102)) (node (lf 106115557105825) (lf 140751649882174) (lf 106115557105825) (lf 106115557105825)) (lf 16712081641) (lf 3424599)) (node (node (lf 129205167038635) (lf 112156629106734) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928551710789) (lf 8781442889593360089100) (lf 59928551710789) (lf 59928551710789)) (lf 7584211053) (lf 1116999920173121560))) (node (node (node (lf 7305658333200028598407) (lf 954876383787122766) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1098981675520901268) (lf 7822320312737077985344) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 8120901717) (lf 1153024869706203172) (lf 8120901717) (lf 8120901717)) (lf 141303956283577)) (node (node (lf 14295441557) (lf 9150485864056349065240) (lf 14295441557) (lf 14295441557)) (node (lf 1423205656265465914) (lf 1135023662652194900) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 7315693637) (lf 3408153)) (node (node (lf 1315106069256880132) (lf 1135019267827138636) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 46734412161093) (lf 8559928836122088685576) (lf 46734412161093) (lf 46734412161093)) (lf 16846250155) (lf 3228009)) (node (node (lf 130303739076749) (lf 7379535399074901999670) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920480632667160590) (lf 1153011674090078222) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 132507057856689) (lf 11543511107)))) (node (node (node (node (lf 1106053) (lf 138551552344110) (lf 1106053) (lf 1106053)) (node (lf 1450033) (lf 9150503894947532996662) (lf 1450033) (lf 1450033)) (node (lf 630857) (lf 8781713106670514438158) (lf 630857) (lf 630857)) (lf 68727597867093)) (node (node (lf 13624270987) (lf 837764098891923480) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651826838) (lf 9298239982621621616704) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 1153025970023153712) (lf 1810635) (lf 1810635)) (lf 2072701)) (node (node (lf 84628054252196339615170568) (lf 102266124582958) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16980091053) (lf 950362886474530852) (lf 16980091053) (lf 16980091053)) (lf 16040927463) (lf 3195187)) (node (node (lf 12416508069) (lf 954863182198259758) (lf 12416508069) (lf 12416508069)) (node (lf 13893165191) (lf 8781505937789120135176) (lf 13893165191) (lf 13893165191)) (lf 139104127590605) (lf 3449251))) (node (node (node (lf 4630585349) (lf 900827140743299136) (lf 4630585349) (lf 4630585349)) (node (lf 12282388627) (lf 864793389479493690) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 846770199171924010) (lf 64327135043605) (lf 64327135043605)) (lf 139104664461525)) (node (node (lf 1006739465) (lf 1116976278525034520) (lf 1006739465) (lf 1006739465)) (node (lf 136901614297241) (lf 9298113886230101524552) (lf 136901614297241) (lf 136901614297241)) (node (lf 16980353229) (lf 1153029269363392572) (lf 16980353229) (lf 16980353229)) (lf 210014909153342)) (node (node (lf 103364831641740) (lf 1116992774689718326) (lf 103364831641740) (lf 103364831641740)) (node (lf 35738356260921) (lf 140751649718314) (lf 35738356260921) (lf 35738356260921)) (lf 13282196222757368004680) (lf 3547567)) (node (node (lf 15637881009) (lf 954868679756480558) (lf 15637881009) (lf 15637881009)) (node (lf 1044945627757707400) (lf 1153011673955860492) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7449731119) (lf 13087014947))) (node (node (node (lf 7231862348606289805445) (lf 109964249792584) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16443138197) (lf 9150512904345811009594) (lf 16443138197) (lf 16443138197)) (node (lf 2023641) (lf 1098979474886524984) (lf 2023641) (lf 2023641)) (lf 16577781943)) (node (node (lf 46730922074131) (lf 9297996766251510611992) (lf 46730922074131) (lf 46730922074131)) (node (lf 105016045559987) (lf 1135019264605683788) (lf 105016045559987) (lf 105016045559987)) (lf 1892547) (lf 3318163)) (node (node (lf 12953329817) (lf 1080969475228827712) (lf 12953329817) (lf 12953329817)) (node (lf 7121298999747529801888) (lf 6272523563778688778248) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1925227) (lf 3408225)) (node (node (lf 1053944578863022218) (lf 113256140750894) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551661581) (lf 1153024868095590412) (lf 59928551661581) (lf 59928551661581)) (lf 7584210993) (lf 100067102187574))) (node (node (node (lf 9740205143286557491204) (lf 1135020368882270286) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 34638441930803) (lf 9298059838636526469184) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510288921) (lf 1153018272770555942) (lf 6510288921) (lf 6510288921)) (lf 9445854497302812229816)) (node (node (lf 3691192343) (lf 918817893310365720) (lf 3691192343) (lf 3691192343)) (node (lf 12953559227) (lf 1135039055815114848) (lf 12953559227) (lf 12953559227)) (lf 6778560549) (lf 3178789)) (node (node (lf 1351813) (lf 1135020367338766414) (lf 1351813) (lf 1351813)) (node (lf 97926681115943859833552900) (lf 792721504474628104) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 68726792478797) (lf 3195245)) (node (node (lf 8707709976289488486540) (lf 9150422830154240180278) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130855776895174) (lf 8781415869095107444750) (lf 130855776895174) (lf 130855776895174)) (lf 1085498367919587504) (lf 136350985551939)))) (node (node (node (node (lf 1597573) (lf 107214598307894) (lf 1597573) (lf 1597573)) (node (lf 7583834161) (lf 954863183003811894) (lf 7583834161) (lf 7583834161)) (node (lf 7584096329) (lf 1153024868632461332) (lf 7584096329) (lf 7584096329)) (lf 13724936101522781798484)) (node (node (lf 1207006482449645572) (lf 94568201322520) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 66524816023607) (lf 918844281589432392) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056395) (lf 8781695110963702595632) (lf 2056395) (lf 2056395)) (lf 14020088513050138345532)) (node (node (lf 6789122479188201341064) (lf 11543511086) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362592315) (lf 950362886608748582) (lf 4362592315) (lf 4362592315)) (lf 16577847527) (lf 3227961)) (node (node (lf 11879637129) (lf 1135007169977434158) (lf 11879637129) (lf 11879637129)) (node (lf 7047028805) (lf 6124958620587021942796) (lf 7047028805) (lf 7047028805)) (lf 9298240007368016167116) (lf 3219847))) (node (node (node (lf 4630683653) (lf 105559559241763) (lf 4630683653) (lf 4630683653)) (node (lf 102816619585683) (lf 7600959380553625829434) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470204565) (lf 801737501433020464) (lf 134704470204565) (lf 134704470204565)) (lf 9298276040563618513108)) (node (node (lf 122889) (lf 7527091320773662916632) (lf 122889) (lf 122889)) (node (lf 1515673) (lf 9150666034429723279432) (lf 1515673) (lf 1515673)) (node (lf 843877) (lf 1153055657642852412) (lf 843877) (lf 843877)) (lf 141304224751809)) (node (node (lf 120958896734348) (lf 918836590108311610) (lf 120958896734348) (lf 120958896734348)) (node (lf 11806208975238779568176) (lf 1071972721602969648) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 136904835915977) (lf 3293509)) (node (node (lf 1044936280432230564) (lf 918844280247222318) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7181295691) (lf 8560054939110678544396) (lf 7181295691) (lf 7181295691)) (lf 1080995317913796814) (lf 107212584632344))) (node (node (node (lf 4765048839) (lf 1135017070347386952) (lf 4765048839) (lf 4765048839)) (node (lf 12416491669) (lf 9298113878533520130106) (lf 12416491669) (lf 12416491669)) (node (lf 1728663) (lf 140750106132540) (lf 1728663) (lf 1728663)) (lf 13872496543863466164312)) (node (node (lf 10268876947) (lf 864774697781821464) (lf 10268876947) (lf 10268876947)) (node (lf 138001260109995) (lf 8855392031758801862734) (lf 138001260109995) (lf 138001260109995)) (lf 1990851) (lf 3293449)) (node (node (lf 417827) (lf 954873083708735560) (lf 417827) (lf 417827)) (node (lf 9445602263833815416992) (lf 8707493781512778776584) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 7449960491) (lf 3539297)) (node (node (lf 95119232770189) (lf 1135023662652096558) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629901) (lf 8781695091172493295628) (lf 130306960629901) (lf 130306960629901)) (lf 7584161841) (lf 105564660326464))) (node (node (node (lf 110511187370117) (lf 1117009268907638868) (lf 110511187370117) (lf 110511187370117)) (node (lf 93696104703966975552176150) (lf 8855355995265201438784) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564368585) (lf 1153019372550635562) (lf 14564368585) (lf 14564368585)) (lf 2056315)) (node (node (lf 10268893319) (lf 927825092565123096) (lf 10268893319) (lf 10268893319)) (node (lf 12685107373) (lf 950363984107126792) (lf 12685107373) (lf 12685107373)) (lf 16443613413) (lf 3309861)) (node (node (lf 1368103) (lf 1135023665873649748) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 1153014972222357512) (lf 125908377247941) (lf 125908377247941)) (lf 13429788193594314358860) (lf 3162479)) (node (node (lf 26941189349391) (lf 864791190456238134) (lf 26941189349391) (lf 26941189349391)) (node (lf 1071970524325265550) (lf 8560081961807954444302) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 7852679219) (lf 138550008840259)))) (node (node (node (node (lf 1597575) (lf 918841538850160698) (lf 1597575) (lf 1597575)) (node (lf 16174817457) (lf 1116992771199860790) (lf 16174817457) (lf 16174817457)) (node (lf 1728595) (lf 1044925284241702948) (lf 1728595) (lf 1728595)) (lf 139104664576213)) (node (node (lf 13758472325) (lf 819738698689396760) (lf 13758472325) (lf 13758472325)) (node (lf 1405189058732695606) (lf 7822347338732888768584) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 6510321741) (lf 1153052358302613552) (lf 6510321741) (lf 6510321741)) (lf 141304224719085)) (node (node (lf 7969822190145161576584) (lf 837769597792239670) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341815) (lf 950360687853895722) (lf 4228341815) (lf 4228341815)) (lf 15503777959) (lf 3244349)) (node (node (lf 15637733513) (lf 954865381221548078) (lf 15637733513) (lf 15637733513)) (node (lf 7047028745) (lf 6936615359831718608908) (lf 7047028745) (lf 7047028745)) (lf 9298226494919463764140) (lf 3506557))) (node (node (node (lf 11074084997) (lf 1080969474624847936) (lf 11074084997) (lf 11074084997)) (node (lf 12416606373) (lf 9150485882748046737466) (lf 12416606373) (lf 12416606373)) (node (lf 9003002017000365523092) (lf 1062946279820984368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121147447)) (node (node (lf 401421) (lf 9297978751853001097240) (lf 401421) (lf 401421)) (node (lf 16711622809) (lf 927853679867445324) (lf 16711622809) (lf 16711622809)) (node (lf 106994141370981130044981282) (lf 8781713156148537688168) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1157563659344281792)) (node (node (lf 12819030159) (lf 1080966176693944378) (lf 12819030159) (lf 12819030159)) (node (lf 106115691421873) (lf 950367286131720252) (lf 106115691421873) (lf 106115691421873)) (lf 132506789388489) (lf 3359055)) (node (node (lf 1044936280432214152) (lf 1080973869248479278) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15772278987) (lf 6936768482219049484300) (lf 15772278987) (lf 15772278987)) (lf 131957436235982) (lf 954852741401444376))) (node (node (node (lf 11208351879) (lf 112161125564492) (lf 11208351879) (lf 11208351879)) (node (lf 16443220133) (lf 9150666026733141884986) (lf 16443220133) (lf 16443220133)) (node (lf 1108004269683425430) (lf 140753327358060) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 141303956300009)) (node (node (lf 10268876933) (lf 7527172385566955733016) (lf 10268876933) (lf 10268876933)) (node (lf 1126003273486450858) (lf 9150666037728258162766) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 7852597349) (lf 3293453)) (node (node (lf 1466531) (lf 1135017068803883080) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 6051171642093026263048) (lf 1614019) (lf 1614019)) (lf 15906726059) (lf 3260771)) (node (node (lf 130304007577765) (lf 1117024657037197358) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062970472097464460) (lf 140748226936846) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 141303419363561) (lf 116559776604244))) (node (node (node (lf 1138699) (lf 136352529055840) (lf 1138699) (lf 1138699)) (node (lf 135802505339063) (lf 9298086860234290741312) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564270233) (lf 1153055656434892842) (lf 14564270233) (lf 14564270233)) (lf 1007723)) (node (node (lf 1237127) (lf 9298113859841822457880) (lf 1237127) (lf 1237127)) (node (lf 1581245) (lf 950352989393338382) (lf 1581245) (lf 1581245)) (lf 16443547813) (lf 3227943)) (node (node (lf 10847144912193109418018) (lf 1117024660526923888) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412670170696942895236) (lf 8560081958509419560968) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104127639757) (lf 3482023)) (node (node (lf 61026184060967) (lf 7600959378354602573878) (lf 61026184060967) (lf 61026184060967)) (node (lf 647245) (lf 8781451897892126474254) (lf 647245) (lf 647245)) (lf 16443662515) (lf 113262784528430))))) (node (node (node (node (node (lf 155655) (lf 136350381572142) (lf 155655) (lf 155655)) (node (lf 61027123585063) (lf 7822338321638029361206) (lf 61027123585063) (lf 61027123585063)) (node (lf 925775) (lf 1153025967741452302) (lf 925775) (lf 925775)) (lf 66528306159701)) (node (node (lf 11476770955) (lf 1135043458626453624) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651925158) (lf 1116998268757999680) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007691) (lf 1153024870511509552) (lf 1007691) (lf 1007691)) (lf 16846315707)) (node (node (lf 10330428896601853558792) (lf 9298239960631389061144) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548461) (lf 950352989795991572) (lf 1548461) (lf 1548461)) (lf 7047274535) (lf 3326251)) (node (node (lf 15503515783) (lf 900819985864507438) (lf 15503515783) (lf 15503515783)) (node (lf 15503794375) (lf 1153024867827154952) (lf 15503794375) (lf 15503794375)) (lf 139104396091597) (lf 3375481))) (node (node (node (lf 7158066364012550996100) (lf 900825483422728227) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11289920813158002606098) (lf 7527136375461634375738) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990867) (lf 140748629737510) (lf 1990867) (lf 1990867)) (lf 16980582645)) (node (node (lf 13892706443) (lf 954846689523777560) (lf 13892706443) (lf 13892706443)) (node (lf 16711622839) (lf 954873078608461896) (lf 16711622839) (lf 16711622839)) (node (lf 14832804045) (lf 1153024871048380472) (lf 14832804045) (lf 14832804045)) (lf 9335178535360133824700)) (node (node (lf 14832378005) (lf 954863188104085558) (lf 14832378005) (lf 14832378005)) (node (lf 12819325111) (lf 1062965521945559082) (lf 12819325111) (lf 12819325111)) (lf 66528037642313) (lf 3440961)) (node (node (lf 15637880997) (lf 900825483422728238) (lf 15637880997) (lf 15637880997)) (node (lf 128106595131529) (lf 140748226920460) (lf 128106595131529) (lf 128106595131529)) (lf 7449960527) (lf 3473791))) (node (node (node (lf 11074183301) (lf 954873077803057187) (lf 11074183301) (lf 11074183301)) (node (lf 16443220147) (lf 9150503897146556252218) (lf 16443220147) (lf 16443220147)) (node (lf 12618104419557378146326) (lf 846777895753318456) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 16712130791)) (node (node (lf 12013723795) (lf 837753100017549336) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487963) (lf 9298113888429124780108) (lf 33539064487963) (lf 33539064487963)) (lf 1876131) (lf 3187075)) (node (node (lf 1319065) (lf 927847087897952320) (lf 1319065) (lf 1319065)) (node (lf 106115288670369) (lf 5239505895649074839560) (lf 106115288670369) (lf 106115288670369)) (lf 16175145161) (lf 3359067)) (node (node (lf 1053944578930204834) (lf 1080976068271767598) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7315497029) (lf 1153018271025725452) (lf 7315497029) (lf 7315497029)) (lf 62129856946225) (lf 11543101475))) (node (node (node (lf 1122313) (lf 113262784675918) (lf 1122313) (lf 1122313)) (node (lf 1098981675118133396) (lf 900825485033406528) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 5973385241) (lf 8781505953182282924068) (lf 5973385241) (lf 5973385241)) (lf 141303956185305)) (node (node (lf 1220741) (lf 9298059816646293913624) (lf 1220741) (lf 1220741)) (node (lf 173731159187514) (lf 9298239993616737894484) (lf 173731159187514) (lf 173731159187514)) (lf 7315693605) (lf 3424537)) (node (node (lf 1315106069256880132) (lf 954876382243618894) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 55531042086981) (lf 8707502788712033533960) (lf 55531042086981) (lf 55531042086981)) (lf 15772246187) (lf 3309929)) (node (node (lf 6936768500368374268044) (lf 7527109351664846848054) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813078204559) (lf 8560036925811680657422) (lf 113813078204559) (lf 113813078204559)) (lf 141303419347121) (lf 13087637600)))) (node (node (node (node (lf 1138821) (lf 918841538581725238) (lf 1138821) (lf 1138821)) (node (lf 4362477615) (lf 9298077847537477845046) (lf 4362477615) (lf 4362477615)) (node (lf 7584096333) (lf 1153052356020912142) (lf 7584096333) (lf 7584096333)) (lf 66528306045013)) (node (node (lf 13624500363) (lf 864785696656195608) (lf 13624500363) (lf 13624500363)) (node (lf 9076653868811560468630) (lf 9298276011418640646208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 8560172052492199690288) (lf 2056413) (lf 2056413)) (lf 68727329366077)) (node (node (lf 10330573028832560988168) (lf 105564659515438) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564735) (lf 140751649669156) (lf 1564735) (lf 1564735)) (lf 16577798375) (lf 3326259)) (node (node (lf 11208532105) (lf 100062001020974) (lf 11208532105) (lf 11208532105)) (node (lf 1646665) (lf 1153025967338799112) (lf 1646665) (lf 1646665)) (lf 139104127590573) (lf 3506553))) (node (node (node (lf 2483134469) (lf 918839888039215168) (lf 2483134469) (lf 2483134469)) (node (lf 16308953267) (lf 8855301948771138011194) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 855777398426681386) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16980549861)) (node (node (lf 3288457229) (lf 1134990677302951960) (lf 3288457229) (lf 3288457229)) (node (lf 1581241) (lf 1080973869248675912) (lf 1581241) (lf 1581241)) (node (lf 1810637) (lf 1153049060572987452) (lf 1810637) (lf 1810637)) (lf 210014909087806)) (node (node (lf 120957017686156) (lf 1135007173199233078) (lf 120957017686156) (lf 120957017686156)) (node (lf 35738356260913) (lf 950360688256548912) (lf 35738356260913) (lf 35738356260913)) (lf 136905372803303) (lf 3178821)) (node (node (lf 15637815433) (lf 105559559241774) (lf 15637815433) (lf 15637815433)) (node (lf 8560262138234951729288) (lf 8560036924712169029644) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 110620845065368920025317422) (lf 94568200822808))) (node (node (node (lf 1105927) (lf 1080973874818842696) (lf 1105927) (lf 1105927)) (node (lf 12685090981) (lf 954865382027067450) (lf 12685090981) (lf 12685090981)) (node (lf 1777815) (lf 140749837697080) (lf 1777815) (lf 1777815)) (lf 1117028513516142774)) (node (node (lf 46730922074117) (lf 7379562404179991855128) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015911276715) (lf 9150666036628746534988) (lf 105015911276715) (lf 105015911276715)) (lf 1892515) (lf 3350935)) (node (node (lf 303139) (lf 1116998272247857216) (lf 303139) (lf 303139)) (node (lf 9445602264933595545776) (lf 6493884492663606050824) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7449976939) (lf 3440993)) (node (node (lf 97318390292645) (lf 116554675683374) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 8781505939988143390732) (lf 112713566560397) (lf 112713566560397)) (lf 7584194665) (lf 100067101401142))) (node (node (node (lf 110511187370119) (lf 116561319559252) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339772796967) (lf 7600977398250670227520) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901705) (lf 1153024869840420902) (lf 8120901705) (lf 8120901705)) (lf 9187586568371679461560)) (node (node (lf 3691175943) (lf 8855355973274968883224) (lf 3691175943) (lf 3691175943)) (node (lf 12685107373) (lf 1135043453861691488) (lf 12685107373) (lf 12685107373)) (lf 15906709733) (lf 3195173)) (node (node (lf 1876133) (lf 116559776055380) (lf 1876133) (lf 1876133)) (node (lf 117111747322053) (lf 1062937482117349384) (lf 117111747322053) (lf 117111747322053)) (lf 68727060930637) (lf 3244397)) (node (node (lf 8707709974640019669132) (lf 7379562420672666271798) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 113813011087502) (lf 6789194530728616263694) (lf 113813011087502) (lf 113813011087502)) (lf 1153054011731837104) (lf 136352529481848)))) (node (node (node (node (lf 1138823) (lf 864793393975787578) (lf 1138823) (lf 1138823)) (node (lf 12953460909) (lf 8855392018564662329398) (lf 12953460909) (lf 12953460909)) (node (lf 794697) (lf 792723705108496420) (lf 794697) (lf 794697)) (lf 13724936103172250566740)) (node (node (lf 11610988683) (lf 1080958478770372632) (lf 11610988683) (lf 11610988683)) (node (lf 66524279136281) (lf 8855355999663247949896) (lf 66524279136281) (lf 66524279136281)) (node (lf 137453719142602) (lf 1153049059767681072) (lf 137453719142602) (lf 137453719142602)) (lf 141304224768245)) (node (node (lf 7969714099905612644488) (lf 131952938975278) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356211759) (lf 140751649685542) (lf 35738356211759) (lf 35738356211759)) (lf 16040911047) (lf 3277113)) (node (node (lf 15637815463) (lf 864793387331960878) (lf 15637815463) (lf 15637815463)) (node (lf 4899512329) (lf 6272532573176966791180) (lf 4899512329) (lf 4899512329)) (lf 9298240007368016167084) (lf 3375485))) (node (node (node (lf 4630814725) (lf 105564055797824) (lf 4630814725) (lf 4630814725)) (node (lf 133603213631667) (lf 7822320309438543102010) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002018649834406084) (lf 846773497706807344) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023543)) (node (node (lf 401423) (lf 819738701508034584) (lf 401423) (lf 401423)) (node (lf 2039993) (lf 9298239987019668127816) (lf 2039993) (lf 2039993)) (node (lf 876645) (lf 8560172060188781084734) (lf 876645) (lf 876645)) (lf 141304224686273)) (node (node (lf 10805764239) (lf 927843789363068986) (lf 10805764239) (lf 10805764239)) (node (lf 1441187619047702584) (lf 140751649767472) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16712016103) (lf 3342661)) (node (node (lf 1044931881714614408) (lf 927851479636181038) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13893214411) (lf 8781415867995595816972) (lf 13893214411) (lf 13893214411)) (lf 131957436268774) (lf 918823944382414872))) (node (node (node (lf 9597689991) (lf 927853686511222860) (lf 9597689991) (lf 9597689991)) (node (lf 16443187365) (lf 1080966172667281466) (lf 16443187365) (lf 16443187365)) (node (lf 2023623) (lf 140750240350270) (lf 2023623) (lf 2023623)) (lf 13872496543863466033208)) (node (node (lf 10268876947) (lf 8855301930079440338968) (lf 10268876947) (lf 10268876947)) (node (lf 855787295844221098) (lf 1080977167783559246) (lf 855787295844221098) (lf 855787295844221098)) (lf 1990819) (lf 3326217)) (node (node (lf 1351843) (lf 109962706288712) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 8781280757807751200776) (lf 1597507) (lf 1597507)) (lf 16040960235) (lf 3162467)) (node (node (lf 130303739125925) (lf 131948912312366) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464516) (lf 8781713105571002810380) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507192107241) (lf 107215270019136))) (node (node (node (lf 13490004101) (lf 131952334995552) (lf 13490004101) (lf 13490004101)) (node (lf 93696104730989123407757334) (lf 9150503900445091135552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885013) (lf 1153024870108856362) (lf 16711885013) (lf 16711885013)) (lf 1024123)) (node (node (lf 12282175639) (lf 954846690329395224) (lf 12282175639) (lf 12282175639)) (node (lf 139100906021037) (lf 140751649439752) (lf 139100906021037) (lf 139100906021037)) (lf 15906676933) (lf 3326245)) (node (node (lf 30239724199943) (lf 131952938975328) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670172896167502018) (lf 6936768480020026228744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 139104396091627) (lf 3211631)) (node (node (lf 61026184060971) (lf 8855301946572114755638) (lf 61026184060971) (lf 61026184060971)) (node (lf 5302231113) (lf 8707655914397899292686) (lf 5302231113) (lf 5302231113)) (lf 111830139851395719213236274) (lf 138551552737404)))) (node (node (node (node (lf 1204363) (lf 927848738104918074) (lf 1204363) (lf 1204363)) (node (lf 131954281685164) (lf 1135007169977778230) (lf 131954281685164) (lf 131954281685164)) (node (lf 696403) (lf 140748495519780) (lf 696403) (lf 696403)) (lf 16980549875)) (node (node (lf 13758734477) (lf 837753097467314200) (lf 13758734477) (lf 13758734477)) (node (lf 1405189058262908952) (lf 927851480844189768) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 8389402717) (lf 1153055656837546032) (lf 8389402717) (lf 8389402717)) (lf 9445872513900345131228)) (node (node (lf 7969822190145161560200) (lf 864791195556511798) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228341807) (lf 950362886877184042) (lf 4228341807) (lf 4228341807)) (lf 9076870068535266164902) (lf 3277117)) (node (node (lf 12416589989) (lf 102261024309294) (lf 12416589989) (lf 12416589989)) (node (lf 128106595147973) (lf 8559928838321111941132) (lf 128106595147973) (lf 128106595147973)) (lf 9298240007367613317292) (lf 3359103))) (node (node (node (lf 13221568645) (lf 1080971125838446656) (lf 13221568645) (lf 13221568645)) (node (lf 12416606357) (lf 9298059835337991585850) (lf 12416606357) (lf 12416606357)) (node (lf 974937) (lf 1071953479075741744) (lf 974937) (lf 974937)) (lf 974963)) (node (node (lf 401417) (lf 7379535382582227583000) (lf 401417) (lf 401417)) (node (lf 1531963) (lf 8855365009061525962828) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 1153051262549065832) (lf 1892581) (lf 1892581)) (lf 141304157634752)) (node (node (lf 10738647182) (lf 1116994973712973882) (lf 10738647182) (lf 10738647182)) (node (lf 106115691323553) (lf 1071972722408276028) (lf 106115691323553) (lf 106115691323553)) (lf 16175145189) (lf 3375445)) (node (node (lf 1400875) (lf 1117002666804314158) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 7231916387398939181068) (lf 13893197963) (lf 13893197963)) (lf 131407344877774) (lf 89620398997528))) (node (node (node (lf 13355835527) (lf 112163273048140) (lf 13355835527) (lf 13355835527)) (node (lf 16443023509) (lf 9298276008120105762874) (lf 16443023509) (lf 16443023509)) (node (lf 1777753) (lf 1153014974101405732) (lf 1777753) (lf 1777753)) (lf 141303956299961)) (node (node (lf 1253525) (lf 7600959361861928157208) (lf 1253525) (lf 1253525)) (node (lf 1548349) (lf 9298239990318203011150) (lf 1548349) (lf 1548349)) (lf 7047258181) (lf 3277077)) (node (node (lf 1351717) (lf 954875282731991116) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 6124958618387998687240) (lf 1630403) (lf 1630403)) (lf 16846282987) (lf 3309923)) (node (node (lf 103915728511117) (lf 1135039055815114798) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854107422429315212) (lf 6493992582353198022670) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192074417) (lf 116561320181844))) (node (node (node (lf 1006739467) (lf 138551552344160) (lf 1006739467) (lf 1006739467)) (node (lf 105015642841255) (lf 954868680561950784) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711884953) (lf 1153019372953288752) (lf 16711884953) (lf 16711884953)) (lf 1007675)) (node (node (lf 1499287) (lf 1080947480969609240) (lf 1499287) (lf 1499287)) (node (lf 16980123837) (lf 950356287928270862) (lf 16980123837) (lf 16980123837)) (lf 15369543845) (lf 3326247)) (node (node (lf 10847144907794593103878) (lf 1135039059036438640) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 8781442887394336833544) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139104127639725) (lf 3359091)) (node (node (lf 34637770743847) (lf 900819987475267638) (lf 34637770743847) (lf 34637770743847)) (node (lf 6510207049) (lf 1153019370671587342) (lf 6510207049) (lf 6510207049)) (lf 16577880243) (lf 10939531310))))))
set_option maxRecDepth 524288 in
private def p25489 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc9c07f82889b9f19e46e74e079a920cea702c6830d021362701cdab020d1b9e373878d0e4e0cda6f0c67f1bc11e7e32c87870f421e7c3564e018cfe0c7432186ac8f4f18f432c46cb88f21e9a218c41f0861002e00587490d951e9e31887a68b3f056c2cf4d83883e032c219473d8f421cf2686c68505e6189c35144418d0a0bcc6c1411182b63432083c1110882041a6ffcdc90e4537f66d487269bf710144b34437884610da6a1c4231a8537e6227845b0cd9364e18d833a8e231c443d0872306751e9e21184a91b251df618d890a8e131e9c3be87088f33195c143c2870f3137de6ae87248f3711cc3cd4dd39ba6195a6fac0d901ce009a6d1c0eb1b4537ce07f81449be30edc24b427984d209e41334def813a04d2396c42309561cb234fc49f0cee1a7a3cdc10b0dd2195a143c79b0f110a16142845b050d37b623c81189bd7123c16c4de9883e18342194de78c6210ea6f2c2e1066d378e05f810e9bc318ec18a8d689bbf352419c4ddd861e376e31d867f0d59376614c8dd78c76195a6eac6550d56170c3484dd399c61e226e8c63b1ab1373e2358d51893e3542683c4231a0d373620f8365085d372e01c80a09b931e843884dc78f12195a6b6c4ab1ad937166ba87868e871e843a184469b8708841394dc185f20b62682c4231a0935e6211872d81c211e421d472b8e5a1caa3a8c75105c235e26dfc0df1b7536f6107833a9b7712c418581309b7301ac0874db78c6212a43514db5856204526d9c3b707d936c631e867f063a1a7e35685779aee12ca29dc427092d14be297853b0d021a8a29dc53b0aee1362084c06b021115de2bb86830d3d36be22d8dad86460502389c78d0e2536ae3a78da98f1a1b9a6d3c56f19893696323864509b1368e06d80269b4312c434282f90d4535e66bc83369acf0c646b38d709a9335243cf4d9f841e31026cec2f10269366e211843a886f0dbc21b4c23987e30a41018c229b33127c39187970672174c34a4d97884610da6cac4b11b1d1d4e3a987509b27038421d4d9188ce042a6c7c30b0d453636149833a9b17186c31484d89b13084419d4d8784560b5a6c2c67905c21a4a6c1c22b05b1360623f81189aff16943574d7d864a35826aac467083e35526bdc7511af31d4c3944d5788f6150c33847419aae1d026bbc74b1aeb1e843cf4d738c9203fc11582a7051135c632183190d5935be06f81309adb03840984d6b864e35826b4c6ad1acf1e7c3d08723066d359624f8d471ab21e6421f879b1ac71d3425940d581ba03540134d6181fe05026afc385076135763cd87989ab7107c230843319cb33946654d598cee351c35687991aaf1e6c3d14d558866042c3a0879b0dc9354e07981189aa31a4c2598ce199c21e626a7c0f70231188e30c862309b1353632b8d4b8ea21d4c3c74d498f421c8a6a3c6770d253516079814082cb00dc0b24d43894e0dbc21c4d41853211cc087451d810e167a28dc51d0a36117269fc5630b6d1ba63c787530dd134f627785989a7701040134d2f84e214246974d218a26348269cc5190bb616da69bc47b08b934ae02e80610289020e2aa820501060702381c33d06511be60298201029e1be40bf84b50972058c6958d348df3053c37c86fb0f261e54376870302c612dc69a471f8ef21c7a69ac08304020702699c6491a6311ec2a4866e9a5f053c103817c9a5b022c0e44d2b8e021bb239ac7490e6934a668a86ec87ab0f441ea8496879f0f3c24b46738b8619ca693c359085a0daa692c15d099213440c480190471348e0ae8017003e062426582388ce7153c2b84167829e13840b3466b8cd6113433947658f0a1d92690c05d0311347e28685570bae16da382c4ad0d451b2638286c919f9347626885b69a3701740e484c9031134660a8826f04491e0e27c85968e17159424b437f86ba0f4c1bf436d86b213a4216836c8dd71e4c38546d1821e1b3636886ea8d5312541ee46158c2a034c36687828d431a8424786a89a2f0d741bf406380c611723b9c33305c51b3e36787729a2b1e4c37c46fd8ed615ca364c6c90df9344e2ac855b092d34462ab85b69a1f040414647198df61e5438146c78e161b1c38c82e29a1b15740e44d0b8182088a684c35d009613fc1bd46e186ba012c27f837c8d9b1b3437047018f261c02386c6fb0f2a1c321f0c44f05190f6e1f0848d07b51b763a486dc9a0f11d4682c4ab08751cce36d87850e65340e04080949a031dbc378c7850de133fe273803302cd072e2b3808f03951d6e364875b0979167e2b181c88b37166c260859e99fb054c029820102fd33ee67d8cfd152e0ff45504cfd8826101c5484cfb883210342008abe99f30144283817e99ef0c1c0b880e704d133d62fe84f10c6933ce224808d092d33c619d878b0f1a1c9a2dcc5630b7133be167823909a20732676c5610b6933ae16e83b38d121a1c26c43ad8766112c1d645618ac2157c24b4ce9877a125c2af83f499cf11f408e4ce58e9a338e3cd874099c31e6c3a64cdf943615bc50f4cdd877e0fd266dc15702b206e266cc327131d335e1c283b707dd33561c283f299a71a1435345bd876e0f5a2ddc5630399047e2de84c90b75045608f844f0229163607c81448afb15f42c684d899a315fc2c784d8999f01e41d74ccd88e60a5c32b4ccb88c2126c2594cc98112125a663c14f02c9) (q (ReplayFast.packedGroup 6 0xaa407b8ce69d831b3c2b94ebf8b0e16f275ec22b1bd53aee256858707ad3ae630686569d6f11ec2a183a89d6b003c03d4eb38b4a1ac2758c08b004d1db6045876c9d5f13bc3504e5184563942756c6430d3e0c8448947838aba1e0a755c67f063e1ab2753cea70d41072604381c89d5337243714ea78bca19aa4a9c411082e254a752c4b11a193a8e01f8d169d430d8424b44fd89fa18d274fc75319953a7668d8d4b19953a6e35c8d569d3314dc7024e9789621ad46864e958c1a1ba2749c31f1afd3a4638e82e29d1f1c5c14e4e8d89ea155c26c4e8b9a9633326eac6770c763752744c5490ce13926724810e9d0f05240374e859d0a224c236896e9d0b119c23088949d07331c740c7370ded39fe2a2866a9cfb13dc1bd4e7b814e04fa3adc05701551c763ad871c9cf313ec1bb4e778ea612ca73ac90f026939ce1c283ec9c5711fc15e8e2b08b6046271fc4fb06f938ae23f8545057a19c26b1cd630865252e1be84f707b9250e02e818880df01bc4a18417129525462578130929b39ac35349498d0a38aa37ec7470df9251e3218dc6911f150426c47d78c0a36823eac6c10ce113fe306894881b713fc68b406f81b6037c4a5894700de38fa03ac26119ea09a2037c7d50fae036c03a806f08fa12bc447812f0262026401380f1019208ec08c49498c7619524a3c0db01be223c06d847d01e6045a4a2c0a701520352447c14701b50dc602c81b481b70dc4074888f01b636ea1b8c94b06e22522498c0a1010a04fa1b8c88f129a105c208894306e2251248fcdd30865243e022837a911f2544447890f08da252a487c94b01b6127c20b8411080a250c4a28947070a0edc1f686770b4212cc487874b1aea1aac3578643063e247c6b589309ce302a409f4e6f810a0282736c25904a604c2735c49507bd39a60c2864d0a3d399e32486709ccb00fc03d4e5d85f21a1472e4e638c4e19aa730c05700f5397e70284969cbb1a94351849709ea156c2cc4d838c0a360a72dc2b70cdd3966325822f0c05395e66480a09cab0ef42d883ec9ca708ac70f8e5185b20b5c3448d2c8ebb153c26d852b0ae61d743b14e4f8cee18ec3554e4d85aa125a725c03b00f5392636687aa9c7b132c31a422d81f608b2709c0991c79167e045859e8dd338ec3748ccc81b7252c06d8e129c8700e4050801700f5036e4a580db1c7d253e31d86ac81b725344a7894b0faa1f5c06d894906e3126c2c384b1111e11b43ea87d7080a251c1db838507da0f5c2d984b306e238143a68ce31c850fa62b083e907811e9e14b87a69c8f0e141f74e4588ea379a721c4b106c610c421780cb0c0a0c2c09a83d30d4d390618586a6929f252c4a78e3f88222512716c6770d21253e4a6894b12a2127c447846d0faa1f5c20b84051286251c2a380db076e0e144a483ed0cee1684259874b0e9a35d467186ab0c76190c4a7891f08f638b469940db895e151c1b7847501b60eb271ec3bb07b138ee0768297021d036e6a1807700e2048c06d4e398c761a7a71bc5a91c6b14a4719c7390ec538c601f83789c5f13d42cb4e2d8c0a0ea41b1842e8f0b04043c24e2b85f21a9a714c4311ac7338c6b14e2781d218d2712c0f9004d382e31d8dc78cee1ab2677c47b0a9233bc1d7422d845a03226e0c4fb06f53556233860d094610cc6aa8ce3088a371a1c8c63d08ce107c30684a3199a1e1c3c4874319c60e442174db181f203226adc519031134d621e8d0904d10b2616484888e8b002c3a24d0f8306343a68dc60d1999342e3428dc099ff08ac1424cef88ae19ba3d0c5a506421ac206dc3d901b60eec01347958c9219ba3c9c38507511e3601d803f08711e2e302856b0d211e1607d80268eff1a34705452f8d6614ba3bdc49b1ab51de62358db08eeb0574677416589da05923b6c15b1a3519ce26d86728ed3054469a415582aa342a3afc14f19fd05ee0a8817a844f0554113422582aa0892114c1550451088e0aa822282ff05440bf417d82a205f20e0c15303810da61ac836886d70d641b54163829e058a219c41f086510be20f842e82c3053c0b047158f0a1c5239cc7950e711cc63ca87308e371e5438d46ef8f2a1bba3aec7950ed9111e3c684468e771e343c545f78f4217da244c7a109111c86390873a8eb31c843bd47498e421da239bc7210e6d0e0e3a483828dab1d2436a47178ef21c5a36fc7790dbd1d1e3c987468eaf1e4c3ba45f78efe17da25ec75d09791d1e3ab84bc8e8b1d7c25e47398eb212f2244c7470911111e3a2844687071ce41c1473b8e760e0a711c507030305440c0443788ea129c21b4e21828e3512666c63d19990db601a836c9a430564690408382a6020a696c15b1a5934ce1558d328a3b056c28e45bb82b616ea1bbc35d06ed0df61ae837c8c07109c30140c9885203220c4c159031110f6211843c8873108c21c43c186c20f021bcc35d06f10dee1ae837a839b056c0e641c782b6071a0e4c15b039108e60ae82389c3f0c9c6f94d7d829235f20e5c15b0395387623d85430cdd25364a6894a9c37127c259494d88362532297c4b10c4e0c2c297866a887711dc255842301d218ac21d4e1988da1b446654e17876e0f72368c6d10ea938566e286569c27105c4a14e1180ce0432707c0ed04ed379e255842301d2379a706c38508b9382e33b86c10d26150c302866e9c13) (ReplayFast.packedGroup 6 0xf8622683e086e30dc403d4f6584c20b540f44eed845637ac7b282d69da708ac6f582d704c204d40438043014104360868ed301be051c1e186511dda1aec0a380f3027e0bf41588db51e760d5401c8085042e028269ac30b1a693b5e31d8eaa821b0434769c411150904366be810d082223fc50d8aaf08e60a5c76b80cb1afa286c31e887710f2052417e80e91fda039c5708aed09423b4c258873f1e3e35d47f783231c02295a76bcd7d143618f40a48eed15da3eec570893189561e6617e8130821b35f420888ff143611cc14b810d15c203a425581491dda341c0988aed0c0a0b7c2528798821b35f450d863d01da0a5c239887710f205241e184a105fa3fc40658fed01ce2bb42588f1f1fde0c8c52b8e010f461e94671873b1b5210c432c810d06c614840338ef71dae24c27f8cd7d143605247768aed0c1a33343c38d7515da382c19089d69fdf05040a180851f0d36d60a680df1b69353631d8d4c9fdb032c0748ec915c13fae6ba8e0a9fd301640c44fe79a1210f27f2c15704c134d625880e90c6234d27f1c16f04d13f8618d8e071c153f7e108863b0b4a0c6c7b94df79bee0ce26ffc33b1bfe09ca7eec60504cd3f6e18a8e071f653f6623982990cb10a1e14386909faf026c18380e702593f5604b81329fa70a8c0b481b29fa30d7c212845c9f833cac23c8dc11f813f3e11880f101913f36224845502313f2e0ae815905153f261c480649f8f13cc68b4fc584d209842fe82389f870bc46b74fc181c234126acc31505c2356269dc30b1b76036469d81329f7f12ac1788fbd81d204c26acc63b094218346ac4fbb894a0d946e944859aea1d0c242894e9f7312847694f8781fa030c0134f0d8c763c32374c4730dd13b5e1578f868f43190c3d04e3b89c2058a3d3ced91dad1c8623987a68bef11cc71d4421884217da1adc35b0e410e0e1ad83829f4f0bfc7d3443589f610d27dbc6771ae13cce1df8f329e6f12c479b4e13895e384a7dac327088105960a781649f5b03cc7d64fb38cfe0c544a74fb18d0a0bcc6db4f0587e60fc41c68f049f5f051c0984fad829636b21f4c497011a0fa23ccc63b0f32351a6a9c1471aa53eae13482610bfa18d27d4c35d087312ac07484389f4f1ad47d2c6270d413e8e236846710dd3e8635c83549f3f12c40994f2b89563caa7cec2fb06a93e6e1ae8f2a9f331a2c24b4f9781be04b2293c52710f13e5610e8354838f071c0f44ccf88fa0d741af8547199d3e4e2588361084a1a1424b4f919d6e3aec422cf9107f210244224f9190ae0ffc4214ebb86ba0d8475d4f2b88f23caa7c7c58906121a8275bc35d06be3ada7c6c4ab08713e2e23f842506be192407b845c9f1333e416e4f8782d2085c0de4f8585323c4a7c1c2ef1f0305a41314435886a0df2447c537111d157e286855f09b13dfe6bb8e009efb35dc3574ec588e63b143d3437f808a13dc1bf4f7b881a299a7bcc5e1023d2036405880d09b125ae2d6896a9eef16b44b64ecf82ba056c16e4cf9810e3b3a0a8c15119f118562fa86149eeb30d42944f73867635243584f6f9ede331a7b8c5f504513dbe36a86f49edb13242cc4f6b894a35627b4c55303813d9e2a785729ecb09840ea8134859334a47aa42c7858e0b227b1c46914c93d860288f509ebf01440c04f5d873a14aa7adc55503813d6620883fd081a2a7a77cc4e10b96140c77c81629eaf172c281852a9eab014c1048f509ea7086c35d4f518a1205fa2c0c58109b13d3e2c486c2810733f438c80829e9b014c283817e9e97022c2dd4f498c86118434f4f478e921bfa7a2c5c1023d3d0e01781609e8300ac6634d2d8aba074c6964d019a0215ca79fc02f198d3cf625a84b90ae53cee0a6812c9e7316b43574f3785f204ca6cbc5570b29189623b84a90c4a365a79ac5b307160fb21bac4a7076e160c1ba83d69e67029c0484e5f895a397a798c3a709e600fc1be4e938cfe3a4a797c4af013e04d20e3c1c7039a021c0f845418a8219ba796c03f09e60e9c1bd4f0b8c763c2a795c0e108713ca61348f27818a08e2293c87d0a4e2132792c2c518f1250e28c89429e47143c3274edd8c763b72790c411083623ba1d5c3a903620eaa78fc14902653c7623584b29e37151c6af4f198152029c0134f1786b614141c18f158ece14aa719ce330a55350e0ac8157036d1e6e023804b087110de23a84371a861814065879a9e2711cc085479b8c7a1e6a788ccd10d493c3e24782da9e1b19dc785c6571b8a1aaa784c58d028a3c1e22c80fd07de3c161df80268ab7156c1e04f0388ea0ec2780c0c9004d3bfe020804508713bf604280aa86a70bb41a94efb998e3be62958c358e921bda614cc35186e0b146144ef7889e11641d74ef588362322779c6430d3d358e24d8d629de3190c1394eef82923bb2740ce8106d13bb62588305026135366a684b29dd71b543b34e2581fa38926e9c60d1ba610ba774c4d10b313b9e17681309dcb1bc436d4ee38b1207c276cc46b1db13b862c481e89dbf012468b4edd8c8622ea76dc48309653b66232847311ed1446288850f08b93b5e47d846d15c53abe2788eae82a7054c0b24ed581da042a769c36508613b4633b8e150d593b3e0ec81109d9b085c0f84ecb838a1362764c4650c1a128c48f479b81da1e6a763cccd1d8b37147004ec38c7a385470042a980f2))) (q (ReplayFast.packedGroup 6 0x184a1f2c44307c938460658e10a197127c2368fcf2195360607980df05723602873c2a70a5d439623585771f65438e1938e209a1b1acc68650e18652388286fc0ed052e042a86ec2931acd436e31d82991ad11a9614c8de085ef1a1417b86a4a1b318a4277866a8d931b243b450d789e60df286ac3c7072e0da2616cc2f18a20b041658c2c985f0b041628c2e85930b2466350d398822f740578ba6a1a317147b350cf8bea089a85dc4eb0066331a383c26f21751bfe37f8707219b05fc00281c0a1970a4c6f24ed585263b526dcc4711b713c7e180809f1e3d43263a58d751d253bf602b8efca18f039c04d8134a18b030406850c3970e0e6465650c18046005405050bf8042004c05043f5877a0fd200fc019003e02aa661c5cb0ba2330a85ec1e90d4e334c34181cca17734543758f5f0976089a85cc5cd0b92325a822c4af076e41127f7c1231fdd42de26d8507073a173c29550b581160732859c00f01553cee10a89908f3305243cc4db581e63cec6da82fd01be04fc01c90b192a239ba3ccc4ab01d21e62857c4730532195a498c0e1029a24c2856c47f0cd942ae02981fb02fd42a63218276a12f12c434282f90d493e961848fa49b130c5c6c44f738b5a0c6c1078f72a1031d2c6ba8fb30eaa1cac6e4874f053218ec076831904ee1ac419d81fd045141e61cc836885770aec7ca4de586223792831c0df1ddd13f627e8264a01f127c235863b1c1638b43d285cf20c53ee66a08dc59b8a3eda1e7c3cf212d3c1e23090809d2b118c7dc45678ace403a691c27f059e348c72ecd250399188e2588e5c872303b41c84437852e10da07cc0f91e0d15f62328e9487731a1417c8ecf095e114c3238645092e3e4c2be83b90c4514ee1db86851d9e14ea827c5191a7d14ee2c3904f0a761a9c27d90788c47188c35343df8b160f7a17ac2f51e5d11a62348461153936666ba8d98a14f0d841ae83dea14b19dc34a50a38c0a1dea850c5610b6d3fd61db8ff4a13f127c24d8ae89fc70abc7f1477f9aae11ec3bf504f8d1216c4827509d88da386a827c3b7209e36ca814c46b2051426e27c81690b31426628a864ea12f0c2c25880e90c6239d44a4509580863ffa849c16904c1424615181bca11f0eec048508d8b2607ba845c41b13a13a862128ea089fb13f41305089880a298a843c417210b106c5344fe582ba3f92841c3071e5d338633c849f1c36338434a5081893610ba83fc429084e08e2776c3b71da7413c1fa4a13842a24aa2dec41b080a284a2c1ceed1da515e61db83f08a770edc79a85bd0b0615e429d43cf8d0a18c41e750778e621d8a38dc71b0df50f3e257842320ee03a41e7843ca0fb0364116507b876e39ca821c3b70962164c82150799e6a14ee26c83b30a7541de0748d9c846b0c2c31880e91cea1a82064c235019101ce15a8072a0eb13dc68b5071a0e2313a839c295053222da21ac049086941c6620833318a940a63c390290f1d1d663ac86fe9f9f39dc394479f8c761e7a06bc0d71f9d41be23587230e5240a66ba8753205141b64cc82111475385631d8e151f6541ae6d18d069f93060c7e4506982ba056c16b5067861a3f52832c6bf189d3cee06f82fd1e75418e39d86548e83382c3a08de8a0c30c3c16f834ca0bf188472c4b6f8b362dba82ec057004d3ae62328eb89f7711bc7dd50299db6253a4a5c94b07b138ee107902881c738ec6948e2280e701cc07181148e8f1d1c3c0505b99961d543958dbca0b313140134dcf85c2373a82bc2150671353e1528d4e878333241e0505581963b22829c46b1c3537a62518de8a0a30dbc795504785ea411a827c451092d41362518d849bef0b8433c8df70d25412e6bd8e1aa09312bc823c09f026541162c59043813e0f72801c2b52005410610789baa07f0d9450a4b2f8616400a580cb2f016e2c0281ecbc7170202b45fd503b842a275a7ffc1d51ffd40e627b8376a06f12c417c8134a06b0b7c19a47098c5e187c26c420b8e12082a678ccf10cad40ce16d90318ace0f02817c22b1f053f861078fe0a05b032c09a435b82fe0d6c37f502b82d201ba687c2a31a1d40a610a89dea04f085455b50258452408e393833a9f0b16244a44d418c7a0a5432b422985321cec6d487130e4233347c28d4104e609dc2fa80c104513d3e7a789488e1b25dc1088914845308a43868150a03703a480d5021891e04d280fc26909ea3eaa80ec60d0d25406e3198d04a03318b42c786a6a02f1cf41f2500b897e402a7ccc4d509a60d847cc454b898a13342a54d21836634840de491f88ca247a80ac2af01b7085c1aa404b8096036a801c16904d13ca679482629ceb12ac21e8d07200639d2809c4bf0c9d40462ff864ea01f023c0e64ee989863ba2806c15702b6079a6f4c4651bd13b360b48ecca01713242ca50098aba0732803c21b06a9312e2fd868a96df2dbc6254c118982134431a4b6f982204145b74fe9836a3fa40de4feb83a23ffa141c4fb008a345a140c283050211727f3c4ab04ae3f9a716cfeb0f2e38b2802c1e10b35400e27a84f70879400626184d10b293ffe04380a09ffb070c16d4ffb89563f9e6838fe69ff313d431a4ff7852e18f439d8713199a09cc302822104c93fd61c683f49e2b12ac24b438387063c527f9c4ab08790dc61b881bc9fe316fc2f847778eee16ba7f6c57b09b1) (q (ReplayFast.packedGroup 6 0x1fc6811810e8e5b085414b80ed0c7a0c641da8fdb204915e630f89ea886f19242a282ab0ce10ed614c8fde858f25ec396889b058e01bc1da8579083625fa1dac2c700de1cb444d89810532246c1c1c20f0636286a163c2c71afa24ba163c72d113625ec23682c7130210ec4ba8ccb0eaa1cac15b8437076a18146b180cb070601bc14985790fe50e0e4bd814905fa25441c1443792f6105c4ae43b592f625d4665874b1aea1cb444d85491a6219ac7008941076a0cac2bc86c0876b01bc7438dae858f1cb444d897b082e25741638975086e0e0e2088964858f1cb444d897b082e0a5c31e846d01da1fd43f8841f0936332c70c874b0e9e1d540348dc90e861cec6d4872b199a1c8478986050c1e1414065842d189225043fb806f062209cc19b833b058e085430383b507051fde0a482fd0fed3126396889b052e03b43a78da91e26032c39d8ccd0c0a0bc4840806f1d0e1fde1578fe312a204b47448c488fe725fc6c4891a8e5b1fdc0378fad12821fcc497897b0e5a25b67bf8cca8fef1fcc497872d12f6332c3aa872b0632051c48d820f0676448414a89808fe738847be82ad08fe1cb44bd8ccb0e9635d407987f70fe60c3c19389410cfe246c79c8147027e354c4b680f5014e03527becd7d00de2604396897b19961d2c6ba8411082e10144b2895d12da41ec48d85a10636443a396c97508f312ac070872d08f2051c7368d529eef151415b81ba8af315e448d831b12f610ec82d89748af325ec149892f1ae6250418a867f087615e44ba85a11efa332a2bcc293125e35cc4a0867f062a246c4bd843b20fa25d4665874b1aea1abc7bb91230af233544a9512392f61fdc3f980a9014e105c013895d1e3701dc23d8f1aa2430a4c6c0889a823b01e408e511f81e644426f0c2e11bc1446e0379117841e245286cc67705c20c54719cddf0d5d181e30786071c6542862d28914821311c40844f3b9e7638c408a507982b2055c0da506f89f63a8a75fc4ad1d7d41466dc8956a0970c8418e890c9f833c9c0d182689dd3068c13147058d021c147744ea78c4e3a9a7c4c6271d4e0d527b8c02d20f13cee024837886a705241a94d9d9f123672775cdab1da93b4627785d70b2d16662ab85db0b313a66082802900d91b5e68a87670dae3d7c296829700d9349e3a4852a806b00d4693470781821c1a3c0cd150f013a2e0608f709d1301141bd8d071a2d34f62f28d3c9cb300fc73e4dfd8a5a3bac0364df1871e01ea664c59b0b3212c43418cc88c2b10b401a80c10c2908a631e82289bcb3f041bc4db788f619241558e889b2b0a647ed4d939c4a117208ec47f02390f9633f86ae857b121c1f2411d857a0472511c20f067128861078295143741bc19d4a1785c2412c19c4a0b852a3792500c46513ef183431d8ed093d71a0472c4235896218c4074843d061636dc11a86a107a6408245cce8b1e390bde256859305ed1f5e3068d628d2737f408345bd8b421aba17aca1b0fae288434986470d26115c22982f5144612c420885bd141642846d947d78ca216f434982f5144612c488d845708a636cc6f885150d02193a349d11d13ee3cec500874f0e7644744fb86931442364c45c829905ea288c361863b1fb642bc3eb89ea9403286c17a8a231996105c50b8e451401364e17a8a231427051c6df492b828e3602349ca1b05ea288c21d8627142e24ac3aa872b0d260a44698841714012646313830b0d42365486c8e990cd524ae6658a1a8d27447434989f685eb44744fb82f51442286c8288e388fab03a468242f5856e447c45c911d13ee286c50987550e560bd451082990d273cec6c9899085eb286c509874d19c6447c45c846d093e10ec50b892b05ea032c2188363222d0bd649591211436447434989eb0d1a0bd45058409140211ec3ea51219436284c3a58d75223a27dc31b90511b8d447e0a3911e8fab15243ea511f94361a4c4f5892b0822411c505505186362642811cda92045284e70d8ccb0822105c2368a171416280482888b88d2744744fb911f224244744fb82e10cf2051c50d88b9093e11b4259874d0eaa357439586930d2a0cdc19c86050ad60a441068a13060e05a4134812303e1448688e89f7062a0b8415f892b060e0ca4628511f8626264288eca1b22363c7c495511b8822282a88cc14d1b693c7e2578f1ea22f10442de8a0b076e4456257809f07b1253625685931299411e2579046a22712bc099428582ba0564142507989be41e2004c009000a09bc11390cd8976060267ec5090aaa080c86647699a2a1c0467e84b90ed144460a3813ea21f18ec358510d996631dc1018c6ea217128c6e8c60d1ba1442615a8ce780f2339a07ac0f51ce1380e70184b28397072c24b51078c4e441615b8e7ea2070a546b3510185c224fa87fc0210155247e250891e9e77083c79d47338e660252717cc111c5d35ce1938d72a1fb0c6c18a890ca1f741bc19c50f9842e245287bccb50ca632ba7fecffd004d43d62d88e72a1e712b42c9894886d700a426e8399085a0dac83b852c9a5300ac7af8d29198d43c62738f3ea1df07f42d74fef88da1a7a07bc0f705113e1e0a0814301ce3fbc7c3813301163c3a876c32302920d42875c0e71fdd43a60b48fab00ea12fc7f44d7f8cee35fa7d2c5890d663e9271cc46b1c7139de7e783388e8f10fc73b46138e8e) (ReplayFast.packedGroup 6 0x101443e43df8c1a21ba012c3df055e35f415f802509aa08e4011801d015605246be840f0286101440788148c4b36543e043df8fb60f7c3a288788b6b085419d4527852a0cea1efc7db0a4e1b341ef87c10532103c31d854b9ee620021efcccf07bd149e31286cd10fa103c1ef884510ea332c3a58d750cfe0c5479c8808880703a4254835d0c6210f21efc3df081e149c4268403109d149e20783ff0c4a0f7c2a5852709a6133443c840f0b6a1b0c2d18cc08e8b101c20743df881e1d1442683f910860f7c3ec4745881e0ffc3a2485781d23fca3a2c74510be0f7c3f3484b894e3e6a3a2c3f7081d1b36366840e824304843a2484588ea3ea21efc4af06ba0d8404f83de8c4b1f6c31248339afa4472312c40f0c4a20ec419887f1f4e21141fe885e908b164c3f3483389aa0afc269868d0d16189441d82b3081e009417e8ea11afa05242578239102a217c40783510d720fec43c481f98a230bc622480f881e134c01184cd003a099405285ad0b7e02ac0c4880e902302ac0a1480f97fa30041378be88ffb03cc011801d13051b36202883a8c4b1f6c31286cd0f811f6e202840e8d9b0cac15f8f8b21c1189620784d5057e134c312868d0d163a8425782e10cf21b3442f90dd102a259423d83f710991b3618a84d5057e134c346868b1d4212ac7d184af0cf2386c865874b1aea3ce436683f9101d1b364b2847b07fe1fe2312c40f057e134c26a86250d163a84257887f07f2218a312c3150cfe103c36687ab0eaa3ce470087fd1022189440a884d08f62592312c35d0c4a332c3ed4811881e0ffc40046cd881e0d7431283150cfe1b34408881f1096332c3a58d751e721fe240fc3ff081d2046366840f08022132366c6cd0e560d743128fa3062a0afc26a802508f6259411c8811102a0a4c76a833701960b7c313826702d21f9a408c35d0c4a0c542078f9110221ea43a98ccb080621ca408ce0105ea1ff633f85a30d5d1f6e7c888728f7702b45c343d786ba0d8425783d6881f246c3dd840f1066134c26a886708da1f6c4368e1b0e961d3c6ba873b1f6e20443fe8865103e21ac3248d73114a1a2c23d8ea1095e211240fc2990c763ae23fec40f10661f6c436891b0f76219c2368e1b0e9635d47db88110cee03fc40f886b129e0c6c3fe481f88ee19247e847db881e20cc7c9881f10ce1f6c432849b21ca21ac665874b1aea38044088627054e1ff474988690d6639fa3edc40f10663e4c40f83150cfe246c3dd886706ba189443590db21ca0b7c24e87db10ae03a4797491b90ce246c509886c9237246c4358981931a388248dc91b10da26047c5881093030d74795886508c226023bcc3191de5103e3bc840f1f2621b2207c1490ef23efc43381490ef20bb420780cb026212bc2088856881f103c435886510ce1f5e23587d68ef3219c6be8811103e103c435877909361e6443249838156444248dcf91083621a2207c4d5004a0acc207886d0d6a3a946be82390292246a207c40f103e219c6b98fad10221eec3218fef06421ff2207c68d10ce109415f8f99095e215c422840f1d6e21a24c0c7fd12eb0c8477949658c92229607f8fd0900b124c22e47b38b0a3fb2132c14904c90c960578c0484cb1ecc192880504ca200e20d82f484cb201440187b30c8609944528d8108362772132c80504ca0c3c7f748a5883622aa402c265100a128c4b24805861e09943d989d7064a263c3218dc70f463574191899f0cf2200c4ec868d122a0c0478f89c50ade1a4430282b3100a40040b48f28900b0c0487c81691d9a09a413181e9012e03643ba480384ca19443468803114a25d2401c26510061ecc187900f0c1a1e6484548038f66099418789d70c763fbc4558411138e3c7c6da42658f321ecc191832504ca275c17a89a113a2277c4c089dd0f662014401897e9303126c3bc497f85661ad44c842658836099487c89db13b224be35a82ff125d09961918325061e18ec4bf89831302106c4c7899f21f2380407682970cfe1e94761879f1b521c4c302852105fe42a4139817504420abc0dd8e1104c9260e2358465139d260620d8419115226ec079910892ff106c4ed49318bf2404c31a400d801a42ca3d9c149064625fc3d9899f0f320c8c4d18325061e2674498849b06460c944c18eef0196037c44f894181da0a5c7898dab1e3924c64ce89a308d6260c32189a51fde1d044fb889f01960a4420b8d5308fa26623d9c97f064a1ecc49882fd01be36d41588dbf043643a2452c2fd01be0ac46a9895108fa228e4e2840d137503960728dec8f6b19fc4a78d771e391ece17e897f130225d44a087b50f66101420b8411114a22844518cd712a2029c0548df492830c944a089e1132a1de424d879913a92506192830f131a25044c9498d861e38e24bac325061e263c4ec88a912ea276a4c0c6b712fe12c44c090f906aa39b47c78914930319fc192830f0f32260444e8993131a11b44a7849b0aed260625886b7130239b47ca49818d6e3e3c35085871302127424d89c293031de448c497f85fa0aee35c82ba92f70acc7c4443f9c3610fc6e3497588e60a5c4fb89658f32273a4aec30f1de525062368ef2925f0acc1aa491b8d6a189c17f866b1dd20d5244dc2111c651fde74f87a888e303b423847f585260a5444c47f382762fea114c2290e4d11c603584710526)))) (q (q (ReplayFast.packedGroup 6 0x2bca003c00915f2091437686eb1a2a07e4148815f00162c7c0a7800715e601447af817b0a122ca44ca8afd03f62c6419e81df1b19014e05f8af2800f06bc58c822302fa05ec25d800700a6089c57e8b1b02ba35da111c1fb199d053e0ba845308aa2c942838e231ebe001c0298af315fa35dc0ae8fcb1636088c0da82bf0e05002e0058b08812713c4713400b85be002457c82450de61c5c3768d1500160a6c0918b070eb204145798d7715fa014c711817b164a07ec0d78b18801709141798b23006e1bb468a81f9092211441998b1902762bf402982c91c462ca459285df1ac5002612282f3164600dc37a86f30e2e1bb43758d1503f2057c0a78093096a002c16f836d165600241358b0906b20b7c14e8653164a3a1c0d781e6801312d40a781f9048a1bd43768d150dd61bcc1798b23006e002c148836d0852109c36e8009163608e415f8b2b0e3e114c22482e305ce0cac199868d0d1e2c645968b270bce06bc33786bc86db07e412286ed1a2a1bac37a86dd05e62c8c01b814f0016002458d82df0126122c126813486b30cac1998b1902762bf402982c91a76060459481ef0a02176c688400980120f2404a400b963e2c241ac8735024a2c1c005824716560f241b6400b96360024060800b00a604ec57e44b59a3207e2179c6f70e9207e41798af91a5e346421384231e622c9428384b5071e14ac29685cf0ca2194c5968b2716561a747fc44b58922108c24584b49aff04945844d2f83f200fc68ccaf3015a333e57e899582762c2225ac94b06f10bce37b87490dea1b542118045096a2c9479890d715e60e3c015805110d20bca25ac42306fe2c9c02285070b9e14ac294838f0ca638fc59542f3844a2c1a122c245084612d20fcc42303f21bec37782f3096b13b42738b23164e0dfc7a18af885e707e437d86ef048b331c019802f160e2be4112c123161107e65908271084607e437586ed044a388c0c08b25096a331c01b802b16463cc45794225884600040288cc702ce2bcc2768b251e622c8a0fccb2104e208940be81f91632333c5844225844a2c7c59082710976091458d82271a32001c18f817a848b141c5928b211a5e2ca41388453052211540ba828d084e10a40ae8239048a091c17482f305de2c1c595899521762c9c37a87351afe05ec0fc8b191b1b177c10f4d7f8846014c0288afd15e63cc46bb8b2315f20f341b64ccf844a2c7c1a28b211a5e2ca41388453052211540ba828d084e10a40be8181000e35fc58d823905de333c10f4d7f964209c418f8222844b2c841388453052211540ba828d0926109c21482df05b608e458d82c10446089400390cc9a6b34d41a5c34b165934d60ba829105be124c213842908a6115469a813b05b60a345908239065a09c458d82c113c534d629084e702c61bb468a856b05220b7c21384530916112457e8d3500a63d545838e23165209ac1378b1b1e4e0934669866f165a178435e4d7780721094214808520b934d601984e70922114457e82c91a6a2ca46b1c3ef023d34ee10f81af164a34d627082c91652333e2f08b2c8eb30a447f245af8a123d543ac85ae8e0f1c1c3694c4980560e7477d4c458822105c549453b85f214ea618c4bf098216da54bc41708362a5a617c4231e29118e2318dcc984b104c20d8a9487cf11441f3849698430cec6a486ae901b021409a4809871e39f238cc55504063d8438c81c090030b4c24b47fb841e40ea3fcc3950ff913364008bfd099a202475b84170ff113365fe880109a6135426684c51842203475d84110ff53086400846b004a0d7c1b083ed0b42386c600cd771c9d2ff6012836109a60d7c26685b707d92fa60b48fe894371794802453b895a14ea452c4a311491ff601b87fc93ef11cc86f461589d218521a9c32306a527ae27290d493bb391469a478383ae1e0a4cac5571da103d60a380f490e70ef487a403589d200d2080c10110e5023e04790309327083c037477f9d361dfa4c1c0ed1fed25961778f648b070bc42c1491b896234ea29dcebb0a75121631d8484914b11946e9487581d2420a439c0711f9121be0748fe680c706d408981b680c30624030806290db13840198efa90d304140364867895e12ac68b47fd89da3a040b2426584ca0ca23edc04506fe0f4c7818e7c8f5b139c66347459e42169e47f854b882623b2210c4e71e81103e2078c2503ee3082207c1fd03e630c21efc31b1afd0e061ef887e86cf05a403a43578b12425a012c0250fb6208c3fe87db0a961f047c9887f0e8a05246be8dad102a113c31e82971f5221bc82a87db0a963e4c3a281491b5a113c7d4886f1afa20541768323065621fc3fe87c10f5a009420783571dce25446f5885f0442183414b84731e1a169c33b84a3083e18f475c8dd30f0e1e241b388111aba0e046a384211d211d163ed8f9310fe152c3fe87c108e620ec14c8745102a18f4433886910de21ae6e28eb890d33e4c43f835d095610f43028fb890cf1f0440a863d10760a6443f80cb1d9203a443748658c1a3c32408c63d01da1d0a366c5ad06361ac22a5c7db0a961ff43e0454b90221f6c01288230d9a103c6b988150c860a4c2a548118fb620ec0a487db004a208c011801d1021213e1078845862e3632421c2ed0d720acc876481186462042407c74b1aea3eda3a2c023003a02ac70f46cd881e) (q (ReplayFast.packedGroup 6 0x2c9426e865300a60ec43704053964a141c5798051000e2c2c59183990a5a1d8468a818104de092458d4035800e2c2c01a819f163900d60048af3160e00a40038b0b084604140c581a316222c94028850709ba194c1b58b230dc20e3c6fe4009800e06845854007800e2c7402981ab006a2c1c0038b1d04a200240af822503cd00d60298007163a06ac0038b1d00a600d457e803302fa2c9458c81610dda34540ef80d38a0e42aa01ac0351656014c0048007163a057c228844901a62c2408981eb031200e41d58e6083d7001c58e81ab00a5034e0038b1d00a600cc0d58053000e2c740b080d303bf0664588418984a6079a060c03f20e900d6019817d164a13846638053000e2c7401a8b2301822c440d580d382fa2c942838053007e1bdc3a486ed1a2a00240af8423163242ac57e80d306fa0e3c2ea806281a7131c27b8d7703d50306029800703322c72031c4e10a0e14aa01ac009006605f459284e1198e1bd439a86f30dbe1bb468a8053000e2c740af842d006a0e3c0d5819916322c4428390ab15fa018c730803901a6030458d823b03cd018e0038b1d00a606640d5817d02be018c584417d80a6001c0d88b1c829f02dc57e4053829e014c58c8007035a2c720a7cb2515e600ac0b086f70e92014c58c8009000e2c7405d8af903c22c9c85b817c81a307f47b0400981a213ac0048007163a077c579802b035a2c940c48cc70dee1d241138009029e087a113c5c11eb9077e004800703562c720c4c50702fb064c588414f8012001c0be8b1c81a30344004814f1656001c58e80d108462cb4332869d1c5d05f61a38b0881a32c9c5958009000e2c7412c8b0700661d7c37686f30dd61b7c38f8493163a2cac129824105ba2c6c12c8b07163e2cb41a4806f0cca108c06882e1220224ec0aa89391d3a4312068c20d163a2cb41a4806f1656094c12c824116362c1c0608b1f0cca108c06881031d0a034c17382c106761c9c394873b0ea6332c4bc8cf11a8218e41134129891604d2004c007163a2c64004812904a62caa094cb190252002418582c68253002409484eb000e2c740b186ed0de61bac36f8251160e00cc0be823b163505f658e8251160e2cb41a1806f01823a2c86790c501a6432c30689788253001c15b8b1c8013001c58e82b7163e001c58e82af165a124c245812916520024595817d0d4e1764361417d965a0b1c35e868f0bb22c9a004cb1f0846001c58e8009164a0abc037812909c2058c37b87490d9e1bcc36f86ed0dd6124c2138451089218140be82c70c6a0b8427d825904822c8c1d58b0716360b7401b8933031224fa0bec605165a1a3434e8b270ba215c425c85510a5614a41cd8f0a8253002459284e1163e001c58e82af00de058c37b87490d9e1bcc36f86ed0dd62cb42e585031df214a415182b502fa181412c8241160e2c6c01981290313030416382e1218a034c0aa83910dd105f658f8b1d0926108c2458b2b03120b1c170868f0c1a2c9c49c82dd047e04d41ca817c831311bc249841d0846122c3538189112e25c417a897701da332c70c874b072620420c4c38f0846161c81c8395164504a6346869d0ce62c9a004cb2d000e2c743348009162206c41578af3005604a459481fd1ec21bec3778160825317743614009800e066c58e4007800e2c44004812903be09143798717031107e61a08b2c83132c2458c80b715fa2c7c58c833300ba144c0c4819d04d62bcc14d80b9020a07e457c41df82522c640048b1f0666057c0ef81e904473a1c58441df961204a458c842303be0dfc0fdc0bd15f1077e0948b1900122c7c592833302be2c8c0ef81e71d0d077e0918b07072a04a458c84e102c61bd439a80071622056421384251df200d45948b2b0a323a320bec37f164504a609481fb00122c7c248845102fa0cb45848b2102760fba0bec0071622077c594819515e614640ac8291084e10942288453089205f42ab84d909de13d427b8b25165619bc59183af0ca60e64535417d800e2c445938197164a088c2e7800716220654579802b02c21bdc36784e702fa12e42b8422388a2057c0048b1f00de07bc0038b1103be2ca40ca8af3165a17840cb8b250056058437b86cf164e108c224868f1656173c0be8f3d07860a0c59183af073229a20fdcb2d03be3de459441f982462c1a0efc5a100122c7c0038b11025207ec590832d053a077c0fc8b251356140c111429d892211441f642238b4606540bec4e102f907ee0038b11032a2c24579813b016a2bf20fcc1df164a140c2708007162216940ca817d98922bca094c34b16110026584812900120a44229845508922be4017817d15e607e459281670de61c5c6bf8b07023604140568afd16120d1409d8b2103f6091c595866f0ca60a8414f8317115907ee590829108a6115458d828904da227418d88b083f300240efc007032e2c420bec009000e0654588414f8bce2cb2004cb0902520022005cb1915f202e4579400996322be40578afd060e3a1c198813b1641001e0fc8423000e13b427384e116462c9c592837f1e62346457c400783f22654584824503f2001c1378b1b084e09ac2148239059a2c7c15f86f30e3e00243b98b188013002c12282f3164600dc57e81f9000e09bc58d842704d610a411c82cd163e002457c833f1a7607845938d35035e2c92005cafd016a) (ReplayFast.packedGroup 6 0xadc2a2866e85630c64236833707ce437212ccac105da290412c8a710562051c1c888eb05c22b1c4af89c3041e106c5618fa51b2a2b12172c46d1ae20a4c1b680ed0f4a36a46f142b184b229c41d58ac709622b0442d885907220b7c098813312be010404b824b06a10966560825911d6105c54982b105c90d462028aba84b30bb45208ac11afa281c321831d06a22b146ed87a51b520dac12c8eee86a30bb45208d7d140e0c743218ac106a20dae7f78ac686a3216c42c897e85db2b041b5841d158a0bb4538842511d635ac1a88a071442270a176cac1083a2b141b5885b10b235ac50382ed158e0ebc71c42ed86460bb47c38eee883b0dac20e8a71084a3604475442595820dac6b58a070632190c23682931fde2b1c6dd80cb1daa36a44e187271b79107620e8fad11d51076159836b158211b420e874b1aea35cc1228a070d722b0c3d089c2883b2b0470d8e97158d0dae1b5814914e10dae20e8ac11f6a35cc5638ac506d638e220ec9c3140e0c845608149028e29c4475846d0526083c1b6833b07cf120c7e743af8642270a1c8cac10722281c18c83af083a29041c88a07084a19dc56382f9090612cc78e841b08da2b1456188eb0d66051c62a4391883a290407f83271c3e2b042168abb13860e44107831b158e43ec258868505f22b141f38b3b0c9234dc622441d883a2aec216c4051581107633f8ac1084a10745034425a2064374562892b11d5107618a867f188a03fc4e1820f21f638cc56285a108f6192470684911ce50ebe3aa872b1446270a1d5c39113850e6e33b90db093e11b46b28e1b0d3e1d2c3a6863f0c8235d46ae86af214a138c2a7861287230e44475831b158238e44958ac48723083c18d867706da281c1cd8299158a0e4419c82e11ae629021c8c31b07210e6e107831b06760e4639187291aea1d4c21f8ac086db35c41498e0686d70c6c4e14359853e42921a8c30f1a890d2e047880085f70bec0e3434988da380a1a2c5f90c9d0d0e225844d0a3d0d061af836107da009219fc5630b7d0cf61598e6285e7128423142c9806e13b416442e9897e38f208cc217069903c608c80f11f890b9606f847d1aa50b8e0538cdc859b132c68e417d903e30b40be82c318550b2e11986028543164c1ed429f89c61bf214ec0f3028e045a14dc33905171c8c394826d9aea1d4c21f425d841e0c5c6ff425b9b52260c12cc0cb13ed095e107831b04a3377c705424f994a32041978ca88017002c3fa892c84973894738891a848b0c8c17483508487170c7b3423d89ca00c41b4423b8b861d72113c08b0155089611280b7017e2d6a112cb6d016a2f6a111c6db0de2059a0fdc4bf1ed907e6040871883d72abc1b28ae083c7164c06041df88ee11720c8c4a71c2d06263d38ed908c2119c48041818a0e1b220becc2d1885053e655814f194105566d489f6829f0b2c63b414b843201ba08dc46b08c22ba2082c94318dd034e18c8e07128d014e33f8315066e35a43a3872880530adc2a0400b85321fd4445400983ee3d6a003c0071616002c0048b1902ae053c00481fb1631002e0058007161600a41278b1c806b41dc295402980522c9457980071616002c148825b160e041422484550236114c12e8b2b0cde194c0b4889880532bcc0148af9001202e458c4029800e2c2c57982910016114c22a844903c6096c0c88243160e046c588828b16360414137888a801700a4112800a8053002c58f80091632001c585849308462c1c014803506660b8458e823d04ae0b74595868f164e07941bf8939085a2c8a01ac053000e40ac585402980a62c7c0048b19000e2c2c0148b0701a6001c585823d1636124c12b8b2b09161a9c163800b000e00d458540d3960e002c0038b0b08460dfc59180d3047a095c58d86151655034e0038b0b00a62c7c0048b1908a6115458e833301a6092c58d8155031e2c44145826f029627e20aacb0701a6014c58f800916322c74199845508922bcc08d810511b6052e34e8b2c81a72c7c0048b19163a0ccc005842306fe2c8c0298b0708aa1124595817d085a13a446980d30235014e58380071616002c211845508920cac1578b1d00a6092c595815502fa0604591842d09d2052c0f280d30236224a069c00b00122c640038b0b02ae35dc0d4818f15fa2c94588865301a61e0430b414b960e001c585805304962cac19582af163a05540be8181164610b4249842309161a9c47e814b1f9906060038b0b04962cac0058b1f00122c6421384230852012c1bf83c3164e138c2e985750ede1dc438a871f05ca0afc11c826b053505f658e80091632001c585815700160414579814f9aee053a0aacb2b0656002c58f800716161a3c59381e50445014e58f8b0706560abc58e8b1b00a609b416086c702a900d621186151646027c025400b801600d40038b0b091605a4157818f035204d45928b11163a001c585845308aa112412f8249165619bc58d828b0ca609bc496400b8012002a029cb0903f22c8201ac00916322c7c0038b0b02520954014cb1d066640aa004c00915e6001c585803504be2c1c014818b033e068c5888b1d164a0144283805316460e6443486d31a2a0604137824b1635014e02880071616097c583802908461b841c7824b10d21c1c58d40358012001c585842308a2112459580350316067c0d18b11163a))) (q (q (ReplayFast.packedGroup 6 0xac0358efa840327d41908cab06ae08640b48a89190e12947058a01020a1e8c53f8c771aba03a41678fdd1a8d0476056814b023a24ac15b8ca71cfe1814752820112520a4c2f0829311da240c3218f6a8403151465786510b8212d40b4850118ca07ae2708568823b02b40a5811d194e23ac07981471ada339c79d8cad0c460a544e6411d856a170408e81eb222e321a0f5c291168208340d5819f035a064c5c38c65195e31bc028802b09c2141c0b386ed0dee34543a48e2302a214a4295831707260cd439187051129047610c8c87057e083c454822913b102b60a58a07015a28844e58e1f0152029c193906901fe09ac2cd87fb190e047406e86491b6e0a340cb8195195e2e1c1ce840b155d04760d5819f035a064c5c38c65195e31bc27085071a510376193844120fa0a8c2c186c901ce03a411b90590c6902b60a58a49015a1fec3288c870422080407981471ada11fc6a9811d01ba07aa108c1ab033e06b40c98b8718ca32bc637877109c2141c37b8749073a14b2100c0ad14923a9415b8ca704020bd44c78591143d080652082930a9502b652487fb14e202b4653907313b22bac1088a1c815b166c0b48c65190e06ac0d68193170e32bc63787710a0e13843768d291a2a054418b8cab18aa04ec602820118ee07440568bcc94e303cc0a38d6d00e644240f54a49940e28865498a84940f166c10b835291d741cc48082931439228e6968c048c47282481f89fe86cb29cc53f836514cd07ae6f28cad081607ac564459b9686188c2cd414b8296321c0fb8a2103ee23ac6be8a07135d07de05b8c04829707dc0a588a3144317e413d48a3914623ac6be8a07945a0c7c13dccab041304ec62a414b83ee228c4758d7d01fe447c0a2814b180a082410c80b1016a2f347218b8684133014052820d061e0ce43918d75140e29247d9867f1d562b6471986371aae082413d4a07980a391c2b38c77016a08045c389eb832a31ba451c8eb1afa267c4d783150cfe228c0a38d6d13d6273c4ec910b1b7e276a451c9af1152436c4ec8db71145270e8618cae8553159485a41f79396281c0fb8a851592270c3fd8c87081a2abc5108db70552329c575829911fd270e52b867f150a0bd45208d6683ef102c4758385140e2a4c3fd85f9195636dc62a833902761c8c6028cd507de35d41de856714e216dc63b851903ed0aa60a382a88817102c4e148eb940e23aa205c40b18492a4e2098a7294e3267c7d989d891d70ca465585f911d626ba520c29505262bac49588fe944306b40d5819f032632bc5c38c6518de13847a08c3500c5168e2d285a29397272c56483fd15ad272e20989ca940f052462a49eb88fe10da13dc27b18dd27365658ae306ca2ac20fbc20118dd07d660280b1179904160f981f503ee04122cdc59b132a32c24e5c4071579270e20c8a9493571294852470b8ace1c2a4cac2c712ee15bc4b049918aca1a2a4c1ca2b14621834519497f80720dc22d1c5a31399257e190894691fb16942d189aa8c2f084c30b481187662042475c31f064227a2325ce93134d08de32582371c1122c610d8fa08453263c3518228913b05a410c81b6845303b414c8229066d226e31884a91e9e3ec20b5c16b0ae904166598105180921a631e82950cb1216e115861486fb0df4150485982ea06d20bbc6bf191903be0bb80ef04ed207e31e829519e10bbe17787b3043205a40e181e890233b2c16d47f586320bd23d3c50921dd1e061a08f04805318a40144773860e431a121c4db04851dc60158166847b0f3411e42cb8d0e0b2a3afc02d13d51d7604b8cc88eb30bc46ce4747a0d23e1a38fc2b713211c6618d8a208e0b11cc40846a18e0a1a82129c6b31d4d08ee281823a81cb35e412980e48e2f1a1c82f471587c61c3e10485ae8e0f02bc5b54443814a110a339c2311b61121e64680af180d110e2d6831b041e1a3c3398e330e46110c24390168b6308ac70444b98b62071425c4703863219dc6cc8fb68dfb198466d46f3842a083c4e8436d86320db2375c6b3220d18e618d86388dcf083c45446df862637da369c649054e19ba366c3ef00491b26151902e8c27184c13146c7841e276230ac2ef0c291a8e18d8319131d1a3e18d8a228ce7377c36644b5843212d2332c5430f25194e1558e7e8bf30c6c2fc42bd863616b436682bd1e7118e6107829a8c2f169464e40f78c9203da108c7a11a920842184c3091f010ac614982b08c2b05a47c186139b060982301c67f0b0e276a2fcc315133d178618d83191139172e0c281b48b23169418d86771135161e2d2831b113516062c885808aeb12fc29f8fe8866332ac1988ca68ae3083c48c45178432145a2b4cf7502c5084610883170671154614986e71da9150673d80a9004d145e2c2853f0be5144e107847305320c5c076863d08e20cec12e8cf10e461c9c6e4873b1b5209dc7ec8ed502f213747458d270e1d13ee18c847089eb19fc71944e9852a3622271c17904ed12ee177909289730ef42b442898c960a2225ac54517d1129e62e81e1174d118e181900688932f1c05b8ba4887f10fc56a85a5139510fe2d685a313a110b624a82d8884b123424a86a2868f0d1c653441d8626288a1cdc31505c20e6a156c2ad0c9242b21d7c31f0f690eae10d8f9c8723352c6a0436b8ac6145c2df435184220bd2176c45b089e) (ReplayFast.packedGroup 6 0xd7406a8e64815b31943b88b87032a0002050c1d1039100c600081a3000232c40188089835e2e1a018cc6509ce32cc018800318dd00c67a086ed1a2a3d847aa820704f63012001c1970003321c0448caf014200c400182370012041464385d507860f4c656818f09be0e5463780ad0a0e31dc29582b50ec21d8c68a873102fe00041b440a198ca321c0448caf000600241e1814a8113000c68f8031990e32cc2e68003046e00240508031195e022463b8555020a0f4c656818f072a137c1ab8c6e811332cc05080310be2000c11b8157190e17341a080091686075c3c184ad0e3e06944be8ca7011243dc34d825f039640dc1e888008143000c6438009078631940508caf029702f45e6811d87a61fe465640a198ca321c6598003046e002405e8bcd07a633e4656815318ed000e64381051962028465784db190e1744001823700120f0c0a5818f18de141c05b811d180a31dc0ea859e829732c4659854f0142321c65785d1046e000c00483c304861dac3ab818f18de1e9c200823a815b075428e40a1800600c60d482368007321c0828c65190e000c6578cb10ba6139c00483c3006231bc28380ad016e32cc60280a118ee04762a981f31d821bfa050c09f0b3d00c66328c87000617cc65882370062413c0f48199016e02241048c04806308dc6438caf0ba6139c00483c31966434411d85030ede0e3c1ca86f10eca32b40cc87ad0a52329c01990f7086a3052001cc87020a32c464385d30012319427383c3014231bc0568cb3016e30140188c770aa607cc2b9876b0ede1c043788f6900061eb2018c0310b3d02b627390d103fa1dac3b78d150de23d4400087ac8143067411b4089990e0cc41a7806e8063027c004c0ad006204745a1800903c2052c01c80a102f232bc04480851fd631dc0c085db200a0d940fd84b11c8e33b20c0cc05196617241f18555040a16bc4f541798bca13bc3ae4009829600240f28c87007205e2004c14b190e00e40048179814202140fb400982963194643803903b2025c63b8181195e1754004855704020e3c0bc8cad06ba0dfc27b8867072631bc0ac80590a320d4c83584d90c3a16521c9c1f307250d4e5a1805906a607da1c9c4e10a0e018c3b087631a2a1bbc0bf8001198d0d4e0ac85190f6641ac2fd83e884033964656839502f1002665784e1190e32cc2f88365071e3d5c3b087630e021bbc0048003198d06060ec8c771e5a32b40a98cb30bae0d941c78f2d195a05e620887fc82a7054c3768d150e0233f40ce8c6e829708dc0f0814b034613e40c58caf0b3232cc2e48cb318de010c7ff80a118ee44340428555180a0f8c2d7414b98ca052c65784e1170e08dc0f08b43218242fc0bc83ad008a13dc3ed88671cae0e1c2ac8e050b3905e61ce836502f230942ed8cad1966140c29587630e6210447b8414b846e07845a18a1b06a634f208ec0ad0302052c0d08c6519620804273811d0ec61bbc0b1420192a608641b2414b8062060405682011962321c2e980391ffe31dc2a98393071e06a465784db06ae052a1c9c365035217ca100ccb1190e31940c08031015a08041c785d3072632b479685f3079210444b143c9996231946438201071e0e4c656807106ba00e40f4809702b6009c0fb8393195a3cb46578b43082208ec62a8cb3024604ac7a583e905aa36c21c9c3c70ff908066588c65040217cc1b2c411152d08067968cad078e105c3fe41818062080411b8cb1034632bc0ed80431fd6028463b80850aa630140c5818118dd0d5e0f985070a561d2437f4237990e02fc5c34201970e02b40188201017e321a100ccb118ca0804656804509ce2e1c21086f70d9e104420d8feb046e15ca100cc6509ce2e1c0158e830ebd00c65e6820106ca00c215ac1f30297063c637403198ca00c465682011e5a32bc5e6814b015a0ad42708bcd005e08441ab86db0de2331a1abc4110129052e0188cad02960e3c5e68cb104023cb41e5835706cb068415a4357995e32c42e78bcd18ca0d5c637819503e217cc4b1435780c630d4878423d90ce012c0748134806300c40828c86806300c40d0820080632f3415a8bcd029608f4658821118ca13b41c783c9006108a63b486ed02c900c60188228847b31942768031071e3a0c11e43538962344a19ac39506d10ad605e8c86846f154c63b42298e660da20a5c201179a052c05680b1082e301462a813b136a32ac18d814914c10846040807f114631da100cb87032702ec5e6417989ee243a0a5c3cb079232c472c8cac823b0e3c0d78195195e31bc2e78062820b02f45e640dd8342068c4e140ad815a052c0828d7d1c3e0c9c08e80dd086e194c6db847706ca39e465640dd864e387c08e8e511afa29cc70f832720d20ff453d80a70152037208ece510432321c1518330820b02b40a58105043a0d4a082c0ad029604744d7883b106e29cc0bc83fd14f6041488f8147128a38aa082ca7313ea2354076806f13ea0c8465586430a8a32bc3288835107217041ab82191512321c2528947020a1e8c3d28c771aba1c4c1678d471356328430284dd0ada17d43358e350522138a0bcc9af107620dc54381791c4203cc0a38d6d061e29fc25083fd14f603d473d80d51b7637445444179950e27d42e088d5052e329c0bc8c870402264a0bcc1ad032606ac0cf8caf18de2e1c63284e102f2)) (q (ReplayFast.packedGroup 6 0x3f9210ec21d00dd096e07b825a81e3353c078430781ee0d9a17fc0f71dd10bf607b8d6c85e30adc25a42df81ee184a029c05309f90b2e1788746855b03dc80f407580a601d2137c0531f55084617f897a84130b2c447866e83fb1e8445940f78616014e029820881cb15dc7004053860e014c16f821101e638840a380e5061e0d6402980f703f9084602980f704de07f417883070cee17e416f90db112907f6183897881ef24ac029867701ee09bc18382df055a0c1c44a40f780a60d3c02982fd08760bc418382a70c9203dc0fe85f90cee170416f87e10fca24544b7820f1c660ce425185ab0b521c946fb8d5d0c121dfc108840d12ad0f066ba895e80a70bc4137805305be0c1c31c890c8733268c4ba89ec80a7014c137831505be0c1c31c8e391231014e495830705fa01bc24f82df062a014c87285710535014e17e806f062a19e424f80f705be10ec0298d6505360a443028399078243747f786371c3a0f2620b89208783224c7a4888a8733181414886491c3a083c1afc417122109b62028a6e848f1e5c136879c825f039c097420b8b5a082c79c412f895e04ba07bc0f7048e0d7c1788a5a86bf091c07b82df05fa2a243018aec86b3442c4b7424781ee091c1838976848f0bf418380f7048d0ab686e8928848f19dc16f806f0b0e245207bc20906be106c18382f105fa1b0412380f71c420ab418783591c722972123c2fd0d820d7c17883070836091c156893d06b3127c872897c855b28bc5458e39063e26c2123c2a705fa0bc418382df06b2192433b88d708da3544302866d08f6421a07bc2a505be0ab430282471aca0c3c07b435f84de0d7c1cc830705e224f21ccc2df060e0bc4381891c86bf09bc16f841b05ea432c70087a90ea60c1c1af843b1256332c47c435f85ea19e4881897c86b3127c1958897127a245c2368313132639da1abc4611ec50d4e0ad8eb1028904be04e812e869f0c1c178893a868f0c4414a8336866b105c2088a6081cb12ac07242b5842626b213dc70716b109c618a84f4840f128c103426f85fa07f2121c49708a619ba11dc63d1c1d08de07f8fcb0a8204fa111cb6d18720e6461d421186b2351a104c307058d081e2528258840302dc05e8b4683ff02ec5cc41fd860e01ba0fdc6090c2216ac71b41f9894640720fbc0b501762e8a0fac0bb016a2e5a0f9c09702463c020efc4f903ca16720ecc3fd082229ea0e8c8d5052e27d20e5c1cb017a07420ebc35f06c21b320e5c1cb173907460588bf0839702dc5de41c9802e3ad2043c0871b95068e2588134833f0524096419d8aaa1c520c9c6190d41064602d8d928317123c3544181891e39aa0bfc419184905ee21181de82f3105c2008abc82a71a04757855e82a3158406e414b98220ba42df41119c4a04fa082ce250289037609583c1000502260da85191fd101fe16a8601047100d64bf81bc80670aac73340319e8e0542016c70119f900262a784e71a021082002c38f06f5000e095849680030004001800503422e1c004819303422e1c1e183d3034632b4657818b033e037426f802d1ee231bc653872f0e6a1cdc02885070dad00166328003000200241e18005170e00c463b8033179a00bc05686db0de2331c27081af195d00ce63283d3195a13b401b81af195e3a0c0824031800600046968cf903e9001663280310002000c0048067006631bc0028c77032600ac2ed83c307a6078465684ed072e0da43978d15016a301462a821f006a0d1a002c003000234b467c8004806700c400185571a720002002cbcd0f763012001c0050002052c0048001006232c40018caf0066064a002cc65001200040188cb1000632bc0198bcd005e0f0c87886ed0dea345436e8095000a01fc60280bb170e31540ca813b18de06ac6558e2304e2329a019c03318ca052c0198c65031631bc044819f194d02260288507216e0e743b087671a2a1b547af8e9904de30541248ca080670f0c0198c770aa6136c2e785730ede1bc40b140038002000c0d18c64800700240008031000631bc0448bcd0a1a177c65883c321e21bd436e80ad18ee16e40c883db01763cc45c340899962068c632803318ee139c0888c050ed21bb42108088822300cc63b81a318ca06b465380891e821bb468a803580a2315409d8cab03fe09c40bd40338ac60282018c001001232cc018803303422e1c0888caf0326140c5c383c307a632b486185c909be00d47b841118002068c019410589c20f0c1e98cad006e0cd2019cc65006200241e18105195e13840198c7702222f3408ec0ad1dca3cfa088c3c3023900ce6328105006600c46328caf00120f0c67c8111179a01f40178223012904166328031000200240828c77196606bc0cb8b8718de44340fc8f61179a1bec1e986ef02ca32b2082c001035e2e1c00080311a5a02d46024033806232cc0008009078607840e98bcd18ee08442aa80ad0db61b643788701038244340cb8caf09c23cfa018ccb1000200c46578033020a052e0d08b86820b00cc65980090786090c3b78765020a42dc637410583160002019ccb300120f0c121876f0de21dac3808d15000231943b88b87006631dc0ca8cfd18dd02b60178d02806700241e182430ede1bc46328771170e1d943b58d150b86056c0568c6f00c643c43d68f5502ca0e3c5e68033180a32b40438c1500ae) (ReplayFast.packedGroup 6 0x35ac21d893b0bf2245410f80d50cfe17042a28253058e0b842518e3318a607ec6fb4399841a040c03780f707d224a46b5893b063a087c1518979188e094c1cc43e981da0c641b684fb067619dc4ab8727058e39146d48dbb01aa032c6c8439985c20b1a104c2b7041103462368ef301da0a4c15890a91c020cec08782e70e3603421aacc05027632aa181c0f7028e037c858812c825f03a40978605060504be074812f0607341c23b831d0606105c499430386060d3620b889086070d7c181806e863b01bc44a891512760c0e14c89931fb504be0378631058e11dc097893b112a0c0617086a4825f11ac24f90530e9a1d3c6ae873b1b0a376444640d592de03540978477124d04be1808147112611b4097806f05260c64172848309661d54395833b1326244a180c0d51ad6249c097806f12260c5c3218301112611b41498fef058e36ec065899320463b52180c12f00de24ac38c8972825f03543ef81491afa0c8c7d68927112611b41658dbb1d5a0b1a06ac0d51271045e2c184b281ab0354449846d0fbe1f7408b806f1d0e35f44938643063a03947f7858301ee0b1c889812f0132092c6fd4117822e0c4c489411781aa224c23681170e461ca46ba87530822105c259825912aa101424189670b7a41ea08bc91301aa224c08b82e1058e0cac4c9833b053225cc375841b12e1045e511891281ab105c4aa80d51bf503ce6df82c681ab11f40a380f3223e1f7c3ee80f5014e035403c811684f7175413d42ff813e423217ec4a9203103860708fae85f7056c76542eba17232742ea8cc0859b0b3464985c519290b362e785c9193109ee2e685d31979099605b80bd1735085e4b58918829b19dc6a841198926144470240db9c0a3c42030c1490232018418182af0d6a036a08cc06105d6046418184b11faa21f443d8f1f1f3e2b2c04d83fd04962b6208cc06105d60abc231811906563c7c0a6411980c20bac831830309623f5415784631afa3c7c7cf8eef04f6026c31d82650426046410b830f0b4a3acc3d2873b0e8a11cc16682971026205450483fd04962842166c2af1906375c16686051e4e0c22132c7ff099a0992175c061055e118c78f8eef04f60bac20d855e85d7032c78f832b0c76106c419810d0ab2271c75587a51b52037c4fb851884cb0994875427b9f260baa0bfc36502fd01866be806082ff05fc557840d159108ee2578ce3205a37a20a6c10d1591018618082af029a01840a48f1f11620bd411d8413141108ee0308301055e05340a488b1100501860a68301055e08ec08181491e3e22c413d8217202a05a40308fe90992402c17d423b8476053418082af02923c7c458892b0b4d08ee11d814d06020abc0a488b11e3e106c2088ad08477053418082af0c86052478f892b1162164413d8fef063a0c8411d427b82920c041918118847710444cd4119855e04620e4c411082e27ea0d9d03d04f602cc05c8ba4829b1e6418082af0366053443e814905d60bf20a6c1b3029a0c0415781491e3e072411d89e9143e2854504859f040e18347168cdf042e0bfa11dc301029207240c482af069a16741aa8a5b1bb608ec7624355852e0abc2ce86771c161e7c11dc7a50a421c4c10b823b02d221620e4c2af06460724122434d82923c7c157830112061f0447b88ed040e0bac306859d1c5a15bc10b88ff05ff0bfc80a41b383663c7c2ba814d031206cc84f834d110e0bac0728398869b05340c482af02920c0410b895d06990bf610b82fc84b7104447841b39e3e096c0d9821b8822283a0d9c149055e0c040d986bb043626341a6425b86aa3c7c2c18149029a0624180825a85fb405417f86ba84b70abc25982fd0e9e0c3c12d43ab882222d21aacf1f0292053418082af0e8a086c1d5834d06460bfe21b816907d209bc71383d285fb0abc0d981c99ea60d320d9c2af042e3e720a6c14d05fa085c06f814d06020abc1aa840b0d75064638581cc80c3152429b86670cc21974265826904c60f4c83f84d500c206cc0e48e4b05fe06422dcc269018a098a2d7c5af08b205122d7ccdd0209167e18e831f131d1676190831d133d166e754823a8b3331fc1628c728b233c7c3a24583893a126c12c4577882223ca2bac411141915ce2088a468ad32bac2afc411159d15660868a448aab183476345539e4a328a2a5c3ef07e20e2c69f446588ca2192296cc8d171e02e45e8452988ce10ca28ec41110c50bae0a48fd71b5a116422a844f1b5e0bac19190690596364c04b819e8a33043447742878c7619dc30682871d7113f68348ffc89f3181417f44f581ee09a43c581e885ff00f401d826883270bfc0c98fc089df18a413444e38fee1ac226fc30f0e81136e20b9088886b1b8421a8262899705740ab826288c71adc23143998732297a207c40f184513065b88c4101722e9a25cc16904cd12d615b81690c4e0c241e985ff1a6112b615b826888ef0c9c07b8e52851308bc144443781ee108626081730b0a071a205c1690aea09ba1f4c4cb09a23fa42f181c687c724dc49a907b1265074683981d085cb0c6417243d381ee3ca21e8c0f71f8903e60eb80f88797075c784423b852e08ea1b3c68909710d6607b900284231adc108427981ee09e2129c0f704a50cf635a833c869f03dc6c3426781ee099a134c0f704d1098e07b826284c303dc130430b81ee))))) (q (q (q (ReplayFast.packedGroup 6 0x118424d84b30e9a338c2188363010e01bc068874f1b521cec496800b0c763f64083852100ce0eb203ac055010e01bc0688461093612cc3a68ce3043a18dc31d892d056e01d44908d3108f61524302842f06c61e4c2028924843b032c02a808700de03443be80f700aa021c03780d108c2126c259874b1aea1ab4358869f0cfa0b1c25880751242087431386eb056e34c4669826908a60ee4689909a843b1f2c3e7805508c2126c25987550e561d3c39d892d00163f6485782178b6a140c30340d188c2126c25987550e561d3c6d4874b1aea372418c864301a21ac2108c19303f70154230849b09661d2c6ba8e01010e01bc33f83150d5a18dc7d9892d0eaa1cac15b81fb05ea415c17082c70c4e34c41e441fb8e9635d4700808700de3ecc49682b70cfe0c54356863f0c8218dc3e887cb0f9e1f34357874d1aba015424d85c10a5e0b1c170904d0d2a1dfc2a7829f081224820c9c47700aa118424d84b30eaa1cac043806f0326067c446893f0532243418d81f993260cea0cfc08700de0c5402a8461093612cc3a58d750cfe1abc2d08fb30fd61fbc83e87550e5624642b8821708361a3c19d897d05c2105c14882c712b6151c66a8873070a3c6473480e702da1c24134419388ee021c03790fd08ee0154230849b09661d2c6ba8149080a04b449e86eb058e19dc35785a1082e10441f1414980aa118424d84b30eaa1cac3a58d75010e01bc33f86af0d5a190431f814920ae169417082c70c4e34cc1af414980aa118424d84b30eaa1cac043806f0292245c34782e1058e189c699841712b1052633f805508c2126c25987550e561d346ae808700de052437582c705c2413434786950c2224443e387c90a9e1ce41ff8776829336dc6998605209a1acc163408786563a1c6be8149010e0b1c7c98312810f05247d681930e9635d4043895f1112021c0c9874b1aea257c0a48daf033e1d3c39d80551a3624641598e9b0836245a0cfc1930e9635d4043814900ea1f6418982c712be24420c9cccb00a9021e02a8ccb0fa205241898055058e200c0a4832b108624b410e8086829301d402a81490c86064c0cf904b08220f8c2d084e2833f101402a4193829225b402a4149825a015417a891d199619fc03a892108561d2c6ba890b1d560c7c79c863b0d5e249449685a10d7211ec2a1866520f617a40608d5e825b106c02a40878c761d2c3a6874f1aea357439d808705223ae2043c6771c1641840fc4075882e0152039c0f70259015602a893b00e624a470087a50e2636a439d864300ea01bc18a867f010e0b841638a13112a0db407682931b7208544c990a912ae25dc72286eb01aa06244bc841f1a8221a4223810f0c1e1414018c0310a55021e02a893b00ea01bc03989291c021eac395867f068e43744bc892b112901ce03a807300dd01d60a4807512f235f44948087058e446444a8055127615540aac79901a901d66be8929010e0b1c88c889500aa24ec3f187e71c021e8c67180f7056610ec03a80d50196039c06c8467094610c429483630c0a0aec4bb841312c2444c04c81111c4a009c2a0805712d233bc2008956810f35f41828055010e189c19e892f04220acc35a819280ab015444a8fad00de015444a90e3028e3514494830f122a264c495897901e60a547db8a010f56035439584ab206a0382043c4b1010e24ec7e180551129021e4bc91191afa3bbc44a8929019638040aa87a480eb015449d81491b760b1c33c80f712a204c424c879901aa35f44948e010f4635742aa897900ea181434882bb132901d6159814901ee25444b0819f04d2010c737813f082637e435c897680ab015423b892880ab03b403a814904a601bc4bc829308760c0c06a8ea5083e119c35983190c8625dc10a840709f60cec3918dc91aea1d0c13b8eb300aa142c1ad407580ea01bc0fd829304a625e4181821f0d6625dc10a83e880eb3efc13580f70fce0c8c18982cb02863b9c0cf89511e1e4254043876d055e091413481b90cc201d2181c0f70fce0c0c0378e8705660c8c1658143048a067c4a88e6f0d7200e44ca8b6e860710ec06a846701da0b1c149830312ee3edc33b83190c861e941b68da90e260834087827700ce05d47bb43038b820cac16386c10cee087c106836c84a7094c494831d058e0c0c06a879900de1cb4163830301aa1e6403782bf0a26245218ec25312521f9c189806f057e24541da851286270c8c0a482cb1ddd0c0e31e80f7052e1944215868d0c1a35542be8eb9114a032c033806b0f0e0d8c4ab8d751f6e01bc7438323055e36b47738c4d1dee33d46f542539ad63a1c039c07312f20c0c12982c6860725e46b98d7d12f224544c9806f0fc21f9449d83030cf20b8418980d50672128c3928df71aba181430486951a66255c2c382710b5616a4206829e84a71f8c3f38253052214bc31389771a6610644ab42539afa01bc1298d7312750c0e6be806f087625e4039c31d053222540a3911f00e60c0a18ec9150656264c7ed84771275094e3248253058e10ec153892b01aa2254251832b01ee0b1c1708ca70cf20c546b486c1066e111439287271aba36a43bf905084a71f8c3f382530cfe0c5487389770e1a42846104253942625e415f832b0639087e0378d7312520a4c15b911b190907ee106806f01ee1f843f2839905220a4c14c892912f2) (q (ReplayFast.packedGroup 6 0x884065875880eb3b543fd8da900e90bfe17f800a880703dc09843ff862e149a1f4c4b120cd0f9e1ae866e87c7037c3138358805b345401643d782d20a8c130406d9ede01b21e4c5630595046633b867f14b5005600a811881b7005406d42fb802a0bea1dcc0150b5d0ece00a8f188733005427e4353802a0d4a104c015041108de00a823683e700540f94153802a054a1c8c0151b25044600a8110820b00540824381802a2042177c01505dd0d8600a858086bf00542a0424b802a092a1aec0151b490d6e00a87b2869b00543844347802a38921a0c01521cd0cf600a90ea8673005448d4337802a1e12195c015111d0c8e00a8e5e863b00547024313802a362a186c0151b450c1600a83b28607005467542e7802a3342165c01509b1009e00a8026813b026404e80151c4a0502163c2bb05670acc1fe840515910aee203841308362af2159cad708222afa157c58900150a7e770800a843b0be410e4125824a048c135d00d001507a60f4800a843b1a1476741d79faa002a096d0f300150096236884507ce0db2011c01502b63ac200ac1d7004a04b4097801500460d7479584cd043a09ac41d421d899a005415980231f5211d409782ae804b04bc01282bb043a20ec20a883e843b008c42584cd043a0a7a15dc12f00463ea442584cd08ea20b410e8854853f00940118fa908ea215443f84151109087600a821d20a609ae3e082991fc108761358014813f027c00541f9825e1afa00ac01503ae221c011835d1e561f1443e812f053e21020ebc403004507362c5800a804704bc0fc8023043a20c2011c4cd004607340eb81f90a39075e0eb81cd056711ac70d826b8e9635d41224253828e07b2122c31b1c15087620881cc83af073400a81d703f3009426984c5004608741eb41cd839a0f5c01181f9098a0734269821d843a165a0fcc1cd004b00940f7d0450015073600a8023025e21f41c0883b09aa131431a885f039a133410781ef03f21afc1ae83c7197507be00a8023025e13542628635048a07bc64f4245802a1afa0fcc015004604bc26a84c50c6a1afc66241cd90be005443e8023070221fc09784d5098a18d426988790b2a1b146d3406188c225d2011c00b03f2002c0308f93002a134c01184cd039a094c107826b0576051c1598244857701841298f930576208c208881c857712c41868131041e018400a8d9f18521b0c1248ee084a7094c41d42b3802a06242588ea10cea3e4c159858309661d2c6ba831b129d0ace312882284d7002c10c8bfc848b21f40ebc41110c1068e2c190e480f703dc0d1401d81ee3e7a00ac015003a24ac0978bfd048a3adc03d826b109a20ec03582bb03ae0f5c1a084cd0bb60aca15dc26b10be09ac5fe8eb7081a2132159c20f06362db409d8b7884d704bc5fe8eb704d60abe20b882c84d709ac122829f88da386c3a58d750cee133418d86af0b420d02135cbfd1d6e00941ae826b1d7e105c42a426b97fa1044375886284a71044418424592561f044958bfd004a002c82284110f7107e62c981f8843f0e545c541f9813e07e210ec35d06c2445210bc2e1083907ee33b836c83f312bc85341ef8bb60d020aac0f702a907b607b8f96833f0c34005415583da002a0a4c62721e504be030800a825b147443f40f383de002a070c46b0722414a06ac7511c3501d6393884480df012c141826880ab12ac07b8fbc8017002c06a84ab00aa01d4079806f01ee10ec070889908d604bc44583191de60b1c722834c81e7002c0aa407580aa11b400580d508761e6403780750fd21fb4079893f07360b1c722841712b503ce00580d50f3201bc21d805508ee0f3c4968779058d01d600580d50f3201bc074805508da040c14c812f00ea03cc48e83cf058e386c3a7873b1bae181468383c881e711b4043c2e521023b6a03ac2990016035402a867f1bc20b9420b82c71c8a2482005c075029235ac02a808700de07e4068819f0fa20b2c485830f0f9a118424d84b30eaa1cac065877b0c0a036407380f31326101419d892500163c64096813f05da0bd20fcc075029235ac07982bf042d067e0a480751b760b1c043806f00aa118424d84b30e9635d47db8d6b01ee2544491841100a903ce03a80551a8a0c3c0798dbf1c720b1a079c07501e601d40a48d6b12560154230891912ea24b20c9c0f718a905260c98149010e01bc02a846109360394872819f1259064e0a48075010e01bc02a893f0326223466580d105321d5448e872b01fe0504486830f03f1064e0a4893f0c7601d402a84611a8a0c3c34f80f28293064c043806f062a05240fd42118d1a0b843608c5483270154230849b09661d2c6ba873d00ea021c03787d312562234068891d0c9203fc09f890d01460af449b82a720fa04b420b8237127a3c6c4994075828e064c1088075042f085c445808700de0c6402a8461093612cc3aa872b0e9635d47db82c71ae219ec33e874f0e7608743d887af1116002c44c833710d2149417385230e39085e445808700de0c6402a8461093612cc3aa872b0e9635d432186b11ae219f47db87b10f5e1d3c39d821f0016226443482170cad087e1638055043b1bac20d889680eb064c02a808700de03441e4805508c2126c259874d19c6064c108808700de034448e807508620d8c3bd8605043a0adc23d85491a62115c1d4421d80aa) (ReplayFast.packedGroup 6 0x163e0b483070379017e6d8810500be0e4219bc337051d0d6630283588b170a8c11c406d805601b22c4c0df061516160ab815b03d11606819849686eb12bc6f7432388460edc1ba8f35064515fe1d98e46878f190c14b8287078e22921eac4b10d4d03760958d1307aa03722bed02105b115ee0e385638ac6155c0f4457181ee31da2b7c0f7190d157e3598ea48a4f0a9408ac0850a4e04542adc057004d156614a8a008aab432466542b58de60ad4540454f93f20a5c46d454b812e009a094c0f7025104d607b81348a832c3c24b452f97da17245f5450388aa114421485028a57112c22780648a4f00e402081148a4b0c6419d87230e5235d43a98edb1ae1148e30284a68a3f11b4775909c8a3b023c2ad81e88a33414c6bd83fe899b1a4c19d43e789960f9a210c1f1084105ae0f8816a85ff14dc26641ff816a07fa0cfc19f05fd0a1e251828685ab180416a44d382b2134a1e4c15b07910d9e10283668a2f05742fe82ca82a304ac0a84477854611da0f9c09b03e50e06834838088c704bc23142ef80420bba078c0f701e113562d984d48a0b14140dc4513811e3932285c20f137d141e05484e28a0b179c079450380ca009a16ac2d513210fce1f683f3027610b2132c265177602c45f7402380ae008a27ec1c1040207fc5b144f5813605c40f341c1816a0702271c0e701b2009a26cc0d901ce008a26ac38b0a6639a2269c08500ba009a268cb33092d080605f8200879314341e443d784560f5a266c2ab0b9512de1ca8c9083ff02dc0588b4e838302fc0ff4081805e020405686db0db21bc43808cc7096e0702264c4111ef50b362088413002d0536235814c845b19cc116832884f709ec16644318a3e0b2a0a4cce51e0d04ce07b8132813b02748894061802e10c446488ab00c2241c7da82f5025e235c38c8905120e23240a48f2080c304bc46b88ab063610c44648e39120a35cc21d82f500c223e2218c0171e42005c09788d7062a10c447c82350876241c71c8904886303dc09788d708c2126c665874d0eaa338c395809f04e6032c3bd8431115618141b1821707ea241a262c0f70962189c669405f80be009a11ac23508761b0a1f4c6450c8e0c7410886a6800303dc000410d94ea0434545400b87d2002a1f1c3e300150f5e1eb800a8293052400542fd85fa002a17dc2fb00151086210800a82d705ac00544bb89ea002a1ccc399001512e625c800a896b12d400541f383e6002a1b3c367001512a644e800a87030e0400544a79f0a002a23bc85b00150d661ac800a88c7226c00542ef85de002a223c4bb00150bc6178800a86c30d8400544378d92002a184c309001510d6253800a883b145c00544158ee6002a205d04900150a86150800a83c7078c0054307860e002a1adc35b0015071e0e3800a87eb253400542f785ee002a1f8d04700150ee685e800a86fb21d4005435fa086002a1aac96500150b9e7e9800a85733f5c00542739e5e002a12ecee30015086667b800a84230b9c005420b8afe002a0f2c1e5001507760ee800a82e305c400541d583aa002a0edc1db001507860f0800a8137026c00541cf839e002a0e9c1d3001507160e2800a812f025c005416982d2002a102c57b001507c610c800a83cf07c400541c38b1e002a0dfc585001505ce0b9800a8373079c00541118386002a080c6150015036e2c9800a814b036c005409182ba055c06f82b904c1005e097840b11fe03dc5428111002e12c40958aed0d8219dc0488a570ff60db417a83271d79024618a82e1179a02c41aa4075884e134434080dc802f002c3b980f710ee005c7978075058e0ecc54289d7081623fc83e8db105ea0884321829301da097203ac00b01ee005c09a80971e5e2a143fd8773081623fc43b82c7020a01d483e8327004e295c1c68091014a365457540a58016189c1538b2e81232a144eb831b0ff6044407b8aed0d82024417083550b42321c10283f5014231da03ac40b11fe2a1417a832906da09cc33b8aec802f002c3b9811110ee032c07480d902462b841088017004e029403a810102fd01d620588ff08ce275c542807505e9029643b8027020a275c0dc8cd715ae047c2d680a5174601c405d8b688373102c47f8ae108ce2a143fd89d700162abc03a82f5064e295c2008ad71fea168461881b90121005e00587730422275c00b85a10b5a0d7c56b401780161dcc10881110246005c08f8f33077e152a0dcccd706f9024654290d915d9005e00b800b0ee608440888123150a275c18d87fb07e20eec04881bf0386295c33f81b915ae029410541b980161dcc1088111024603a454287fb081623fc43b8eed20f60ee45578e4b065201ac5bf81d3039e0a8c0c0843521ae09fc0dc43f1858e0d7e1df83f08423044409180d9150a275c18d800b10ee04ec1d98ad7023e16b45e7816918ce3d0c01786f50dba0844013807d07fa0252108c05701762e32088c0f7001621dc7eb9049042204c47ea80d9068e04441af82c68423102c47f80f7150a12c457686770422295c6b587fb06da0bd2205c0f7028e35b4570800b20922b24710830f150a284c4958aed15d628046ac829514ae0c9c17a42f98e220c6477840318a0e00c2139ca8513ae0c5c1e78ae10d0a0be425882bf142623fc2898467052603b457588450c4e1c8c3938cd31b9236a432182730216))) (q (ReplayFast.packedGroup 6 0x35d4871834f12562ae21a7cfb71256280a17cc11508f224ac555411585f2194403d8e21028e0c3c71c834f022a284c3038a3f09321ed21a7c41b00f50be61a7807b08360be21a7cfb30f521d4c03d90e5199612741a788e106fa23721a7cfb31b2a01ec3d2829921ca127424c8da9070602fc08380cb026a027c4da42f98ca2045403d88bf05320e0c4cc4115825e045436182f908d22ada17cc11500f611ac5098da100c2181414c8dd720520c6c4de41c99ae60722158c545056e05a42d241c980f60a2c495843b0392190c18c82b105f22ab406888e685f30c6432189751fde118447041c980f6101403481ef03910ac64e08fef11410a2e08a84b11a1a035a08ac28b14263ed408a8295053222ca08ac28b00f6284c7da84b1056222cc08a8986856311ac18c90290a46375a08ac31b02290a2e234807b0516281487188e705320e0c4e0428b80f61c644e04177841e146208ac63b2052148c85740d780f6035c08a88e50562280c70f832702ee04bc22086bf0546171a0bbc29119fe0d3c0c184d907ad045609781470326284c35f40d785f20a2c199829110a205dc472911f028e094c06f80d7022905de097829314060c9c22081f102ed0be618d89be851701ec17c8ab90516142c19d42f980f61014034853b02ff104454c407b825e05fc5588a6705f2238c14c807b15663f844dd407b825e01ec51c8a6702fe2ac417c88e308e60a644dd84b10c760c6c1078fdf19e2148c00b42f9825e05fc558807b1472299c5098ab321c611e471089ff154e0c3c2ac417f82fe24ac471417f825e05fc4ff8a67052626ec18d807b1472083c19d836d0e4619dc6ba8ab30f42157c00b417f80f635cc51c417186320a4c07682f880f701ec0b8892b156105c603d812f14ce0c5415f847909d2284c559407b825e299c471807b156241046ca407b91c605c44ff807b137505c60978a670cfe0a4c1b68d67042a0b8400b86eb156501ee03d812f054e299c18a809f013605c454a407b825e299c1538315057e01ec221817f1529110e0978a670cfe0afc0b4861d15660b842c38443002e188e0f780688c3b12bc21d819f0ace252a0bfc12f14ce238c4dd820f1b2a2ac41e1817182e22acc375817e82e304bc33f88e314ce0b8420990db002e2ac40f885450c0501ee0978a67041e28e4073841502e201ec24c84ab156613a46fb8ab10c0a0a9c1344527a0fa051c88f825301be149a2a5c09b0a95180e0b483708a9f0b840c9446988d2153c301831b1375180e47182991c161eac39590410675153e71c84690c32153c187831506320c6c0a68605095603a43ea8857026a11342278045028a180c4cc86010ce6009c68789868c33183430ace39029b11ac24f814d065a35322a7c8e10c763fbc18d89b888d311e4710830f08d2438c71c84e9954e28e4170910a88d338841878479130227fc2ac8aa680d32a7c0348615153901a60978a630c32237c2a78aa308d6107c24d8ccb0e961d3c3aa873b1b521cac23489fd1a8221a42fb87050c1e01a478b84e9136d11a6097854f1546298c2348fb521ca28d230cca1308d1153e234854f1426237a2a7c46908762a74665874b1aea153c51a86eb15423a4c4db454f825e10ec54e8a631ae603444fe44698c3210ec55284691c3604bc30c8aa50a9e28d4531874b1aea35cc7db89fc8c3304bc551846b154a153c51a8a63093e386c3a68ce30c2a2a7430680e108ee27f230ac37d1eb22a422a7c12f14c61854551846b0a9e386a30ac12f14c624ac46f909d0a9f1d543958217136d12b6097854e86070a4c29242398c8a197c32d823904c509b628b830283b304bc0ec841104d904c60b484ac81ef03dc098461381ee41c21bac0f706e9161607b85848af703dc2bd458181ee16022b1c0f70ac515f607b857c89eb03dc27a460781ee35ba28ec0f70a390fce07b83f28a0b03dc282425d81ee09721f4c0f707d1027607b809c87eb03dc1fa429f81ee0a7a135c0f704d50bf607b82fc814b03dc052423b81ee08ea210c0f708410e6607b8398884b03dc212415381ee054a1c0c0f7070110b607b842c866303dc198424f81ee093a0a7c0f7029d180e07b880c82fb03dc0be43b981ee0ee20f3c0f703cd180607b90688bff03dc76745fd81ee39d22fdc0f71f5d071e07b81c68beb03dc75741b981ee06e2181c0f7060517be07b8c6481e703dc07945e581ee306a0f4c0f703d1177e07b8c508bb703dc5a142db81ee0b6a16cc0f705b1175e07b8b508ba703dc61b45d181ee2ef22e5c0f716ed0b7607b82dc85af03dc16b45c781ee329a146c0f7196908f607b8caa82df114c146907e82db03dc0b6816f04790c9607b8c87064a2f322e1c5a3002d0eee1dd84968b7f0574133440b81ee102a139c0f704e516f607b8efd00ae089c07945b586fa1b822d7d07d09a516ae27885168b4f134c83e8942839703dc0e5443188a610c2164c0f7161a2cf45818b3f05922c522c5c26704d218042c543d581ee0f522d2c1f10379167e28a90108ab700e4042855a8b3b16746608cbf0b8e325a1e4c5f30bde10741e4459d9986326c2e185d11939075e1538313045e098a098c1d7061a04c210fc21f17120e7465b421f872e087a2cbcc8b072a3222228c61d0c5a0b2a218c451084e10c20ecc1d914e5164e2fc89af063e28b22c8c0f71799) (q (ReplayFast.packedGroup 6 0x4866998024822b1bb40b0410b854607c40b481b5030a0bec02040f182d20a8c13440e5875a0092048c09101af131c0ab84d70c6a16fa066c4ab1c8a18c442b841506f501ee62d839518b101e603c802480d30c9c11582d8808739cc012404183e205a41ad81e8806b083c1ff402580f6106c02180d7022a033401a802501ca28f442884b10cfe0074201804101b20b9450180ff027e10141d9806881cb04bc01a804301e212c40668a3b062a035c2368025046a2aa424d8ccb01ca1d2c00e82f51aea100c020864920fa0a9c11b83e5093226f2078c6eb0069035e0218115006a106c06b88e50dd6018206bca130069033601280351b763cdc020821d07e2002c066824b19f503361458042806b009401a8fbf01e201ec066804302161d2c6ba81211f6e033402180d705ea0f7c4c34121804a35ac01a410b9996427447040d7806a035c02140f1826600d2066c0350086033406bc1150392035a066c07b08362ada01ac035004a010c03d8115019a03c40858a3f156e10ec15c8aad0936118420580e5153628141fd864920fa0a9c11b80688217010c08a80cd01e200d403d82e1147610ec51b8ccb0e9635d409040f180862ae41708a3c819b04bc01a86c1004a064a01ac0cd03e200d2066c12f004a010c08a86bf1572153c51e4085825e0ca201ac025006a01cc07381ed0a8a0adc3014035804a151415b8169006a11fc06f80f0804b042c04286eb019a0adc01240cd8086042c04281c9087601ec0668a371092211c1cd8aac804b05fc0858085004a010c37580cd0206072403d820d199603443a689e5140a35742a28169209a06f427c837082ff042c042802500861bac10780cd0206072421d807b041a0a9c4dc899913820c542a28169048e41340da909106e2181401d8278821704bc021807b021603340128085087635cc15a817f01a20d420bfc04300f603344dc80d1130d042e012804320da01ec085809f06c9042e0978043004a042c360902705c20002085c07b06ca009410682a101b616d40f340cd808600940a3820f1141009604280251ae60332012c043004a042c0668133004a2282099c2f90085042e03d846d0606261a012c0cd010a010c012810b05f20724030410b804a033402182f900f6021421d88e119961d2c6ba8d7303f9033e23384a308ed00960668085008635cc03d81c9004a200a066c085008601ec06681330cfe042c0bf836d019e1bac401417f80f6051c042843b0dd623842aa8060819f02141538627099612c420a907d0dd610ec03d8043062a19fc202841b00d22aa41d98ccb0e9635d406786ae8217033404286eb021504ce4cc8147117e0334021807b004a2794099841b147504ce40c83410109042e03d841b13790336021807b019a042c18a829b0836104455b84050c462a6a085c0cd008601ec51f863913310336021807b028e042c45f8a3f0cee127c84e836d0e961d344f28d7519c6033451d812187be2662066c07b028e22fc2368999010a0a9c21d8a371032010c18d8f3900d205a42a281f109aa0b7c01a822f0199042e021807b028e021433f831505c2239c429846d06da10ec5028aad054e126c665874b0e9a35d467186af02d2270416f8e930b5a08bc55b80690a8a07c426a8035019b0d6c0f34085808601ec08a80850086045403d840500d207bc0bf408588362ad2021c12f008629b40428a65046a04bc414808514ca010c536807b025e136c1918334810b04bc0218a6d010a29ac313812f010a29ac03d804314da03345128da10d664212066c12f010a29ac03d8ccb0e9635d4230849b01ca27bc097804314da20a41a0864b14d10216097807b19961d3c6d4849b008629b40428a13119e27dc4f78fb502150216097807b19961d3c39d874b083e010c53684b11052032c2fd8135119e0214530809906ea03345128fb50ce627bc0138ccd0e421c14027860f0836101478b40cd825e01ec24d80cc82172894066c3af134d021609784c8808704bc02184af09922982021c12f00f604cc0a388cf08da0d5c097808514ca01ec0998147119e11b470d874f1b521d2c6ba86771056209c4f7804301961f5c3bd8a6b0c1218444d38d73144a0c7c75586af088a19042d4810b1d1e12f2021c12f20fa0214532807b0266051c467846d1c361d2c6ba8677105204d406686050c1a29ac6b982a7144a09a402189a7080a0c7c03486af0766033e2d08780819b04bc83e808514ca107c03d8133028e233c2368e1b0e9a3574671874b1aea19dc24f882b104e20a4219842f0d22033c06684e5087a35cc512809f0a96298402789a70ada0f1475584890c8218fc090443d825e01ec24f86770266051c467846d1c361d346ae86910ad61d3c39d874b1aea1a3453586bf0c76393c6ea86550b42142c5344085825e01ec0998147119e11b470d874f0e761d346ae874b1aea19dc24f868d105210ec0748a6b0d7e04d471c863b1c9e0c3c2d084e913de41f46f98085087a18146ea86910caa29a428cc56b0a1714842f4443d887a366c022844d1a1e009a274c12f0266051c03d88cf08da0d5e4ba89a6826704bc41481330806010419e830f025e01ec71c8a6b0cee10ec06c8a6506ae332c779869f0e9627bc31b8d75054e08dc35789a7093316b40344469813e110e0e6834f82d2079a17cc11500f6284c17c8ccb0e96) (ReplayFast.packedGroup 6 0x7b417a8017021242743a68d5d093e361430280f0841307b417a8017021242743aa872b041e085c18d8fef067618dc14885b1059a29120f6c0170212070e407909c83270b34568412d802e02440a3806108da0ad408480cb01d2070c0c9858309661d343aa8ce30e5604b45738ad11c76277c3bd8e950636181419d829105322bc417e866a825b039c06c81c3002e02440a3806108da032c08480e90326160c259874f1b523b5417a8123025a07b470f83b3043a2b541fc8258825b005c084858309661d5439582b505c216fc09682170b2227441e6848083db005c23681090b0612cc3a78da91daa0bd45288a450ef61f5c3028a5d0c920a9c08641c381d2024409180cb002e051c030846d0212055c0ad8871110603cc2b5821d0b7e20920c9c0e901b2039c04881270246032c0a38061056a005c08481930a3e427417a874b0e7a35d40e18209014604ec10581ed043a2b5415e89d0843b042400b851f05ea42743a68ce3093e11b423b420b82120b8418a823c841303fc00b846d0212387c0a2830f03da285c170820d064907b600b84051495070e00b81090a3e0bd407f846d076e0ecc70f8145061e070c240836307b1070e084801714a21bcc50b4193802e2b9c2408363080a2b7c1db83d88123102c02a8109002e160c159809100c211b4259874f1b52064c06580e701b23b5417a80ff027e0ecc43883b111061f5c44041938566100c2468193027e11641f741938806123c0398055056a0424054813d18ae35843fa413d827a08b42a580d7076217fc042409185660154710825301be024407a822d0a9504b608489c7042e2b42084c1090a61043620483a505fa19ba084c40b013e09cc1be8147019607b4030801719961dec240874b0e9e18141b18d751b520fd41f887d7043a032c0868193025a0bd432482a7046e0ad4755866d088a04241d2412d821a38040c9410d802e070c096821d021a0bdc1f890530e9a0df40f6809f047504b66b9812c838704b46b982a0825b0a5c150829703860e943318017056a04b420484bc83870ad428584b1098a189c10581c307d2082214bc2f5052e14c417b843b002e0fc40f6846109a114c625e8411002d0a5e086821d05ea0bdc1f8801708d63bcc829830f0e9e388439d8061052e375c68d84170c0a07b41b7885689a325d411b448b870a0fba1cec48b07390f260f883c8893718e41a842398c9208e20b0c15902c1075e26b81d6867316642b7400b80160ce2240c46109350eee25783ba8133026484743b18c92161a1c7c38f09010dde1c7837686f30e3c1bc4025876200921d4c3a900490dce1b9802486df0dbc01243a1874200921cfc39f0049130e2a38024897f150c012407780ee009225ac539004911ee298802488eb14f401243d38a6a00921d1c3a300490e9e1d38024875b11d40124389871200921c3c38700490e9623d802486f7427423680ed05261b4207dc2931f6e03b472440c981f6032218ec5630b6d0bf62a480248503116c227866f0d3a19c2108c31d04223902089c07101be01c425882810226100a140c071096204d4365806e818f07c42f685bb03d101c6307803f00e20dec6e08e3105fa1a140748e650032162a038c4b107420e941d6860f007e391468b84bf0986131c3178e411292124c14083d3096a193c03881ab08ba079c04b854b09c6031c13343d3807e183c1d683a50742391468b82a3050318bc1318e410926130c4a483d3050216e424a84c70afe16f46f943ad8182391472c429785ea0184149829704390e762498b31072a13421cbc3ad004a0e5c1ca839d16f50e5e1d6802516fa0e5c647464385320e0a320cdc3097118fe18e83d48c73240c17088c68c5b2e0c63f80b91791071e0f88169038d18960b981e68b37287c57789030b363b5223ec47d0049188e0b981bf03d1187662085d518b5098615b82608c2308c4130421f843e039224dc49b1c51036e06d82b48c1f3424722804a8baf1a1415a45d181d204d22e5c5cb017e02ec2e845cb8b9602f42eb435d86ba07e2304c1f90c25181e34c82b48c07123c20144a78962368425382a08bd3391401245c7813e036c0f345bf85c233822dac071004916b6073803900e516a637e84ca8b4b10a41c84331866215ba2c9c86f04cd161e1538fca8adb341c0124385870a00922afc0cb04e5156666b80248aab056c271907d04c219cc72e4449889202c405e8bfa825f04bc2c9422d825e08b211ac12f04690436097810c8a9f04bc832453b825e23f20e8c12f03a1148e09789828a1704bc41e44f9825e20da274c12f13f113960978a6e89b704bc53b44c9825e27c225ec12f14e912660978a72891304bc417447f825e28a221ec12f14f510ce0978a2a885f04bc469441f825e27ca1ffc12f14fd0fee0978a7c87e304bc54643e5825e2a221e2c12f15050e6e0978a8e86eb04bc53c4371825e23421b2c12f11b10d5e09788da86a304bc46a4341825e28c219ac12f13c50ca60978a26864704bc516431f825e205a17cc12f0d790ad609786c0854304bc361429b825e26ca145c12f132d09e609789a8849704bc4d64247825e26ba11bc12f136108be0978984843b04bc54541fd825e2a1a0f6c12f150107260978a32832704bc5174185825e27d20bfc5b306850586013805d0f0104ce04f81cd03e2079a07bc4ab01ed)))) (q (q (ReplayFast.packedGroup 6 0x105c206809b0832005c2008abd138a083c04b803702be00242ee805101ee2b32004c161081e1e0461f8cf90ab630f40048b6c81ef174c61d82e1072a00a461c8fbf06f1014637584b1055e2b2c237863b07722714302820f063633c2005c09b013e0144005801b02c90146028809f002e0b3420d885d093203dc10a81b1034a30ec60b85c90b9e1ff461f8c3d187213dc0898d968017014401b800b02ae056c14f8236801701440058237006d059e2278459075103de04f809b00a2059404b822502ce130c07b8385015503de07280f70fb606340be857b1ad6356a0b3c09f013601440b28097006e005c166841b080e126455e8215070a059c0728c3b0fb6173c61e41678cd2069c17c8c1709621ff42018c39061a3f1a0b2c019071216d4112805d01ee130c00b841b080e0b341d98abc81ef009407281b7075a012a028c051006e01ee26182fd054101460b49079013e06f42da854b00f6179460e8c1718321754199801703b216e41c28e5501ee08d40f4829f00a103de04f80f7050501ee0de809f006e01ec00b82cd08361ff424c82151872044c15a407ba0f206f42da854b036a01ec67c817d20fa356a03dc5b9013e07a414f820500a3015406c82ad01820e940268312806f014462080bf016e02f45b88bdd174e00e404f803718b6187410e801719f2079420e85f11866307c03d83930b4e309a01bcc41017e2dc40d481b11e5a307c3098c5902ca13b401b86f50e6a02b41b484c3059902b62068417093101b626c81b880a3082420c841b0826102c0568c5d0b9e316c0b381db183e139c0d7816703b6307c24c8b71032e309c17e81ad00a22b2c627829900d9059e5d380bb035e2dc2056c4130ad607740e98435183e30cc05d802f015a2dc436d81af0de2059c62d407b800a01ea11dc389004908de15b81f8846b33e40be8235074a0ea41c2836a846b33e40ad85b5043a002c0fc42218d0a07e210ec61d042f17cc00b41ef8986005a0e4cf4b07d905f613d85ed002d03860be80d185ae00a2030c4bf002d01361e981088063123409a402981c207c4018846903e200a402689e71036075a014c04d01a2038401480610dd611b40e48975051503860708016823707340c5404d809a01840708017080a11fc0f7811a82430ea40898024809b0184026812114be087452985730abe085a10ec12106fa15ca090c41b01a20a641c1804d134a04844ce8177882e17a2090c0d105320e0c00b89a5055e11b4665874f0e76375c30283d50d06071a026c04d00c204840688299213a1d3c39d874b1aea11b420b8619048a05dc6eb412180c2038400b857303de101452640eb89561742026c3410c760344239867701c2005c346806103f2127c7f78e1b061e1d2c3a6874f1aea357439d8e4f0b42048419a80ff20fa051402685230d22146432a404d882e12ac074831f075a013407583b306520ff423f412181a211cc70d874f0e76127c68d8417117210cc302812082ef18144ce8121875a1f52075c36f1f19013677f80eb0f1a1e6c1b9804c81a3018406881210a4e0a942c4412182ee00a42088120842f027c10b41218242279a108c04b09de345a105c017097e04620bbc1210237104419440d180c2034400b8031118207bc20288c281c3106c03040d18b823bd403040878562005a014c087005224ac01484790052037c03080d114aa297c08d8ccb0e9e1cec1ac8d4081a3284c01440878052037c139802900c200c40438a4702ee038430684791339021e495802880631044030402980c2021c01480310416232a018c0870052018421d88c5101e332a014c08700c200a41bd806705620184043829301da11b420b837b0052170428f80cb213a1d2c6e4874f0e761d54395884f134618f407088690c0a182c25c8221006209d2043c087119a018423682e5090612cc068908114aa10ec52f408780c208443758061010e232c18c846b052a07b410681690b8e104446040878dd6018420b85e901a20184236808714a5085e3bd84810c0a0d8c1fa42118836005a105c177113d064e1de851c82e3027c0024119870a0ea2048c40d097d01860c988c700c229642398323053202444cf85f9041e07b2048c193118e0c8c0308a590532296c7f0899e80c30c8c04881190326231c0b8836d13d2267c21d8a4f08ce296c15b882102d2082c0f8801707be1e8c671806108320bf2105c16905fe075c00b82b5063a185a0ebc16905fe41f415b8545036a060c2a581b903ce15740eb835a841307c400b41ed896218ec678833b0c0a1c8c6ba894f0cea0f546c782af054105c60b88322832738844108527010905c6107899e8243037c1394109870e0ea2048c6eb06460f8c31382b7118e0c24110809113d204843758419002d024600b821502e1018621d8a4f0b820ad452d866b0826128c52182df049a09ca014c017042a0a4c2368524802f00a417a80170122284c030846d0212034418182350de500a60488fb5005104b61d28385004900a607f812d07620aac04884b1002e189c014853703261e52014c6270af2192410880290327105c1d2412d825a005c0488a1300c204240c98d95080a2b741af8568832702445098061002e04244d0864314b904b60488109041a05a42e3820f059a271a048c12d04e6064c0968091028e01840f682f50412082c1eb89a08417) (q (ReplayFast.packedGroup 6 0xec6f884c302ce05b40f380e901810146023815b067a13f2024c001058d011e01784550002023c0a18127092e030c07f807f039e07c402386970569011e150845b089e396c3348262800300bc07e80ff01861154000815d013a04dc27183bb00fe0262000c047000200bc0238161013a04dc257833d00920264028805d00da0b0403dc111005101b62438bd080bb2ffc63f80af17910146017804702c2027409b84af067a012404c81d300f501260b08455068e012401d81b30002017402880d080bb06440e9818105b1011e017845b08b21154227805d0286048c0368125008e01241c883bb0236020a023ce1300ba050c0368125024600bc1a3804703ce073406d406d80ba050c091806d0107036c02e8143024601ee257802f08b6116422a844f07b6062c02483bb05b20e440c8815701e501b6257802f08b6116422a844f0bce046c1ed83bb05b201240c8839102ae141202ec02f026e02740ad80e0805f017401781ab028a050402e802f034a015c091806c805f00bc0458082805f051402e80571c4200ec6f8807b005d022e0a2805d00ae0504091818f032a01b2041c169028a017471081b503e203a406580830116036400b803b0766101c20d88f48117132c3df90a30f79020e065805d00ce051401d81b5041a015c0f880170836023404180d90766009c70982c6810707c400b841b0196050402e8067041a02340a28123024e00bc01d80571c4237c40f880e90106007c011808a810700ec053808307650236300828509f200a4409829306221332041c3a108520314041808b81e6078c15a408381060b6404a405d81ee07c40a2814101ee00bc0938123024a045402e850502aa095412f85e3055e06ec69581f909c60234679824280bb0454073814501b2050409283b301ee00bc09381230116136402e834f0bb2178c0df81cd0aba40242188580822b039c0a280d9028204941d980f7005e03a4091811505520ac4110411582aa178c2e5811b20ea0e5c10f832f03b103de0178141024e048c07b8145022a05a430380f2822b124c045808281ef051401780e701b203dc08a82b5005e0f5431382a0822b077408a83b3023a0be415b85a8823b057434e8309056e0a8208acd2d056a067c16340f7805e05040938123028a03dc0b481b90116402416c8069047e348207bc1e704be390415a40b9897e04b204ac5670391020e2eb819080fb01f40c8814e80fb00a40c8805182ca154a017c0e7028a0504091812700a201f40418095005e385c00f8023023e2f6405d8b90805f020c0a281410246049c028802f005201f41ee842d04660f2204ac083028a0504091812701d20144017802900fa032c04a81cf07b6385c1b18133087e12042e1409583ce09240c582d8810705140a0812302c2014403e808b03a6073400b8083012a168485c8419083603dc2d183a31b65025610a85070a75020e02881cd002e05140a0812300fa074c0b0800101062f1c5e8832f0426106c1234083839a074c0458507003e047c0118c9d01722e4203ec0511c4205140a08123024e03a401780290786058416b82db018a092424986870d120ecc0798361039a047c041807d17b2330463d8c6b09c2047203ec0170836170a017c2bf005e176c03e85910786053c2b8824d04920a3408a85ee805f0afc1e1802f17a2025463c82c5194609341248cb918d20456275811c812b2d1403ec08b032100be15f802f011601f408a819080fb022c0628353047e01740b78190805f0b0416183c302c22ee463a824d018a092463e8c5f09d600bc66386f50dba025403e802700ae02ec5ba416182ba056c3008029029e05840b2c2c3058231d20b0c15d02b618040148553029d01460a0814500a203641d9812503e202c20afc3150051045659c82c1168902c600b82cd08362172041c32b096a0e3c28840518282049c0918145058e020c0588249022a008c0288afb15ee02e40f88b36822b07c40dc40b1858e07c40a281410106049c09180b105ae008c29681d901ee0cbc2e540f7978e02ec5c040b1816202de0b481b8816300a40458023032214b431682c10bb5020e00f814481030e1c7f840518116144c0c8402d881a05e2015c5a5004d006600b8419082600ac00c802d016e02c402885c50b9202045e981af178502060408bc1074e06a45df87fd175102060ca81d3035e2ebc5da85090105014605880b7002e2f140ca81a1035e2ec45d58bd50b9e1be45eb81d3176d00b600b802b0032104c0168ba3017a2fe40d081af17c6302c2e784e1181a04740e9852e805b005c01580190b9a17142e4802d181206bc5fb402d802e17242e6841900560064209802d17ea0e9c0d48bf30ffa2f7a016c017032a06840e981af0a5e2f845cf808117cd00ae00b80bb016a07040fb85c50b922e845cf81d303ba065c0fa8b93172a00ac01681148033005c02885c50b9203dc05881ff16aa2d4c0e981dd032e00645a486f9169503de00b85c90b8a08042098b63168e2d9c5b281d303ba065c00c8b5d16be0206101808080a32d5c0588b6880332d340588b60801716742f580168013002c20684170802027c55e80ad0832005c04d8097006e00644e2820f00a205a460b80090bba02240c181b480a3002c04f80ad082e103404d89c5041e0a440288c1702e6069c0d2800504450146005809f015a) (ReplayFast.packedGroup 6 0xadc104809b02d2097a016c017005a00d40e089030cee0d44476805d116e3edc3d18d5d19c60c6425287bf1152083c1fe88f5087623dc0aa82b703a605a410481b5011214041c5818705c6138c09882610976181469182f318c2322c4368c1280bb005c01688ed00ba0ff447a405d802e03fc02e8145005a00d432488ed0f7e029c054840d00570e141d280b9013e00fc015405d802e00b401a81c1120623b41a887bf01c222a411f83fd11ea083c070830f094a41f4153805d02760ae41d9405d9bee09c430285a104321e0201ac08b018e12ac01a80c5005a24043df8903019a03840ca800120363e340648135008a134c08881f100b9031e00b802d120223b41a888f70116240c6ac803501c20004016808b120624041a88069022205c40298291018d022e01a819f002e00b42588203006a23b43df907d082a0ff40b48209038e23d41198683077a0ecc7694035805a24041a8808b1f661eac3958035116d022e00b802d116e0d4407a89030632080c48080c511da1efc124816f1152181410783fd11ea081440f846f1db20e14045809d024103d6016890103a20d44063cfe111510316016890106a203141d688f7018e22dc0e8863d01ea21ac48140f5805a240406381d1116e117c1a883190dce07b2063c0f5027a00b44808147120600b400081350136113c0a28351032e031c3738fda828f005c07a8001027a04d42278145005a23b406283ad11ee1284226890106a2183483e84151152134c107828f0dbe044209ec02d018a0eb447b845f1202123c2588903027a005c01688ed06a23564034413d805a12c4481860d06a222dc6a087910e5600d601a88a881eb00b406283ad11ee112c48080f5002e00b4476835101c235641fe890311ea080c0d781c681eb00b448081d1061e03141d688f708be0d444548a01041e03d2063c29103a216bc1f040c5805a0e3c062844d12020d440638903019a22a47f0829104a60742066c02d06a20b8412b88a8818f005c25581350406079431880cd012e215c7fd84f3018d03d60f68902818b0314016c26d01be447c23c847d0bf612c40a380730c06388401680f5027900b600b802c84db037c14e911f00ae17ec25881470c0601cc7108479027a447a0c7c54b0252146c0e4818f0412079a135c017093e12741ba426380ce02e212fc1bd036a01646f8425d802e2022105cc0120a505f60998624813f0e941054019846605f200bc09f0032082400b4019813e097c12e801884bf106412e85591e8909762058273011b04ec00040178886005a014c08d00510246048801682bf0afc0af42558c2200a20ebc1d7002d02e605c80168103020400b40b18b8202c200cc5c10031094e2d880288443088401440c7802e0afc063424d88ea005a0e3c2bf038e005a124c4a70051090e15f9008847f0afc24d40498092005a11ec623002d08e61368028846f0afc11c40418082005a0bfc17f002d033e06780288217005c085802880d301a40144191857e064211ac3c9002d04be15f812e84670afc2bd42318afa00a2115c4d5002d089e1eb802881930324014422587e600a2111c4a9002d087e6858028843b097400b4213886e00a2102c01706ce00a2101c2af002d0806339802883ff0bec01441f7802e0afc210416b82d6005a0fac399005107c638b802883cb118c01441e380520bbc00b41dd888e00a20edd105002d0406080802883a70bc400b41cf869600a20e6c2ed002d07261ad8016838b0afc1e841c18dd6005a0dfc949005106ee1e78028835f395400b41ad8c0200a20d4c5ff0051069e81b8028834b0afc62541a186aa00a20cfcfb50051065e2208028832b387c014418d857e34920c5c3050051060666c802882f30afc2dd41738d1200a20b8c687005105be342802882db0b4c0144165840a005a0aac545002d053e2d98016828714cc00b4141857e1a2a099c1bf002d049e29f8016824b178c00b411f85b600a208ec2dd0051046e1198028822b0b3c014411385a200a2088c22b005103de2e082a0810b0afc04240f3846200a2070c3270051036e00d80131be103466358c0f18f61be463840c581d20e3a061c1c5005102de25b8c96809b0e9402640b386ba014204ec47b002d01462f8805081330264796811302fa16542f8843b03f1026627b84f302f9020e27b842306fe020a03ecd6b0051017604b84ab08460cdc02e864d070201f401440958b820ad2049c9d5062e2862046c4cf0c020c2c13e8344811711441ea408388463b7c094407f8b220cbc5e3407b98c60cbc2f7406d808a05c202ec64903f1014617580168093176422440478ac21454165402f980602cc5c24001800200a4023815b005e116c22c8455089e039c02e4001808e00bc07e84d9057e00040178459008e159c1f74047808e00bc07380011e660d1c0ab80f304d6135c0ae804900a206b40d782630b521a740494051805e039c0008f33068e055c07980490a0a0ad415082b705010126000802f01fa058419e8f3309c5000600081f10091011e091833d02ba0382000c02f01fa0004091833d21fe050a000c0b7005e03f4113815b067a0004047802f01fe030c22d845908aa113c0a18127092e01fc023805103e20b1a02ec111072101460ad832503660174036803b058201ec1c840478092011c017800102b60cf407e8e2100a2))) (q (q (ReplayFast.packedGroup 6 0x274c067840905be07dc0f7826f036a09fc000400d802e081c0028103000e062473b830f0546001c07f80010512014c18a8110800f03fc1d8820903ad000e0128007001a00140098003004202fc6ca4007801a001c328801b84120a8c2c7400d800a0a64006801b00023784070401b802e003400080e1034600144ed820f1b29003600b80cb000e001423986510206007c000830f001a2b345728a1f0b363b540ba86e519c63a5400d400d802e00142c189410019007e00280cb053235542398001061e000c17080d50aa22852003c0050532019c00f80cb020e001c6d48727005e00dc6aa8a151416000a01bc02f000a019c14c801f0196041c6d48727000e287c42789da805f00140338299003e032c08386e31aea00041878ddb01c1007e00f802580060c04002401f80ce004c001801f0043001414c8a1f01da17dc31e86e906221b8c3028dc90c81007e002829908e603c43028e148027005c00284730b0612cc3a58d751f66000a006c0170435001e00b80050b060d22001c0030f1e1d4c3c38d75000a001c84e8e0b061e06b435186510019001e00187910e56001414c80070676083c81489da800f000c3c787530ca20c3c0d68007001b01a400680250025001e0498ccb0d45000e001800702d208240dc801f21a601cc260805709b1007e001802f003e08240b4800700422eb45e3807f09c2083c5e8816302761bb40d98ba51a2a06647a68bb28043000c00f81690412079c0038020805f001431d8fd8805b01ec5f2813b18d1008600b820902d202ec05e8c6317023d0c0cc81b101821bdc6368c97016e1d24031400d801a01f200fc0070006001414c86510a9e2f2c0068169041205ac642826f015e0234601400d82220654070808d0461001e32881f880071944006801303f2001c01b801719f2023c00184270469001e0d4811f023a07e408d80f30a9600dc09d80170256025c0b48209008214740c380030a822c5c58286f9000d006e0f782228027194411080130036048c100801f02e205cc04b854b068e008467c82d5014207541338635029613c400540218ca205c40b4820900820ba40a18187097206dc089875b0289006e11080368027005c00d84c702b20084009815702b6035c68b80ab024631645ee8c27183e08a4619400d8ca20034110802501ae048c01b4025844205c401b8123003e08041d98025022605b425c82e90081009604b8104801b06a400282990ca207e401b81230402007c1d9800d070a0f2c07c848b077e009c10485b5061e011c032802f0336085c3ed80e4801b06a432881f9006e048c100801f076601a4006401f82561052006c00502060e3c09180970f02009c1c683ef09220e44498859f097100160168005001a105c23e400d802e00b400f825b002e00b4044800d004a080c0dd803e804b005c01690e502ee160a006c025002e00b4044802d093e0114002844d1e3a439471c874b1aea005c0a68605061e00042f0803d0222164c1294005802e00b4006800504da014406580010076022400b802d003e080c01f87c311f623c4204877b049a0274302863e8077005c01d874f0e761d2c6ba801f03121484016805d010223c420481ee81030c3c4348fb31c16038445e4051800a09b401d874f0e761d2c6ba801f03120034290805100ba020431d865905220c1a040c9091f6e0c1c15188ba80bb0d5c21784ff06c9014600b800504da00b400f825b002e080c016803f011101262588414800b005c00684ab08f203ac80d87d508723bfc3108005013a0e7c00b802d082201743db81af0595011e5c08c8d016a1fca006c01f005a09b40068de70faa18140458047115e18544564047802e007c016831b004a38e412d4025802e15dc016400d802e00b41368089004a09b4006803f008b005c016801f04b500fe00b802d096200ec3a7873b003e06242c190e5037e067c3028d41075500961048024807b091430c88a68077005c00f8189022e00b2012c01f03f2085c006c26d001a115c0168025082e0ea2012c017005a007c10181f9001a115c0128453007e030427b820910ce03a43ea80510c42011c84c82a30615009600b803b004a13dc3ed80eb06ed003600b802d001a00ec099803d008a03ac1bb8025070a017201ec01702ca00b400f820303f2003401d907504ba03ac012838503c2020201dc41701c900e604b83910852152a006c017003e080c0fc800d0412014401c80eb009241d402b8df102d2042408c833f037100e600b801f040607e40068097007209740608083074201541c8845d0272058201cc0170412007c10181f900a2155c0ef8cf90b4210e400b801f040607e40168583031200dc25981230e960ab46ba82a31dba1aac35886750cfe0c3c08f400d803e080c0fc8039007a00ec2d680eb02520ab40d58051009204dc22e83eb0019022e00b802d011310441b8405d802e104420288e8803f021c00b801f041200b42088417080a01e4474809f02d2079c21d80c080970e942da823a803f005c02e81550876012c1418167002e017421d804b0506027c0438089002e017421d804b0506027c04385b5056e048c185820902d2152c0eb8255003e02142c6404b80ba021c15b81cd0096027c04581230261022e0e680899dfa04fa025c017099600e421d804b042216e4091855b027d01760aa892b006b) (ReplayFast.packedGroup 6 0x2b41d6400d899225d413c4009802e000c0568017000600640028009003e00ac71c830f001a09e411783c7000215b4125402b8c760014236800304d612cc3a7873b0e963724081829b09d212b420280ed064222e439080ef090a137478b401f802e0024001801900560dd400f839a8057005c001800d082209e2006c017000a11b4001897508221322004c017000600bc006802b092a000c00c826b00120a6c1d780688013005c00180191c7200ac18780ff028a00bc0fc816120fa123420a8008805f0e9403086d2805700640158017000619dc2088374805b10141fd402b802e00142368003003209ac259874b1aea104424483750052122c02180a70152168410586ab09b618dc0154029802e000c20284e48047093404e82ca802b005c00180148033080c1ea86830962071c0df401589320ff421e4011802e000c0ec400d8822136a004c3b303b1000e00b80030962080c0048415041205a42c2821d03d2048c04b8011033e41f4151800d02f2071c2a589dd00de06442a681830a060b242da8b01066610045898aff0e1e2cd2008c009000612c420a8203041216140b4821d012e0d1c0918011028a08b400b8003041205a410e82030b0a152c0028103001212c420a8097068e00440a28015002616d40388067024607a41dc80850eea18140ee81b1004612441ce820f082e0062011c0170006001408180090962105410182090b0a05a410e8097068e00440a2808503d20ee4317861f03fe005400985b5038218c41c7805b0722073c28a82248033000c0e0800503021ba44ec401582d207a42c2818707720214061834c8027005c104821d012e080c2c284b1036e140c2958065024e00541c6851d092d004600b8011000608240b4821d012e0024091820303d216142588005020610540e0813b0026008c1d984d3077234840db80750c6209040f78f23071e01ac57a805e8027000c1048169043a025c0048123040607a4258842903220802008c009000612c420a8203041216140b4821d012e0d1c09181e9061e0514006801102be0802008c585068e0c3c0a2816903d2008c1dc815f1a42090410f400da0fa008c26982e68013000c6dd8003003a0364001820304121614004854a8007000c02a8017000603ac04b809b02d203a421d8209001a00441008013004e00640db818703f200a40f480410c4217f2014c02901d5006607581ef024e050c03688570c4207fc0074013800a08240ac815b0b0a06b46a181f9027607bc68f806b01a22dd45b9819d16d5004600b800d000603ac04b816901d210ec10484ab084606440f485fd0c0a1884007815d1a86004c092820f0671003e04b809b02d208241a38041028606dc0de8187048207ca006c00301d6025c04d816901d210ec10484ab084600341078011075a07bc2da87d5203610e430286210742003c0c8801902ca004c01c80410a2a02ca009c80b100e373c3ff4011802e019c002810301d6025c04d816901d210ec1048df101b6016400881f90026049c0a18f2d0362062c42b81dd185e064c2d5401381d2089c07581690412004c014ccf9042d004e00b800501d603a421d823d03d201b40b285fd087208e4302817f00261ba420b89d88027005c4c583f71311004600b80eb012e05a410484ab0846004a006c017000a040c00180eb012e026c0b480e9087608242558423001a37c406d804f01fa016402b8145061e11c4008801383ee064403681e90872215c0b286210082050c1a1817f034a0542008c169041207e46318c6d17f6038c37c8c9718e606c408a81dc801b000c0758097013603a421d83ad0b6a1f5421c83a1001a003e1008027035a06a401481391009003600b8003075a10e480d87d503de03ac04b8169087608242558423032200640b281f9034a026419c80dd029e145a001c017001a0044001800f15a500462088010801f001c00b8011001e003410d4011801a000c577800f000e287a007c00d000a003c0088ae508ce276c00b8319159a0014076829307fa083c56d84fb04c61fc2008c017001e0014076829308da160c259874f1b520044087400f802e0014006800302062bbc0c4858309661d54395884f13c100360018005001a003c00986c703f5004e00681c30009003e006800503860034002800f08ce001407d801180ce021a007c005139e083c0fd400d802e003400180050206004c0aa82b7041205a40439079036a0164010861b001e004421480d904aa37c4108826105c2057c042818d0282027c01281c701ba177a007c01702aa0adc1048169010e41e40da80590042186c00281030a96079c0dc81c901821404012825f001e039c15c824304c20454017844f0cc6051419880a3005a07ac1278333192d00be104816902aa0adc83c8087036a01642a581b903ce008430d80050206009412f800f0486039c13081150572063c09b81cb04ca0ccc1968596804b055415b820920f205a404381b500b2008430d81e7009a0722010c005020608642dc8df10a960e940be81e702ca0f9a00fc08702aa0adc1048169036a016483c813103b616e408684e30c8e191411b81e28027003400180170aea2872006c00d05c20a8c0038227041218240468194801b001c001800d0d8e08240fc856e801b005c00382a3000a040c0c48207000642743a68ce3001a083410781691392)) (q (ReplayFast.packedGroup 5 0x18143bd80cb001e035c665874f0e7605241b18003015a076420884db199a07bc26480e520fa16d403b83b3004e0efc245400f802e0004001800f08221222007c017001610ac0028103001e0e3c22580010012181430f862f0406332c3a7873b0006076420881af09b6071c0118ccd02161322007c00100121814005861f02920d8c00b8001000602b40ec8411070a046424481af0045002e0088017000a000423680090c0a000c003848909b6096431986210c6209ac259874f0e763334264822b05960ef461785650081001e2088001802e00243028003000a126427c800100ce0054003809b00160ffc21184ab0c5603a431881fd001e0f9425286e9030a41f409783b30a9638b402d856b19d2071a005c00b002e001c004842b050600540018499000a040c0488035013d002e00b80030932128400280090c0a07f400582f30a52032c12380130f0e35d476b800f800e026c00a800100ce000c27c80090c0a001410083b3032a003a009c00303fa001c00084f9001218140028ccd030a41f42da854a8017001c04d8097000613e41a3801500121814002873f19c635d43c48ccd030a41f41d981451bba0652003c0030016005c00180ad0006005427c8009070a06bc00f800707ca12c400e834d026a053c06c808d0f01001e00f80150006001c0fe84f9002641f400c83b30062122a00fc0770001006e00b906e800f005c00a80010012006c31480071d46027a003c0170006006c1ff81c107ca1264004860505e6001c39f81850782091a00dc62b0011004e0008067001218140018005001f1ba40c2400b81d60ffa000c0870006004c00081850012181400181fd000a33343c38d7507ca257c12340018006002c1ff80eb0002000c00583ff0956108c27c8009012e0644310800f00a90006001800b07fe13e40708195000203ac064809b07660052009c00300160ffc31880088017005c00181fd09f212640048605000a040c31d800b0092006c0c281d101da3334763891f0f0e032c6e48247034e080419083fd012e152c13b843d068e05a40ba83b30025006e00b800303fa001424c863b0016012421580090c5e345c2398605033e04bc33f894f0f461e94671873b05e6195429080e48017000c0fe842b07ca002c00d80198196137c000400b800607f40028103030a07445008321048d0026001800909f2001408181690412002c0fe82b702aa021c10c825f0b6a0082005c009000608240b4801f07fe00641f28005020619440fc800b052207441348213019604bc3a0400b802e18ec0018009003e0ffc24c801907ca0a1c2328fbb0ad616840f7800a803f03a400b80031a0a) (ReplayFast.packedGroup 4 0x420d84130006005c24c831b1389000e00080170836104c24c8003159a085404a80051596001c5048e0b04a21eac170872b044e0cec06f829911d9001e14a80d2800b000400b84130836126410a82bb08320e9417e8033025a282403c81fb11d9000e00080170826106c24c80b1057612c420c8003000e2b2c002847d11da0ed44e24005802e12c41c281210bea001430f80a50a1e14340218491077e11740248346800b10940028d8e800f005c1c28627074a10946c78121000b054c02140038002005c20c82bb070a03dc1d282fd0241000600b800b001210ec0008003038218140028375078a10240a48363013e00b2002c00b0876001c002800108da000c006841f12ea092a006c01700121814001800100160704135800508da12cc3a68d5d0cee1a442b5800f000e00340008005001218143bd80cb0402002c15b815508da000c0e0826b09661d346718409041205a4080804b09ea07a40d0811503e9003e00b800b056e10ec0038155000a00042368003038209ac259874d1aba1d2c6ba80090c0a380433f84e90992107c348877b029210242b5820902d2032c1b1804b004a07a40da81c5012e1552003c0170002000c00580090c9203fc0038029015a0e1405c809f02f6006a005c017001610ac00080050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25489 : (runProg 6 (evenMask 217) (s25489,get4 s25489 0) p25489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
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
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h63 h64 h78 h79 h84 h87 h90 h112 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s25489 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4404 u87 87) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1160,Z5676,Z1160,Z1160⟩,⟨(R u40 (R u8 Z2056 8) 40),Z7134,(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u1 Z200 1),Z4710,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1398,Z5775,Z1398,Z1398⟩,⟨(R Z2294 u112 112),Z7647,(R Z2294 u112 112),(R Z2294 u112 112)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u107 Z558 107),(R Z5048 u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u78 Z1559 78),Z6130,(R u78 Z1559 78),(R u78 Z1559 78)⟩,Z2575,Z3517⟩,⟨⟨(R Z960 u20 20),(R Z5506 u22 22),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u43 Z1801 43),(R Z6828 u64 64),(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2770,Z3842⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4534 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1254,Z5702,Z1254,Z1254⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7307 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u90 Z2982 90)⟩,⟨⟨(R Z296 u72 72),(R Z4970 u87 87),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1439 u20 20) u26 26),Z5798,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u45 Z2334 45),(R Z7704 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3206⟩,⟨⟨(R u45 Z638 45),(R Z5445 u22 22),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u63 Z1590 63),Z6418,(R u63 Z1590 63),(R u63 Z1590 63)⟩,Z2628,Z3613⟩,⟨⟨(R u84 Z1027 84),(R Z5538 u87 87),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1867,Z6897,Z1867,Z1867⟩,Z2787,Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4580,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1337 90),Z5726,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2214 43),(R (R Z7342 u16 16) u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u63 (R u43 Z3016 43) 63)⟩,⟨⟨(R u1 Z414 1),Z5004,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1467,(R Z5823 u112 112),Z1467,Z1467⟩,⟨(R u113 Z2507 113),(R Z7847 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3314 u112 112) u127 127)⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u111 111),(R Z5462 u22 22),(R (R u79 (R Z773 u77 77) 79) u111 111),(R (R u79 (R Z773 u77 77) 79) u111 111)⟩,⟨Z1661,(R Z6597 u64 64),Z1661,Z1661⟩,(R u84 Z2669 84),Z3708⟩,⟨⟨(R Z1065 u22 22),(R Z5557 u87 87),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1939,Z6977,Z1939,Z1939⟩,Z2840,(R Z4104 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4640,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1354 90),Z5753,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u43 Z2243 43),Z7426,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3089⟩,⟨⟨(R u78 Z498 78),Z5023,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1523,(R Z5853 u112 112),Z1523,Z1523⟩,(R u49 Z2526 49),Z3418⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R (R Z5483 u22 22) u112 112),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6735,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2719 113),Z3793⟩,⟨⟨Z1137,(R Z5584 u87 87),Z1137,Z1137⟩,⟨(R Z1995 u104 104),Z7077,(R Z1995 u104 104),(R Z1995 u104 104)⟩,Z2875,(R (R Z4349 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4412 u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1167,(R Z5682 u112 112),Z1167,Z1167⟩,⟨(R u40 Z2060 40),Z7163,(R u40 Z2060 40),(R u40 Z2060 40)⟩,Z2952⟩,⟨⟨(R u65 Z227 65),(R (R Z4952 u22 22) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1409,(R Z5781 u112 112),Z1409,Z1409⟩,⟨(R (R u45 Z2312 45) u47 47),Z7660,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z587 u16 16),Z5054,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1563 90),(R Z6242 u16 16),(R u90 Z1563 90),(R u90 Z1563 90)⟩,(R u49 Z2588 49),Z3540⟩,⟨⟨(R Z988 u87 87),(R Z5524 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1819 107),Z6856,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2775,Z3859⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4554,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1279 u26 26),Z5710,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7320 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u79 Z344 79),(R (R Z4974 u87 87) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u84 Z1447 84),Z5803,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2361 109),Z7743,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3210⟩,⟨⟨(R u78 Z711 78),(R (R Z5449 u22 22) u112 112),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R (R Z1620 u87 87) u127 127),Z6438,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,(R Z2650 u20 20),Z3618⟩,⟨⟨(R u84 Z1031 84),(R Z5543 u87 87),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1884 u104 104),Z6934,(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R u63 Z2802 63),Z3885⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4599,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1341 90),(R Z5733 u112 112),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2226 107),(R Z7355 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z455 u77 77),Z5008,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1473,(R Z5828 u112 112),Z1473,Z1473⟩,(R u113 Z2511 113),Z3322⟩,⟨⟨(R u79 (R u78 Z806 78) 79),(R Z5467 u22 22),(R u79 (R u78 Z806 78) 79),(R u79 (R u78 Z806 78) 79)⟩,⟨Z1669,Z6716,Z1669,Z1669⟩,(R u84 Z2674 84),Z3756⟩,⟨⟨(R Z1091 u87 87),(R Z5563 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u40 Z1956 40),(R Z6991 u64 64),(R u40 Z1956 40),(R u40 Z1956 40)⟩,(R u40 Z2846 40),(R (R Z4315 u22 22) u87 87)⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4660,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u90 Z1359 90),Z5757,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u43 Z2247 43),(R Z7467 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3096⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z5029,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1546 90),Z5860,(R u90 Z1546 90),(R u90 Z1546 90)⟩,(R u49 Z2530 49),Z3437⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R (R Z5489 u22 22) u112 112),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1754,Z6745,Z1754,Z1754⟩,Z2731,Z3800⟩,⟨⟨Z1143,(R Z5658 u112 112),Z1143,Z1143⟩,⟨Z2038,Z7092,Z2038,Z2038⟩,(R Z2887 u104 104),(R Z4357 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1210,(R Z5688 u112 112),Z1210,Z1210⟩,⟨(R u40 (R u8 Z2064 8) 40),(R Z7184 u16 16),(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,Z2963⟩,⟨⟨(R Z244 u77 77),(R Z4957 u22 22),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1413,Z5789,Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R Z7672 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z591 u16 16),(R (R Z5422 u22 22) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1573,Z6350,Z1573,Z1573⟩,(R u113 Z2604 113),Z3572⟩,⟨⟨(R u84 Z1019 84),(R Z5528 u87 87),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1841,(R Z6882 u64 64),Z1841,Z1841⟩,Z2779,Z3864⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4560,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1286 90),Z5714,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2177,(R Z7329 u16 16),Z2177,Z2177⟩,(R u90 Z2991 90)⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z4992,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u90 Z1451 90),(R Z5808 u112 112),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7793 u64 64),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩,⟨⟨(R u78 (R Z720 u77 77) 78),(R Z5454 u22 22),(R u78 (R Z720 u77 77) 78),(R u78 (R Z720 u77 77) 78)⟩,⟨Z1630,Z6466,Z1630,Z1630⟩,Z2660,Z3633⟩,⟨⟨(R u84 Z1035 84),(R Z5547 u87 87),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1888 u104 104),Z6956,(R Z1888 u104 104),(R Z1888 u104 104)⟩,Z2816,(R Z4063 u22 22)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4610,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1345 90),Z5739,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u107 Z2232 107),(R Z7362 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3052⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z5013,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1505,Z5833,Z1505,Z1505⟩,(R u113 Z2515 113),Z3339⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5471 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1674,Z6722,Z1674,Z1674⟩,(R u49 Z2686 49),Z3762⟩,⟨⟨Z1124,(R Z5573 u87 87),Z1124,Z1124⟩,⟨Z1979,(R Z7015 u64 64),Z1979,Z1979⟩,Z2853,(R Z4324 u22 22)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4678,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1365,Z5762,Z1365,Z1365⟩,⟨(R u43 Z2251 43),(R Z7565 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3103⟩,⟨⟨(R u107 Z542 107),Z5033,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z5869,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,(R u113 Z2550 113),Z3491⟩,⟨⟨(R u90 Z926 90),(R Z5495 u22 22),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1769,(R (R Z6778 u16 16) u64 64),Z1769,Z1769⟩,(R Z2756 u22 22),Z3814⟩,⟨⟨Z1147,Z5664,Z1147,Z1147⟩,⟨(R (R Z2046 u104 104) u111 111),Z7109,(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,(R Z2891 u104 104),(R Z4361 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4518,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1240 84),Z5696,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u40 (R u8 Z2068 8) 40),(R Z7297 u16 16),(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,Z2973⟩,⟨⟨(R u78 Z282 78),(R Z4963 u22 22),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1432,Z5793,Z1432,Z1432⟩,⟨Z2329,Z7682,Z2329,Z2329⟩,Z3186⟩,⟨⟨Z614,(R (R Z5428 u22 22) u87 87),Z614,Z614⟩,⟨(R u63 Z1579 63),Z6402,(R u63 Z1579 63),(R u63 Z1579 63)⟩,(R u113 Z2614 113),Z3598⟩,⟨⟨(R u84 Z1023 84),(R Z5533 u87 87),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1853,Z6889,Z1853,Z1853⟩,Z2783,Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4571 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1306,(R Z5720 u112 112),Z1306,Z1306⟩,⟨Z2203,(R Z7336 u16 16),Z2203,Z2203⟩,(R u43 Z3002 43)⟩,⟨⟨(R u8 Z365 8),Z4998,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u90 Z1455 90),Z5814,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u49 Z2495 49),(R Z7817 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3308⟩,⟨⟨(R u79 Z756 79),(R Z5458 u22 22),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6530 u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u84 Z2664 84),Z3649⟩,⟨⟨(R u84 Z1039 84),(R Z5553 u87 87),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1924 109),(R Z6970 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2836 u87 87),Z4092⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4626,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1349 90),(R Z5744 u112 112),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2239 107),(R (R Z7382 u16 16) u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z5018,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1515 u77 77),(R Z5844 u112 112),(R Z1515 u77 77),(R Z1515 u77 77)⟩,(R u113 Z2521 113),Z3372⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5477 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6730 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2712 113),Z3767⟩,⟨⟨Z1131,(R (R Z5578 u87 87) u112 112),Z1131,Z1131⟩,⟨(R Z1991 u104 104),(R Z7035 u64 64),(R Z1991 u104 104),(R Z1991 u104 104)⟩,Z2868,(R Z4336 u22 22)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4696 u112 112),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1388,Z5766,Z1388,Z1388⟩,⟨(R u107 Z2272 107),(R Z7611 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z5043,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R u78 Z1555 78),Z6050,(R u78 Z1555 78),(R u78 Z1555 78)⟩,(R u113 Z2555 113),Z3498⟩,⟨⟨Z954,(R (R Z5500 u22 22) u112 112),Z954,Z954⟩,⟨Z1779,Z6821,Z1779,Z1779⟩,Z2763,Z3823⟩,⟨⟨Z1153,Z5670,Z1153,Z1153⟩,⟨(R u40 Z2051 40),Z7115,(R u40 Z2051 40),(R u40 Z2051 40)⟩,(R u113 Z2921 113),(R Z4388 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4406 u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1161,Z5677,Z1161,Z1161⟩,⟨(R u40 Z2057 40),(R Z7136 u64 64),(R u40 Z2057 40),(R u40 Z2057 40)⟩,Z2942⟩,⟨⟨(R u1 Z206 1),Z4714,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1399,Z5777,Z1399,Z1399⟩,⟨(R u45 Z2300 45),Z7649,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z565,(R Z5049 u112 112),Z565,Z565⟩,⟨Z1560,Z6134,Z1560,Z1560⟩,(R u49 Z2576 49),Z3519⟩,⟨⟨(R u84 Z970 84),(R Z5521 u87 87),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1807,(R Z6838 u64 64),Z1807,Z1807⟩,Z2772,Z3848⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4536 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1275 u26 26),Z5703,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7308 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2983⟩,⟨⟨Z300,(R Z4971 u87 87),Z300,Z300⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5799,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u45 Z2335 45),(R Z7711 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3207⟩,⟨⟨(R u78 Z708 78),(R Z5446 u22 22),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u79 Z1601 79),Z6422,(R u79 Z1601 79),(R u79 Z1601 79)⟩,Z2636,Z3614⟩,⟨⟨(R u84 Z1028 84),(R Z5539 u87 87),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1873,Z6898,Z1873,Z1873⟩,(R u63 Z2795 63),Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4592,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1338 90),(R Z5727 u112 112),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2222 43),(R Z7344 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u63 (R u43 Z3018 43) 63)⟩,⟨⟨(R u65 Z434 65),Z5005,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1468,Z5824,Z1468,Z1468⟩,⟨(R u113 Z2508 113),(R Z7850 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u111 111),(R Z5464 u22 22),(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R u79 (R Z774 u77 77) 79) u111 111)⟩,⟨Z1664,(R Z6598 u64 64),Z1664,Z1664⟩,Z2671,Z3716⟩,⟨⟨Z1076,(R Z5560 u87 87),Z1076,Z1076⟩,⟨Z1943,Z6978,Z1943,Z1943⟩,Z2841,Z4110⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4644,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1355 90),Z5754,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u43 Z2244 43),(R Z7433 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3090⟩,⟨⟨(R u90 Z499 90),(R Z5024 u112 112),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5854 u112 112),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,(R u49 Z2527 49),Z3432⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z5484 u22 22),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1731,Z6736,Z1731,Z1731⟩,(R u113 Z2720 113),Z3794⟩,⟨⟨Z1138,Z5653,Z1138,Z1138⟩,⟨(R u40 Z2006 40),Z7079,(R u40 Z2006 40),(R u40 Z2006 40)⟩,Z2877,(R (R Z4350 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4414 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1172,Z5683,Z1172,Z1172⟩,⟨(R u40 Z2061 40),Z7164,(R u40 Z2061 40),(R u40 Z2061 40)⟩,Z2957⟩,⟨⟨(R u65 Z232 65),(R Z4954 u22 22),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1410,Z5783,Z1410,Z1410⟩,⟨(R u109 Z2314 109),Z7662,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3153 u127 127)⟩,⟨⟨(R Z588 u16 16),(R (R Z5419 u22 22) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z6298,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,(R u49 Z2591 49),Z3553⟩,⟨⟨(R u84 Z1016 84),(R Z5525 u87 87),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u107 Z1827 107),Z6858,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2776,Z3860⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4555,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1281 90),Z5711,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2155,(R Z7321 u16 16),Z2155,Z2155⟩,(R u90 Z2988 90)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4975 u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u84 Z1448 84),Z5804,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7775 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩,⟨⟨(R u78 Z712 78),(R Z5450 u22 22),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1625,Z6442,Z1625,Z1625⟩,(R Z2651 u20 20),Z3619⟩,⟨⟨(R u84 Z1032 84),(R Z5544 u87 87),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1885 u104 104),Z6943,(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u63 Z2805 63),Z3886⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4600,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1342 90),Z5734,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2228 107),(R Z7358 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3041 107)⟩,⟨⟨Z459,Z5009,Z459,Z459⟩,⟨Z1477,(R Z5829 u112 112),Z1477,Z1477⟩,(R u113 Z2512 113),Z3325⟩,⟨⟨(R u79 Z809 79),(R (R Z5468 u22 22) u112 112),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨Z1671,Z6717,Z1671,Z1671⟩,Z2675,Z3758⟩,⟨⟨Z1093,(R Z5566 u87 87),Z1093,Z1093⟩,⟨(R u40 Z1959 40),(R Z7000 u64 64),(R u40 Z1959 40),(R u40 Z1959 40)⟩,Z2847,(R Z4321 u22 22)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4664,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1360,Z5758,Z1360,Z1360⟩,⟨(R u43 Z2248 43),(R Z7487 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3100⟩,⟨⟨(R u90 Z505 90),Z5030,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1547,(R Z5863 u112 112),Z1547,Z1547⟩,(R u49 Z2531 49),Z3439⟩,⟨⟨(R u84 Z922 84),(R Z5491 u22 22),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1755,(R Z6747 u64 64),Z1755,Z1755⟩,Z2734,Z3810⟩,⟨⟨Z1144,Z5659,Z1144,Z1144⟩,⟨Z2041,Z7102,Z2041,Z2041⟩,Z2888,(R Z4358 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4494 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u8 Z1211 8),Z5689,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u40 (R u8 Z2065 8) 40),Z7230,(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,(R Z2970 u26 26)⟩,⟨⟨Z247,(R Z4960 u22 22),Z247,Z247⟩,⟨Z1419,Z5790,Z1419,Z1419⟩,⟨(R u109 Z2323 109),Z7678,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z608,(R (R Z5425 u22 22) u87 87),Z608,Z608⟩,⟨Z1574,Z6354,Z1574,Z1574⟩,(R u113 Z2605 113),Z3575⟩,⟨⟨(R u84 Z1020 84),(R Z5529 u87 87),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1847,Z6886,Z1847,Z1847⟩,Z2780,Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4564,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1287 90),Z5715,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2178,(R (R Z7331 u16 16) u64 64),Z2178,Z2178⟩,(R u90 Z2992 90)⟩,⟨⟨(R u8 Z359 8),Z4993,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1452 90),(R Z5809 u112 112),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z7795 u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3301⟩,⟨⟨(R u78 (R Z721 u77 77) 78),(R Z5455 u22 22),(R u78 (R Z721 u77 77) 78),(R u78 (R Z721 u77 77) 78)⟩,⟨Z1636,Z6474,Z1636,Z1636⟩,(R u84 Z2661 84),Z3635⟩,⟨⟨(R u84 Z1036 84),(R Z5549 u87 87),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1889 u104 104),(R Z6958 u64 64),(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z2819,(R Z4066 u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4614,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1346 90),Z5740,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u107 Z2233 107),(R Z7365 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3067⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5015,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1507,Z5835,Z1507,Z1507⟩,(R u113 Z2516 113),Z3351⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5473 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1675,Z6726,Z1675,Z1675⟩,(R u49 Z2688 49),Z3763⟩,⟨⟨Z1125,(R Z5574 u87 87),Z1125,Z1125⟩,⟨Z1988,Z7027,Z1988,Z1988⟩,(R u40 Z2856 40),(R Z4328 u22 22)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4680,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1383,(R Z5763 u112 112),Z1383,Z1383⟩,⟨(R u43 Z2252 43),(R Z7577 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3104⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z5034,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨(R u90 Z1552 90),Z5978,(R u90 Z1552 90),(R u90 Z1552 90)⟩,(R u113 Z2551 113),Z3493⟩,⟨⟨(R u90 Z927 90),(R Z5496 u22 22),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1772,(R Z6805 u64 64),Z1772,Z1772⟩,(R Z2757 u22 22),Z3817⟩,⟨⟨Z1149,Z5666,Z1149,Z1149⟩,⟨(R (R Z2047 u104 104) u111 111),Z7111,(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,(R Z2892 u104 104),(R Z4362 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4522,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1242,(R Z5698 u112 112),Z1242,Z1242⟩,⟨(R u40 (R u8 Z2069 8) 40),(R Z7298 u16 16),(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,(R u90 Z2976 90)⟩,⟨⟨(R u78 Z290 78),(R Z4964 u22 22),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1434 u20 20) u26 26),Z5794,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u45 Z2330 45),(R Z7684 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3189⟩,⟨⟨Z615,(R (R Z5429 u22 22) u87 87),Z615,Z615⟩,⟨(R u63 Z1581 63),Z6406,(R u63 Z1581 63),(R u63 Z1581 63)⟩,(R u113 Z2616 113),Z3599⟩,⟨⟨(R u84 Z1024 84),(R Z5534 u87 87),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u40 Z1854 40),Z6891,(R u40 Z1854 40),(R u40 Z1854 40)⟩,Z2784,Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4572 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1334 90),Z5721,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2204,(R Z7338 u16 16),Z2204,Z2204⟩,(R u63 (R u43 Z3005 43) 63)⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z4999,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨(R u84 Z1457 84),Z5817,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u49 Z2496 49),(R Z7832 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R (R Z3311 u112 112) u127 127)⟩,⟨⟨(R u79 Z758 79),(R (R Z5459 u22 22) u112 112),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6570,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2665,Z3651⟩,⟨⟨(R u84 Z1040 84),(R (R Z5554 u87 87) u112 112),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u109 Z1925 109),Z6972,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R Z2837 u87 87) u127 127),Z4096⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4628,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1350 90),(R Z5745 u112 112),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2240 107),(R (R Z7391 u16 16) u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3079⟩,⟨⟨(R u78 Z492 78),Z5019,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1516 u77 77),(R Z5845 u112 112),(R Z1516 u77 77),(R Z1516 u77 77)⟩,(R u49 Z2523 49),Z3375⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5478 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6732 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2713 113),Z3769⟩,⟨⟨Z1133,(R (R Z5579 u87 87) u112 112),Z1133,Z1133⟩,⟨(R Z1992 u104 104),(R Z7056 u16 16),(R Z1992 u104 104),(R Z1992 u104 104)⟩,Z2870,(R Z4344 u22 22)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4698 u112 112),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1391,(R Z5769 u112 112),Z1391,Z1391⟩,⟨(R u107 Z2276 107),(R Z7631 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨(R u107 Z554 107),Z5044,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 Z1556 90),(R Z6098 u64 64),(R u90 Z1556 90),(R u90 Z1556 90)⟩,(R u113 Z2556 113),Z3500⟩,⟨⟨(R Z957 u20 20),(R (R Z5501 u22 22) u112 112),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1780,Z6822,Z1780,Z1780⟩,Z2764,Z3825⟩,⟨⟨Z1154,Z5672,Z1154,Z1154⟩,⟨(R u40 Z2052 40),(R Z7117 u64 64),(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R u113 Z2924 113),(R Z4392 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4408 u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1164,Z5678,Z1164,Z1164⟩,⟨(R u40 (R u8 Z2058 8) 40),(R Z7144 u64 64),(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,Z2946⟩,⟨⟨(R u65 Z221 65),Z4716,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1407,(R Z5779 u112 112),Z1407,Z1407⟩,⟨(R u45 Z2307 45),(R Z7651 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3141 109)⟩,⟨⟨Z579,Z5051,Z579,Z579⟩,⟨(R u78 Z1561 78),(R Z6166 u64 64),(R u78 Z1561 78),(R u78 Z1561 78)⟩,(R u49 Z2578 49),Z3521⟩,⟨⟨(R u84 Z971 84),(R Z5522 u87 87),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u107 Z1815 107),(R Z6847 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2773,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4538,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1276 u26 26),Z5708,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7317 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2984⟩,⟨⟨(R u8 Z310 8),(R Z4972 u87 87),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u90 Z1442 90),Z5800,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2337 45),Z7736,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3208⟩,⟨⟨(R u78 Z709 78),(R Z5447 u22 22),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u79 Z1604 79),Z6430,(R u79 Z1604 79),(R u79 Z1604 79)⟩,Z2642,Z3615⟩,⟨⟨(R u84 Z1029 84),(R Z5540 u87 87),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1878,(R Z6900 u64 64),Z1878,Z1878⟩,(R u63 Z2796 63),Z3883⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4596,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1339 90),Z5728,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u43 Z2224 43),(R Z7345 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u65 Z440 65),Z5006,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,Z5825,Z1471,Z1471⟩,⟨(R u113 Z2509 113),(R Z7851 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3316 u112 112)⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z5465 u22 22),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1665,(R Z6626 u64 64),Z1665,Z1665⟩,(R u84 Z2672 84),Z3719⟩,⟨⟨Z1077,(R (R Z5561 u87 87) u112 112),Z1077,Z1077⟩,⟨Z1949,Z6979,Z1949,Z1949⟩,(R u40 Z2843 40),Z4112⟩⟩,⟨⟨⟨Z139,Z4652,Z139,Z139⟩,⟨(R u90 Z1356 90),Z5755,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u43 Z2245 43),(R Z7460 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3091⟩,⟨⟨(R u90 Z501 90),Z5026,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5855 u112 112),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,(R u49 Z2528 49),Z3433⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z5486 u22 22),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1742,Z6743,Z1742,Z1742⟩,(R u113 Z2725 113),Z3795⟩,⟨⟨Z1140,Z5654,Z1140,Z1140⟩,⟨(R Z2022 u47 47),(R Z7081 u64 64),(R Z2022 u47 47),(R Z2022 u47 47)⟩,Z2879,(R (R Z4351 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4416 u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1201,Z5684,Z1201,Z1201⟩,⟨(R u40 (R u8 Z2062 8) 40),Z7167,(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,Z2958⟩,⟨⟨(R u65 Z233 65),(R Z4955 u22 22),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1411,Z5784,Z1411,Z1411⟩,⟨(R u109 Z2315 109),(R Z7666 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3158⟩,⟨⟨Z589,(R (R Z5420 u22 22) u87 87),Z589,Z589⟩,⟨(R u78 Z1565 78),Z6314,(R u78 Z1565 78),(R u78 Z1565 78)⟩,(R u113 Z2602 113),Z3555⟩,⟨⟨(R u84 Z1017 84),(R Z5526 u87 87),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u107 Z1828 107),Z6860,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2777,Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4556,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1283 90),(R Z5712 u112 112),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2175,(R Z7323 u16 16),Z2175,Z2175⟩,Z2989⟩,⟨⟨(R u8 Z354 8),(R Z4976 u87 87),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1449,Z5805,Z1449,Z1449⟩,⟨(R u109 Z2363 109),(R Z7781 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩,⟨⟨(R u78 (R Z718 u77 77) 78),(R Z5451 u22 22),(R u78 (R Z718 u77 77) 78),(R u78 (R Z718 u77 77) 78)⟩,⟨Z1626,(R Z6446 u64 64),Z1626,Z1626⟩,(R Z2652 u20 20),Z3620⟩,⟨⟨(R u84 Z1033 84),(R Z5545 u87 87),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1886 u104 104),(R Z6945 u64 64),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u63 Z2807 63),(R Z3954 u112 112)⟩⟩,⟨⟨⟨Z87,(R Z4604 u112 112),Z87,Z87⟩,⟨(R u90 Z1343 90),Z5735,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2229 107),(R Z7360 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z463,Z5010,Z463,Z463⟩,⟨Z1493,(R Z5830 u112 112),Z1493,Z1493⟩,(R u113 Z2513 113),Z3326⟩,⟨⟨(R u78 Z815 78),(R Z5469 u22 22),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1672,Z6718,Z1672,Z1672⟩,Z2681,Z3759⟩,⟨⟨(R Z1094 u87 87),(R (R Z5567 u87 87) u112 112),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1962,(R Z7008 u64 64),Z1962,Z1962⟩,(R u40 Z2850 40),(R Z4322 u22 22)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4668,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1361,Z5759,Z1361,Z1361⟩,⟨(R u43 Z2249 43),(R Z7511 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3101⟩,⟨⟨(R u43 Z522 43),(R Z5031 u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u78 Z1548 78),(R Z5864 u112 112),(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R u49 Z2532 49),Z3488⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R Z5492 u22 22),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1756,(R Z6767 u16 16),Z1756,Z1756⟩,Z2742,Z3811⟩,⟨⟨Z1145,Z5660,Z1145,Z1145⟩,⟨(R (R Z2043 u104 104) u111 111),Z7104,(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,(R Z2889 u104 104),(R Z4359 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4496 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u8 Z1221 8),(R Z5693 u112 112),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u40 Z2066 40),(R Z7264 u64 64),(R u40 Z2066 40),(R u40 Z2066 40)⟩,(R Z2971 u26 26)⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z4961 u22 22) u112 112),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1420,(R Z5791 u112 112),Z1420,Z1420⟩,⟨(R u109 Z2325 109),Z7679,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z612,(R (R (R Z5426 u22 22) u87 87) u112 112),Z612,Z612⟩,⟨(R u63 Z1576 63),Z6366,(R u63 Z1576 63),(R u63 Z1576 63)⟩,(R u113 Z2612 113),Z3583⟩,⟨⟨(R u84 Z1021 84),(R Z5530 u87 87),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u40 Z1849 40),Z6887,(R u40 Z1849 40),(R u40 Z1849 40)⟩,Z2781,Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4569 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1292,Z5718,Z1292,Z1292⟩,⟨Z2201,(R Z7332 u16 16),Z2201,Z2201⟩,Z2993⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z4994,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5811,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u49 Z2490 49),(R Z7796 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3303⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z5456 u22 22),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R Z1647 u64 64),Z6482,(R Z1647 u64 64),(R Z1647 u64 64)⟩,Z2662,Z3639⟩,⟨⟨(R u84 Z1037 84),(R Z5551 u87 87),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u45 Z1904 45),Z6966,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R Z2834 u127 127),(R Z4068 u87 87)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4616,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1347 90),Z5741,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2234 107),(R (R Z7369 u16 16) u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z486 78),(R Z5016 u112 112),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1510,Z5839,Z1510,Z1510⟩,(R u113 Z2518 113),Z3357⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5475 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1677,Z6727,Z1677,Z1677⟩,(R u49 Z2694 49),Z3764⟩,⟨⟨Z1127,(R Z5575 u87 87),Z1127,Z1127⟩,⟨Z1989,Z7028,Z1989,Z1989⟩,(R u40 Z2859 40),(R Z4330 u22 22)⟩⟩,⟨⟨⟨Z182,Z4684,Z182,Z182⟩,⟨Z1384,Z5764,Z1384,Z1384⟩,⟨(R u107 Z2270 107),(R Z7587 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3105⟩,⟨⟨(R u107 Z547 107),(R Z5037 u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u78 Z1553 78),Z5998,(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u113 Z2553 113),Z3495⟩,⟨⟨Z936,(R Z5497 u22 22),Z936,Z936⟩,⟨Z1774,(R Z6817 u64 64),Z1774,Z1774⟩,(R Z2760 u22 22),Z3818⟩,⟨⟨Z1151,(R Z5667 u112 112),Z1151,Z1151⟩,⟨(R Z2048 u111 111),Z7113,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u49 Z2902 49),(R Z4363 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4524,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1245 84),(R Z5699 u112 112),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2102,(R Z7302 u16 16),Z2102,Z2102⟩,Z2978⟩,⟨⟨(R u78 Z291 78),(R Z4967 u87 87),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1435 u20 20) u26 26),Z5796,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u45 Z2331 45),(R Z7686 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3195⟩,⟨⟨Z616,(R Z5443 u22 22),Z616,Z616⟩,⟨(R u63 Z1585 63),Z6410,(R u63 Z1585 63),(R u63 Z1585 63)⟩,(R u113 Z2617 113),Z3601⟩,⟨⟨(R u84 Z1025 84),(R Z5536 u87 87),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u40 Z1856 40),Z6892,(R u40 Z1856 40),(R u40 Z1856 40)⟩,Z2785,Z3878⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4574,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1335 90),Z5722,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2206,(R Z7339 u16 16),Z2206,Z2206⟩,(R u43 Z3009 43)⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z5000,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R u84 Z1459 84),(R Z5818 u112 112),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u49 Z2505 49),Z7843,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3312 u127 127)⟩,⟨⟨(R u79 Z767 79),(R Z5460 u22 22),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1653,Z6574,Z1653,Z1653⟩,Z2666,Z3680⟩,⟨⟨(R u84 Z1041 84),(R Z5555 u87 87),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u109 Z1930 109),Z6973,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R Z2838 u87 87) u127 127),Z4098⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4630 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1351 90),Z5747,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7394 u16 16) u64 64),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3083⟩,⟨⟨(R u78 Z496 78),Z5021,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1517 u77 77),Z5847,(R Z1517 u77 77),(R Z1517 u77 77)⟩,(R u49 Z2524 49),Z3378⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5479 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6733,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2714 113),Z3771⟩,⟨⟨Z1134,(R Z5581 u87 87),Z1134,Z1134⟩,⟨(R Z1993 u104 104),(R (R Z7067 u16 16) u64 64),(R Z1993 u104 104),(R Z1993 u104 104)⟩,Z2871,(R Z4346 u22 22)⟩⟩,⟨⟨⟨Z194,(R Z4700 u112 112),Z194,Z194⟩,⟨Z1393,Z5772,Z1393,Z1393⟩,⟨(R u107 Z2277 107),(R Z7632 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u63 (R u45 Z3119 45) 63)⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z5045,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z6118,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,(R u113 Z2557 113),Z3501⟩,⟨⟨(R Z958 u20 20),(R Z5503 u22 22),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1781,Z6824,Z1781,Z1781⟩,Z2768,Z3830⟩,⟨⟨Z1155,Z5673,Z1155,Z1155⟩,⟨(R u40 (R u8 Z2053 8) 40),Z7125,(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,(R u113 Z2928 113),(R Z4396 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4410 u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1166,Z5681,Z1166,Z1166⟩,⟨(R u40 (R u8 Z2059 8) 40),(R Z7151 u64 64),(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,Z2949⟩,⟨⟨(R u65 Z226 65),Z4724,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1408,(R Z5780 u112 112),Z1408,Z1408⟩,⟨(R u45 Z2309 45),(R Z7659 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z586 u16 16),Z5052,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z6182,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,(R u49 Z2579 49),Z3525⟩,⟨⟨(R u84 Z972 84),(R Z5523 u87 87),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u107 Z1818 107),(R Z6855 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2774,Z3858⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4553,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1278 u26 26),Z5709,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7319 u16 16) u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u90 Z2985 90)⟩,⟨⟨(R u79 Z341 79),(R Z4973 u87 87),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1443 90),(R Z5802 u112 112),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2360 109),(R Z7740 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3209⟩,⟨⟨(R u78 Z710 78),(R Z5448 u22 22),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u79 Z1610 79),Z6434,(R u79 Z1610 79),(R u79 Z1610 79)⟩,Z2645,Z3616⟩,⟨⟨(R u84 Z1030 84),(R Z5542 u87 87),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1879,(R (R Z6931 u16 16) u64 64),Z1879,Z1879⟩,(R u63 Z2801 63),Z3884⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4597,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1340 90),Z5729,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z7353 u16 16),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u65 Z446 65),(R Z5007 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1472,Z5826,Z1472,Z1472⟩,(R u113 Z2510 113),Z3318⟩,⟨⟨(R u79 (R u78 Z804 78) 79),(R Z5466 u22 22),(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,⟨Z1668,Z6713,Z1668,Z1668⟩,(R u84 Z2673 84),Z3733⟩,⟨⟨(R Z1090 u87 87),(R Z5562 u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u40 Z1955 40),(R Z6981 u64 64),(R u40 Z1955 40),(R u40 Z1955 40)⟩,Z2844,(R (R Z4313 u22 22) u87 87)⟩⟩,⟨⟨⟨Z141,(R Z4656 u112 112),Z141,Z141⟩,⟨(R u90 Z1358 90),(R Z5756 u112 112),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u43 Z2246 43),Z7465,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3095⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z5027,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5858,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,(R u49 Z2529 49),Z3434⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z5488 u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1748,Z6744,Z1748,Z1748⟩,(R u113 Z2726 113),Z3799⟩,⟨⟨Z1142,Z5655,Z1142,Z1142⟩,⟨Z2035,Z7090,Z2035,Z2035⟩,Z2881,(R (R Z4352 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4484,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u8 Z1209 8),Z5685,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u40 Z2063 40),(R Z7171 u64 64),(R u40 Z2063 40),(R u40 Z2063 40)⟩,Z2960⟩,⟨⟨(R u65 Z239 65),(R Z4956 u22 22),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1412,Z5786,Z1412,Z1412⟩,⟨(R u109 Z2316 109),Z7668,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3176⟩,⟨⟨(R Z590 u16 16),(R (R Z5421 u22 22) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1572,(R Z6346 u64 64),Z1572,Z1572⟩,(R u113 Z2603 113),Z3561⟩,⟨⟨(R u84 Z1018 84),(R (R Z5527 u87 87) u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1837,(R Z6862 u64 64),Z1837,Z1837⟩,Z2778,Z3863⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4558,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1284 90),Z5713,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2176,(R Z7324 u16 16),Z2176,Z2176⟩,(R u90 Z2990 90)⟩,⟨⟨(R u8 Z356 8),(R Z4977 u87 87),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z5807 u112 112),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7790 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩,⟨⟨(R u78 (R Z719 u77 77) 78),(R Z5452 u22 22),(R u78 (R Z719 u77 77) 78),(R u78 (R Z719 u77 77) 78)⟩,⟨Z1627,Z6454,Z1627,Z1627⟩,Z2659,Z3632⟩,⟨⟨(R u84 Z1034 84),(R (R Z5546 u87 87) u112 112),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1887,Z6954,Z1887,Z1887⟩,Z2810,(R Z4061 u22 22)⟩⟩,⟨⟨⟨Z88,Z4608,Z88,Z88⟩,⟨(R u90 Z1344 90),(R Z5738 u112 112),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u107 Z2230 107),(R (R Z7361 u16 16) u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3047 u127 127)⟩,⟨⟨Z474,Z5012,Z474,Z474⟩,⟨Z1503,Z5832,Z1503,Z1503⟩,(R u113 Z2514 113),Z3328⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5470 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1673,Z6719,Z1673,Z1673⟩,(R u49 Z2682 49),Z3760⟩,⟨⟨Z1122,(R (R Z5572 u87 87) u112 112),Z1122,Z1122⟩,⟨Z1976,Z7013,Z1976,Z1976⟩,(R u40 Z2852 40),(R Z4323 u22 22)⟩⟩,⟨⟨⟨Z176,(R Z4676 u112 112),Z176,Z176⟩,⟨Z1362,Z5761,Z1362,Z1362⟩,⟨(R u43 Z2250 43),(R Z7538 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3102⟩,⟨⟨(R u43 Z532 43),Z5032,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u90 Z1550 90),(R Z5866 u112 112),(R u90 Z1550 90),(R u90 Z1550 90)⟩,(R u113 Z2549 113),Z3489⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R (R Z5494 u22 22) u112 112),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1768,(R Z6775 u16 16),Z1768,Z1768⟩,Z2748,Z3813⟩,⟨⟨Z1146,Z5663,Z1146,Z1146⟩,⟨(R (R Z2044 u104 104) u111 111),Z7108,(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,(R Z2890 u104 104),(R Z4360 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4514,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1238 84),Z5694,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u40 (R u8 Z2067 8) 40),(R Z7295 u16 16),(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,(R Z2972 u26 26)⟩,⟨⟨(R u78 Z281 78),(R Z4962 u22 22),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1423,Z5792,Z1423,Z1423⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z7681 u64 64),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,Z3185⟩,⟨⟨Z613,(R (R Z5427 u22 22) u87 87),Z613,Z613⟩,⟨Z1577,(R Z6398 u64 64),Z1577,Z1577⟩,(R u113 Z2613 113),Z3585⟩,⟨⟨(R u84 Z1022 84),(R Z5532 u87 87),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u40 Z1850 40),Z6888,(R u40 Z1850 40),(R u40 Z1850 40)⟩,Z2782,Z3873⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4570 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1293,Z5719,Z1293,Z1293⟩,⟨Z2202,(R Z7334 u16 16),Z2202,Z2202⟩,Z2999⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R Z4997 u112 112),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z5812,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u49 Z2491 49),Z7798,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3305⟩,⟨⟨(R u79 Z755 79),(R Z5457 u22 22),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6490 u64 64),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u84 Z2663 84),Z3641⟩,⟨⟨(R u84 Z1038 84),(R Z5552 u87 87),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u109 Z1918 109),Z6968,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R Z2835 u87 87) u127 127),Z4090⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4624,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1348 90),(R Z5743 u112 112),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2238 107),(R (R Z7376 u16 16) u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u90 Z488 90),Z5017,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1513 u77 77),(R Z5843 u112 112),(R Z1513 u77 77),(R Z1513 u77 77)⟩,(R u113 Z2519 113),Z3359⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5476 u22 22) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1678,Z6728,Z1678,Z1678⟩,(R u113 Z2708 113),Z3765⟩,⟨⟨Z1128,(R (R Z5577 u87 87) u112 112),Z1128,Z1128⟩,⟨(R Z1990 u104 104),Z7031,(R Z1990 u104 104),(R Z1990 u104 104)⟩,Z2867,(R Z4332 u22 22)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4694 u112 112),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1385,Z5765,Z1385,Z1385⟩,⟨(R u107 Z2271 107),(R Z7604 u64 64),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨(R u107 Z548 107),(R Z5042 u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1554,(R Z6026 u64 64),Z1554,Z1554⟩,(R u113 Z2554 113),Z3496⟩,⟨⟨Z953,(R (R Z5499 u22 22) u112 112),Z953,Z953⟩,⟨Z1778,Z6820,Z1778,Z1778⟩,Z2762,Z3820⟩,⟨⟨Z1152,Z5668,Z1152,Z1152⟩,⟨(R u40 Z2050 40),Z7114,(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z2916,(R Z4364 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4528,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5700 u112 112),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7306 u16 16) u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u90 Z2979 90)⟩,⟨⟨(R u78 Z293 78),(R Z4968 u87 87),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1437 u20 20) u26 26),(R Z5797 u112 112),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u45 Z2332 45),(R Z7687 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3205⟩,⟨⟨Z617,(R Z5444 u22 22),Z617,Z617⟩,⟨(R u63 Z1587 63),Z6414,(R u63 Z1587 63),(R u63 Z1587 63)⟩,Z2626,Z3602⟩,⟨⟨(R u84 Z1026 84),(R (R Z5537 u87 87) u112 112),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1866,Z6896,Z1866,Z1866⟩,Z2786,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4576,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1336 90),Z5723,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2213 43),(R Z7340 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u63 (R u43 Z3011 43) 63)⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z5003,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1466,Z5819,Z1466,Z1466⟩,⟨(R u113 Z2506 113),(R Z7845 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z3313 u112 112) u127 127)⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u111 111),(R Z5461 u22 22),(R (R u79 (R Z772 u77 77) 79) u111 111),(R (R u79 (R Z772 u77 77) 79) u111 111)⟩,⟨Z1659,Z6590,Z1659,Z1659⟩,(R u84 Z2667 84),Z3707⟩,⟨⟨Z1042,(R Z5556 u87 87),Z1042,Z1042⟩,⟨(R u109 Z1931 109),Z6975,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R Z2839 u87 87) u127 127),(R Z4102 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4632 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1353 90),Z5750,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2242,(R Z7422 u64 64),Z2242,Z2242⟩,Z3085⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z5022,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1519,Z5848,Z1519,Z1519⟩,(R u49 Z2525 49),Z3417⟩,⟨⟨Z883,(R Z5482 u22 22),Z883,Z883⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6734,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2718 113),Z3773⟩,⟨⟨Z1135,(R Z5582 u87 87),Z1135,Z1135⟩,⟨Z1994,Z7070,Z1994,Z1994⟩,Z2873,(R Z4348 u22 22)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4704 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1397,(R Z5774 u112 112),Z1397,Z1397⟩,⟨(R u107 Z2278 107),(R Z7642 u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R Z5047 u112 112),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R u90 Z1558 90),Z6122,(R u90 Z1558 90),(R u90 Z1558 90)⟩,(R u113 Z2558 113),Z3506⟩,⟨⟨(R Z959 u20 20),(R Z5504 u22 22),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1782,Z6826,Z1782,Z1782⟩,Z2769,Z3833⟩,⟨⟨Z1159,(R Z5675 u112 112),Z1159,Z1159⟩,⟨(R u40 Z2054 40),(R Z7127 u64 64),(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R u113 Z2934 113),(R (R Z4402 u87 87) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25489 ok25489)
