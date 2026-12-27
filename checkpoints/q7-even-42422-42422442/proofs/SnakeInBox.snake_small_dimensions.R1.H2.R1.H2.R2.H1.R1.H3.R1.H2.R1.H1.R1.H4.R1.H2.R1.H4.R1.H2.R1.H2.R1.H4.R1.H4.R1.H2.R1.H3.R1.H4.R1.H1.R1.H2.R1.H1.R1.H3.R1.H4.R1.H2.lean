import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s25067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087653934) (lf 57349) (lf 57349)) (node (lf 11879686315) (lf 1143997876692516888) (lf 11879686315) (lf 11879686315)) (node (lf 13893197963) (lf 1152999578522845198) (lf 13893197963) (lf 13893197963)) (lf 9372022478413690945710)) (node (node (lf 900812293645844612) (lf 1144021520219095098) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4094107699) (lf 1008898683561574440) (lf 4094107699) (lf 4094107699)) (node (lf 64327135043605) (lf 1071946878650122276) (lf 64327135043605) (lf 64327135043605)) (lf 17114816755)) (node (node (lf 1253401) (lf 139649252048936) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 9371954895824997842998) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321749) (lf 828760191998033970) (lf 6510321749) (lf 6510321749)) (lf 3375385)) (node (node (lf 31338833174565) (lf 139653010145376) (lf 31338833174565) (lf 31338833174565)) (node (lf 581699) (lf 122607358148656) (lf 581699) (lf 581699)) (lf 7449944167) (lf 3375445))) (node (node (node (lf 1597587) (lf 13825065027) (lf 1597587) (lf 1597587)) (node (lf 61026049810471) (lf 7822239229252087496734) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906513101) (lf 801722101559345172) (lf 15906513101) (lf 15906513101)) (lf 13577380159482921549904)) (node (node (lf 1417355) (lf 1144024269602144328) (lf 1417355) (lf 1417355)) (node (lf 4093943829) (lf 7527091332868290822190) (lf 4093943829) (lf 4093943829)) (node (lf 974919) (lf 1062940778772791334) (lf 974919) (lf 974919)) (lf 2089087)) (node (node (lf 972878684850651272) (lf 112161863598126) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12550758555) (lf 7527172407557188288576) (lf 12550758555) (lf 12550758555)) (node (lf 1843423) (lf 1071957873766400056) (lf 1843423) (lf 1843423)) (lf 3326247)) (node (node (lf 57728185999369) (lf 6715389545532692463640) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747289221) (lf 1099005866588143720) (lf 117111747289221) (lf 117111747289221)) (lf 8121032745) (lf 3440993))) (node (node (node (lf 13221666949) (lf 1008913529116033048) (lf 13221666949) (lf 13221666949)) (node (lf 11745452175) (lf 900806794946347038) (lf 11745452175) (lf 11745452175)) (node (lf 131405532717199) (lf 6494019616045590200356) (lf 131405532717199) (lf 131405532717199)) (lf 16443654372)) (node (node (lf 783713206178758790) (lf 102264782405656) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101717107957927) (lf 7527172397661583638574) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288981) (lf 9002839863767970807850) (lf 6510288981) (lf 6510288981)) (lf 8658083905)) (node (node (lf 999886538786652302) (lf 109963645616186) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953510047) (lf 1008918474770874444) (lf 12953510047) (lf 12953510047)) (node (lf 1876131) (lf 1044949469739221052) (lf 1876131) (lf 1876131)) (lf 3424567)) (node (node (lf 101716705222793) (lf 7379517368183718068248) (lf 101716705222793) (lf 101716705222793)) (node (lf 40136939708425) (lf 765686707470549000) (lf 40136939708425) (lf 40136939708425)) (lf 7181262891) (lf 3408249))) (node (node (node (lf 7305658333200028598407) (lf 878304194132918326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11215908654132681343016) (lf 819747499211669544) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 114912858317001) (lf 9002803831672416895012) (lf 114912858317001) (lf 114912858317001)) (lf 1144050111280365750)) (node (node (lf 117108257235077) (lf 112160789856286) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558569) (lf 7527109351664846848054) (lf 35737953558569) (lf 35737953558569)) (node (lf 778333) (lf 9002812845468741419056) (lf 778333) (lf 778333)) (lf 141304358772929)) (node (node (lf 1026913085091496068) (lf 116561655005256) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1144019870952112302) (lf 1062965521542905892) (lf 1144019870952112302) (lf 1144019870952112302)) (node (lf 7315693637) (lf 9003074085033454960744) (lf 7315693637) (lf 7315693637)) (lf 3227973)) (node (node (lf 8633859947400709554314) (lf 8265006119719660945432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668971721) (lf 9003074032256896827400) (lf 128107668971721) (lf 128107668971721)) (lf 1067481769849749676) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 13087719478) (lf 1138821) (lf 1138821)) (node (lf 130304007577765) (lf 8264898036627138740254) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162629) (lf 6567779561946705330196) (lf 59928820162629) (lf 59928820162629)) (lf 7449976881)) (node (node (lf 5033287691) (lf 918841539252813888) (lf 5033287691) (lf 5033287691)) (node (lf 4094058533) (lf 819749698234925100) (lf 4094058533) (lf 4094058533)) (node (lf 102762974708232082422267924) (lf 8707908128071660404772) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16846250171)) (node (node (lf 3825410057) (lf 105564659515436) (lf 3825410057) (lf 3825410057)) (node (lf 105565532897432) (lf 864793391090106426) (lf 105565532897432) (lf 105565532897432)) (node (lf 761941) (lf 9002839868166017318962) (lf 761941) (lf 761941)) (lf 3359007)) (node (node (lf 26940786663433) (lf 7379409281792660979736) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663171) (lf 1098994319501459506) (lf 1663171) (lf 1663171)) (lf 6912794663) (lf 3490133))) (node (node (node (lf 4630585349) (lf 15033172003) (lf 4630585349) (lf 4630585349)) (node (lf 97318524510375) (lf 7084387480700872769566) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132676) (lf 828743699323617300) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1990771)) (node (node (lf 1679533) (lf 1144026468625399884) (lf 1679533) (lf 1679533)) (node (lf 11363716799950966112292) (lf 819750797746552878) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1827033) (lf 792726996932493354) (lf 1827033) (lf 1827033)) (lf 14093889002893308969054)) (node (node (lf 1269907) (lf 11677925422) (lf 1269907) (lf 1269907)) (node (lf 4362575931) (lf 8265060184905422045248) (lf 4362575931) (lf 4362575931)) (node (lf 1843297) (lf 8707800052675719594040) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 128104447402149) (lf 8264916047727113371672) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670172895966150788) (lf 6789041405042750504968) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 128108474212521) (lf 3309923))) (node (node (node (lf 2617319431) (lf 1144021517937393688) (lf 2617319431) (lf 2617319431)) (node (lf 16040452263) (lf 918821193455861790) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092566125265038) (lf 8560054952304818077732) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16443539668)) (node (node (lf 927837191354310790) (lf 113259898847256) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 135802102669479) (lf 8265060175009817395246) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288969) (lf 1062942977796046890) (lf 6510288969) (lf 6510288969)) (lf 8658083905)) (node (node (lf 6510092313) (lf 123157785346106) (lf 6510092313) (lf 6510092313)) (node (lf 17114341535) (lf 9371954912317672259668) (lf 17114341535) (lf 17114341535)) (node (lf 1892515) (lf 1062977062656868412) (lf 1892515) (lf 1892515)) (lf 3440955)) (node (node (lf 6789194545579406164104) (lf 8264961083723387158552) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259970569) (lf 8707655911099364409352) (lf 57729259970569) (lf 57729259970569)) (lf 15906726059) (lf 3506553))) (node (node (node (lf 9740205152082650513412) (lf 1008906383028650038) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 106114751766697) (lf 9371783751342576058408) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912791199944) (lf 8707664933691781955620) (lf 114912791199944) (lf 114912791199944)) (lf 70926621024313)) (node (node (lf 2080579607) (lf 139648580960286) (lf 2080579607) (lf 2080579607)) (node (lf 66524279136297) (lf 7527136373262611120182) (lf 66524279136297) (lf 66524279136297)) (node (lf 761883) (lf 9002839867066505691184) (lf 761883) (lf 761883)) (lf 17248813248)) (node (node (lf 88858040197222780681601030) (lf 113263388508236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1581121) (lf 950356289807319082) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 9003083094431732973676) (lf 6778560549) (lf 6778560549)) (lf 3375433)) (node (node (lf 26941055131685) (lf 8265042148516679974936) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443769540) (lf 738668408241160206) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449927759) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 12886237248) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 7822194193255813709854) (lf 1433647) (lf 1433647)) (node (lf 12249124504285802504266) (lf 9445471637450629873684) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 8657952817)) (node (node (lf 1269899) (lf 1008913531800387648) (lf 1269899) (lf 1269899)) (node (lf 7852154917) (lf 837764096744439852) (lf 7852154917) (lf 7852154917)) (node (lf 8117540287063797563540) (lf 9445831934216913190948) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8657936445)) (node (node (lf 101715094462601) (lf 116559775957036) (lf 101715094462601) (lf 101715094462601)) (node (lf 1531963) (lf 7822338323837052616762) (lf 1531963) (lf 1531963)) (node (lf 1843421) (lf 1098976173398392882) (lf 1843421) (lf 1843421)) (lf 3195173)) (node (node (lf 26940786647049) (lf 6420223625954293252120) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734143692805) (lf 127557509644348) (lf 46734143692805) (lf 46734143692805)) (lf 15638257831) (lf 3490135))) (node (node (node (lf 1122437) (lf 1335416) (lf 1122437) (lf 1122437)) (node (lf 11879702695) (lf 8264979101420431556638) (lf 11879702695) (lf 11879702695)) (node (lf 100948774286038799349235726) (lf 1098959680723976212) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16846315699)) (node (node (lf 43432789794823) (lf 123156242038880) (lf 43432789794823) (lf 43432789794823)) (node (lf 31339772796967) (lf 7600896323561772761134) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728711) (lf 8781442906086034505770) (lf 1728711) (lf 1728711)) (lf 17249067255)) (node (node (lf 10671579275) (lf 109963377180726) (lf 10671579275) (lf 10671579275)) (node (lf 532541) (lf 954868682172563520) (lf 532541) (lf 532541)) (node (lf 1153045214564942040) (lf 9445777902016500924472) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211569)) (node (node (lf 101716168335497) (lf 6862972505321892069400) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893181639) (lf 738665109706276872) (lf 13893181639) (lf 13893181639)) (lf 1049465172316979368) (lf 3342697))) (node (node (node (lf 9597689991) (lf 1008895937332641822) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 9371900839435329765406) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 9445498667844487168036) (lf 5436465229) (lf 5436465229)) (lf 8121147495)) (node (node (lf 1220629) (lf 139648178307096) (lf 1220629) (lf 1220629)) (node (lf 12282290327) (lf 927837188803641390) (lf 12282290327) (lf 12282290327)) (node (lf 5973286937) (lf 8707800044979138199594) (lf 5973286937) (lf 5973286937)) (lf 8658034753)) (node (node (lf 1351843) (lf 112163071557696) (lf 1351843) (lf 1351843)) (node (lf 12550791327) (lf 950356288330924052) (lf 12550791327) (lf 12550791327)) (node (lf 1990851) (lf 1071986461069115452) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 8560118009301034107016) (lf 7527109335172172431384) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455614661) (lf 8707691939896383438856) (lf 114912455614661) (lf 114912455614661)) (lf 15772246187) (lf 3375485))) (node (node (node (lf 92919001325703) (lf 1144021519950659638) (lf 92919001325703) (lf 92919001325703)) (node (lf 105564995944616) (lf 7822320299542938452008) (lf 105564995944616) (lf 105564995944616)) (node (lf 696403) (lf 828752495416639524) (lf 696403) (lf 696403)) (lf 113643491687329514818043960)) (node (node (lf 10671562903) (lf 102265856147496) (lf 10671562903) (lf 10671562903)) (node (lf 8120705081) (lf 9371846809433940754486) (lf 8120705081) (lf 8120705081)) (node (lf 104576584825608356753915930) (lf 1071953475719888944) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3547567)) (node (node (lf 100616656707719) (lf 139651667968076) (lf 100616656707719) (lf 100616656707719)) (node (lf 70922862534705) (lf 116009885728810) (lf 70922862534705) (lf 70922862534705)) (lf 15638241445) (lf 3375437)) (node (node (lf 59926403964965) (lf 8265060162915189489688) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 8707628892800135020558) (lf 1663051) (lf 1663051)) (lf 69826438094895) (lf 10201096216)))) (node (node (node (node (lf 1204363) (lf 13422362691) (lf 1204363) (lf 1204363)) (node (lf 26941189316623) (lf 6863008537417445982238) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980293) (lf 6567833605142233874452) (lf 13758980293) (lf 13758980293)) (lf 7315726385)) (node (node (lf 11476787339) (lf 918844288233209928) (lf 11476787339) (lf 11476787339)) (node (lf 7852236857) (lf 927836089292013612) (lf 7852236857) (lf 7852236857)) (node (lf 729159) (lf 8560081975002093977638) (lf 729159) (lf 729159)) (lf 14020102023849557327932)) (node (node (lf 972861642219094152) (lf 100067235512366) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11585104750433446281242) (lf 9371900854828492554298) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 794719) (lf 9003074055346641010738) (lf 794719) (lf 794719)) (lf 3162407)) (node (node (lf 57727112224777) (lf 7822176175558769311768) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747322053) (lf 140746078969916) (lf 117111747322053) (lf 117111747322053)) (lf 9076870068535266164902) (lf 3490139))) (node (node (node (lf 1220741) (lf 17046683715) (lf 1220741) (lf 1220741)) (node (lf 16040468655) (lf 7822284265248361283614) (lf 16040468655) (lf 16040468655)) (node (lf 131405666967755) (lf 9445831925420820168724) (lf 131405666967755) (lf 131405666967755)) (lf 991349)) (node (node (lf 113810124955787) (lf 92369177608216) (lf 113810124955787) (lf 113810124955787)) (node (lf 11437233557518980268054) (lf 9371783754641110941742) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1630359) (lf 9002812842170206535722) (lf 1630359) (lf 1630359)) (lf 2105473)) (node (node (lf 14765211796) (lf 123157516910646) (lf 14765211796) (lf 14765211796)) (node (lf 12953542831) (lf 8265096218100487585864) (lf 12953542831) (lf 12953542831)) (node (lf 1892581) (lf 9003083065844430651448) (lf 1892581) (lf 1892581)) (lf 3506485)) (node (node (lf 97318121808009) (lf 8264925054926368129048) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893165191) (lf 6789149491433807593480) (lf 13893165191) (lf 13893165191)) (lf 7449976939) (lf 3457393))) (node (node (node (lf 11208351879) (lf 878301994572759086) (lf 11208351879) (lf 11208351879)) (node (lf 4362477615) (lf 9371729708147047514152) (lf 4362477615) (lf 4362477615)) (node (lf 53331750395977) (lf 7674638258362913259556) (lf 53331750395977) (lf 53331750395977)) (lf 7986798647)) (node (node (lf 10268876947) (lf 100066161770526) (lf 10268876947) (lf 10268876947)) (node (lf 4362543159) (lf 1008901982096457774) (lf 4362543159) (lf 4362543159)) (node (lf 14564368537) (lf 9003074050948594499626) (lf 14564368537) (lf 14564368537)) (lf 8658034785)) (node (node (lf 88255274378863047984037892) (lf 12885884992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114259631) (lf 950356289404665892) (lf 17114259631) (lf 17114259631)) (node (lf 1876069) (lf 1153055653616320572) (lf 1876069) (lf 1876069)) (lf 3522881)) (node (node (lf 90068884532267569981440010) (lf 837753101628162072) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128106595147913) (lf 1062924286098374664) (lf 128106595147913) (lf 128106595147913)) (lf 892973) (lf 3473789))) (node (node (node (lf 110512261111941) (lf 954870335869190202) (lf 110512261111941) (lf 110512261111941)) (node (lf 1089973376620322978) (lf 8265060171711282511912) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1990867) (lf 9002839860469435924516) (lf 1990867) (lf 1990867)) (lf 1040507)) (node (node (lf 12282159251) (lf 113260972589096) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023593) (lf 927841586850152502) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056395) (lf 9003056039848619868208) (lf 2056395) (lf 2056395)) (lf 3326217)) (node (node (lf 8486322021408760414342) (lf 123159530176596) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17248559281) (lf 1062965521945559082) (lf 17248559281) (lf 17248559281)) (lf 16443547845) (lf 3490125)) (node (node (lf 59927477755949) (lf 954846691940007960) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893214411) (lf 8560117990604973473806) (lf 13893214411) (lf 13893214411)) (lf 1144045712696983726) (lf 13087522846))))) (node (node (node (node (node (lf 90119) (lf 12214255651) (lf 90119) (lf 90119)) (node (lf 11611234469) (lf 7084306415907579953182) (lf 11611234469) (lf 11611234469)) (node (lf 8634004080183119200394) (lf 9003056021156922195982) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7449976937)) (node (node (lf 900812294652502150) (lf 900825489529700416) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3825623077) (lf 6863008545114027376684) (lf 3825623077) (lf 3825623077)) (node (lf 102762974726248130400632900) (lf 1098968476816998436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114816747)) (node (node (lf 1677893641) (lf 95669054717996) (lf 1677893641) (lf 1677893641)) (node (lf 101717107875993) (lf 1144014369366933558) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321741) (lf 8560118010396182773810) (lf 6510321741) (lf 6510321741)) (lf 3408153)) (node (node (lf 22542605918217) (lf 17046683768) (lf 22542605918217) (lf 22542605918217)) (node (lf 614467) (lf 1062965522348212272) (lf 614467) (lf 614467)) (lf 7047274535) (lf 3391829))) (node (node (node (lf 7158066364012550996100) (lf 13826023502) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049810447) (lf 8264961087021922041886) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832738501) (lf 8707664924895688933396) (lf 14832738501) (lf 14832738501)) (lf 13577380159482921549872)) (node (node (lf 1679499) (lf 954875282128011340) (lf 1679499) (lf 1679499)) (node (lf 7852236837) (lf 7600878309163263246382) (lf 7852236837) (lf 7852236837)) (node (lf 974871) (lf 1153012772662378534) (lf 974871) (lf 974871)) (lf 115457138711704186634747998)) (node (node (lf 1269787) (lf 113261375242286) (lf 1269787) (lf 1269787)) (node (lf 16845856939) (lf 7822320312737077985344) (lf 16845856939) (lf 16845856939)) (node (lf 1827023) (lf 1098979471933276216) (lf 1827023) (lf 1827023)) (lf 3162411)) (node (node (lf 97318121824421) (lf 6862963498122637312024) (lf 97318121824421) (lf 97318121824421)) (node (lf 7822338331541218279556) (lf 1099008065611399276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7047028777) (lf 3490145))) (node (node (node (lf 13221798021) (lf 83570937061400) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 9371846796239801221150) (lf 16040452267) (lf 16040452267)) (node (lf 8781650092566125297862) (lf 6789167521225479897124) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16443654356)) (node (node (lf 927828394254614662) (lf 105563317338136) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12416639143) (lf 900815591039369262) (lf 12416639143) (lf 12416639143)) (node (lf 5973385289) (lf 9445561721537805353002) (lf 5973385289) (lf 5973385289)) (lf 8658083961)) (node (node (lf 4362330137) (lf 112162668904506) (lf 4362330137) (lf 4362330137)) (node (lf 17114341559) (lf 9371954907919625748556) (lf 17114341559) (lf 17114341559)) (node (lf 1925351) (lf 1062963868517138492) (lf 1925351) (lf 1925351)) (lf 3522871)) (node (node (lf 128105521225897) (lf 7527091320773662916632) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729259986953) (lf 8707628889501600137224) (lf 57729259986953) (lf 57729259986953)) (lf 16040960235) (lf 3424633))) (node (node (node (lf 1122313) (lf 878307492667850806) (lf 1122313) (lf 1122313)) (node (lf 97318524526761) (lf 9371765736944066543656) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709085573325) (lf 9445525689442251440164) (lf 123709085573325) (lf 123709085573325)) (lf 70926621122665)) (node (node (lf 14295408773) (lf 116558836432926) (lf 14295408773) (lf 14295408773)) (node (lf 35737953558553) (lf 7822257256844736544822) (lf 35737953558553) (lf 35737953558553)) (node (lf 761939) (lf 828759092486406192) (lf 761939) (lf 761939)) (lf 17249059040)) (node (node (lf 1026915284114751620) (lf 123158724870216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1144019870952112286) (lf 1062972118612672548) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 7315693605) (lf 9445795942803289505896) (lf 7315693605) (lf 7315693605)) (lf 3293509)) (node (node (lf 8633913990596238000266) (lf 864774699392434200) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311039013001) (lf 9445795890026731372552) (lf 119311039013001) (lf 119311039013001)) (lf 130307833036972) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 12483584058) (lf 1204357) (lf 1204357)) (node (lf 15906250925) (lf 756691606870229022) (lf 15906250925) (lf 15906250925)) (node (lf 100344827939109294114947140) (lf 6789140490831622602772) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8657952873)) (node (node (lf 2885902347) (lf 954868685058244672) (lf 2885902347) (lf 2885902347)) (node (lf 4094058517) (lf 9371765739143089799212) (lf 4094058517) (lf 4094058517)) (node (lf 134704738771093) (lf 9003056033251550101540) (lf 134704738771093) (lf 134704738771093)) (lf 1144052310303654074)) (node (node (lf 84628054252196339615170568) (lf 109962706092076) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101717040758936) (lf 7822320309438543102010) (lf 101717040758936) (lf 101717040758936)) (node (lf 761933) (lf 9445561725935851864114) (lf 761933) (lf 761933)) (lf 3473695)) (node (node (lf 57727649128487) (lf 8264852997332330070040) (lf 57727649128487) (lf 57727649128487)) (node (lf 1613893) (lf 1044951124375568440) (lf 1613893) (lf 1613893)) (lf 16040927463) (lf 3539285))) (node (node (node (lf 2483200005) (lf 15033720928) (lf 2483200005) (lf 2483200005)) (node (lf 11879702699) (lf 7379535385880762466334) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 8707691946493453205524) (lf 1695823) (lf 1695823)) (lf 16577896691)) (node (node (lf 112161729888388) (lf 1008922877850550356) (lf 112161729888388) (lf 112161729888388)) (node (lf 11363716799950966112276) (lf 9371765740242601426990) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1777863) (lf 7674638261661448142890) (lf 1777863) (lf 1777863)) (lf 14093884496544902529118)) (node (node (lf 1269899) (lf 139649654702126) (lf 1269899) (lf 1269899)) (node (lf 4094124077) (lf 918839885153534016) (lf 4094124077) (lf 4094124077)) (node (lf 106390194929471084095537232) (lf 9002947957855609290808) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3457325)) (node (node (lf 101716705222823) (lf 774702706844860440) (lf 101716705222823) (lf 101716705222823)) (node (lf 1630279) (lf 6125057697579801018376) (lf 1630279) (lf 1630279)) (lf 128108541542600) (lf 3178857))) (node (node (node (lf 2617368583) (lf 774708756708950046) (lf 2617368583) (lf 2617368583)) (node (lf 131403384938639) (lf 9371864810638310735902) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092016033906830) (lf 8707628904894762926116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2023543)) (node (node (lf 1204243) (lf 116558433779736) (lf 1204243) (lf 1204243)) (node (lf 12282388647) (lf 918829989548884014) (lf 12282388647) (lf 12282388647)) (node (lf 8120967257) (lf 1071950177185005610) (lf 8120967257) (lf 8120967257)) (lf 70927023611969)) (node (node (lf 303139) (lf 12483231802) (lf 303139) (lf 303139)) (node (lf 12550856879) (lf 1144037459111116896) (lf 12550856879) (lf 12550856879)) (node (lf 1990891) (lf 1071984262045827132) (lf 1990891) (lf 1990891)) (lf 3473723)) (node (node (lf 8560118009301034123428) (lf 819738703118647320) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877828) (lf 9002803816279254106120) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16846282987) (lf 3539321))) (node (node (node (lf 79791760605869319544422404) (lf 1008913531129298998) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318457409704) (lf 7527136365566029725736) (lf 97318457409704) (lf 97318457409704)) (node (lf 123159329751244) (lf 8781451909986754379812) (lf 123159329751244) (lf 123159329751244)) (lf 113643749955258445950943320)) (node (node (lf 3691192343) (lf 94569274638376) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 8265006136212335362102) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007699) (lf 936845484885508144) (lf 1007699) (lf 1007699)) (lf 3227907)) (node (node (lf 88859811084653856798556166) (lf 116561923440716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362575929) (lf 1004399485335765034) (lf 4362575929) (lf 4362575929)) (node (lf 15906709733) (lf 9445804952201567518828) (lf 15906709733) (lf 15906709733)) (lf 3424585)) (node (node (lf 33538393350187) (lf 900803496411463704) (lf 33538393350187) (lf 33538393350187)) (node (lf 7969930299079227113608) (lf 8707601871202370748430) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8523735119) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 12885450816) (lf 1204359) (lf 1204359)) (node (lf 26941189349415) (lf 774706005379743774) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124504285601153092) (lf 6567806583544469602324) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 7449747505)) (node (node (lf 1400971) (lf 105564055994432) (lf 1400971) (lf 1400971)) (node (lf 7852154901) (lf 9371783753541599313964) (lf 7852154901) (lf 7852154901)) (node (lf 9003002018649834406036) (lf 765703200144965670) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7852630077)) (node (node (lf 101715094446217) (lf 123156845821996) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064487979) (lf 8265060181606887161914) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832804045) (lf 1153019369732145202) (lf 14832804045) (lf 14832804045)) (lf 3227941)) (node (node (lf 57727649128485) (lf 6715371531134182948888) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681079912863791333380) (lf 129756532932668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911015) (lf 3359067))) (node (node (node (lf 10000343173) (lf 983107) (lf 10000343173) (lf 10000343173)) (node (lf 97318524477583) (lf 837756400163045406) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465358) (lf 1153002877057728532) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2007157)) (node (node (lf 43433863667727) (lf 123158389522528) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772698647) (lf 7822257252446690033710) (lf 31339772698647) (lf 31339772698647)) (node (lf 2023635) (lf 9002803834970951778346) (lf 2023635) (lf 2023635)) (lf 17249067247)) (node (node (lf 12550660251) (lf 112162400469046) (lf 12550660251) (lf 12550660251)) (node (lf 4362575917) (lf 1008911877701107776) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942032) (lf 8781713129760258621496) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375413)) (node (node (lf 128105521160359) (lf 7527055291976643887128) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503794375) (lf 8560027915313891016712) (lf 15503794375) (lf 15503794375)) (lf 128108541313192) (lf 3162479))) (node (node (node (lf 10134560903) (lf 1008913529518686238) (lf 10134560903) (lf 10134560903)) (node (lf 35737416622125) (lf 1008893186003435550) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412361) (lf 6567833613938326896676) (lf 53331750412361) (lf 53331750412361)) (lf 8121147447)) (node (node (lf 5704425491) (lf 92369580261406) (lf 5704425491) (lf 5704425491)) (node (lf 16577388711) (lf 8265096203806836424750) (lf 16577388711) (lf 16577388711)) (node (lf 8120901657) (lf 8707908131370195288106) (lf 8120901657) (lf 8120901657)) (lf 1056865)) (node (node (lf 1368227) (lf 113262583201856) (lf 1368227) (lf 1368227)) (node (lf 17114292399) (lf 1098959680724262932) (lf 17114292399) (lf 17114292399)) (node (lf 1990819) (lf 1099008059235991612) (lf 1990819) (lf 1990819)) (lf 3375425)) (node (node (lf 32438747504683) (lf 7600896311467144855576) (lf 32438747504683) (lf 32438747504683)) (node (lf 110514274869385) (lf 8781478916191355863048) (lf 110514274869385) (lf 110514274869385)) (lf 1941613) (lf 3391869))) (node (node (node (lf 110511187370119) (lf 878307492936286266) (lf 110511187370119) (lf 110511187370119)) (node (lf 3959873587) (lf 900812292504485928) (lf 3959873587) (lf 3959873587)) (node (lf 680003) (lf 8560118002699601379364) (lf 680003) (lf 680003)) (lf 113643749955258445145505848)) (node (node (lf 10268893319) (lf 105564391079976) (lf 10268893319) (lf 10268893319)) (node (lf 8120639529) (lf 7822338321638029361206) (lf 8120639529) (lf 8120639529)) (node (lf 1810643) (lf 1098975073886765104) (lf 1810643) (lf 1810643)) (lf 3178761)) (node (node (lf 6715398561535624495238) (lf 116562057658446) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11806492703664571351088) (lf 122606955495466) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 16443613413) (lf 3391821)) (node (node (lf 59927477723179) (lf 918817894920978456) (lf 59927477723179) (lf 59927477723179)) (node (lf 5302231115) (lf 792711603769704462) (lf 5302231115) (lf 5302231115)) (lf 110621361574202983892762670) (lf 13087473688)))) (node (node (node (node (lf 1335435) (lf 13423370312) (lf 1335435) (lf 1335435)) (node (lf 61026184060967) (lf 7084369466302363254814) (lf 61026184060967) (lf 61026184060967)) (node (lf 15906480331) (lf 6789194534027151147028) (lf 15906480331) (lf 15906480331)) (lf 7315529777)) (node (node (lf 13624270987) (lf 954873085252239432) (lf 13624270987) (lf 13624270987)) (node (lf 3825508373) (lf 954857687056285740) (lf 3825508373) (lf 3825508373)) (node (lf 974937) (lf 8707655927592038826022) (lf 974937) (lf 974937)) (lf 14020102023849020457020)) (node (node (lf 972878684850667668) (lf 102266258800686) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11585104750433446215706) (lf 1008908579166224442) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 778319) (lf 9445831941913494585394) (lf 778319) (lf 778319)) (lf 3211559)) (node (node (lf 31339370061833) (lf 8264898033328603856920) (lf 31339370061833) (lf 31339370061833)) (node (lf 125908377215173) (lf 140751649374268) (lf 125908377215173) (lf 125908377215173)) (lf 1908841) (lf 3318163))) (node (node (node (lf 1351813) (lf 17047249022) (lf 1351813) (lf 1351813)) (node (lf 131403519221903) (lf 864777997927317534) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300559) (lf 6494001601647080685604) (lf 114912858300559) (lf 114912858300559)) (lf 8121131093)) (node (node (lf 96217938911367) (lf 94568200896536) (lf 96217938911367) (lf 96217938911367)) (node (lf 11437512781245968695318) (lf 7527136368864564609070) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 2023575) (lf 828755793951522858) (lf 2023575) (lf 2023575)) (lf 8658083961)) (node (node (lf 1302559) (lf 12214796342) (lf 1302559) (lf 1302559)) (node (lf 12953542815) (lf 9371900862525073948744) (lf 12953542815) (lf 12953542815)) (node (lf 1925349) (lf 9445831945212029468728) (lf 1925349) (lf 1925349)) (lf 3522869)) (node (node (lf 128104984289445) (lf 783709906099617816) (lf 128104984289445) (lf 128104984289445)) (node (lf 8486430125394151096454) (lf 747672308961034248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315742795) (lf 3482023))) (node (node (node (lf 13355835527) (lf 878307492130979886) (lf 13355835527) (lf 13355835527)) (node (lf 3288703017) (lf 7084369471799921393704) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 8560081973902582349860) (lf 5436448841) (lf 5436448841)) (lf 17114783975)) (node (node (lf 14295408787) (lf 102265185058846) (lf 14295408787) (lf 14295408787)) (node (lf 3825655849) (lf 9371954891426951331886) (lf 3825655849) (lf 3825655849)) (node (lf 15101272265) (lf 9445795908718429044778) (lf 15101272265) (lf 15101272265)) (lf 8658034753)) (node (node (lf 774711505958748292) (lf 139650862661696) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 17114259615) (lf 1004399484933111844) (lf 17114259615) (lf 17114259615)) (node (lf 7852597349) (lf 9003056050843736145988) (lf 7852597349) (lf 7852597349)) (lf 3547567)) (node (node (lf 102816082665643) (lf 9371783742546483036184) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107132035269) (lf 1098953083654209544) (lf 128107132035269) (lf 128107132035269)) (lf 7315497005) (lf 3506557))) (node (node (node (lf 110512261243017) (lf 1008908582051905594) (lf 110512261243017) (lf 110512261243017)) (node (lf 1089971177395601554) (lf 8265096200508301541416) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728659) (lf 936838887815741476) (lf 1728659) (lf 1728659)) (lf 1007731)) (node (node (lf 10671546503) (lf 116559507521576) (lf 10671546503) (lf 10671546503)) (node (lf 66524816023577) (lf 8265096208204882935862) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056347) (lf 8781713125362212110384) (lf 2056347) (lf 2056347)) (lf 3211535)) (node (node (lf 8486322024707295297670) (lf 14228062292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197695665) (lf 1098994318964588586) (lf 141300197695665) (lf 141300197695665)) (lf 16443547813) (lf 3359055)) (node (node (lf 59927477723173) (lf 9371900836136794882072) (lf 59927477723173) (lf 59927477723173)) (node (lf 15772262603) (lf 1044913185855340558) (lf 15772262603) (lf 15772262603)) (lf 1076488969238724782) (lf 11275624488))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12215148598) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15906218155) (lf 7379454321087469649950) (lf 15906218155) (lf 15906218155)) (node (lf 1679437) (lf 8781713106670514438158) (lf 1679437) (lf 1679437)) (lf 8657952877)) (node (node (lf 900812294652502148) (lf 900827140743299136) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3825623061) (lf 7527091331768779194412) (lf 3825623061) (lf 3825623061)) (node (lf 102762089264516544363790356) (lf 1153011673150750756) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114816699)) (node (node (lf 3825410069) (lf 100067101294636) (lf 3825410069) (lf 3825410069)) (node (lf 106115288604825) (lf 7527136375461634375738) (lf 106115288604825) (lf 106115288604825)) (node (lf 794717) (lf 8707691962986127622194) (lf 794717) (lf 794717)) (lf 3490073)) (node (node (lf 57727112241189) (lf 6715326495137909162008) (lf 57727112241189) (lf 57727112241189)) (node (lf 1614019) (lf 1062972119417978928) (lf 1614019) (lf 1614019)) (lf 7449927719) (lf 3424597))) (node (node (node (lf 1409359877) (lf 14228414548) (lf 1409359877) (lf 1409359877)) (node (lf 61026049777679) (lf 819742001653530654) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480325) (lf 9002812830075578630164) (lf 15906480325) (lf 15906480325)) (lf 13577380159482921353264)) (node (node (lf 1417349) (lf 954875284275494988) (lf 1417349) (lf 1417349)) (node (lf 7852236821) (lf 7822239238048180518958) (lf 7852236821) (lf 7852236821)) (node (lf 103367511432038938879508502) (lf 9445831935316424818726) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 14093889002893577470046)) (node (node (lf 3959676955) (lf 116559910174766) (lf 3959676955) (lf 3959676955)) (node (lf 1126002723126591642) (lf 900825486644019264) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2089183) (lf 1153022668267028536) (lf 2089183) (lf 2089183)) (lf 3195179)) (node (node (lf 101716168335525) (lf 7527046284777389129752) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412634141899923931268) (lf 1153055659186454644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 108807751456828358694338600) (lf 3514795))) (node (node (node (lf 1105927) (lf 89620399194136) (lf 1105927) (lf 1105927)) (node (lf 131403384971407) (lf 7822338308443889827870) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191291231262545068174) (lf 765702100633337892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 134706416615636)) (node (node (lf 927837190347636870) (lf 109961363914776) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16577405111) (lf 9371846805035894243374) (lf 16577405111) (lf 16577405111)) (node (lf 8120901717) (lf 936842186350624810) (lf 8120901717) (lf 8120901717)) (lf 70927023808609)) (node (node (lf 6509813785) (lf 113262180548666) (lf 6509813785) (lf 6509813785)) (node (lf 12953444511) (lf 9371900865823608832078) (lf 12953444511) (lf 12953444511)) (node (lf 1990887) (lf 1071971067906097212) (lf 1990887) (lf 1990887)) (lf 3359035)) (node (node (lf 128104984289417) (lf 7600878297068635340824) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729796874309) (lf 792708305234821128) (lf 57729796874309) (lf 57729796874309)) (lf 16846266603) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 918834390481076278) (lf 40134926082057) (lf 40134926082057)) (node (lf 106114751783085) (lf 7822257249148155150376) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573321) (lf 6789203550022498926628) (lf 123709085573321) (lf 123709085573321)) (lf 70926621122617)) (node (node (lf 954846693886673028) (lf 123155906297886) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524816023607) (lf 8264979114614571089974) (lf 66524816023607) (lf 66524816023607)) (node (lf 761931) (lf 8560118009296671146032) (lf 761931) (lf 761931)) (lf 17249059008)) (node (node (lf 1368103) (lf 13422755912) (lf 1368103) (lf 1368103)) (node (lf 1144019870952046750) (lf 1098994318561935396) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 7852564549) (lf 9003083092232709718120) (lf 7852564549) (lf 7852564549)) (lf 3342661)) (node (node (lf 8633913991695749628042) (lf 7527172385566955733016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128107132035209) (lf 9445831918823750402056) (lf 128107132035209) (lf 128107132035209)) (lf 130307430383788) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 12482797626) (lf 1335429) (lf 1335429)) (node (lf 15906218149) (lf 7527046288075924013086) (lf 15906218149) (lf 15906218149)) (node (lf 12249052440094493458500) (lf 738671706776043540) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 7449944145)) (node (node (lf 5033517067) (lf 954870336271843392) (lf 5033517067) (lf 5033517067)) (node (lf 7852236851) (lf 7527109346167288709164) (lf 7852236851) (lf 7852236851)) (node (lf 134704470204565) (lf 9003074047650059616292) (lf 134704470204565) (lf 134704470204565)) (lf 8658002029)) (node (node (lf 84122774184073) (lf 112161729380396) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495894168) (lf 8265042167208377647162) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101305045) (lf 1062947375842558002) (lf 15101305045) (lf 15101305045)) (lf 3490079)) (node (node (lf 31338833174537) (lf 711652312061558808) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412161093) (lf 1062965522885083192) (lf 46734412161093) (lf 46734412161093)) (lf 16577798375) (lf 3359063))) (node (node (node (lf 4630683653) (lf 15033172035) (lf 4630683653) (lf 4630683653)) (node (lf 97318524510351) (lf 7527109338470707314718) (lf 97318524510351) (lf 97318524510351)) (node (lf 61028331806735) (lf 9002839851673342902292) (lf 61028331806735) (lf 61028331806735)) (lf 16846332147)) (node (node (lf 1171471) (lf 116561319755860) (lf 1171471) (lf 1171471)) (node (lf 11363716799950965997588) (lf 7379535394676855488558) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 2023641) (lf 8560081977201117233194) (lf 2023641) (lf 2023641)) (lf 141304358985975)) (node (node (lf 1532059) (lf 102266795671606) (lf 1532059) (lf 1532059)) (node (lf 499771) (lf 927847084408291392) (lf 499771) (lf 499771)) (node (lf 9445746397716005191888) (lf 8707908139066776682552) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3457327)) (node (node (lf 97318121824393) (lf 9371720692151699734552) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302198343) (lf 6272631650169745866760) (lf 5302198343) (lf 5302198343)) (lf 128108541542568) (lf 3211625))) (node (node (node (lf 4764852231) (lf 900809546275553310) (lf 4764852231) (lf 4764852231)) (node (lf 16040452239) (lf 8265096195010743402526) (lf 16040452239) (lf 16040452239)) (node (lf 1712209) (lf 8781415881189735350308) (lf 1712209) (lf 1712209)) (lf 8121147507)) (node (node (lf 12013707411) (lf 123155503644696) (lf 12013707411) (lf 12013707411)) (node (lf 12282388631) (lf 9371864819434403758126) (lf 12282388631) (lf 12282388631)) (node (lf 6510288921) (lf 1098971775351881770) (lf 6510288921) (lf 6510288921)) (lf 1056889)) (node (node (lf 319523) (lf 139650460008506) (lf 319523) (lf 319523)) (node (lf 12550856863) (lf 950352988990685192) (lf 12550856863) (lf 12550856863)) (node (lf 1925315) (lf 1099005860212703292) (lf 1925315) (lf 1925315)) (lf 3506491)) (node (node (lf 8560118005452542083208) (lf 9371765728147973521432) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485877768) (lf 801715504489578504) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040943787) (lf 3187075))) (node (node (node (lf 9740205152083657170950) (lf 100066497855542) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 105564995961004) (lf 864783495485456424) (lf 105564995961004) (lf 105564995961004)) (node (lf 123159329751240) (lf 9002812838871671652388) (lf 123159329751240) (lf 123159329751240)) (lf 113643749955258445950943288)) (node (node (lf 3691241495) (lf 95668786282536) (lf 3691241495) (lf 3691241495)) (node (lf 4362543145) (lf 7822320307239519846454) (lf 4362543145) (lf 4362543145)) (node (lf 1007691) (lf 1044931877553012784) (lf 1007691) (lf 1007691)) (lf 3252619)) (node (node (lf 88859811120682653817520134) (lf 123158993305676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575921) (lf 950357389318963242) (lf 4362575921) (lf 4362575921)) (node (lf 16443580645) (lf 9445831973799331790956) (lf 16443580645) (lf 16443580645)) (lf 3457353)) (node (node (lf 59926672416811) (lf 9371846792941266337816) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262138234951729288) (lf 747675607495917582) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8523735087) (lf 1335363)))) (node (node (node (node (lf 1335431) (lf 13087801408) (lf 1335431) (lf 1335431)) (node (lf 26941189349391) (lf 9371720695450234617886) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124504285802504260) (lf 6789167512429386874900) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 8657936489)) (node (node (lf 1663115) (lf 107215269593152) (lf 1663115) (lf 1663115)) (node (lf 4094107685) (lf 918828890037256236) (lf 4094107685) (lf 4094107685)) (node (lf 9003002017000365523092) (lf 8707628905994274553894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14020102023849557459036)) (node (node (lf 119309428007049) (lf 11543707692) (lf 119309428007049) (lf 119309428007049)) (node (lf 11584825526706189451290) (lf 918836586618650682) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1810645) (lf 9003056040948131495986) (lf 1810645) (lf 1810645)) (lf 3309861)) (node (node (lf 31338833158153) (lf 7084306412609045069848) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115941660810297348) (lf 129757338239036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577781927) (lf 3391835))) (node (node (node (lf 11074084997) (lf 1597560) (lf 11074084997) (lf 11074084997)) (node (lf 131403519221927) (lf 7379562407478526738462) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644900102929432590) (lf 9003074038853966594068) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7852679253)) (node (node (lf 9961448981879698046982) (lf 1144037463741677664) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 65424767508519) (lf 8264979110216524578862) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728663) (lf 9445525692740786323498) (lf 1728663) (lf 1728663)) (lf 17114816751)) (node (node (lf 1269909) (lf 113261912113206) (lf 1269909) (lf 1269909)) (node (lf 499757) (lf 9371954901322555981888) (lf 499757) (lf 499757)) (node (lf 876647) (lf 9003074058645175894072) (lf 876647) (lf 876647)) (lf 3391797)) (node (node (lf 128104447402121) (lf 7600842268271616311320) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490512007) (lf 8707601867903835865096) (lf 13490512007) (lf 13490512007)) (lf 128108407095464) (lf 3375473))) (node (node (node (lf 11208302727) (lf 89620801847326) (lf 11208302727) (lf 11208302727)) (node (lf 3288719405) (lf 9371954882630858309662) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 6789194542823244169252) (lf 5436465225) (lf 5436465225)) (lf 7986896951)) (node (node (lf 5704458261) (lf 94568603549726) (lf 5704458261) (lf 5704458261)) (node (lf 9076626847213796245654) (lf 954858786567913518) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272277) (lf 9003056036550084984874) (lf 15101272277) (lf 15101272277)) (lf 1056833)) (node (node (lf 1400995) (lf 116561118134336) (lf 1400995) (lf 1400995)) (node (lf 17114292383) (lf 950352990869733412) (lf 17114292383) (lf 17114292383)) (node (lf 1597603) (lf 1153051255569743932) (lf 1597603) (lf 1597603)) (lf 3408193)) (node (node (lf 90068884532267570048622626) (lf 7822257240352062128152) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128107132035271) (lf 9445561702846107680776) (lf 128107132035271) (lf 128107132035271)) (lf 893035) (lf 3416479))) (node (node (node (lf 92919001325701) (lf 900827140340645946) (lf 92919001325701) (lf 92919001325701)) (node (lf 133603213631667) (lf 9371846801737359360040) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745107) (lf 8707691955289546227748) (lf 1745107) (lf 1745107)) (lf 113643749955257345633878072)) (node (node (lf 12282175639) (lf 109962437656616) (lf 12282175639) (lf 12282175639)) (node (lf 8120639513) (lf 8265060179407863906358) (lf 8120639513) (lf 8120639513)) (node (lf 2056403) (lf 1153018270220517424) (lf 2056403) (lf 2056403)) (lf 3211529)) (node (node (lf 8486322024707362447522) (lf 123159127523406) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953526449) (lf 950367284923760682) (lf 12953526449) (lf 12953526449)) (lf 15906676933) (lf 3440973)) (node (node (lf 33538393350181) (lf 927825094175735832) (lf 33538393350181) (lf 33538393350181)) (node (lf 5167996939) (lf 8707655914397899292686) (lf 5167996939) (lf 5167996939)) (lf 140203773452495) (lf 10940039198)))) (node (node (node (node (lf 1597579) (lf 13690830915) (lf 1597579) (lf 1597579)) (node (lf 61026184060943) (lf 7379517371482252951582) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027432133) (lf 9002803822876323872788) (lf 14027432133) (lf 14027432133)) (lf 8657903665)) (node (node (lf 11476885643) (lf 1008916280780783688) (lf 11476885643) (lf 11476885643)) (node (lf 7852204069) (lf 1144008871808794668) (lf 7852204069) (lf 7852204069)) (node (lf 729111) (lf 828753594928267302) (lf 729111) (lf 729111)) (lf 14020074998952721350716)) (node (node (lf 7969822186296669536392) (lf 105564793733166) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12550824107) (lf 9371954898024021098554) (lf 12550824107) (lf 12550824107)) (node (lf 1040479) (lf 1044936275599523896) (lf 1040479) (lf 1040479)) (lf 3227943)) (node (node (lf 57728186064937) (lf 756688308335345688) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111478853765) (lf 140746079068220) (lf 117111478853765) (lf 117111478853765)) (lf 8121032807) (lf 3375457))) (node (node (node (lf 1613957) (lf 734173610880778264) (lf 1613957) (lf 1613957)) (node (lf 11745452199) (lf 7527172388865490616350) (lf 11745452199) (lf 11745452199)) (node (lf 131405666967695) (lf 747687702123823140) (lf 131405666967695) (lf 131405666967695)) (lf 958549)) (node (node (lf 113810124955783) (lf 95667712540696) (lf 113810124955783) (lf 113810124955783)) (node (lf 11437512781245968597014) (lf 7822284274044454305838) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9076798002143725928598) (lf 8560118005998136262698) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1056895)) (node (node (lf 10551960965571011592206) (lf 139650191573046) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114341563) (lf 9371954905720602493000) (lf 17114341563) (lf 17114341563)) (node (lf 1990885) (lf 1062957271447273532) (lf 1990885) (lf 1990885)) (lf 3359031)) (node (node (lf 128105521160357) (lf 9371729699350954491928) (lf 128105521160357) (lf 128105521160357)) (node (lf 1646665) (lf 8560036922513145774088) (lf 1646665) (lf 1646665)) (lf 7315742763) (lf 3252619))) (node (node (node (lf 11208417415) (lf 954858789453594670) (lf 11208417415) (lf 11208417415)) (node (lf 4362477613) (lf 7822239234749645635624) (lf 4362477613) (lf 4362477613)) (node (lf 6510223437) (lf 8707655926492527198244) (lf 6510223437) (lf 6510223437)) (lf 17114783927)) (node (node (lf 10268876933) (lf 105563719991326) (lf 10268876933) (lf 10268876933)) (node (lf 3825655833) (lf 1144009971320422446) (lf 3825655833) (lf 3825655833)) (node (lf 15101272217) (lf 9445831937515448074282) (lf 15101272217) (lf 15101272217)) (lf 70926620958785)) (node (node (lf 1026915284316102818) (lf 112163608428616) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 17114194079) (lf 116009483075620) (lf 17114194079) (lf 17114194079)) (node (lf 7047258181) (lf 9003074065242245660740) (lf 7047258181) (lf 7047258181)) (lf 3178821)) (node (node (lf 6862972516324592599178) (lf 7379562404179991855128) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455598217) (lf 1152996279987961864) (lf 114912455598217) (lf 114912455598217)) (lf 130307833233612) (lf 3539325))) (node (node (node (lf 756688309476966532) (lf 1008913531397734458) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1089973376418857106) (lf 954855488033030184) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1744981) (lf 1044925280483246116) (lf 1744981) (lf 1744981)) (lf 1007675)) (node (node (lf 12282224791) (lf 123156577386536) (lf 12282224791) (lf 12282224791)) (node (lf 66524279021593) (lf 9371900852629469298742) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956932425629850) (lf 9003074054247129382960) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3244303)) (node (node (lf 1384489) (lf 139652204838996) (lf 1384489) (lf 1384489)) (node (lf 140750441873584) (lf 950360688256548912) (lf 140750441873584) (lf 140750441873584)) (lf 15369543845) (lf 3440975)) (node (node (lf 11068532865974057410602) (lf 1008889887468552216) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 13758980235) (lf 1062927584633257998) (lf 13758980235) (lf 13758980235)) (lf 1144045712696787118) (lf 13087604776))))) (node (node (node (node (node (lf 1106053) (lf 12214362166) (lf 1106053) (lf 1106053)) (node (lf 11879686309) (lf 7527028273677414498334) (lf 11879686309) (lf 11879686309)) (node (lf 59928551710789) (lf 9445831922122285285390) (lf 59928551710789) (lf 59928551710789)) (lf 7449976913)) (node (node (lf 2885804043) (lf 918839888039215168) (lf 2885804043) (lf 2885804043)) (node (lf 7852204083) (lf 7600878308063751618604) (lf 7852204083) (lf 7852204083)) (node (lf 102762974726248130400632852) (lf 8707800041680603316260) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846315707)) (node (node (lf 31337759285257) (lf 102266124582956) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565532897448) (lf 8265006138411358617658) (lf 105565532897448) (lf 105565532897448)) (node (lf 6241820749) (lf 8781478939281100046386) (lf 6241820749) (lf 6241820749)) (lf 3522841)) (node (node (lf 31339370061863) (lf 6862900447727854010392) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630403) (lf 1098994319367241776) (lf 1630403) (lf 1630403)) (lf 7986798631) (lf 3473749))) (node (node (node (lf 2483101701) (lf 14228676692) (lf 2483101701) (lf 2483101701)) (node (lf 11142328842871013457934) (lf 9371765731446508404766) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 15906611405) (lf 9445534687845413175316) (lf 15906611405) (lf 15906611405)) (lf 13577380158383141290032)) (node (node (lf 1679493) (lf 112163273244748) (lf 1679493) (lf 1679493)) (node (lf 7852040213) (lf 8264961095818015064110) (lf 7852040213) (lf 7852040213)) (node (lf 1777875) (lf 6789194546121779052586) (lf 1777875) (lf 1777875)) (lf 14093889002893577404510)) (node (node (lf 1302683) (lf 123156980039726) (lf 1302683) (lf 1302683)) (node (lf 35738222026797) (lf 7822338327135587500096) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826975) (lf 8707746009480191049784) (lf 1826975) (lf 1826975)) (lf 3244331)) (node (node (lf 92919941079177) (lf 7600833261072361553944) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670170696942895236) (lf 1153055659991761012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 128108608430249) (lf 3195235))) (node (node (node (lf 1006706695) (lf 83570937323544) (lf 1006706695) (lf 1006706695)) (node (lf 11745419407) (lf 8265060166213724373022) (lf 11745419407) (lf 11745419407)) (node (lf 8781650092566125297806) (lf 7674611236765148987428) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 134706416615636)) (node (node (lf 927837191354310794) (lf 112160387203096) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 101717107859607) (lf 7822338317239982850094) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 1044928579018129450) (lf 5973385241) (lf 5973385241)) (lf 70927023808577)) (node (node (lf 6510092319) (lf 116560715481146) (lf 6510092319) (lf 6510092319)) (node (lf 17114341551) (lf 1008922872817385556) (lf 17114341551) (lf 17114341551)) (node (lf 1892547) (lf 1153035862406725692) (lf 1892547) (lf 1892547)) (lf 3391803)) (node (node (lf 128105521160329) (lf 7822239225953552613400) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120437257) (lf 8560081958509419560968) (lf 44535120437257) (lf 44535120437257)) (lf 15906726091) (lf 3473785))) (node (node (node (lf 9740061028098481635332) (lf 918841538581725238) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 106114751783081) (lf 8264979106917989695528) (lf 106114751783081) (lf 106114751783081)) (node (lf 123709085556937) (lf 801730897652367396) (lf 123709085556937) (lf 123709085556937)) (lf 66528306077753)) (node (node (lf 1237015) (lf 10604183582) (lf 1237015) (lf 1237015)) (node (lf 31339772715033) (lf 9371783759039157452854) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007709) (lf 8707691961886615994416) (lf 1007709) (lf 1007709)) (lf 141304291655872)) (node (node (lf 30239724216359) (lf 139651399532616) (lf 30239724216359) (lf 30239724216359)) (node (lf 1144016572148727966) (lf 950352991003951142) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 7852564517) (lf 9445831971600308535400) (lf 7852564517) (lf 7852564517)) (lf 3342663)) (node (node (lf 1417261) (lf 7822320290746845429784) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 6272631653468280750094) (lf 128107668906121) (lf 128107668906121)) (lf 1957999) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 13087752250) (lf 1597573) (lf 1597573)) (node (lf 1062946280693907620) (lf 7600833264370896437278) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12249124497688531386436) (lf 9002749779680795328532) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7449944113)) (node (node (lf 1171595) (lf 1008911880586788928) (lf 1171595) (lf 1171595)) (node (lf 3422855189) (lf 7600896322462261133356) (lf 3422855189) (lf 3422855189)) (node (lf 9003002018649834406084) (lf 9445795905419894161444) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8658001981)) (node (node (lf 101715094462613) (lf 113261241024556) (lf 101715094462613) (lf 101715094462613)) (node (lf 105565532782744) (lf 9371846811632964010042) (lf 105565532782744) (lf 105565532782744)) (node (lf 15101305037) (lf 1071954575231516722) (lf 15101305037) (lf 15101305037)) (lf 3178789)) (node (node (lf 57727112241161) (lf 9371657641756916432920) (lf 57727112241161) (lf 57727112241161)) (node (lf 55531042054213) (lf 1098979471933464632) (lf 55531042054213) (lf 55531042054213)) (lf 15638257863) (lf 3424599))) (node (node (node (lf 4630814725) (lf 15033983072) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221931) (lf 7822257243650597011486) (lf 131403519221931) (lf 131403519221931)) (node (lf 100949364644900102929465414) (lf 1062930883168141332) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443662515)) (node (node (lf 43432789794827) (lf 1144030866671910996) (lf 43432789794827) (lf 43432789794827)) (node (lf 1499191) (lf 7527109347266800336942) (lf 1499191) (lf 1499191)) (node (lf 1777815) (lf 8707655929791062081578) (lf 1777815) (lf 1777815)) (lf 17249067259)) (node (node (lf 10671579283) (lf 105565330604086) (lf 10671579283) (lf 10671579283)) (node (lf 4094124077) (lf 8265096213702441074752) (lf 4094124077) (lf 4094124077)) (node (lf 1013431976714764496) (lf 9003056044246666379320) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178801)) (node (node (lf 128104984289447) (lf 6715398552731947221016) (lf 128104984289447) (lf 128104984289447)) (node (lf 98531217785703672605851654) (lf 6493992579054663139336) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1049465172316979368) (lf 3309929))) (node (node (node (lf 4765048839) (lf 900827138461597726) (lf 4765048839) (lf 4765048839)) (node (lf 8781442908838841073806) (lf 954849990474891294) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412365) (lf 9002776810074652622884) (lf 53331750412365) (lf 53331750412365)) (lf 8523817079)) (node (node (lf 7748434236364146507923) (lf 10201530392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577388723) (lf 7822347324439237607470) (lf 16577388723) (lf 16577388723)) (node (lf 8120901705) (lf 1153014971685634090) (lf 8120901705) (lf 8120901705)) (lf 8658034785)) (node (node (lf 352291) (lf 109964048269376) (lf 352291) (lf 352291)) (node (lf 17114292407) (lf 950352989795991572) (lf 17114292407) (lf 17114292407)) (node (lf 1925283) (lf 1153049056546455612) (lf 1925283) (lf 1925283)) (lf 3522875)) (node (node (lf 8560118009301034123400) (lf 7379535382582227583000) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485861384) (lf 828737102253850632) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16846250155) (lf 3219847))) (node (node (node (lf 9740205152083657170948) (lf 107214598504502) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 105564995961000) (lf 7527172394363048755240) (lf 105564995961000) (lf 105564995961000)) (node (lf 123159329734856) (lf 9445534696641506197540) (lf 123159329734856) (lf 123159329734856)) (lf 113643749955258445950812216)) (node (node (lf 10268893331) (lf 100066832859176) (lf 10268893331) (lf 10268893331)) (node (lf 4362543129) (lf 8265042165009354391606) (lf 4362543129) (lf 4362543129)) (node (lf 1007643) (lf 1062946276330930224) (lf 1007643) (lf 1007643)) (lf 3293443)) (node (node (lf 96218610196615) (lf 13691191372) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362543153) (lf 950360687853895722) (lf 4362543153) (lf 4362543153)) (node (lf 15638241477) (lf 9445831974898843418734) (lf 15638241477) (lf 15638241477)) (lf 3293515)) (node (node (lf 33538124898341) (lf 7822338305145354944536) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769480) (lf 765690006005432334) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449731119) (lf 10939990040)))) (node (node (node (node (lf 1597575) (lf 13423108168) (lf 1597575) (lf 1597575)) (node (lf 61026184060971) (lf 783713204634501150) (lf 61026184060971) (lf 61026184060971)) (node (lf 14027432139) (lf 9002776801278559600660) (lf 14027432139) (lf 14027432139)) (lf 7315726417)) (node (node (lf 10403045515) (lf 1144021520621748288) (lf 10403045515) (lf 10403045515)) (node (lf 4094107669) (lf 9371864818334892130348) (lf 4094107669) (lf 4094107669)) (node (lf 778329) (lf 792724797909237798) (lf 778329) (lf 778329)) (lf 14020102023849557459004)) (node (node (lf 828746454143238280) (lf 139649520484396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11585104750433446281258) (lf 8265096210403906191418) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1810637) (lf 9445777898717966041138) (lf 1810637) (lf 1810637)) (lf 3326245)) (node (node (lf 57728185999397) (lf 7379454317788934766616) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115943859833552900) (lf 134154579509308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15503777959) (lf 3440987))) (node (node (node (lf 13221568645) (lf 17046986878) (lf 13221568645) (lf 13221568645)) (node (lf 11879702671) (lf 7527136360068471586846) (lf 11879702671) (lf 11879702671)) (node (lf 114912858300615) (lf 9445795896623801139220) (lf 114912858300615) (lf 114912858300615)) (lf 8121131093)) (node (node (lf 9961593105863866925062) (lf 86871619387416) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 30239992635415) (lf 837765196256067630) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827015) (lf 6789203553321033809962) (lf 1827015) (lf 1827015)) (lf 9445881521099734106334)) (node (node (lf 1810581) (lf 116560447045686) (lf 1810581) (lf 1810581)) (node (lf 12953542839) (lf 918844283200045128) (lf 12953542839) (lf 12953542839)) (node (lf 106994141370981130044981282) (lf 9445795916415010439224) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424565)) (node (node (lf 101716705222821) (lf 7822203197156533583896) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503843527) (lf 6494001586253917896712) (lf 15503843527) (lf 15503843527)) (lf 1925227) (lf 3441009))) (node (node (node (lf 13355786375) (lf 918841537910636588) (lf 13355786375) (lf 13355786375)) (node (lf 3288719401) (lf 1144001175227400222) (lf 3288719401) (lf 3288719401)) (node (lf 6510223439) (lf 792723698397610020) (lf 6510223439) (lf 6510223439)) (lf 8523800631)) (node (node (lf 5704425477) (lf 95668115193886) (lf 5704425477) (lf 5704425477)) (node (lf 1515577) (lf 9371900848231422787630) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 9445777894319919530026) (lf 14564368585) (lf 14564368585)) (lf 8657838145)) (node (node (lf 1466531) (lf 123158187999296) (lf 1466531) (lf 1466531)) (node (lf 12282355871) (lf 1004396186398179364) (lf 12282355871) (lf 12282355871)) (node (lf 8929278100447367282850) (lf 1153052355081388092) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440961)) (node (node (lf 90068884478223274941366282) (lf 8264979098121896673304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614601) (lf 1044909887320457224) (lf 114912455614601) (lf 114912455614601)) (lf 893005) (lf 3441021))) (node (node (node (lf 110511187370117) (lf 918841538850160698) (lf 110511187370117) (lf 110511187370117)) (node (lf 837769598262853778) (lf 7822338313941447966760) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728707) (lf 8781478931584518651940) (lf 1728707) (lf 1728707)) (lf 2056315)) (node (node (lf 10671546515) (lf 112161460944936) (lf 10671546515) (lf 10671546515)) (node (lf 35737953443865) (lf 918834387595395126) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728667) (lf 8707908134668730171440) (lf 1728667) (lf 1728667)) (lf 3293449)) (node (node (lf 8486285992611741450374) (lf 13825409102) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17248559289) (lf 1044951123436044330) (lf 17248559289) (lf 17248559289)) (lf 15906676901) (lf 3457357)) (node (node (lf 59926672416805) (lf 8265096191712208519192) (lf 59926672416805) (lf 59926672416805)) (node (lf 99740291179273090748661770) (lf 9445534684546878291982) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1144045712696983758) (lf 10603749406)))) (node (node (node (node (lf 1335443) (lf 13691805772) (lf 1335443) (lf 1335443)) (node (lf 25841409253391) (lf 7527091324072197799966) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832771277) (lf 6789203541226405904404) (lf 14832771277) (lf 14832771277)) (lf 7047094321)) (node (node (lf 13624500363) (lf 109964249989192) (lf 13624500363) (lf 13624500363)) (node (lf 7852204053) (lf 6863008546213539004462) (lf 7852204053) (lf 7852204053)) (node (lf 974931) (lf 1044926379994873894) (lf 974931) (lf 974931)) (lf 14020102020550485573692)) (node (node (lf 972878684850667656) (lf 109962840309806) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16845856947) (lf 1144016568390189114) (lf 16845856947) (lf 16845856947)) (node (lf 778271) (lf 1062950674377441336) (lf 778271) (lf 778271)) (lf 3309863)) (node (node (lf 57727649128457) (lf 9371702677753190219800) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377247941) (lf 140752454680636) (lf 125908377247941) (lf 125908377247941)) (lf 8121032777) (lf 3408225))) (node (node (node (lf 11074183301) (lf 878304192119652376) (lf 11074183301) (lf 11074183301)) (node (lf 96218744414351) (lf 7822320294045380313118) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813078204559) (lf 8560036937906308562980) (lf 113813078204559) (lf 113813078204559)) (lf 134706416615636)) (node (node (lf 113811198828687) (lf 100065759117336) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639155) (lf 8265006131814288850990) (lf 12416639155) (lf 12416639155)) (node (lf 1777753) (lf 8707691958588081111082) (lf 1777753) (lf 1777753)) (lf 8658083937)) (node (node (lf 10671579279) (lf 105565599039546) (lf 10671579279) (lf 10671579279)) (node (lf 12953510063) (lf 954875279242330188) (lf 12953510063) (lf 12953510063)) (node (lf 1876163) (lf 1153029265336860732) (lf 1876163) (lf 1876163)) (lf 3408183)) (node (node (lf 128104447385737) (lf 6863008534118911098904) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259987013) (lf 6789167505832317108232) (lf 57729259987013) (lf 57729259987013)) (lf 7449960491) (lf 3375481))) (node (node (node (lf 13356032135) (lf 954870335063883822) (lf 13356032135) (lf 13356032135)) (node (lf 4362477609) (lf 8264961092519480180776) (lf 4362477609) (lf 4362477609)) (node (lf 6510223433) (lf 8781442902787499622436) (lf 6510223433) (lf 6510223433)) (lf 16577781943)) (node (node (lf 14295441557) (lf 109961766567966) (lf 14295441557) (lf 14295441557)) (node (lf 8120639543) (lf 7379535399074901999670) (lf 8120639543) (lf 8120639543)) (node (lf 14564270233) (lf 6789203556619568693296) (lf 14564270233) (lf 14564270233)) (lf 8657838145)) (node (node (lf 8412490009117514285188) (lf 113263120072776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 864793395251757214) (lf 122606552842276) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 7047258149) (lf 9445831951809099235396) (lf 7047258149) (lf 7047258149)) (lf 3195205)) (node (node (lf 8633913991695816810658) (lf 7527136356769936703512) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 128106595131529) (lf 9003056017858387312648) (lf 128106595131529) (lf 128106595131529)) (lf 130307833233580) (lf 3359103))) (node (node (node (lf 900803497552822404) (lf 107214866939962) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8929061901273685835922) (lf 9371900844932887904296) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972254741) (lf 1062939679261163556) (lf 48933972254741) (lf 48933972254741)) (lf 8523833403)) (node (node (lf 12282159239) (lf 11275272232) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719529) (lf 1008906380142968886) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810525) (lf 9445831940813982957616) (lf 1810525) (lf 1810525)) (lf 3293455)) (node (node (lf 26940786663461) (lf 15033368672) (lf 26940786663461) (lf 26940786663461)) (node (lf 565315) (lf 116010288382000) (lf 565315) (lf 565315)) (lf 9003074085041038983332) (lf 3457359)) (node (node (lf 97318390292645) (lf 9371954879332323426328) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772278987) (lf 1098956382189092878) (lf 15772278987) (lf 15772278987)) (lf 1144045712428351662) (lf 13087637548))))))
set_option maxRecDepth 524288 in
private def p25067 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e0e3c487da8e071e0c25187d50e06042a767c50f08ce14ba761c4cb0d9e3b0a766c2e90ca619ba765c7d30d313b2629086e50a613b1e2878ec588c610a2761ce9d0d31281650283729d831d641b94ebf9c7a0dca3b5c7c50ed53af63398ebb8f7e1f7e3f0851d0fbe1a9275cc67f1ca13ade1748eb58ca619ca242c47109093ace29085309d630eb41e647b78c4e1f0c3e287b68ddf00143cd86ee9d5f045c08c80f5060d1e263d287889d5b148426e85308ef71f843bd4e5982aa3962755ce550f6938d623a8e348f731eec3dc4ea982ce0af2396c7bb0e593a7633787d39d3a1f4a753ce9b1d4b392c3aa4ea39d1a19ba750c59f07953a7e1f884fc9d1f14247474e9d8faa1f02747c6790c9e11c426286371d1d3a6e33e86391d330cb434c4e6b9cd619aa74bc0df01ea136408d4e9588e218dc2434e9387720202748c43d018d3a3e24387830f121f543d287c10fc61f6c33586a30c061a52746cd950f813a2e31d866e9d13193c7234dc988ea3722743c2bb1d0b0c6439f87478faa1d1a741c6791ca13a0601880aa9cff37d415d473d8fc21cf272ec511024e149c07884dd1b4e14c41bb8e5d0271394e28a8e529cfb19bc6facdf50e7939ee72a87be8f1b1f843c684a49b8f11d46e347598eb61d6273cc0d1027139de3f3877f8f761dfa73ac6390cdd35fe32982df1afd39ce2cf85d71a9139c6267859f0ce5398628e8e609cdf16442d74e6d8122008a735c4a10799385e23a8e169cd30a8c63747418f8a1d0271ece3d0fbd399e34186810aad124e23a84929ccb15ac2ef448f88ea123a3d1c7a50f45021607d83b50979020e04180070109398e33e83290d3139862f686a69cbf0b7415d4e5d823e023c0288e4c9cb7144409c47438eb61d0a71dc3311c7539662e481e09caf1e7472ac7e10fbd394e06f81389ca3147432b86a49c9f195c7234e4d81ba036401143ef87620fba725c7d50fa51e163c286990f8a1f5a155c273055539263e287849c8f147433c86c11c761a94722c7d30faa1f8a721c0f10235364e6c987d29c8303d408d470d8f4a1c3271fc7a30f4a1f2271ec7e10ea538ee3608e398cf21a622f2c5210bc9056601781589c6f135c28a84909c6b144c1cc84908e3301a42cbc7190f9a1bca2cac5970b2a12f26fdc1530b2e37ea382c7a50e0938ce2b585ac9c6315b42d64e2f8a8a1902716c54b0c8137fe2e480931bfd389e2c88e269c57027427e4dc38126370a700c1571c0138a629e85ac9c4f01640bd4e258ad61644711c1af0b5937860ab8de09c431acc3724e1f8b7e088c04381d69c3b08cc2c881af1bcd386e066827782ae09da70cc087043e075a70bc50d0925385604980aa9c27055c317827a8ec71e6c3b14e118ad61772707cddf0e1d106e20d842709f938362b986409c1715b43204e0986ea08dc1374e07876a008a702c37f09020e52701c1570a86152c0bd801304fd3806008801902f6151413f4dff840a078a6fec4d7097937ee02f81789b4301046d04df9811e03026fbc5c30bbd37462b88dd09beb1f843df4df38e4e1bb46dd4df1847e01640f0854302f537a62c58de88e5f1c643e6872f04c137be2e784fc9aeb079c6e8470782a235d2378c6f10e0d05860a8857102c137b62bb8deb82a205821d4c385075137a635985f89bcf01640bb4de582e605d4008854303c9378e2bd815d82a205726dec1511b7937860668dc49bbf1f3438c415b82a2056a6ebc2031bad056e0f3815a8e3b0544021857d02c11bb6376871c83ab16f40ea4ddd8b8a171c27e416382a215ec3178163001609ea6edc62f0c811c963e787249bb3068c1038dd782a2056e01d815a9bab15ec6e84dd382a2058a6e8c1510076058a6e7c23704d937361c280430afa0e921d3c385008615f41d34dcb82a215c40ae47238f9a1c8a6e4c4d71b8f145424947618f7a1d826e2c62f04f9370e11581dc9b8305440ad4dbf82a2010c2be815e8e271ef43894dbd84ee09e4005853d02c5179628684d50a5d178e2f1853b0bc936ee0a7804b043e05aa384c7e10e1103262c585aa818f031c00880c89b6b36ec22d8db49b7736d4228895e9b6f0be417282fb132518163028db69b73055c094812d04f936c631e897a8c0b36c46b086051acd36de6d88d649b6b25a422a895c9b6701242c1816a9b6336c430a86031add36c66b4860b1ad936be25484a70256027c27e4dad8ada18fa6d5c0990b920792502c7c30f8a1d5a2dac5b5140a16845204a0b8f8e1db63dd876c8b6b168c2cf8a0a8b6716d429c85b29b53148423a84d509792ece0c5817f1765369e09381409b17148c6c54da58b9e07826d1c3250d0f1a2434385569b430e1424685790751367e0a8857d02c5172e1ff84fd0b96112a6cec4df0239366e094812b0045366626f811e9b2f1e7c6cac7d50f05364e3ea879e9b2310042254d8f82a2054c0e646ad8a4a12f435684fc9b1b148c1d883f908c211126c5c3b1089136261d8852108ca11126c3c52108ce143c2964d858d0a18c413e45ff8b9a07922fec5ff0a8617f2090c1dd03c204b42e785d109f9045e09084af022d360e125817a9b0315b42d54d7f84e60aea6bec4d305d619ba6bdc60d0c0e35226bcc95912fe13860a388e6892f11c424b84e1090d0246048809509f935de2a7853b1aeb00fc0b14d73819a09ea6b8c14b02b1) (q (ReplayFast.packedGroup 6 0x6419c864306ea0cec009833d1f2a034406082d70c72356467f8d1b180e0a2464881a5194a086449588bd124a193c2698f90890b0e342424fa78f0638e2789c97b1b623c4c49d4b3f8a12142c59f4fa58ca624f2789c4c71e263a0a528ca51028a3e8c4fd4a5194a23e8e31c8ebb8cf23aea510c9c7028a28827d0c64f0ca62bf27cfc66f1c7f38fc2954f9d8c9e194c4e64f9b8c9e194c5804f998c6e3c727cbc8cf11ce05144bf4f95867a3dfe36686bd130539661028e5893f30a2468d47eb8c8627e431e8f7e8e871d0c3f54ebb9d7619ba7c9c4c51f2318dc7c7c5091e393e3632780d1060a0b5c39989d51d7635f27c5c03901c91cce1558eb91caa1cca7c4cf8913f62bf458c86391afa0aac39d87ca9f13131431b85091e3a121c3298e4915ce1f5c74d4f878556121c7c2c7890e713e0e35d897c9f03131c785878b0e7624ec4a582ab865a0aaa7bfc9d9065a3dfa74ece9d1d353dfe4e58f7d84e634427bac07b060603d46cc439d873a038c71b43e99eea0fa23efc7df0f3909d613a86468f4f002403f470b81321e9a21ac70b08693dee14283189ef3024c0f04edb80aa3b6a7bbc27b0032002c0554f75806e0ea27b9c38909f93c7e31c8f1e877f0efc3384f718c7a3a627b7ce670d6d3a6633e8e989edb19e432786950cd6180c3514f6b846a17ea7b4c2fd0b4219d27b3c51709f93d963b287169ec713747ae4f618ca60b7c3384131826202e40a04f5f815a05027aec5111d653d6e3e886949eb3120c77b84149eaf1de43f44f559d1a19aa7a9c67d0ea13d063b9876b094a19cc1e680e705ae3d027a8c6eb0f913d3e0768e831e9b195c25287e49e9718e46ac4f498ada38bc6c0474f86321d3c3ee4f478c5a19027a2c0f301013d0e16f866e9e83018c08f4f3f8762110a79ec07101e6046279dc5a105e619d279cc7730ed6367a79bc3f30ea13cd601e83a28eb701643ad4f338a2e366c09c4e6b8ed61dcc7354f318afa0ea2797c0f11b4d3cb627981389e5712ec08f4f2981e2047a793c4ed08213c960798ee09e4701540e54f21871618cc2474f1f85ea19ba78ecea3090d3c6e01e83a49e331e0c34a4f17817a369a78ac08f01553c4e3f18d95090d3c4626d852e9e1f03f46d345bb8b761bba786c41109da1a52785c50901aa18f42434f0980a201fa782c6cd0cf2193c782470b8efe1c2a783c4a30cdd3c162f586a29e0713b43514f01812202aa77fc68509f915162b68d810a8a18fa77ec0310156004403f4eb585d63ad277dc0a3004539ae31b859f1cd53be62b985de81f303fc07c4d979b2e120a77bc7770f0d3bd639e8d7e9dab140476a4ef38f1e1fa207bc0f700453bc63278eef8cf21a92776c57907493bae74684828c930fe422146438c9214f43214ee98a2214ba773c55f1ae13b9628086cf1dab18dc2958d97090d3b0e07b80ce9d1f164c0bd4e199b2a1212377c6ef0a6d37c633f86a49bcb15bc1d24d9f9b3e19aa6e1c6cf1b6718dc6be4d9f89420f2a6c1c3f3085d2ece02083a48fc317b435447d5806600dc24847cf81fe1f3602b84bc8f8b174c34a40f981f2008a3e1c5051d8504860aa81208f7b195c75447bb8d863a3a2e5c5230b951ece01d8d9e8f630a9476a41598ad20562042c52701091ea60aa8de48f4f05546f847a58402370a3cdc14d1c311e660c48bb28f2f063c6d941d5829e07520b4c14d02d11d6e0a98d8282d705340b541d7829e075a0ecc14f03b10e4e1bf8392872b0dfc1ca439786fe0e5a244c471091110c628d8430890f11c4243448388e2120a295c5190a551a9628e86a4827b147c09e46a78a3a1a9a351c51d0d451aae28e86aa886b146c21a442f8a3610ba219c51b08651d3e3ad874e8e771d6c39d478f8f4a1e3a375c7a50dd500163de80048f231f3c3c8475f8f9e1d7a388c7cf0e211dde3dd87768e571eec39544a58f8a12923b9c7c50f851cde3e287368ecf1f543b3476f8faa1dca39ac7d50e691d463f0876e8e8b1f843a243af8ea20eba3cac7510f611d963a8876487ef1e6c1fb46ff8f361bfa37bc79b0ded1e4e3e687b28a6f1ea429b47918f4e14da278c79709e11e3e3cc84f08edf1e4c27847678f2a13c2252c78f09491bae3c884a487ef1dbc1fb43af8ece0eba002c6eb000905b60a6816c9dc70c740ef854b03ba006413e46a98a3a1aa26bec6531af938de23a8e369c4f054c7134e1f829e387a6f3c1531bcd369e2938da69b5705546d54dc582ae37126d2c1551b4936462918d909b0b055c6c245ff82aa17fa067c47b019d057e0a8815e82f3054c0bc417b82a605ea0eec15503b914ce29085328a5f1484297452d8a4214b20bbc15302ed05d60a9817482e7054c0b9449588ea1252248c4750921100e1c4840287470e141d143a5870a0e92222c52308890eee1c383ba83cb05540f241df82aa077a0f1c15503c507860aa81e0888f148c22344438a46110a224c5230891112e291844a8d6f149435b427d82ae09f213fc15704fd09ee0ab827a84f3055c13c4d7382ae35ca0a0c52702813b3e26d8ece9bff05546ff4e1d82a638726c3c4db1b0d3b860118e4d01de046276fc5110a63148426d853087670ecc25e4edd9cf619ba76dc03100f93b6628286790c9e3b0a76bc523076212f276ac29f054e31c2769c3d909793b3e2908ece9da31f6c3bcc7a50ef1) (ReplayFast.packedGroup 6 0xfb2154c701144214045a9863b060a0aa41e182ff05ae19c419d833d1d0a03540a2848714a2370c5134e858ce20cf45a98a210c760c1415483c30e020bfc16b8f9d0d9e3c4c7428fa313993a1616b866f0f7e1cf419e833b06ee3a144c780ed0c860aec1458d589d0b0b5c7d1467186ee1c04510850116a60c1415483c30ce20bfc16b8e851d863e743678f511f46276a7a8cf9d15c53b0e17f867105521c045a98305078628841bb8e850c760d247618f51137d19162a586449ea3190c367832d1ab13b0e28082d71d86194c4c386cf15c53b0e16b88c10ca618ec378873d0f7e1b643374dc39b2a1f046e14e858c76035432186cf187129463278faa94430c141548b530e020bfc1e182d714a20cf41a48a2094a30b5c7d08e850d9e14145718a5116313a167d082d70d8a3e8a528c33b14a128be75c87431afd288651086530a0a1b3c1e18a2f028a271c4ea865315c52d4e4bd8b5305520c1419d8f9696a719c4182863d0c86233c06a8f8912951cee14682ba8e6709cc519470185520c1417f870105ae2bfc4fe8f97168e131c06a863d1e161e2c39d833b0e651c06154870112f1211e7b283928e030bfc1548939108e035433882a90e020b5c3298f930d762524154833d13011c063218700968b04bc76149d9824a0cb433e870c908f0c1415488cc908719bc3e9869e8fd71bdc3d7478f887a11aa3a6c3f3086503de07d80f68e1b09cc74286f08d3b131426789e68cb32d142f78ad68cab3d4433945bb8cfa175c34d43bf875a3d42154c2ff060a19c43f582a90b760efc32182730c761444652832d0ca90efe7be8511194a0b5c32184c508e2194c31d83bf130e147c07686cd0cde1efc3e08e550f1a365474189db0dc214cc29889cf0cb20eb423189d2877f18ec262865301aa03ac5a98f93077e1ae42988f8d145519662848f0b0906273c1c689d08b7719c47be85bb11c5195609c8d11025209da2ddc3770a2214c44b085110ce232944a387eb055203b432982d704e60aec39e87bf0a223acc25f859f0c723d82154c97b060a0bfc33882a90fd510d621a813c855318f428882d7194a3df415480d51f010ae613b812902710aa62388fb9108e210c4ec898d04e6049428f85090c7a19f419683190e921d343a287370e821c343c787d105560aa415c82bb027a1a7406b80d30caa1964044804b0ac616ea7c4c32d18611fae17f893b0fd60bfc49b4f838a162b8a7bec5111eb3049c09c47eb8ce214443f58ca5825a04e250cc507071a3d623f5c6710c860bfc4968701060a0bfc45f4701865a18ec06a8c308ce319c438087eb194a0c1417f83c31efa3e0c7c48a19130a288c28486cf1e161e0c74d4f8985fe0c1465287eb0e023df47c183c301a224e4280863b090e39243eb85010d9e3a6c0a289be9f07288457d4f7d860a1fac1e187010c860bfc6528e1b01a20b5c3298f7d1f123e0c367850515c605144ea4f83962e3e0c31c832d1a213e2616b86530c6e1424243878b0e763e4c36782ab12913df632983c31efa28be5268a2f1f0f1b3c2828ae29efb194c28486371f26121c367878b14621cec15547398f1e1f6a338c7eb0ce21b8418285111d6612fc38082ff194a03447be88d90c72236c16b82ab0e721e244718f0b116d3df628886710dc214c43f586391d6612fc32182ff194a386c06882d71f0e3e247c7832d1ef93e3e4a38f8d8ca603a428f8639077e25027c4c937125a3acc25f85091f123c2a7c3c7eb0c7219c437083050a223acc25f8ca501a20bfc7c389c7137e14242438f899c921f5c3668e9a9f0f1fac31c86710dc20c142888eb3097e329406882d7119623042848f869f0b194c7c94f83962e09cc57d47eb85fe24ec652894b04e6190c17f8ca51c3625ec196863d1a211c061a48671994a0c1417f86711c36034416b87eb0e0225ea399c2ab16351c0631e8f808ce3329406882ff05ae19c438086390d763e0c49e86bb0a221ae475984bf0a12121c3c5873b05562532380cca501a20c1417f82d71f12193c7c987011f0a134c4e386390e653e1616b80d11f123a763278fa295c718e474e470185ae03443278f93194a0bfc7c68ae28ce30bfc652830501a20b5c1e18f850ce21c043298f891f223e3633c8ca51f1919c617f830501a232947c283c305ae3e243388639065a3b627c6c6391f1919c632786711d721f943b98e748ce319c47c78afa9f0b0b5c7df86bb0d9e3e145804fbf8d761b3c58e4f8587861aec3678b4913fe18e41558f851e153ef60f481f703ea33227ddc1ef03e233ba7dbc03f15cf15ec6e9470195ce193c38046f181da35fa338c63b15f50f0e2658fb6877f11c41df87810f1636543c686f10f82042c1e186708e032b945718ae70c763eaa24bc0410751122632b89ca877f11c424b84891f76042c38086f10f1a1f2c1df4fbb87820f243c687bf0ce13ee607680eb13193ede26284d313ed3ed628384869f670f841ea84bc8b1f163c2c684bc9f6317dc1274faf8a02121a7d6c57b0c893bde28384111dee121a7d5c6c51e25053e0a781e902b139a60f781f5196927e64fc8fab1cd2344a7d5c28d052232124fccc9113f235623efc7df0a553ea62bb820d1ba53e96293852506cd3e563278fa49e27140478e4ca5867a3e5418280d105fe32944c1897b119e14247894ca5860a0ddc01c80e5019a))) (q (ReplayFast.packedGroup 6 0xdca82fc64f0a0e18dc723505d9cf23e4a82dc4db08ca14ba82cc50b071a3a8a3c1c50b0c6e0e3473187830905282e255852e8927124c2778633071619d450583caa0af17ac2288624a0ab147472a878d09d63b0a242c5070909265e2d0859f132d414e45b814711993d463278f508b77142c2dd470d824a1c327b4c4d31ed13b562658ed4a0a3195c3f04ff1853e3fc27ddc1e91f753ad62698eb487ef0e0c1fb43af87020eba827c6c71be12e062808b80862f19e418b4edb835a3b6a826c58b1c650b4602e82d09877173461d4fc9806a3f2234ec4d30d393c2e2638f0a82b3052c0ac47a582aa1e92825c51d0f7513be26a84ee9fc70c0407a8fe29d87193c35244498892111c1dc8ec28c4f1ee43134dfd88ea37f2751c6371d46120a824c453075a10ba1ddc05707a60eea823c133028140ce1c285510a7e145481950458dae1b3c44a503d865216ea81dd03b207a0a641518c74a07b347c6a9829d18fd40ee69a8c8d052a354a3c2c63d0f0940be3c184869fa3130428486370d9e1e163c2848690af175c2ec88569eaf16ac7e88d609d8f18f44134d698fc6357672586949ab7175c5dbc4511ead228628a8bb68bef154429f8641114240bc2a685470a22356c6ae85d70a621b842fb8835104620ec31c8d689ab720d46ad8ec59d9e207a6adc53f0a8e16ac8178639103e02a43ff85d92075228681785470a7e40fc2d58d5b207a18e44504d5ba07e3572451c38507123b1a450c6cd070a40e40078021003a005c2888ec511462264262859f1ace356c37088a10c9e410e33587bf208339547784ec5870a0e24762503d870a0e2476388a69abb0e1481c902f0bae40f444f88ad071a18f46ae503d8c7240f281fc4db08ca3ba281ec53f0a8e16ac2eb902f207735842cf881aa0731354286848e9ad317ac6b45037870a154429f84d50a1a40ca81ac3850aa214fc26c90338c82123a818c68b09f940be29f854d0bbe40b605485dca04718dc5b94fe99fe23f3e1458d229dcb345c6168283181d30fe2fc844a978f06e40af4bbd905e05143f94bab8a063f3a3cccbab178e1e6461f8191177934861c2838709be0fb2687c32109f932662928477070e31de32e8c76976f13645db4bc797562f1c62d81831931341e0dd8dca99031b4c7724c7781ea12f2635cc6b190231dc1448d2099030a0c1408c8098d731ac68382951a1d3c666e982691bd53b962ab86cd1165228645488a1071a22ba72ccfe10bba171435b4b81898214aa5b9c5091e32121a34fcc5b19ca0a5467644ef8a1a124218bc6c11ca10c5618b84ef06291a5e34b84e70d3d2dae2ec862496bf132c7724b5b813217347f44b5796b62d7c5b981f516ad2d7e0f58b5e96b72e045ad81ef16d537fe0498e59067237fa5c2c007002202aa5b1d02316c607d40fd8b8496c72d6c0fc8b62a057051446850298b22068c2b8815f000e05da813c0931cb11e5e0ab8155064905360a68796a04b015403e4b5f83d22d7a811cb95170207dc5af50218126077280fc2c3203b16440ba501b8ae206fc01a815ea02306d480850198dee1c5280bc1c504e1405602a8051049d404e51c838d146940462c8805502f1403e2de81d6a01b164c0ba500b80b205ca804c6bb15b1401e0198080a00b01540bb4a818d7e1aec540500380923fda800c59302ed3ffe024816c9ffb16fc0eb4ffb809608947fb4ff98212019a7fbc58502d53fd64698ff391fa051445c4ff1852e0a6c6414fef98f234bc0c98ce89fdb026411f81e09fd7009c6b8444580be01642224fe9848a07827f3c0690eca1be260fcfe7183e0a846324fe785160a2460546a78be21a9a452c3ad08a610c2451c8a51146008a7f2c64f0d861a8a7f1c4dd02350b4625d86b70b260924168817a98a70a6c1428c5298d33f8c14d828518d13f8e63a828f1a093f862e185dc9de31aec7784a19898628627efc4c908a614aa7eec5050a553f6e33f8e6089331f9c3f4877f0f4610bc24c852a9fb300dc2b783df0749264e17982df05ea264a7ebcfd713fa0b7457f4fd785be0bd44e44c3b845e07825dbc0df09212eae5db81930316067c5d54bb7987606640c28bb6987730ec5d74fd59faa331c63e81e919d93f567ea81eb03ea31227eacc5b03de32b253ec5cd1ef1297653e8a7714ba29ec16f8fce9fa7033413f4fcf899611747e74fd19166167c44e4fcf8db23e7a7e6c9491182051446d4fcb85520c2a71fc22f1f9519ce71f86729f9717340ef4c3b831e30ea7e4c1b91b811cce3998a249a372c6c1398afe9a2f345c68d8c6d053e302268dc29d0536309268bcd09183e0a9c6324d0b9f92342c68d86671a2d3f267e48d150cca340a7e4c6690cc634227e3c57702b91d6e2c9875a9f8b143426a8eb29f87163433044898d423e742444fc188ba231a6f8c64f1be13efe281852a9f7315042a986409f5714fc2a886409f53140c22e852a9f4702f405c80229f4300fc02184909f1f14542474f8d8a2a3292205c50b08153e06276842e881719e42eb84d50a1a3acc35c85e5089a0fcc78287e30ede392c2058f210d293d5e1f985eb08223d5c3514f618c8215e42484f518d7619e43378e7b0d453b0e20080229c6b135c71a4e85807200f42484dc380763ea25a9c67d0d31294604780c4944f14f413c4a21824e145c09c47018cfe1f7a338c4af0972) (q (ReplayFast.packedGroup 6 0x1dd44a6820321151dd62eb8d1f02fa142c63a899f1a561dd4267859f0ee619d2694cf491e4530de4c98d32821704142eb850b1a52042c1858337186d042e06882ff0216431c19e90df9ad22602863c13b218e2b92085c2ff13b2042c4e44fd79ada178c7e9c26906f934a620285d71a523f4c7eb850b1ad20d0c4c04fd39a6e3a7c69d4d298dc634a41a18fd69a5304142eb8d291fa61b8c285833d21d93f4e26b83bd0dc6145409d840521be34d424790e70736177469185c906860cf46608fd31f9a0c4c68450df82fa1b8c23e813b080a368474f8e2d1a4e347c6958c751f6e15ec05086410c5e0d1c19e81e521c534ae0178569072a1d8c38a833502b134a6202846f1a523a7c86f8d2a9a53101423790e11a52116c4f450f78ad616ac874c5430bb942ee16784051f1314442908f009c5b14ec7164e9fa1ce38326edc7db0ef2267e2888521026a3a7c20842cf8c5a1a2c29d8f46820b0b3c08290e91bb60aa416b8511194a0c2c1a1899e93ab014403e499f8c72175c2858f89133e193c33c87050e6e13144ea499f93f6267c85e84c50fa63cea7c4c4d31f12193c33c87369f13134c48090bb1d1a3cea6edc5d70a2204e40948ca5080a376c370837d21e243da6edc63921f6142c20290f921ce083413e8ddb1ad20bd44ed8ff11f1135a633c8d68a1f710142f1863921f334d461a82971aa543de31c8d6ca1eb348c1508c7894c7194c3278a62a1cb19f433c8a6897a334b463a819917a105be0e7817102de0d9a85fc2090bc53fce17a82f3133534ce6738d2d0c1e34ca082c5d7059e142c202810505ae0aa4321863906ee35b48768ff321e233fc19c8c6984ae249a61bc2d721d904162eb82cf080a31a4321837d21e234dc61b8d6d020a18dc4fb4c698dc60cf4202850b059e175c37190e918d2233431c90e51a6931a62f190e7041a0cf41a182791272194c85f90c318d143a61678642a1cb04ec7e681050cfa408c4bc50cd84023852861c2eb127126a687390cc859f26a47e2837709aa385c27785790bca11347e286e11f1a10141678f1b07ba430a768c50b082a3b4434a50c3871618cc28585d7082a1ddc3ec86950cfa19e44ed82f521c90b3e2bc90e70c810b3616782cd097926a628a8ca50bae26a420290c31aaa04ec1968fcca187145487490e70c82372486150f393ae0bac5724f5b8cfa41ac7ad4d699ad23bc2878c20b0bc543be25484fca1db04ec7e68ff30cfa1684852869493530ddc4d450eb93b224e24d4c9a90dc50bf617e89c905d2266a874c5730aea12526edc639183e376a873c53d0a9617726edcc711852348c14785731bb6340217ec2eb05fa297a871d08b1f9926a64668f8d1352029428a8139025214942eb850b21c643846e48e3707360e1432085530c56366c1da8dfd01fe014c7eb90e59856040c5e850e3841a0d0c13b89390ca60bac634c4d30c72307c42149a98a2a04e409581290bae10142f180ab007600f41ce849521c237144d48c69185d4386202846f05ea34a486fc45b12c526a64d4832f13ad437674d90db8b3e429286cc2a1192141ae28f906aa1af0fcc22785f109321aa286ac65305be2b8a869c5c903bd43462278fbea19f15dc6e950bf93b2275a39bd0930cdd1c1628590be855b15ec6f5410b8c720bd407484d31d360cb43ed87d70e0a1cdc3b9810b055a126c49c819905fe23f2866c5730c7d432e32186391a7532d66678cb503ea3142864c3b90895431e4ec8fcc9ec33f246424dc78a2a3d846e350c5841e02aa861cf1b09293c8e79181d0a18303e476b50bf8c72410474c50bd9d32276a85dcf0b12f942e60aa820e9e473c8c03f5089a112334a85bc145117d42d606f90b49e87194c7a150b59142145426c9063206a394c01e8579210a190483385531b3542ce0d690b180aa0202036ce4b1b2a142c2628637090642c40364d9788b20e346cb852aa08341043e850b1880e1a5273ec2df1cf942be26c9062a15b074c18d50ab81be4214854c7d50231429e1988639212e42963e9849aa147167c2d088f4a1430cc431c8698a13f0dcc75286968e9b17bc3a64009800e0024060509d89b611941f7509b84be09744754f2789ce3c9a84cc0db01c6008a84bc6390bae1a5a84ac64f0a1619e431c85d70cd6424e3e98694a12305540498022a11f116c4a74f8b9f1604e2846cc5d1f7632ba845cd1f197e0c4c6824c8d99b2354c0f78c8c97d72ff45f581ef17e13ec62a481550a9e3ec2844ccbf0cce3362843c38708ee12f2775c4c51dd5421645084d91dda418a792c4af1e49033e07780cea107129c25a811aa10315042a484970b5a19c2259c4b308f209f416a507f8a2a1364832507d80a241ee0188080a0f3137c08c811b00f60c1a83bc939028e23623b3c7671bf941d6471814712f13a2e2628e8a92eb137c45080df07ba04623b3c4df1142037c1e981188cdb1174228897480df1f8c3a3831880db11c42838766800301b4000806e893719b424d8674a0e7193c28586390662391a838c5eb0d5239dc3a6506d8a0e1314836506f8ca60b9482e506d8b3e0e34775ceeb0ce941ae0928f529cfb194c73e86f0a0d327644985023898a408a39cc51f125a24d481e867d024a0fcc39c506781e601cc08c50659142418c2bc8e850749418e06f8dc6a0bf0ca482f46458a761912830c32704ba) (ReplayFast.packedGroup 6 0x3cc25a80dd1b1e34843388e4d03a3125c0508d2b1e01032626e811f01e603747b186e10a2214bc29081d105fa0fc47268469014203221f8c5410a9216aa064c4b9096a3c040558d2b011e03246c842fd8a7e151c2d541d189ba047c07984b901ba3d8c37085110a5e363c0e880a104d23b840e7838906ce11a412382490895074626e811f096a03747b186e107e207446e98d7705f90fc66c784dd023e03cc25c80dd1ec61b84288852f0a42099c2348c3f08020fc40558f19011e0734747844a88030e242008e4c87e303cc25a853f1a56393420084fc80eb101428884dd0a42045c8418f3d00ea01ec72d84fb1e0209a461c85f71b350b3619b8f6306f229fc7b186e11fc60c0419f80d901a23a5c32180f509ba047c288852f0a4204d416683e506270c4c262863b1f6a36543e08f3b0bae43945b9431394ca168417986391a5d0b360688643089a10142d9900720fa11a4008805700aa12cc3e785cb059a197c0f285f908960fc428f87bb0626131431d8cf91aca182477b43139bda299426782f31632347465e83131a0529fe26e8f630a2214bc3708fe301ba036407a8301023e3a5c290813b080a3dd4038846906f230e419f8a7f080a178c0558e33034e3c8e3218e958bae40ea719c4b31c6602442c78d2b0b5538ce25981cb012234ac6e94c3f8256366c0608a7494ff02840608e4d14eb151c1c3854d071230fa532ca7f0e0a2992538c63b1bda133c53882f30c723fba538d09514fd1eee2cf85a114e21eec53a4b19a12a2c626f6cb0b0e0a2cea61cc5410a92054c0a885ab039530de7198e95020a190c20286390bae30dc6b690e71e460c0461c80dd1ae637b44fc4c399ab230e46e190d89e4735b46ac837d1a7642fc7914f1d898a3c72791c29519213c460478ed0881b13b42064e9586ee3a52036c51f024a19f40364e958dc60cf42eb86e31c6618e4321850b06863c442628e9515ca194c07682df1a4619bc7c9828b1cfd3a5633e8e9520453c4658b89d915f53bb61038fc89da301440604e95824a19f474c832d0fa2348c3a28f7a9c67041420290b49bcb037c4508305022e01ec01b908487b70aa47e9404387ba0f6c0e880431e6113c625284f09bb7193c33f8ebc9b9b14ec2a185ac9b430f942d94d2b8a7614f43454d29819a09f257ed03914f718ac32085390cc105d60b9817500ba16524fdc2cf1b9a3c8a4fbc4d51c2e3bb427743a587ba1f541d249978af23c6a39bc7bf1caa4142383c09f03c915f61da8dfc882b17240f1440f881e139420a41058c720412209cd290aea13f434485dc85fb14f43458f88859f0f6c6f2416f9b0a13f2085c57d0e0d041608285d70a16042c0b78413059e0bf419e82d701a2147c4cb864f0cf21eec39b84d31195265e4be84c51d2a365448088d10f823da217ec6430826144453d86e10a6216cc8518d66859f190c2eb80d10a160bf46b68d350dc227dc6b4851101a20cdc16742fd880a142c2eb8643082603442f190e7132e1b844fb812d040a0cdc6b482fc932f14442988d3b0b66020c6b38be50212265a209c5110bae034432184131ada1b844fd89f6859f142c16749fb825a354c1548d351f1603341408d1893ef175c2858d6913ed104e202850b0bae0aa42f190e704d20df43708d6914f604b419b820505f90b3e4fd84c51d2a408c3c38d9509da1ddc3e0841308220e342268f11059d0bf60688d73064a19dc17e4a7b8a16175c6b480d113ef175c4fb4a67898a3a524fdc9fb05d62bf24fbc94d0cfa0bf6811897c82df142c08280d1021605bc2eb89f70cfa299c17e82d7067a34aa533c3c3162e275c5338e951d1a3da24fbd0230d2a27dc53d8d398fae1dcc7b44d2ba1da0cdc6b48f9b1f262d225e8c67d20450bf65e8816f0bae0bf47f98d3485fb2f440b785d70a16101486f834305fa34ec35983791a7233a43078d2f1a4f15ac8748e3282df042c08285d701a2142c20282a917a230dc3718d270bc634d41a1833d02dd349e37182a9078609a41a1833d0d6605bc6748d390c1e126c3e08d951c963a5434a867d162d30de1548fd697a3042c321416fa1e605bc33e902315f505be87982eb0cfa408c4fb410b820a042c7e2837702dd1f6621d84fc859f2bc46be89ec82df175c0b78d2b059e40e438e903a859f34ac23a851501c614847e286e10bca05bc2eb850b080a38b415683791ad20b3c096833706721f64050820f064613f4201905b087216cc61b47d99c5a3e247a385390ada17e461b42cf855a38b422685210a16101416790bb014204d44cf84fd0eee100c3ec905b0d2a349c2d9808317a24392695c4750a2a14842028e9f207215d469485dd0b8a1dd609a84fc82df17942268fc50dc2148428a84750bae10140b7812d0eea40e41c58ed10cee19e427e83371a5234ac69a4d298aea171c2ee47758a2a05bc0968fc50a42036c0718475080a3a7c7168379066e0ce4709877501423684107832309fa100c82d8d289b4315ec1018f4706491dd67db80ab1f1200447a385390ada05ec0e5416f9f8a1b8426a90330bca036c071847508fa175c285813b080a1dd481c816f1aa635a4196894c82df178c2ba8269014217741d2854f07b60f740b780228eeb113437085d70a1610146d08e9f1bc20b3c6b490bb0eea376c6934d2b85ea0b7c4e64d2785ea42f23bac5d71a4e)))) (q (q (ReplayFast.packedGroup 6 0x13142eb825f1eea416c1a7877684bf097c2d0840c8eef23c43bc88f88d4b417434b84a10fa21dec6c146758a0e0e342cf8b8a8cbf046c06884870f0e1ddc2eb8f27204510363db8674876f1e043c38e550eee103435243b38cbe0eca1d5c2031c290be60f38f0080db010c4ab83b70a162e444bc84c50c6e0eac47e82f900da24e432980ed1d9a307c3df89490e7a0af40b38353124d01b61d588fd17220edc4bc806d069e2522036c637098a01b43e08f3a87572e444bc8637098a11c428581d10f06137c02189570a3e01ec7ba89390ca60b94076866f1d461efc1c5878d07560fb42cd90a6983f194c17c83291cc61f443eb87dd0e7a1dcc3ac82bd0936062c1b94b918086255c5c888fd05f207443c184df20c622842bc80df076e1014320871d0c5e307c18380c2983f037c29280c8972307443c180df183e24e4021807b09be418c4508579073a145423a882f10560edc29289d91e8e25240969079012b13f404a8f249717133c5c8478392c6133c0218957076e34544bc878312920d3c5c589389a2b0744202907e9a0703d4181811c99173b043c54c6b9d4a0dca61fc653108530de71e9060983f03d403d83031b392e8e26c851501ea42aa1dbc3b720e62602189c64f024a19fc6ed8ec30fc61f943a387730cd60a64143831883a3010c18981d08a5b136c232852c9723120c3c38d950eda1f046cf4b8d8ee629fe2d0849a933f17442014313933e127c53f88c90c721de446085d720e6234419886970fa21dec189835311791de622885d707e6142c3bc8e6294ff40fc53f4b8b8ca60b9482c4b198ee63c1a53fc99f093e23142cf82f1214d267e24f88c28ef31f6c3bc84108e9f135470b43eb89b60ec423283ea8e430e1c703469f9c961a5a24fc143093e1d3c390869e8ee31dbc7258f0c8e43144426d905b0a5e254c226850b0bae0fcc20887710ef60c4c1a9891c875f05ac1d78720881f0e2c207469f8d3e1d3e17a849f0e9e1a144cf86390d31267e20287bb08ea423c4a7850b0c72175c2cf849b0f821dbc4cf47bb8a221e623a7c2f509a61d3a3ccc4d51d0a27da3a7ce9d12b51a7e26d85111d910fa623283b109b60fa484e469992aa41b44a7430f83860c3a344c7730ed619d479083ca893f050c24f46778b3e429a2d3c609085d127e28584d30a2224fc17a86391d362b8c3e887d7093e41ac3b983f30b4e19d2330c0d50f09172e0f48c848b4f254c82d859f129d15f632982e50cdd125e2b585aa887318dc34c43b78086255a189c45101661d32166c5391c5d07460218957020b04ec0a190528193135c71b8dc9073640cc71686411e8e154c315839d019204ac6cd80f981f215f2064c39d09ae145423a84fd0122430420140c3983e31c4680828f185101d63a78e988087041461b8f6306ee3d8c1bc80430a2201d465280dd01b203440968405216a0b347b186e109ba14bc290851f0672030c08684b301920284189807307ae39340e8815121710c4e32184050b6611a404087bb0772074453f84bd062637ac29c853d0cc10c4e53f820f20761a7c18e83230c1213f421c8c6a83a3439c8138b1904f612f427a8324818701d420290b500860ce42888ca501ba0b3426e852f1ec61b84290813b023e12d40798175019202842e580c1018616cc234879914ea1fec72640c381ba42047928a711a41010e2028075216a190c2888ca501ba0b3426e852f1ec61b84290837900860ce4086807b00e212cc61c84691c9a1004050808f0126178c06181d1037e3a520e8c4050bc6034409681cb1ba635dc29c853d0bf23ddc19286770bae34cc16f9023126d030e0bd83b70b26112a021c4dd023e03cc85a8511194a03742978f630dc2148409d83390186010c33885a90b4e05ec0e481511ba602842fb8f2481870ce408f80f3097212d4652812d187211a420084fd0d12030c6fc844a818717e46f48593039d01d628884dd0a5e3d8c37080750186034406f849703a20f94321831294cb16540bc41d18a22125c06180dd01be01d47b186e109ba1484202811f210203cc0e88a711dc202846e08a6494e314fc2a385ac94cb10147b180750a42144426e86e10186125c08f80df210207446938f2283a303cc25a80dd01be348433881d11dc1125e7b183790a3e3d8c37080c301be034403a82cd14e2037426e8e1b14ca02843dd8521021a16cc06c84969633439c330853921d1125e2598643092e05446f580230a7214f402b8661097a29fe5c88ba105322e2a532c5b31b822992538cf630dc201d406180df01ba16cc1668e1b01a2137408f80f3019202842e58a6586f2147c3dd8643092d172e0a88deb0a7e3b8224bca711a2a35341448c8a8193190c20285e31b823a52061c51109ba3d8c29084050236045c84180ef01e6030c03b8e5b09f63c042fb90911b3615040a8854f0bba0de410740c380ea137408d80f320f6045a03ac2cd0a2213747b186e10a4201d4061810d00f601c425980c9014209a461c8e4c819310146f280dd092e0322259c5470aa219848434497880a178c32185d717262e8c14c8b8c819310142f186431e0234ac6e98e9481870b3403a80dd080a379428884dd1ec61b84290813b023e03cc064905b092e16a425980a104d2030c1b385cb0bee3b822e5c1531f6115262a8854d071240c2259cdd30c8610142f18e94892f) (q (ReplayFast.packedGroup 6 0x18ec7a147999b261a6a3cbc501090510c633e85d908611de61788e748eef02a4484476d9a4a34dc0f98cc28ecf3f9c1c947538ebe1eb23a8c6370cd51cf61fc84611e7d121e7aa84868e1312d40798e6c8de3140c86b46ef81be045a34fc4ad1e5519ee2d08eb687e30fc46c74661825a1e5a32fc2e505f6272232ac04314f119463278ebc807f00fc6e0464d898a18ec73e45ef808627922f4c64f1dba413a2eac1892005169e84c8dc88aeb097c3e08e4b212d15ce0768ea88a6f15d42b9848e8a2718e47a1443388aa0eb4059843289d7194c32a44e38a86177a251c7e509271dcc33544358a1219f41968784886717bc21a4105866a0412218c32f0d3510be284866080db18dc0364419899e41621fbc6370af90e862f3879883b3088c0ec439f883a3cd21ccc6371cc50e4629f8022871f1a7c3cf431b81a23e4a082c5d90d2d035e12c88bc816304b472940958a12299a044c10501ae025409d8147011202c426284cf20ea25b44b18399114102260a3808901ae2602082c10501af02241b480d70a1e0c6c1b4838f1d9e1a74058814311a10e3e3728fc481af022404a83690a22035c18dc4dd1d9104f62678e9c81af050c46340b185e23a72057c35904dd022605783310c720da437483bb015e02240a181470a4a025409d847512da144c8299077114242bc4ec839f12923d1c20c40af81120bc404a851f0162137406b831b027a3b3c287865f0a5e133c2cf844d08c602bc32980ed13b2251c1fb89448637137419882f107423b3c287852f089a118c09680af0ca60e3c2678e710f961d641b987790a120c6c7cc438f825a41bc4b040af866218e41788937126a201c4018931098a14242cf83ad1dd6126c1c8838f0f7e1f043e3877b1b2a392c3b68a670eee1a5c8508eb101a610c421785d50cf6011c05785e90ddd0fde1d684710ca90e86288812d12d641bc499431b81a2396a06bc0b109ba022431c82f10bca143422680d706363b3c231865f099e167c06f849b09261efc1d6873d128a1bc449a431b812a04f649989d91285035e28680c981be3292058c089066218e417880b10c860da41848d228163050c04a88c70bca113428684d505e2050c28f8ecf08c622fc46288c90ca603b4267859f075a074432a87d709d6138c8504089866218e41788147012a147c09d80c907420d3c83a8949105220b423884c50a12049433e8ae31d361e1425186510c9a1f443ed87d701ae034c38487450ea21e243b9813d063602242e0848309361574377853701620fda07cce35014603e21ddc6431ab10e8604a80c9086619742928475020a03d426c84bd1d2e037c450876707760c0c08c83a11d2510ce0a3896c81930d3c2d380c90a1e3b3c198863905e229bc26e852f089a118c53b82590f6e427c3a987550eae1dec72587730eee126c2cf860312be02cc2194a778c720bc41ac891b124a27bc48f4a6f869e169c0648ecf0c720bc40a188cb118a23044f7c50921b9169e064850f1d9e19742f284d5089a118c2d380f51b520eee85780df11420b341dd81188b4f0cc431c82f10286231446481d1075a1d5c3be87d706e61ddc2d3869681930cc431c82f102860254064834f14de27bc53f8f7512861edc3aa87571c961dcc731825f0a1229da53fc3310c720bc43db87570ee6126c2cf895c93df0cc417889ef13a2142475387b694df02541ac8920941716842cf8a6e8193050c292809501922e8c46347b784b20dca064c0c9118d1e6628784631416192220cc12d09fa1064450478388c614ba07cc39d01f242623bbc4ed09ca428239cc50509963e7a344c1c30b65032606f80c88cef09745b5439b893a2c620e8c59f099e1dcc34484a11ce102560a3839a80db116c33a404383a201b402180df080a14443cc84dd01be101445085110a5e385c2bc83a5070a11d41ce84dd023203cc28885210129097e1798a7e80870e6c021825f12a90e6e178806d0a22074426e84050736419433b439b8e72074403684dd0a2214bc290807b0cee11d41ce88a101be385c4ba903507363cf404acf470c82154c6cd80948cef19dc12f877704be01b40e880431ec61b943bc85d70c720cc484f477984b20d4c49247398cee07440218405060e1de439c87819142421406f8037022d1de60218677060e074403684dd0a2214bc39c88a101be0f7408b4777926e27644a3467785e21014036851103a2137407a87772156097c33b89608eef0bc40e8806d09ba144429780f512ea3dd439cc25f11f61684853465fa0d2250212fc25f03a201b47b180430dc910363278eba84bf097c03681d109ba1444297844d0086103432f86a585be24ba32fc2d70c72141c26280f50cbd1036021806d04be14442068507098a24bc86a8653127e1a66096905c881b010c036825f0c721444283847d08e2175c34c905b12a60fcc7ad834f127d097e31d82f100da074426e85110a5e113433a825f0d4a41a4498840d12811a962eb825f00da074428384c508e21374288852f089a416c35287390ca60cc442146a58bae04b483789350662429c352860f213d1036096906e84bf18ec03681d101ea131426e85110a5e11342eb825f05ae046c068902309da3bda12fc1d100da1374288852f089a19d42eb80f5098a097c206834f11ea0c0c08d894101a22f42206c1d100da1374288852f089a) (ReplayFast.packedGroup 6 0x10c56444a38c9e128c6f8497392e619a43328d4c92e735643338d4e92d706540c68c3c8f6330a43d890f492c30a8c6324955851a31e249bc937050e0a74633493798e20a446804911819a35cc19b827c8ea700942ad83c909020e543a985a48d47044c35148fb804e3ffc465ce0f1ae11a8e01981c113a912863bd8e551b06128435146cb8d962554189813d067a25f209ec8cb027a14444bc48cb919625e409ec97b09963c8c09e86cb12aa190c31c8d59066a24441ed88fb05e63a72465c3130d96255419b897b027a3ab446582f51e4634dc865413d8d9625546bf89370d7225ec4b989790dc225f44b5896105be04f23c1c50f0f0525ce6c9897b099635fc49b86530d7225cc3df8e749b2725ec6bf82df126d25ce72a8d7f126e1ae44b98e8312f925ce18986cb067a25524b5c6cb12aa1b844be867912f635fc49b86530d72144482d8ecf12e625ac6adc50b1ab535fe3658955066e0c4a4a3ce450b75238e1758e70904f1f8c3a387dc904b364c7df4313904a1b2c4aa897b06261aec6bf431392f6209c4718825128e0c4c723897d1be224963f18e4b10510c4e4bd831311960bd426989251c8f1b2c1a1895486271b2c4aa83131aff0d0c4be431392f20cb4021896b1d9e25842678312904f2094365834112a920967238f2b11c61b2c4aa8827104a39741a4897912fa1afc6bf4f2b926e3cac4a34e47928e391c47189371e5727644bd4e47926e232c07582dd128e09cc723897d0cae0aec3a087e51d723c8e35d897a9c8f1b2c1a4895480df09cc0378eb89aff251c3658955104e209472e834112f20d2449b897d1d721f8c2828e4b1d3625ea3eec67d065e42b2353c6791cc112662f883f309321a9a365c0890d96251c4bc87dd12fa1414194897b0c9e18e472346cb8fba25f4044897920ea0d3436547dd8fba238c044835b1e463caa044c08911c61f76150897a811302246bf8960811314443ee853112f61b6c1b480891e561b926bfc97b0db61f7449b865305ca39c43df8e551afe25f40448f2b86aa251a6bfc6db1d05249674e897c8fbb25ec1ad834d12fa251c327904f0d8e1f943b987dd1196134c3bc47dd86b60da479340899afe24dc4bd82e506523cac4b58b190fba1d641b9825901123cc44924f2b926e25ec17283291e563cdc1b94f2b8eae1dcc7954f3784b224946bf897b01123cc61ae88e29e5724dc4bd865305ca3c8c7388ecf12c135fe791836912fa35fc4658f278dca3d8a6bfc93712f63a0c3f2874101d635fa791c93712f20b644bd8f218ca6363a03ac67d00e93c6633e8273065a01d2774c4dd1dd11b2e49b86cb1d061f943b9897b099618e42be4c3786620b641b9470d986e3ae2189c67f06261c342d0859f126e25847ba88fa9b3303cc0398d989e27355464281f1199d3b4633c86aa9b3b113c7df8d9d0f3938a60f0833903c537ce6f9879a9bf71acc12685fc9bcf08fc2c88de682f33ecc2d9405d895e0b1c6fd817900ba12f2641d04518db224436888b287bf0f7c7684923885a248a612c6cf0e710a86368808885170a2c1508e2905460a24612428b9e260a2c641829318cd0a2e14582a518d93c4e6048c0d051a303a714c2a118420a4461842a1854e0a841478d108b1b1b3c35d8980858b0b140e38307038e0b142c683471c523f0a786c11507ce020a783c3e10b653a3e0148e8f00d13bde0438e1f016e1bfc3944eeb82d6000c0eb4edd8d8229ba768c56f0b6139de73b86a69d8301445284ebd82363d1408b43a5a15e22842bc80df0a2a136408b83a50bc91f3e292865d0f9d3aee22890709d6f0afc13b4c6f9176050c46a4c27a0a6230a608ceb7184e30441458c6e984f0a841448c269d6f3214619828f1a253ac65ee83c91a7d3aa600e800f01553a9e01787110ebe05642ed839287ff0ffc2254d6b8c1e18646b54e9599e60a2c67045758d9a15d2749c32d14f1171e2d685dd07da171c2e284b709f939b63678e6c90a721f443588b313b2214a747d01902b119ce26586728e3b1c746f5857107d915d631c85749cfb02640f24e6d8c721ce2735c7db0f462e021c8c151072237aa71ec03502c138e604c81dc81c3136407090a89c6718bc13c4e2f8aba053470bc393025f1d7c38d40cf811e01f40118ed1025e033a684c5cf03c531e663c8c6d1a220a546844c7998f2320c1418d2298f30a041448c789c0f149c09388029c071b847e24e0186023a5a27dc4fb02521c226f6c443088e0ee40604dc9809608640b54c0b98160a4c63c42bd8cae0af26cfc5cf03bd367628d85031e6d30b632982e90ae517fe34286b6859b15b416685b082e70b0c0b9424787920e4a0d2c31d0bfd05ce12381a502e530a66148c2d0546302a6c8c5d103c1363e2658f8689271414265864f0d9a3bc43ef8d690fca185c2494d779cf60c5a6b2c5050da610c269bcfcb06111d36228874c96331b5458c4d3389823eba3cbc4c10f2d121626184849a5f137c83347078ba21c1a690c2cb047a0c747008e0303c934562678f40983f1aec7b64bd1898639aa5d1c4c51e252e462678f3896d714747a74b198a1640f253fc1af04dd29e628284c10f0929de34a82990d3529be33c869a94cf0fe4864467180f6137c338811c93cb3a6c58248298a0a3a6a401c4771ee51f2e22f894e8f8f354c66681ed19e51ede2828e388f5b))) (q (q (ReplayFast.packedGroup 6 0x1cc7678465010a017c04d8b2b165a2cc459f85d707e611c46528b091eb628ec078835b20f1026e29484dd1ec63ba428886e1003601cc7678465010a100435c86430136010c057907901e2286c1af84c50a16194c16f8ae3194a28a2057c6b90a4a03d432e8f75023209bc6d083d706ba12f407785a11741026e26e80730a523d8c77485110dc2006c7678465010a1ae459384c50a12026c5748f75015d026e32982df15c63294582408588021ae406880df010a256404d8b270b42131404a8a6b1b2a3dd43e08f4315d1026e02188dd0d96175c1aa90230cfa24fa042c0df0c861004128844d0d72021412d8958810b149409380f106ba369c35886af04de01ec08f81c31742021404d425b81be03441af84c504b63ed43c385d70c4d096e2628509012a121c6ca86530f822ba479d8f7514d501ce26e8f630dc21004774844d0d721444294807308d2096c18c86ad0e92167c1e084cf01a2037c1af86750a1202542438e490ca61f5c574834f13c90f0626e85111ec61ae43708ee9089a1ab429487490b3e100400d87210c860d7c23884c50cea28dc284851f17161ddc1e0806317a21f5c65289e487832f7c08b81191d5e340c1e082d701ce13ac57447778b66070c0e281168e932c840218a348e43149402f46ad88022cac59285d71432419459840739ec61b8403989588d4b046408d81c1086d100631990af1a8901ce7b186e100361494039840106b218b6054826c886f02a413844018c721ae421b892e87a303c40a04073898a133c02f8b2280373d8c37086b9003601cc31683d10802096a316c0731dd23d8c37086b90a523b3c31683b387662562316c0f106b641e44ba80d112b224bc32982df0b8f3e4c36543d180e6006c7b186e10d7210041e844379e861f0472581050eed10064ac84010eee09541ac891c880318e40548909129e1a9486d810487a301cc7b186e109ba14447748469063225647b180730dc225442948f630dc201cc35c804311b90c66292812701e2050405c86b10d5e1f6405e908708f6393401180310231096e00688831126221c842806d111501ce00d8f630d720964039835506b60d7448c891b073624a2039c01b04b63d8c37086b900e6311448a407384b20c641dc835306b20ed41cd807311b50ee615088d6876b0a8446c431984b2239c494833106a60d644a5893b0cfa049413983190e8a1f4458c80a912dd0e6e33e863906620bc41398653073613a48508ae30fa2127477a439b8ca60c64743839b0e91096e12e801a81df280c536804314d501de84d890904b623ca00dc52500be352c00d405f8a223ba426e88a12066037c8578e851b8e10744cb85530c5a35044ba401b89ba190c02f801b026a39041dc401b89ba190c02f8f630a221b841da8cf3170e006c77485251cb6037406c80ef09fa01dc200811e81df33a46c280ee80bf13747b186e10036190c28883b506060ee45c38ee91cb6037406c810f00bd0d7e59380431471017e29286b30d621abc25e809109fa105c21b8403133e14ec2a1854f0a96008c13d805f00b6368c127835e877304b4094813504ee0f421dac0210aa2326413d83b519d20ee409a83d19d2a30721dcc389070e2e1c356810f02710ed61da836b19e50ed644a82df10c50ece46e839180862542183c2f105b224ea04dc4fd013603120b7c6390c7a293a039c2a1127e2764497401b80e63d8c37084dd0a223ba42928eaf01ba006c183811f026a1abc03b40ef8502338203bc4b5100603bc27e854102a205542a784170bba083c780401b89ba3d8c37080731d5e036406e801b02a2370403b871d01421c8203bcf630dc213740398eaf01ba006c6e080df0c86036477480a1072202a423483b916fa2cda00dcf630036137403986e11d5e037c06c8ee90c8601dc2d986b90a2214a4292813506b6352c67c8cf318c22f2c2da819911fe010c14485a319c2105c0b74077970e2dfc1518b58803713747b186e100e63abc06f864301ba14447748ecf026a2df464c865d01ea149459b83b31f660f441da80770036028404885e30afe399a03bcee1015615040aa85c7041d01ce5a880d11cb613745a880d11dd21f3c1ee8e370c8601dc03983d71ec61b8427b812b025a04a41c88b37060e09dc0688d1718a60a3c6054b378a4a31da505cb31071a2c923e6c0f30f99168e50588ff0b462cda3e7c03101022d4406884dd1d7a3d8c3708c65060e190c3e78b7d9a962e1a5a8cf630dc213746c18c650c86364c0188d45010203cc02b8b5102262df26c9cd831ec613742928b87183a037408686b1097a015c0404d839dd20f744508d931b0536c635289589b27190c09a8d4b1839360e26e8ee907ba22841eb8f630dc2396c321810d0226360c6a28b7d8a4a1ac425e8b7d06d62dfa6c1c525170e360a5a8cb510a4a3af4040811100ae360e35884bc89c714e42714d7b8c8a3be26a5c6391b61351631c863d1661350628880ee98cb144477484dd11421f541ee841d21090d7e3848da706bd1c2607a80f106bd03be07787088803036406e811300f601c461c802308020ff42344c45854223523ecc13f0fb130a66148c3d9af635043018d42985335146a586171aa127564ea8fbd1f7632a24eacc5718fe07b4622497d9a4a32140c08ca289f7136406f8f8d1142394c28a811702363e9401b84fa92f3) (ReplayFast.packedGroup 6 0xd2455c8fc515663d7425f84dd13622adc36182eb07e1249619d83451236269c506848706820d141a489a5142224946f88aab05be25d2508c9a515ba2aa42828ad51d72283e7228f70941b269c2438341068a0d245538adb15b22b4c503c4c514070b7c4d7c6bb1d39269e1a08345069227bc4d289a7135e26f44dd89251d71269e1a2834912560d041a289a7123127be1a0834506922a9c56d8ad9137203ac35d8a2e93cb18f469949ad9c963a624d3c6bf0e85269636786bf15b9267e35d83f092eb3c8456e490b86ee3d8a452ca271bd51d0e32b87431d71224e17182e51355222e1d684550bd63e047f2488789fa105c78047438e86220e07582731cbd18ee31d865305be2e8a432cd150fc9128611d826c88a311442eb86791dba17ac25087d08f6b242c3da8ecf0f0a006c288905b122a243448b884f121d218e6cc8a508f6b242c3da88ba8f9f131431b8c3e8f6b1f3c26d85110a5e113482d8ecf12121e1448685d7121e142c43189170cf217ac25087b50fa2415c1b68edc90c72424637850b0bae1e141ad8915120a0bec2698653066218e4421484b9c1e3faa3e7c90b10960d24767878506821f3c54a8a85134a2a5c075833b145e2a323e7c84b0a22416c285834106921e142eb87cf153a2a2454c86790cae2eda3e7c50b06820d243c287cf135a2a2c269833b0ca60bac5718a928f9f142c1a087850c9e213c4d387cf0676134c5718a8e909f193c33c8d5a909b142c5db484b89b63b3c3c2884b141a14447ae850b20b6284c2eb86e1141e28542058f050cf228443f186371ab9212e767890d0a521e143f5c04312291f3e54382eb134d1e1e2878eac8f0b1b3448a477f868624123bdcfa115cd1dde1f2846e848f00a4123477197a62efc1118ba88eab25ac5dd4749992e2fcc10f8ca88e6711ec23a84f71f151c86124900c806700cc07246ad8a2214ca355cfc50551025e09f80971bda031a167c41d059d1a9611a90008d3312f41648a648ceb1364247462d9bbe1ebc37c8fff0b4a0bac03545db879200a42ed8e2e805b00b4702411180a6044403e462787ba139c03f45af835e39ba29ac035178d13b62d287eb00d513ae19390ac89cf42141d143958ad20e54272cf6502b112e6018807e896f1b6c021449981ee12f2229c6c50996114c24c88a50ef61dfc3ce87e70a56139c76144998996193c27684e50fbd121e28a846781be3d6221bc3290cfa194c172810d0f85103672690788803369c2938017003a12cc1ab80c487e318dc20640cf80a200c4067435f9fbe17c43ce877b1caa3c0c824431b9f8a190c69d43199ec6006c37243138a06113c24c43079e4a047a176c5f10cfe1aaa144c43d0bf9097e35e8900848f1574123425b8b0a16fc1108eea84a3377c3918dbb0a6a1e6a087c4b7095612e4258858f038a0f642d740f39aae333c1108ca2815f142431b8e8880f7260c35f897e80e703cc78b405f8c760bd478e401b821a01c4039801b04a23d8c37086b90a223ba426e8331021e017c057825b06ba0d6c13780ef01be2cfc03d8373213e1d547258e630bae2c5203dc0f105ae0b6408f886d00f60c64234425b80e2043c47340af86aa239a02fc10f021a01c47b186b90a223ba4292846700be42bc057812d06aa02a409c8a41149e284c06884c30a1240bc08240af8a4a137402f90af1dd2119c0878073021a01c400d8f630dc2144412d80af0a12293c1ae8ad4815f0cc435c80af06ba29045278a33098619f43c280d10d4a04e407a81230e6601d2057c6b904de285c55b8ac315aa03bc33e84c3015d096e00d8f630dc20844316410f80e60434038801b1ec61b8426e8ee90a4a043c12d846700be42bc19886b91296259418981250cfa130c2848f190f0a24ec06880f50d49096e19882511ec61ae44b7825b0bae23fc176909e84b70cc435c894b12de2c6409285d70a161f6c03a909f0f120b5c18382851d2e35fc7ba848512c9043e0398331021a01c400d8511021e329406f864321e2354c2eb896e821f006c7b186e1021d0436319809ba15e352a038c525078201c4093805f215e05bc04d405f80be190a04dc0710252049c774809b08ce0f04039801b1ec61b8426e80a9014e04d41388f3d0eee0d7c2cf825a80e33d8c35784dd1ec63ba428886e10036026c09c80730782119c087862d086e0d74292880301be190c13183591c3605bc17884210146105c08684fd00e22e245cb81b705122d92087c0a906a609b2038cd35023e01c472685d91095043606e810f021a0fc4792409b8782026c7b186b90a22149418d825f00be0d54522834f143e194c34c425f8636149402f825e86370bc4039425f84be0f0404d801b1ec61b8435c84dd145a2c441ae835b04de2b8407786530635097e1e0809b00e63d8c35c85111dd2137412f846908020d6c18c839b10c9100631c8a4513de28f212fc6390782026c7b186b90802291426285091ee22b8c3eb86530ee6287c12f8f75140d100603983310136006c1288f630dc21ae4078835b20f20dcc1cd80d10eaa2bcc1f9cd9501290f06150807286bf213c4268efa8137149402f809a84b70cc46a640ef81e2390c0e08118815f03443c2409b80e6022431b85d7003601cc2028643066243c46a940858a0e175c74586370ee21f02039c01b1dd23d8c37086b909ba144429485250802)) (q (ReplayFast.packedGroup 6 0x8681b802080e31fe429380f100e211c41f884dd0c010fc623887f900e20cec078835f0a4e20d444888b50d8e0d3443584b305ca12fc26c83f1115511c63fc835500e31fe41af8835011221f4038885e88ab1df43f2888a86bf1fe41af80890676203a229c65301d61e321fbc089101d0d7e3fc808906be21cc22a80890ff20d7c439852f106a132c411838501e222846d38879015a140423888751fbe114c3d088810ee60d6c1fb886088e31fe426f89a710c90d7e297883510460d5423885f1112e193c282903309ae22141af835110b518061a684b28be311c41c288a10e1111c61aa85290dce180440a85510a7e18fc09e85050a5e20d431b85f1069a0d4423888588c030d5441d45f1904615342a382110be218046b747018c6e226a297c6cf106913fe2848471866226ca22ac149107d0f2e0ce8197175d0f0e3428525071211dc0968f66804304b428880211f1502260448834878318dc45543ad8c9e132c33f86c50fbd0bb61a4834108a9022604482ed075a2ef2044c5f701110eb61c288a105da022441183c10bee0eb441d43c1870a22841e0834302760c4442984570d961b341e543ad8c9e19fc0928385071220bc09e84cb0a021b1423887011b3a37c4226881f0fc6145c2148e4b0c6e1f12176c7f90112208c1d6852f06920d040938527062211dc2a484ff0a2a145c492867d05da22d4367873885db193c35d82ed0fc61f943f48e4b0ee61e8c1e1886b0626219a1e1c3c3137243444208db311551ce643888b5109222a4457865305d6113c31b87389013332c65881f518991c166628cab03ea311a297c089024e149c18884770a2212de1a48548880302a42ef43ad8e0a022640a83ad106a100425b86db105e136c28889bb1d9e14bc404881f089a194c1729037010a02224ddc9a70ff112de25b8ec5105d219600e80170a4e03c46d389ef0965132626483988803205420087088fe7135c7c7470982921fca200c3ad102a007400b84df1376049c078814113de1002264c7d31d150eb61d684c888ab03c425943ad8a420c4423b85110e120eb40938548875b20d43fc88150e12206c0a188230fe6167c22a83ad0db6146c1c284dd114220ec044904f0c9e11c44324709902a144400e80170e12381c4de89ef86ba03124decda7095e1abc7ae470980361fcc0a187f88993206c41787091046320c26490d10f3e392c41488348e13207c41789bd003a005c0628815062205244dd87f3024e1c240a049bd902a20bc4de835d137526f6188854d0a2e15443458e071377051c3fc49b99d36229a4dbc637111926d62778fb7207110ce09284328497092c06247db8982365a148c7db1a2e0a1c1488c0a935b26b43f1470581e21c124b0cc79136a258449b49b598f20a6449b4705803a005c38249b38c7a393a4d8c54d0aa21a2c2888e06934f03f400e801706ae03146d3499181d63d3475c4975870a0e24471c5170851220e34288038a421444096880286c704b41b1485f89ba03c4200449189b2124242ec5270266200a3edcd171fd23b923c4c1bf1c791c166d383450189139e2e48fec88171074273404186820d140208918879714147358f7080830cec1a2891b06920d1402086d3081622f424383cb06822842205c33b068a246c1a283490e8624aa020c04106760d041a28349154e2ad456d86bd0816142456984870e8626e2205c349068a010456d86bd06822a9c32b8eef0fc6392c19d8ab50862240c054885f15910f2e02083490d9a0cec1a0834507962a9c55a8adb13de3a0c24387e315a618e472585091d310f2e19d834512360d241a2867d125618e424941658412341a020c04110ba0f2c4ba8341068a0d243828fc50d720ddc1bc87db02ca26f45558acd09a6194c1758f8282cb3f1435c85e508ca1e240b28aa108162a8a3edc5e509b6149c0788f2907ae0f7457e8dfc8f1326cc20589b482cb3bc43f287410ee603ac26982eb1afa3ad433d82bd0c66166c0b2903907ba073c476470592ea19f4020885d07960d041a283490d9a1c145558ad7159a194c26285090c6e175c5b9869501a21f6c3eb87890ee6120c745867b0cd635f41c582d714b2166c33889bc8e0b0f2c020885d068a3bc43f18d950e0a0254427c0d11ef91c163668ac70a22213c82d8ace808321741e5804112ea0d141a48ac515821b0c382485f865a16ea42ec041068a3b3c48f43cb80820d141e58ecf15850f2e4ba834506922b7442e8ad50d7a0f2a42ec50906920d1456e8acb0d7a25d433f804106820d142eb851115862aa482d8657176e2b423b5c6cd00d901061a2834912561af40208341068a1dac5548ef10c9e39ec1e7476b92ea3ae44ba80410ca3142450743cf8986167c3a84041808225d41a0834506922a9442f885d15ae1af41e78e5d136d0f3e32b8eb90fca1dcc4718ad480830d141a4892b12ea19fc7e2837906ee1ae41a0834500820f2e1a083451552195c75c87e50e820f2c24389ba87970d141a08883155101067e286b90bca113426a83bd1de2133c327859f0fca19443b9876b0cd618cc81c874f071601041e583cf075a018c794891905d20bac4c889b508c627ea4bac33b06820d141a48a9f1572195c4ba86b9156e3bbc3f28773134e2ab416f8e70934f3b3c55785d70a1635a431b8ab30bca102c2328ab092eb0cec1a08345153e) (ReplayFast.packedGroup 6 0x222e4ea8fbd03f642323fec09303c51fee0498e288e6f08646494291807200ec14846d98db230546608293196d1b6636c8c17050a32e236cc29f050e304a2d8c58f0b6119360cd8c748b2b097c47544fb8b2a4012132cedf08d1097e1328269115613ec19b833d0c9a3fd405880a911da23bc12f89010d9623dc47e90510982117472b8fbe8c9b13ec19e833706f2099413488ff1f8a23b4477825f12021b2c39b851a89f722ac1bc826504d223b447884fb1f8a1b2c445834304be24043288fda89f709a447888ab11a61ff43fd826506ea3fd447e84fb0d96227447788ff0db2193244ec26506ea09a43fe87fb09f61b2c260850111e20d0c12f890111fe19fc32787df0152227227dce9709f522be7e28f6301c922ae1bc88ab1ec60d241a0833b04d222ba455c34906820cec13488ab115f097c478890111de1d0c45c48ab80820d2419d826904be23c448088fd1fb61fa43d180a9090e22745c086ca9153010c47f48a38bae23da44ec45d11ed226e080830a89f313e435a844a912f225c0ca819b18b5225e672819118e5224e3728532911723c447788ff13b2234a310ced11d561882440c4630a1e14ca3d5c5090cf21b0417d864f0c6e3b2c74542e18f5636dc170427b84f6224c54442f79982330c3318cbc85c30bdc17089ca8e9f40e45d9874e90fb309c43e81490286239243ec957028a2372412c24500a210f43d7c09901891eae3d589951b6e26723d5c7ab14b60bac53647ab85c636dc5304799887a11a22cbc0670b2e400a3adc55f033235c2276c6d309d91d4e4f8857513351cbe2c18df28ab71ec4694885289eb2f6c5ee868d17b113b622e88250b7512c674f8f4a892b1e6429542dd85ba0ac223cc6e11d590fb60058080864b1d6c65142b184e63402151c2411c7109ee17d8893134106362e18ef882db10f46fd41638b2609240bd411f842e3ff2083c5d504360624397406b96e213dc27a847908f6041c192827b057e01ac5b482a316aa370c5bc811f0f1218645bb411f85462d5401d8b6f08ea11ec08e80e5052e2d3a08ec4b5094e047a083c47908f609f45b68b7105462d5423a8106821706f40b04107851a3eb45bd406b85462d5410382a316aa01ac6f1887d169a0a8c5aa806b1f6e2d3c012817d034606dc0dd8b6716de2ddc0248583020e2dd41e484950de6377c0b682af0562058c5b6410785461ecc5aa406b90fa0a8c5aa8b7b020e04740be81a3036e06ec5b38b6f16ee156c333810b16ee160c5a6804916ea00a41e485a50f561ebc6ef86f702da0b74035411d854600fc5aa410785462d540838b6f036e04746e58b76823b2d3c1518b55020e2dbc0db8dbf16ea120443e84b5094e046425884a710fa166c1f68b4d16ea0f2423a810313cd041e43e8b4d169e00941518b5508ea12d425382d7020e04740c6817d034606ec5b38b770092160c2ad86670ea62dd41d383bd09d9063643e8b4d020e0a8c5aa84751b7e2dd42408999031a06845b38b77046240a243ec2a316aa3f24151820716a921ce27b8f2c8bab086c2ea42a390e60a8c5b84033822600ca414c3c9105121ce5bd84750c8521c631e8639153521ae2e185fa90cf0f9483d4865808e01a2430c86116c207cc5aa486183f607bc5bc485f894e43ba21fcffb0e3e1bfc05b40978886025c21f485d8a7214ec2fc485b802e0074060485992ba11744b1443f8a4612c421f84fc90931b044c147b18f6221247f88c0d053a30c2429c853126e31e2429c95512c121263d88ff1052a0a6460748478b0a23ea191c3231a1d0fc60d683f0908309644934801902a096440044bb8bae2432125c08f087a0164125405d8976017241fc2231ded0e6e368839a907708744914829805238ba411c5691d4d124e33c84928cef142433b43f7805e0fda1cac02f0729200e36788288fff0b7c79047e18d921f8230ec61d1ad51f6e28187da896715a425941cb83da072a3e2c3770d551ede2e18e648acb071c786402d8aca00b23d6c1b3203d18ae3158e0a834b090c0d2477d94ea00823bcc2071a0d08361068fc68e73027c6c846c791460082353c64f20a919de2628ea28c831b5433b460189a63c7a2f8c6d10ef1152635d8d688a5f1b44850451b898a1eb225fc6bf0f6d12de2848f70896700bc1cb4495820e01aa1fbc569108e05621f8c0550d490efe1b0804106cd0d7e2b18d7083970854043900e83933f0446640798392072c03c85aa827b158c7f5408995022402038c6d50d4d00861af807100422ef404483f7004220d4411882f103e1b3c26590d10f3a3954778833d1075022641a83f7016200841e1851701523294068882f0ffe20ec09e83350cf23f42010c3f710061a1401080891ec5008601083f686bf205403882a1106902262fb86e280e320d40388089077e20fc269835f10fa1fe4093851107e221cc17d849506b640dc43086d110f2194c73c8f90892b02241df87f906be26c443e447788ee15221f8c7f901120d7c1df887d0a22049c2938477096d0efe3fc833b07e20d7c3fc883500e221042698823112231b417d84b310d6194c1df8495115603547c84495870a145424a885d0c661a142be8d7711690efe420886b01d6194c44882fb18da134c28d83850aa214fc06886411f2622ac3f983090c7222743bc8b8f077d12ce1a687f888e318dc7a843f180e2))))) (q (q (q (ReplayFast.packedGroup 6 0xd241ad86831cfa333c042807380e633d2042c99f064a1b2c48c891b123901ce0f3826f040e082c0be8c851aaa04f4301870f1a9e377c3918a7f06c901360b1806d009a0d5c0428d470172013407d895700e6210467a826f1eea0724493897f05f6260432787e0817325b422d8858809b01cc07d80851a8e255c1b080bf1e5e08442158127009a116c4b6408581f601cc23783bd010a02f405f8f2f06ae08442158127009b30045cc8b9d028225fc0738f9b119a134c4a489811272413c3f287730e82129402680b8817b02fc7978357160e2bac4f08743166902e607582eb1d6a19ec15e859d075d021603980fb024e0d8407e8141146a249a039c07301f602141ad8d470392255c50d897e810b01cc1ae80fb06b6249c07780850f1e04c4594408581f60d74039892706b611bc22680ef01721e3c09880bd010904c66ab892705c2210467a897f0cbe34940e181ab1a9e03cc3018dab1aa90216447889115d62ccc4f0865305d6134c50b850b1086021431985a7165d03be23783b1024e30040a084f905a2328c10c821f19ea1e94667407381f601cc078813112da0d6c0778d4708b620bc415840d10b103be078813106b601cc0938e531e5e0d7407d8b9b089a11bc3c784df1dae192c32d817b01de26a456440ef9946355c79780f30436055473e8cf50a9a09bc72680ee93532afc56c8aa715a60b9404240fb81f6058e2358d470cda25b207dc9a906820d2407d8d470392260451c894881f70d240938341130201042f68d57087a30040a080fb02c6328c10f8219199e33d471f81ff06ea287c12f4a398e8624e24d4c96d12fe121c4d486ca946b1e3c6ab85ed130117be2f789ea861b237448e80b312a50b86170830d1a491dee5a1804316950e461c8877a93c73f1479a8d3f1ec628d44f146558caa23fa51bc17912fd28d60a18a3287230e444ac49e391c21b2c1c688de93bf277c02189e29467233c02188c6945b237c2cf88e694370bec2ddc3091a4912c64fe8b4b16361d0c57f43258426085410b832482f3010c4b6406d80da12c40bc806d0b763d8c50d804312fd286e1a18b131682276457a45bb82f201b47b1896d00862d2c58d85bb0bae1f446aa8e5521e23a0c1be830115fd26a62eb86371aaa26a46ac417980da05e4258cf63143635542588a5282f301b47b18178945318f46ac436584b6328a0bcc96d008635e2036c17900da28a41b288e4945301b40bc83650b4725b40218f9686cb3f1476f8f5d095a289c6aa85e321ee39642d183db0aee0d922d1c5e321ee0f6c2d14a0b8c6e4292036c87d1f8a282c5148edf11c2239c365806d11bd28a60a189bd937a233a505c87d11533f145058edf1e6a22a2505c9511f8a3b7c79a8d3f0086282a508cdb508d2351a454c77b1a7d16d62858a6e82f328440bc8fc51dbe3cd469f85b513523564365863712de0e344b245b59dbe355425d8d5519ea18643048d4f1aae162c2d5857110ba090c1074179942228a40bc90f11aa90d966a780830b6a22ac45441798a223acc25784ad1dbe14cc25d85d702f2098c1b2417997362e7c0bc85a38b46353a514ca11144e35545148cf50bc63f141ed8edf1e6a43dc0418d4f17ba16d42d18eb1033e010c5394a298bc63f141ed90bf04be3b7c87b80831155289e7e28edf09760f6c51380830b6633d45ee8d4f033e228a25dc5d90975289e12f8fc507b63b7c50cc0830b66081c4554a1190fa28644c08fcd21e20df4508833f12723ae43f18e4b0b7625b2508c2d7119a0d9c17f8a108e0f1c1c6f74a199432355250fcd25190a25f40ca83f117b9286e2eb8a469433175c4b64a178bae2ca23bdd013146d0fee1fd8e288ceb13643d9877b0ce9285663f82831a1928464c0894912fe23f426985a11bb51ef63f287410f79283e33c867d163d28361bb837919c51d3673b874c940b096446b43259aae0c9460049fb8cce33b24f7cfb30b55246e3688637098a194c17289d50992096448d49d585ca28142be47e184b23afc3f042ed8a4e0bb2205c03d0815132628484c888a3142c228499f93622562037c67f00dd1126221844885c30da417043998a120e62399c4f30e6512d6262899e80bb12d402e475b804e1d6a0b9c05902e50b3e01e82ce8fb308ec74840858d9a02123e7c0a10bc5132636884c88a4714243e744518d821142263c5230fb1114e2698452879f1b341e743998da20e62217c4c7085d017e06a805e937b0a8445b49238f6626d21e9c3870712248a16acfc50d9505c61e9808081ff03fc0b882d493770a1403a49b984a624aa4d9c4630c9126c612c8928934f105c20f84fc934323b4107499d85b227224ccc19518ad265612c891892c304c405e802292ab175c34d49379c8a3f6a426c64f0bae19e435e884c8cb319642f585ed159d249668f81f718e11256282867d065a1252491c44b004123ee0418bd48e77049433f832d00dd1a6e33c865701da39443f187e51c961d0434a869b14ee1cea3a7c5411f721d3a29bc4d51d3e14dc3a744e589ca12ca476c03b02c122d60ab8151051522ae5ee8c850332353a44ecc1b19d20a4c66f46738ca619ca382c705115607bc44e48ab98f61c140f58c58913b33140f48cea8b9732d444e85cb19e9227673481eb18c5110e1c3838908860082445c9d5111622740f581f91895227662e81f31881) (q (ReplayFast.packedGroup 6 0xa9c6ac834b1c25039e0c880270e2a1bdc432860f18021e3c6ab40bd990a33d42b580bd03ce039a05ec2cf1a7e15a4294846f077a11340c880270ba63fac1ca83f70e1e1c542808b811bbe1c8c37b879f10ca1dbc60084110f1e0fd46ab811f0baa333c651823f204d00260268009017a3bb40188d5517362e7c642817502fa0b246a78197030a349465181111db60154089811514ca0b0460842c98a5232141648d4702fa00c45cd8fd91a7e102409883e70c0e355c22b8a1f12d2044476b862b1ab21fcc6a542c982fa00c45cd8b9f0eee353c0cb81851a4a328c0888edb00aa04540408a6507ae0af616484bc82eb355401890cd199e07c429482bd1a8e0c947ec8d3f02ea0ef409842bd8062433466781f10eee353c23783dd1a7e0af41864161822202041eb83e30d3102f66aa8cf50012013405e816100b905d620483f682c30f9411840bd82ea04c46a34009801200ec05e820702c20ea60be8dc082c32f746aa87791a9e081c01d90cd0156333c04785bd180205846ec8ca3043e176c3d98d3e82c323ac0d1872f194502f6004803b17ba013467a80bd02fa067c0b08d4e8723079c6e840bd99ea355405e823086cb35546a7861919e902f667a8d55017a017210bc40912b902f667a803b17ba14a41678d3f005211bc1de8217180221943798723039602f210bc52917ba11bc1f083d5077a0b3c69f802900761e3c6ab80c1194606a438e40c180921c642ea40bd8756333a004cbdd1aaa0134642800919ea02f4118805d004e07dc0c8813d0e2a1bdc1de88651802023c38787230a522e645ce844d059e34fc1fb83950a06101c2608b810f3a1e843b9878f1aae0304667811f042e022c7a981d48183166c01381f7032204f438a86f7077a2194600870f1bbe2e6c5cf85d51946164402c823f1bce030471385a9068203f44f7899f0c961d4205ec04d001202f2118c6191a9d02f6026817519ea355402ec61b1a8d00266428bdd1aaa01740f88ccf001222ac0c181951946349411487ac80133554642805d03e2333c04981e71876355c29480bd0462351c00482ef8c06353a004d0cd007a34fc1de80931876355c1ea846b05de1ce4810826d08960cec00442ef845a08a46008ca31ff6208c38d423183e2333c04981e71876181c6ab40bd8a5202f42378d46817b024c61d8d570c0e355202ecc8517ba009c29482ef1a8e017409e80bd0e2a0b3c37b8d4f04620ef43018d570f1e219460042319a8e05d6294846e80bb32145ee8b9b173e05f44558183032a328c692846b08de1644783805d076212f4164823102e902f669f8d470a522f7423783bd017a353c747804718021e3c186c6031aad02f67478047009202f2177cc8517ba0bbc69f830d02fa22ac0c1856f194616442d6430d889a2f74013813d0e2a1bdc186856f064b185c6a7430d807a2f7478d83a9077a135c0348045008e01246008ca31c3a08cc1f78a5085df32145ee83c708120fdc0be88ab030606546518d250c0e16446ab8235203a0b0471889f885c3079c3d942d18aee082429a42cb83ce3f2215ec78f07e23004651818504a21c3c0ac41db83ce433a0b1c3c5072504c622e81308283079c2f1413188be2572073c5e10b92172a05ecc011c3a328a039cbdd190a22ac0c1856b0b5e328a026c0bd009a01cc07385e31aaa04c4138807719e904c67b18a2681cf039c0988edf028233d47b1808317ba058c0c88189033e32146518d4f0aee39ba0b1c1411ec6020c288812d17362e7c6ee8e110826353c75888f4828333d40ed81408263039c0ed82110622082c66781e71ec635540ea87270e263b7c0f3808317ba081c642813d0b6622aa073cf6301ce09ac67a85e300ee289c6aa40e79ec6144409680e719ea04c476f808317ba2e6c5cf8ddd1c22104c6a78eb1033e23d2098c13101ce33d40a0cf631aaa3b7c0418bdd1146067c4d08d4e826308140738cf51ec6355476f813104063212098c08317ba064445140e79ec609bc76f8a1904bd01ce05e804d02620ce40738073115104c605e813102821aac1be4141826233d402680bd00e63d8c0b188dd133e277c24f89508263013405e80730a2205040b1813102c6013405e814100e63f1479a83911a7d058e02680e7017901b60dc81bb00d9050613485e309763552098c52d018e0c3460040e780e6039a077c5ef1311039e76f89e280e73d8c288812d1eba1ab41aa84af09aa136c09c8f350676411c1a8808f00723c240558bdd1a7e2e6c5cf8469051210ec6ab8323199e039c03940bd817a01341a680ee81f71f4c29740ef817a013419d80bd009a03bc594812d166603ec7298355165e2cd428386791de2391421c40fb96662bac4f082eb0b7503be05e804d025a03bc72983550c86356431c8b4b15fe13fc5a340ef8b760bbc4ce404f8b12013c0b540bd946e239205cc1e7015502160f3827080db3ac46a7404d80da2e6c093804d1eba1ab42888f63095e135426d813902823cd401c808f1a7e3c24508879901562f7405f84c71aae079c04280b9199e02f41b082af01ce33d41378207041605f46428d550ac6211c65182c3059634941418d1281cf085c49086cb071a247a05ec34100820f6c80580f28173173c73e4085824e144409c80391eba12bc0a0808f0d5a02ac26d87991aae2e6c50884c7017e3d8c7848bdd09aa) (ReplayFast.packedGroup 6 0x12ac25685991edd01ee2c6807a82633d8c76f8082825f26948048ada823f0d6c43e410f8e46096a079c6d10dae25fa073c9590d9e255a069ce4d1e6502360fb8d4881170154018816080db086c7fb405d8b02161464f404d8a2e0482022c1550d0e3422019cd0d051e30ba004c23d0f59000e001804d0066011416882090aee2f746838d4f001205f40c7815f1946001c3524009800600cc022800905a22f7420284250ef2083469f8d4f034606dc036855d0052091c6518d250eba1d8c3b280490b0618b2022c04d000600cc0048c85008a05f402e8bdd07e2328c0c2904d1a9d01ce018811080bb32142e18063030622ac0398ca30b1638746c68f6a808b00cc0268003001201145ee808b199e0fc46518c850416017460087b71a9e160c069812f1b75017610585c304763c44250834910ba177a022cc850066002402e8ca3008a351c0248027080a109469f8569078e1d9a045c033009a000c117902680bb321402680330b86000c00482350b2621ac2fc83f9008a11140bb817b03560d3c692829d05360a0c6ac8c331bc2344a022c08d0067013400180091aaa00cc6a7805d190a00ec10383a900ba321410380451f922f72022c05d190a081c20280451946039c0458ccf080a107469f8829043e300411d87d905120d24136404580c608d42c981a302ee36fc0228d3f1d62091c0148fe680bb022c66781f100ba2f741f88ca3030a0fc465185830116333c0f885bd1be6300411d805114a210f4073c6171a8d0176202875b0e2a1d8c1238d3f0c2e10746a34033809a000c004805d1946162c6aa84050ef232140458ccf0b7a07c4073817d143e060c5ee8e091802012c043879b0e4e00cc1ef8d3e806700bc01940e78ef232140458ccf03e2158c2c580e718020944387813d02b22f7469f81c507bd039e3bc8c85047603cc69280bd17ba071407340bd804e3fac38a86f7017903ce0e180e78b2a09ba05ec0491ff1022e11785cd011501760268003001208d40d780a904d501360048d57009a02f4001804d02ca017205ec0bd1a9d034e2af8405084210946a38d3f005e058a02ecd5700ba353c0268009017b10843068d4680bb321402e804d1aae000c00484050ad6389465180bd01e610842128d471a7e039c5ee810f038a1924069826b12fa08dc600842d11f1039e2b4802f030601241e38e171fed034e1ba8270817b013402e85c91cc900ce3b0814b06fe12cc002847d0196034c0198c3280bb01341058002809b000c0048d55009a079c02e80bd199e07c47b040bd8a2e079c0498b9b173e08ac090405d9aae3554001805d0ef20bba02ecbdd1aae3554642811f19460bbc6ab85850306355402681f1199e079c004805d18023fec38d80e71a7e107405e40e78ebe35542b1814b0b7210141bf84b30f2211f431a86291b5a356202ec00300122e7c5cd80e7045a1ce402e88e281cf08b404980e680bb08b402e411f9aaa32146ab82ef009a079c6aa81f1199e024c001822903c2150c29d8e2281cf108c090404d9aae355402682ee811708047bc404d809a1de4001404d9aaa355c001804d17ba022c05ec6071a8d022e0e28da0809b32142b18d57000600240268ccf0116328c079804903061614425816a8117009c2b184051c3a06bc6008e1f0e4e1d843038d47083a34fc25983930c7a0ef41668d58809b158c001800917362e7c100804d1946060c7f5870f1bbe400c7fd8607042230046a3805d8e7238e420f8322809b000c10081af045223ac80e8195023d000e05e8d470006353c30f8cf48007017405e8d4719ea05d4642800301ce01340f387b6809b0024026800301ce33d40458ca302fe162c20284251a7e0fdc1de84968117162c0da808a81cf02f46a380e719e9047e1618d24817b0234001c00306c9022e12490048103079c6e04003800601763c4804c809f014404040039aaa33d402e8d5519ea01340048405083a34fc1188c85005e355467a81f717322e742cd80ab194605fc1af83f709ca1c3c2618ddf0e4618246ab80bd199e083c10988eb201e013c0e380030116349205ec44d00c62e645ce8093104a300410c804b1b92013c0b48587079a1da43c682b7034a344a055c055036a219a026c04d1b8602aa046c421001101366aa80ab19ea01346e882308117158438787151bbe1c8c3b18169201e07541cb82b50566022c04685090cfa13c2055cbdd001202ac67a8c850322009c2028421084a351c69f8569078e0fdc1c981e70b961d9437c886500d2300402484e7194502ae67a8d5500ba33d46aa8c8503ee2f74013819106be18246ab870f0e4601340558c010396333c1218a7c8157321467a81f716b6092c6678ca304260934481404d815200260268009023e02f401880aa823f370c05e811f1a8e00c40988e150b9611744864131817a047c6a38c8519ea05d40f386131aae04c40be904c826304c41de8fd91a7e11741fb411f990a33d42f185290eee353c0c9844d0ba6079c1028ccf023e355c3c7846f18020ef41ee8215010e34fc0a7839507ee1c3c2808b810e461e7c0eb876f0b82104208fc7770c1e353a055c20b0f9e02aa05ed0f11b8633d405e8d47023e05d630f8d4e823f33d42b58fe11a8e039e3098d56817b2f7467a8c850a5202f46a7846f077a039c3ad81e70b9638540499027082a002c01c8c331822))) (q (q (ReplayFast.packedGroup 6 0xaae00a82ff06020fb415589d7065a02a43a942ab85ae0fb400a830105fe3f343678639100611c47fa40eb8cfa10ba00ac2b9002a01d61bb8fc4802b005403a8f96802b0ae403a83ed05ae00540758e030bca113415582d709a626bc49e42ab9f8a1ae426a85290a2a26fc4c289cd008637c44e187e51d9e07444e040eb802a236403a8407002b0ae428a807507da12e426684d7040a03ac7e286b91c06135432982d70c0218e43e087351c96236c139832d145e0aac74d8d1101a2040c2858a7b179a005452544d79c060fb426989d914062532266c2b91f8a1ae4701807507da0b5c2668987093a263a266c2b91f8a1ae4701852900ea0fb402189d913a2276c7678a03099e273a25cc4b907da111a25cc07507da0b5c186c6531b1e3f3215ccd3700eb01d485788a11ca6037c7dc8fab0af202a40528f1b04b734bc6cd4075921601d2102ce1b057101d610283ed099a096c68d8a53168e0cb409285090c7a089c03a425b8202096c196822684b70b5c18684b915f6168433e832d04b50c36329832d13b20c3452644cd94622c6c1af80a91625081618282d7099a135c49d820509cf141447384e5824a352c78c44d784121ffc24b88ee899b0fb4369894b07da24b41f680a90996144c3e487a31f52250a263c6e3000512ee7dc88b4885f0cb421742298452229225cc4b905fe0c144e444b993360c0452f44a991720c0447744a3919e1b342d0825a893f0cb4514449d945e12744d744998d222f8224bc8030c7211c65c687d6888f252487588e48823131423843f388fa352c4b785d716e50fb619b83f307da242c185440d881a24f21f9c33b06720cdc19e83f30a2e145420883ed05ae111c249ca5314aa12d45264447825e022403d84138ef6104c223445f93fa262c02189f0888f2bfc25a8afa87e710441f6833d066e02a4652808911360fca044c08908890fce47280d105ae04bc1f980d105ae0c2c058812f00f6104c2238afe87e727fc5808b4b0162194c2b98b4907e61cfa1fac3f512fd112e05481010b4504be56c812f12f1111e7cd85c6888b1954504441186720cec19b84108873051446c441188720fb416b830b01621114223841114c1111e35f8e830fca1dcc47f84cb0a25111616b8445082224ea222c6bf05ae10f4494841311cd10f625a86ca88730fb418580b108720cf44804439867a24f403d840d91d2260c49586cb185a37d428d43fd87fa190c49d89191a9624cc20685d71a4e33f2212c64f0c01108e32786790d7618dc8498e8a882b132c501441381da1ef47414411899626ba206c5a104ae33e2203d0b712710ff612b891887db1f141f642bd91ce0af44b743fb91b2010c49943ed860a0cec7cb83ed067a16321f6c33b07d90fde26589af131d0fc62658a0320550fb619e830505fe0fb41f88a53144a263452b8505099a19e432b80a9149211743ef43f187da0bfc182833d07e22d2c57f80a916820af62eb82bc87e302a40a28a01139627cc282895487db0c1419e82d707da0fc44c58a5507eb134c4d743f18c72124c47443ed85fe0c1419e82d707e2010c1f684d31302280c0548af487db0b5c17f830507da0fc605481451f3a072473643ef8ca639fc28943ed808602a44f843e390b61df21f0c59f17221e82009c01307d90f3e32983ce87af18dc60f43d58b3619c21e6ca0d1a490f1e2f68ed08763252c825894c875f23c447787ff11fd0eae4e987ff13e90a564b98d24847f260c4a58eb912750486254812084630bd411841b187fa0fea045c1b1011500de01b862683bf1b243f041af852a06ba0ebc23f03bd069e11981d682bf069c0af4073838201ca1d4c50d0a6d025e04b8446872f1af431042278d72000a091c1d30cfe094c2f68fdb0fc61f9c3a3872d09d6089c0918f5e872b176412a862286cb04943ee43638d9a233a090c4a70242367c6d742b78f0a0ada1afc6cd00850ad635e82b48697142c1c684c30c7a3e9c24143258d9a1af4500430d8c6e142474587d316a50bbe28486ca8463134c284823081f3148407c40158faa38d400a807e84630354785870300bd014e27f86ca802b014c02b8da8800f001c00b84b8800f12e41188007002a014407942d18b3e128a163c2c711850b3628e899085931b2c068904a858f0bd44ac42c189ba3ca212dca0b04b50af6285869a856f24343f588d4856b175c2da42b3917e050c46c428f869a0c2207dc6790c9e03ec2f8428992e2010c47442718d96096e284843884a3233c0a188e6849b259403288ce849728cc45b424988ba2542123c2c7057908d60938362846300443d34229801609da069c0931d01028e05180d2835306a41f28035216108562b281110b1d058e0b18748842711b4533846e841b182c30a8d50841732ec68f81f118e1000e00182098d9a0816369897e83c307843aa8c9c83c307840c1896b18e107865d88181179d077e02c87ae83af01645284193832635220eacbb117b207c45e041cb835e319c1428c0c835f0a0c14d8c2082ef05dc6a141a58d6e17fc6cf419398fa07c4663418f97d207c45f74177998a07c463d41758da221220b4c6cd12b105960f381de81ef149c24c40f381ee369a073c0f301cd00b63b0802c82c7058c5f7821317d9058e10a873682c33d8c28887b110a604d40668fc51f15057e01a9024829f3d7426a8642827b) (ReplayFast.packedGroup 6 0x4e406880a50152028432982eb1f2604bc3658167a06e17943a780db061611a2097c511069202a482d833b09a60bac329812f02ce21343a1894482cf1d0c4a1412f92e23e0c4a64089808601d40528345002a0224097804f119d04be288905b019e233a044c04300ea194c044404f89ba3d8c176804e811314440528127068a0d2405480150a4204bc19d84770112059c0278f6282cf22f446388c50bda175c2cf845b072d013e79782c11cba0de461c804e825f144482d80210112033c463884d1191033e4318f2e81130d2446888371cb901d6021852904b602a40b3825f00ea3dfc294823f04ae04ba03ac0150a52380c1a386e11dbe01d40448403080e033c4ae835f12c9022603a82e707b616cc00a80891a62428c4b241678152096c00a80430a520e947b1801b05de1ae411f86791d061f8c72581671a96175c34a41678d72059c470425f86c6092a12dc0430a2214a419e80a9194a3dfc068823f04b6092c74187e31c9636543b786790cae144412f850b0bae2edc34a863304d21b2c31b848512ee416c4b2426989aa1794247844d081d097e12b896e84b7329406880b10d96412c15e423f8512260a114c73b129107260e48e5282cf1cec4a140d992e21f6c4b340cf82fa0b9c032816701062ee43d4872120161dc2044c01500ea0f6c173806511f501d600a825f06f9010e04480430a2a01d406785270152049c05081390676029406d834900f611dc02084b101b2283c0978b0310da2bdc0798fa306262be2097c9830e86252a06cc8451396280424489f301e63e8c37883aa819f033c03ac08901b20cec1a4807b00ea04bc86183f5130104be4e489ff13ae0b7c24e40d981b216340978939025e0364114823f14aa095e26982eb135d08fe114812f089508a60978089045104be11f8439025d08fe06c823f028a0bac26589af11d108fe06c8089047e0b7c1fb423f81120fc406cc0d9067a096a114c0a908bd036606c843901b204be04488be81b3022406c82eb067a0c3206cc089067a1ffc46040cf81123e5a021c089002a033c06c82690dc601ec021833b025e08fc32189931a9634ea06cc0cf011200541be86b901b20cec174812f860212c206cc089019e00541be86b9008702a4097839d00863e5a067c0cf002a0cf406c40cf802a0df419e83490d7202a412d82570451022600a8089019e09a41be86b905b60ae4179830116962bfc5a38b1b0ca23a0a180c6430c723e6c1778301065a3a6c69187d105be39547778b0086032c7422384b5162d0bce00a826905b60df435c82e980ea08fe1808d4b047e26b44a5407580ea24f420a892c80eb1ffc03a42db8152379215cc3490112096c1a48015019e09a41be86b901120ae4114c50504510ae604480a904af132c12b8933125a0cb427642578c72194c3ff82df0571033e00a80a905d2033c04480d88453239c49d84e512950366321820708e1033e00a80cf068e1b8c1be40cf802a02240528fa501520ba4321825706ce049c79780f1011e11c40a88deb045214ec29f8d2b019e045c08e813701b20c1427e40cf80a2393406742578c860df435c834904ae111416d8c6919d218e431e8b4685d342bc3c08e531f723eac0e4425786fa0d2435c8301075e0ff412b84e71295095e2d082e9092e095a044c015015202c419d808907b60cf435c812f05e60e72021cef10fca1dcc1f780431446146c52643ef95ea146c36542f38d9624e4503897e825f1b2c6a583010c8604bc46c88e711d20b7c21e412f898204bc33c84a30fc61fa46ca8e4b0f461e5c34a852b081225bc5018932825f130449e898301da18ec16f8fcf07dd022619c833b016202a419e807b01120bbc6a586cb081a130433c84a30fc61f943f48d951c961dcc3d187970d2a2e0420488f712de3b34499408981120b6c2498413025d0b6e17982db15fd128e7418ef112751036206890083cb1c1c0f2447190a6386c3d8444795ca0b7c58d4415a082200a203c6cd11cd100e366892887db193c31b9042873b1dec52a430b9f4603ca182c96108050c0628086ca85ff25344a589430d86010a0bcc17911c90ae65d589428557134c4d7828884b7111c4bf41c981be0e7412d4075929610544a64015839200541f680750692131c196894a80eb01d40e4c01512160d043e2830a80eb0fb400a80a900ea0aac1a082d70692131c19681c909a626bc4a641c983923e7473689d685570d0416b8305090e0d2436683770c860bbc53186391ab2297419684b514d101d60be8015068201d41854257925a25244a1845d0ce501d624380410d9a0ddc1ba86430c72095c67f40158556005417f88ff080e0aac00a82ff06020fb403a86b91f8a3b7c0988643049a252c6a582b880eb0c044678075129603ac4bd4407855600541808f9685571b3415542b9865a2f6a155c2b909a60aac00a82ff06020fb416b84071c0611c425189af1201128e2d0832d09a614a46ed82891d9e020c2d9896700ca2f5a238c4d509a614a446d894d008618e47a889430bd61e0c4a2440787da005417f82b9080e10be07586ca880f23c43658d4b1ed23a3478542b9855601d400a83ed05fe0c0415782d70d9612a4460832d0cfa128a155c01505561b341f6830105fe0ae42038a3114120cb42ba80a9148d101e1f6830105fe112c15ccfcd0d9e18e44018d391fe9)) (q (ReplayFast.packedGroup 6 0x172c14181e906ea0f32010c37902cd0046007817b00220164079401d8142010a00bceb90fc61d1c00a822f065609cc18a81d30081003e0079037105e003c1c288a10e12205400b800f206e20ba00bc017001e0e144508529042d005e00785150a9a154419d83490d16381a007c23b0daa3b1c0108089003a3d8c00780170a2214b403f853f0a8e16ac2a8863f070a359c5f28d5f0792206a00ec01d048a14fc2a6902c803b0224010854d0d8e074417e8465003a37a422141d184760da437280890d8e154429f863f00420fa40e8825d113e175c38088831aa60ca443a425d81121b1c11d83690dca0744441823b070a097419485d71ce634f41c688ac84bb21fc3b5887883a314fc044802107d208ec2a8863f03a2229c44c859f1a9a0ca44418876848b3aa4044854d0a7e177c363423b847617dc044423b847626dc44a423b8476091412e827b1111097604480210a9a14fc28786c708c6177c00a8892848b0224010838704ba26cc359824484bb097411d80890aa214fc31f854d1112177400a86e110ae35b212ec23b0d72091436688a6848b0974044423b880a0adc00e827b04bd007629f854d0bba02240108385001e0e2400e83eb08ca36241f484430476091453881bf21890ade29f84050a9a177404485510c7e00841c2827b04be175c1f583e9100229c40e28cfc84bf2254446876b1109022612f86e90a7e02242a685dd1906154431f8ec71ada175c40f41d18c72229a044c54d0a7e1004763825f0dd2320c2a8853f0c7e35b4007853f0152010c0e88cff04da022466e81f11ba6324212fc25f051222cc1e080150aa214fc31f80210a9a151c13d85df12ea11847ab4289802a1764117425f802a097c11782b70dc6153429f85df0aa218fc2ec8288856f00542a6853f0bbe097c117827b12ea0f0c22688350a0a132c295879f1c96359440742ab8cce33f2144cec71ad909ee00a8ea884bf154429f854d0aaa151c640425d9102008212bc25706da0dbc68f425799de0dac6734217977a1fe20e8c25d1029010e48a81d1042e010c48b835b120a0d543ff8906845f010c48b8217068208bc0e88905120e1ffc48a422f86aa085e02181d111aa245c0a38909042e0cf4483421783a2235448a8043122e051c48487ff0efd01be17a86390f85010e0e88043028a097c484878511aa0d0419d82571209010e45d82170d96097c4848e01120a097c48482170d9602c4700822f01da241c0928785120e3ae43f287410cae085c36580df215e145433a8e3304e601bc02182ba84bf07440a48147117608be46a8217090e1b2a10bc21704be09ec5094217842e0d341174217922a0a2410b8909052f413c3f18e4b07310a26548827b842e24240e882698982140407d425f842e24240a381d084b71e843b9879f1c961e7472a83d6842f085c117c905122a07442608a02842f074419b8915082a241a0e8c1d112261ed426184cf09a21b2c10b89aa83a31e1448a891303a21ed411789170b3e0fb212bc743120d08fe28484c501f508be489822f121208fc00d8c6e847f006c2888355024e0d6c09c827b01a224543c281d1012a3e147248a8304631f5c1cc422f9226006c70186e1067a1b2c3da878510e2190c24f89a3152208c417a806506361aac47541d18d9607442f28fc50a1a148423a812708ce04e445d80e3110e1abc067891683a31b2c10b84d50a1a1e143da8fc50bca1134117878311aa22ec48782a105ea24240e886e108aa245a117c529056d085e06f87b5035e0ef43dd41af8bca1074277417983f207b46638ccd0cce32ea0b3cf1302ce323c0f98c5082cf07bc0fd8cda825f07cc5f3411ba042222a06cc92519c50226117822d07a501ee19682dc80eb0edc242404f8186010e0d782970502302200ac04306863dfc00a804f00860d0c1a088e7019e23a2027c0150086013c19f852906820cdc1a180a905fe08fc03a8929011225ba03ac2f50555005602780a10086005419f852906820cdc1a183e300ea01ec7f18e0101a21b2c1d880a9047e412c4b78965065a0d2a03dc8cf118223444628639099e0b4203ac52906823b3c11f825f1fc60e946cc80d10d9639348258830809f013c03a80430682239a027c07b009e01d44bf40898cf20cb44a38e60809f051402780750086005446789831c0219e419b894b024a1b2c28286431a960cb453c89bb1a4501d603a807b809e01ea03ac0a900860d040bc80750152010c00a8341009e0cdc0448e970a0a046c0a288e111be23a406c88da8237231446388d11182036622c83ac8113141426586cb0c6e036433c864f1de20fb42a487df0fc6365424183c5042d01d60548043068205e40218341009e0cdc03a8089028a23a420a88da8113230420a88d080eb132c021804f066e005407a8e0109be046c06886cb086a0ec2027c343008701d449d8015008614440508075011202a41a28127027202940278349127a033e26982f5135d013e027886f10da39744e5404f819e013c4e0816713861dac4e340cf8692144482d80cf138a270c42689cc811301d404486cd1275022603a893b008601d429480a907f501d603a83491efe010c28880a100ea02a40938139014a022412b8167025e03441a4898312ca1b2c33c84d107e5095e0978511069202a482d833b141e260c4b789770cae356a097c511024e) (ReplayFast.packedGroup 6 0x90c0c681e916ae079c1b78e351b023f5430f860d101233c40f78c5e86c70de400a81e916ae08f41bb80150f62214c09b81e70c622442190c91110a5090e2138140847b0de4044407f88d601fa11dc3af0a220f6a0c7c53b1ae905de1b584fc80c312ac2578060825f2fac0c781fb025d01fe03f8177047607cc0fd8c46847733440f78c8683c72eb40f98bb4825f04bc5f54079802a01e409081e306f605040fa830d0a2200f401c84ef194a0c820f1c079002a08ec2888f5d1dbe1ab40fb84ab08d2078c0fa423b86ea04820f1c015047608bc121824107fd048600a814101120c340498511007a00e41eb84ef194a078c2a586451b720a2a03cc01505ae04842888141011208bc186823b0a76150c1f1833f047a01e44c9412186f20482190c3c30a9619142ad423b872e04b41eb4193872e064a090c12103ef050400a4121802a04841338edf0b6608ac0c9c1930cd2059a090c12103ed006619583230031048600a851102423d720fbc01502ce19a43328edf1ec63f140c981f71e9232340f981fb189d07de00a82f51e6a0754084828903ee34f20c9c23b032504861eb832102410a561d6801483bb0a544b98d1d0cc6348a00cc32b06c638ac0ee400b8032002c05c43e3806200e408b4313802a0c4c08d43db84e604e213dc253064e074c13d43d7827200e4186436d86f238820e4c6bd03910ade35d842484bf142421141b18362005210ac153056d082e1b6801482af055c317825e814f029c7b141238d92048a0e3c1c7042907de36588c7071a2312059c97711ce02cc49441f5841607d462181fb197d07d60f781f318e907c60f88b5916c207e45ae41f183e207d40fd8b8283e32e4c0fb8b7e80d721840358b9303e22d721e9c4f507a612645f243d38d1e1a4c5f140139b16004c22442ab855627da1e6c3d307ae0f345d743d783ee07e45d843d397922ed40fa8bd8879b07ec5e241d98b7e021c0ec42b7811e01640114283912e0f340cc8c5481bb037414187cd056d0f360cf8896849f0b0c127820e858711744ab424f849e03dc39e8248849f2ca439e80f792ae115c4a940e38586093a02dc0e308ea0aac079805b01ed05be31990af02dd0b9e00a82e706f90b861708428878b108435642dd9efa03f46d380db01c6023c6d4805b0045079e0f382dc8787079c3fe404d83ce0132021c1e71bed005600a80428783079c78a412183ce04821dbc1e71b9d0ec60f384e2875f079c5c241a583ce0692069c1e701a506c60f381b0808b079c02243ad83ce248a1d5c9a100850e960f389b4873b079c6ea439783ce4082151c1e7054506360f3818c80ef079c03b403f83ce00fa1c4c1e7110d0e1e0f38534870b079c250436f83ce35ea1b6c1e71c510dae0f38d0886c7079c6cf434b83ce38e2195c1e70e710c6e0f38ae6862b079c77c431383ce434a186c1e71c290c2e0f3901a860f079c80b430583ce372a180c1e71c7d0bfe0f38b5a85fb079c7db42f583ce3bf2179c1e71dc50bbe0f3870a85db079c6de42eb83ce3692174c1e71ba5080e1018042840f081c02140a5814a010a0ffc1ff00850806100804282bb079c0ae426b83ce09aa0eec1e703b909b60f3826c83c7079c0f1426384c6010a081c03100722f640818c2e84f7079c8108ca8835f0c6437440a78692003413d86e28147029c051400fa15e228406f800f035e265a0f4c06b05d207ac0f48b5c85d32dfc0f78b5885cf0aa41bb81e712460b7e19a800285bb00e409a841b1e01093612688fe85b7347c3338d48848b091416d81f30f8e27ec67142db9966329c3338cac821f377c087404d812601345c242d18a7608ba15ec2271aa90aee09b8774839307247ed84e9104d072649b8430801f003c0e442b9801e3e8a07cc00f01f1028e00780a2827b003c09e4045801e011207bc00f01ed03ce00780f2856f003c18342ab801e4262149c00f1e650a0e0078e4c84f7003c72e4273801e366a12fc00f0aad008e007802280df193c33c833500dd09760f59088848b33dc1558ce6847708ec64481ef19a508ee0fd81f31891023611d8c7d011a33b211dc23b03ea07ec67b423b991207e462d422f802a1fea08dc015023608ba010c089002a0084117420f8f96255a0e8c2070346057207dc0fb03a234141498d3483a303ec14f82851a3103ee61a8c23050e30aa03fc66d00fe115c4b6407f8cda25a2006c07f001a2042050c505099603ea006c20f1016003405084bb03a2085e06f80d10cfa3a4c365420f80fe003405081cb025a14a42a981510a82055c0e88e530c8e1b9c4fc41d183a20032054c0a9008507460a487ee81431b5c006c00d003e02840e8885106aa0d6c43d8869073622c20e8c2a111610286006801b003e01fc0a881571f72214c184801b03a2050c05041d186b61fd20e5c6850cc1003603f800d1021007e03f8810801b20ac41b800d00fe007c0e58f271079072e0678854803f050c00f40a18542211200fc82b00fe0c643f7400d803e00347be88af00fe1b92027c04f03950226107888b008501fe00a822f0aa605540a8815701120284445807f06ee3834429407f802a01fc11740a181120054117837900ff0cd403f40898aa605442a0815701120dd4429864706f23f12044c015045e153c0aa81510a82177c445407f802a08bc0aa815102ae089c6428d13199e)))) (q (q (ReplayFast.packedGroup 6 0x132c09e80d102ca03dc29541658f3e1e8412d8d950ee6256c241834f071624bc3298d7d0cf60f3c337866b008623cc4a782d707a903de4ab80f7041e093c1248d8d01520bfc1c28cdd19fe07ac121413d825a255c5af904b01ee09244ad83f90a2e3bfa097c6390dd2039c1638d3b051e21f2095c20f129e0e2c1f08fdc8247175c366893f02460c644ab82c309961252091c5d70d9a24fc02184d30246255c16184948247175c20286cd127e14a41d9812b0d963f1409186e4825719f44279022824724fc0218f7d06b6036c13b830900f624ba03ed01500f9046e01d83c080cb01944b3410583aa078c0fd81ef178501964808065008503f6199895881cb052408640c384760052059cf631dbe0932030c0b306ea0182059c0b3018e030c19e83470235031e01d823c816701841ba8061002a02cc14a803b01030aa404040b38a76030c117808880d709341e9406183fa006c030853b01fa030c1a380e5002a07d429e833d00d6064c2b6855a80d703941a380c300c214ec07e8349002a01ac287853308c6031c059812e80d70d1c00a837d00c214e429d80fd01860d0c072826b00d63f1429e833d069214941d7800b0a223d7476f86ad02f637e413f84ab05ea11a427c81cd05f2151414840e5803600ec0308fc506860d1c061853b01fa0cf41a480150a221ab407280b9001604ac7c540e58ae215ec29d8539002a118c2fd80c705da041407280b318062fec14c8bf881cb077407281f305ee33543328cd6820b005408281dd01ca342c0f9828d05023302082c0c7016604140918c07051a2fda091c6910c163012082cbff17fa1a3460040fd867a00541a3816481870f140fb4061801a0df4061850f01fa01840e88779027a3aca030c6b500c10396072876d1a6a198c69640e581ca35b43338d6281cb19a43328d6080c3030c07e8015070e039428783490a4a0d1c759853304d61f640d18061007609cc1c440fd8186143c07e8349002a0d1c29984630842031c0b3812f0d9a02ca061cf5d094e12bc26d84dd09aa030c0828015068e0d0c356852508d20ebc17a826b0bea05ec4f781cc820b0cf435b83430d0218fc23840c381863d7207ec33d002a0c041a381a48187129c00a852503a21de401d813d0172144435a8090809f013c06140d78b9a170c04440a7820a02a2021c0d71186029c468804306ba26f206bc0a711a20d1c02140a7814e230c00a8335014e230c00a85d9014e230c00b804301ae1f4472a80fd11823ae419f88be81fb010c05383391185035e00b86970c72233a053c0a7117e03f44de40a7862e1f9c3dc80a7021a233428883690d42035c46485eb112602a4226864081af14441b484631125029e00b810d118e0cc415a87d11caa0c5c45f80fd0495010e45e812311a2005c0e488c3021a233428880d70bda01c43f387b90086231c2eb80a70c49010e0e488c30246234406b88bd0bda02a4199826d0bb233c40218cee8393048c4688017117a005412a88cd119e193c2f681c9078e23043f3833b0f72092c1ca8ecf0b3e231212ac015066a233c09188d1208218e425f4123824609541a488c284ab233c0918355024623041cd835b117d048e0918015137a230a091c8bd04aa048a0fec4ad1eb9048e45b88bd024623041b2874b0e56230419788bd03a617640fe4123937a0cf446140fd802e03f41ab834d117a23047ed81230fc602a47258b19118d043608680a1119d047613486ca821b0da429480170d42043408e8487069a1b2c11f86e70596252a011c05100450b2e321849e823b051c05088e6821b051c282811d11b20c5c3f18e4b021a38ea08ec4870d96028427f893a81db0b9425a40178d423dfa007c833059a204c1658839002e003c28c847307061b1408e86cb0a0203b416a833710190b56092867f1de637c2076c00f023a1b2c16588390d8a132c00b8381100e03b435387bf0a35047616588390c9e003c36284cb059a204c08e80170a3211cc1c08e01100e03b437587e901623ae440642cd802e051c00742cb802e003c165814710250b2e19e880d001e20cc00a811d002e11cc1c185050d9e41ac19787d1021a2d4a08ec017001e05143f840178fee20cc00b883905960d2440940179066003c36287f7002e028440940178682201c19d80171019003e0078832814f1134449400f814e20e40078813023a1fdc165c35b100e0d541cd880c823b003c1508812814f003c40980a70fe20bec368882d06fe1a8432786e50cee0b52053c00f063220b2007c82d1066029c40383410fee0d7c366881d001e20e419b801b1c06203421787f0801f20cc7678819099e1b341a087f70a3e1fb423983810c9e003c3f880e9094a1f9422a86a907422082007c00f05923f8a053c82d06fe11cc1c085111066047436584c5014e20e41a484790dc21fdc3f88edf0d5a147c2298819089a1da475040a7905a20cc08e86cb098a11cc1c086c3014e2dac3fb40a790661b0c08e86cb098a11cc1c0833b014e203416687f0823b20cc3f684730702380c00788391efe1fc42698b6b059a1fdc19d880c81cb081c16582df023a00ec23a847b01ca21ca16fc207036e13cc27b803f0271090e1138d58847b0ba400a41e985be00520f3c3210f61010e42e804283b7076c17041a183420f2a0c6c379002a08f41b1814108421c1418a85c50762) (q (ReplayFast.packedGroup 6 0x1a40188c7f17262e5413780730b22404485983d907ce091c718903a80e72ff45c98b9519423fec0c08d1f00e6159434482c51da5002e2f3800517b201a4042800b038a30a2034c379013e35540e280b2801700145ec8bfd18fe052c1838085024635240be81ad1a3e157c2c08ca11ff61c6c392800f01a6002c1d78cc9006e16fc0ec8d3d06220dfc3c8862904fa2852007cd1f18fe2e4c5ca841720760a6c50a8c2f019a18bc13e831f05750016031809b17b231fc5fe8047018601a405a8085000a08ac136400582fa31fc0138bfd008e332403f8405000a10ac2168d43083a11b469e83bd0ad21d9a002c223010e05f40078c7f004e011c0a5808d016e328437e86fb035600143928d1f0196031a03fcbfd1992088c043817d008e002c03f808d016e328437d81ab0e4a347c063c1d9142a40ec1888dc480ff10ac03f40b5840202a4664883f085610b42358d4280d31ae402385290632010c0348085040202a466480870446387c39486ff016a04ec0a183b280d30c64021806902fa009c0848d1f038606ac6a48ca10abe09b44658ffa80d305f401380470bce084413181091a3e070c0d58d49185232840a6871f0dee01a41de83c91a7a008420e8cc908d2021c215808c81872ff42f382bd0632010c06380c30109031e15e8047040202a4664883f085610b41328d42818735540848d1f038602ce1068d48813f0de409882bc813b021404dc37900220af2046c04b044a10fa040cffb194101e6182820280d715b40ab40658312012410d8596809f067c0c88d49060a31fa020c0070dd100fe2e882ba804700c404780228043107401e830c8023005419a80071f8a004400a8d75004200fc032806b05520104027406b802a00446ba800702c10196003814e809f005403c80b302620412020c01502ce01846c3878701060f4c03586bb00c900fe049820b000e3f1400a8643002235d42a581e706ea001c7e28011002a0df4154815d00420224049820b01ae00546e6808d0c3a083467a4011800e005400883ad008200fc15480610af615dc2b8853b0a720df413385f91a961812020c011001a010401d80c2808301840088015075a14f4006850f0f0e3acc256803b02323df4652815b05260b9c15480ff04ce0d9a008c011004307dc003850f002a01ec2994011800e00847e285111d5a1ccc32180110afd00867e285110a620e7c2994011800e3f142988ead00c2005429085b305520df400881c5004207d40828109064900d600386e680330c8c0bb40118a76082c04e809f002a006419184fd068e34aa003c377000e00440208035002a0b441744041800e0de4097822f0ba2173c00a81f116c6039c15d804e8023001c0978379002200540f88b63008200e41868137026a06c427e85cf045d0106020801101ce02040278f8d0551020600880e7000e0a2c070801480830de4020800700220d1419d831280830ddc003812f06f2004400a83cd045e01046e6808d01ee23fc0908ecf214501061bc812f0022001c049822f0b9e17440408015079a3fd406c804103f607e462a81090085020600a81f116c6029c08b869f026e04d442f80dc808301040c8864c8083339c0ca8c5c80230054003818f045d001e003837906ee02041a08345025e022400a801102b60e440e74011811200ec05380110a7235d2003c081024e04bc1bc8089014e005400383d102360144051400781020de4097808902be001c00a812f06f202240408345018e0a241bc80810082058c0978015013607ac5f882191929031e01d811b1d82145c1fc846103b5026e0408379025e01041a28089007600546578c9b043e08845fa8cfb02363b040b684410a2e076a040c37906ee02040978015018e0de40978089002a0e741bc812f002a026c0aa813c818f3e5c044803b06360e440b84081802a04bc1bc8089075a04bc1bc80890102005417e8379002a031c6a5813c818f352c0aa40818a220de4097808902720204063853d1b7102060978379011200ec05380c3002a059404080890076029c061801502ca190c06f417999de35243078d5082e309140aa817904ba0b6a0b2c5e5083a0e9209ec7c7027a33f20aac7c703f207ac66c413d83e632ca097cdff1b860632095c0591bf1039e0738dff031904666dc8139019a3e2a07dc2a5054e31fa073c37901120c7407340d981b2066c4cc40e786f2022400a83130786152c19f827881c338b41e140df81ce03ea02bc0f508ea037c28a88a11d2e136459b80e10606046402b817081cf039c0f686d88247070404240618dc2018208fc63913a9039e073889c81ef068414140e781ce0a7c1428ce081cf30741438c18814f05440aa808880f710840a0406f925e0324037801b0a2236c41848043014e0d5449f820500f5029e4ac86530d9a03244ac801b0086134c31c85290cde0ecc3e08e4b014d0326064831900df01bc4ac40c980862564067895a80eb141c03a40b1816221f2037c0e712ae01bc49f80c9042e0324037812312a2145c0738957099603dc36590af1c6a1244319812a81ef11f4037893f0dd2039c16540c98c7201bc49f8957058e0cb43ff8ed9125e047c4ad406f81ee190c28a80c90a2a03dc09681390086255c408848b10fa0d541a6895b14f601bc00e805a81ef03dc36590af025d03de37480e70c722e9c5d289570a0a) (ReplayFast.packedGroup 6 0x3d8c1b483711efe347c1ac83088017002c00ac009000235440098d551efe01840b440138d66003e00386e4801700046a8836900161b447108d54801700046a889b10daa33bc1b68d5480130af400380011aa20af435986e6800b237412988d6800300146a18001004d0016007800917b20004677844d0016001400a82270032004c47988fd028e052446980431e5e121c0b986cb194213042808b8100ca1e7c01280291c31004e22680010012003c00a80130033089c5ec8d1f04ae04244ab8043022e1bbc06886cb1daa256200ac00917b2003c00a8d1f02120c640214015800200142f3803b021605e2009c0050bce06f40bc400f8002002c00382bd1aaa0df403080170f8a2402004c0050002179c00481bf02f1002600480510002179c433817880130004009800519de003c65081a90011003e5fe8cef199216fc00580050b0a003c6f94013800a080c002800119de003e18580098c1e3522000c09b000a0004115826d03fd00066648005002a00140048bd9001606dc0dd81a31a3e01746508109009208840b5871f0dee010c03380010dde00a41de83a71a79002600281b90011002e005817d002a0012005c17d000a33bc0058bd9033e013c6a482030755002e002803b19de002c5fe817d02a2179c007815f010632840c58d4900f20f9403e8d43002620ea007c00502fa375c0078d1f022a05f4002803b022233bc00585e717262e5466480191a92062c650805509f6038c5324019801e347c0898c2f022a05f4002803b02220ab46a9800b17fa2e4c5ca8571060a071c70f83df0b621c9c69e83bd0059003e002803b19de05f45c98b95033a066c0c38d4917b232840af90112162137c07a83d905a612f2005c00500162f640be800f19de005604e8206801f05f40cf88ed1a91002e002817d001233bc007800b1a91003e0ce818b1a3e05cc650400b91da0012004c09f010a081a002cc7f000a0024005800f17b201440be8b93172a219c6a48185032e00cc650400f833206440c180188017002c0448009000a2e4c5ca800f005600546508021014a0852010c1d7087604ac6908021026e2d1200ac02b001e00140118bd9002a3c42011c00b19de002463f85d51c1e012a00ac00b001e00ac00280a719de005412b821b0b0a02240048c7f17262e5402880231d8210ac21d8021083e00dc09b8d3d168a056418e82bf0e1e39f41df87930b6e1a842f9401599de086c00a8005011200242268b93172a041c5ec80511e223b0421d8021083e00dc55d85110a2a04dc69e8227157e2af4617848108fe0e3c7df402b801602241208004801f00140058089048231fc0028009001e34f4017808f011233bc5c98b9506960bac0268df902660d344d382ef0782034c650810300ca2f62010c099027e0c8c0f2400b8042002c5ec8009000a31fc2f3802b002a012c100870f0e2e33243ca810f1942054c02c8e1d034e04ac6a4855f0b0209bc0d5820d1aaa00c42d286e91a3e00545ec84650582042417889dc8063023c1de83c91a7a107401e83a3055611ba015c09b04d9008611b8004801f107401e83c08017001400585e700d200240028c7f0d4607040918c2f005609bc119822d194233240878da10e1e3b9c6a44009800a179c0048bd9001e00c40e08021185100c66a180278c2633ba010c6a3185e2e4c5ca8031038e38c407d8d52803333bc6a48e1d1941003e002800917b2002e68f8c7f142a0a6c0068c2f019a008a004c00518fe018c0078cef001630f470e80091942347c0f080bd0ab215a42b38d3d1aa6285414d862f185e37846b9848d04e90026005800f19de001463f8e1d194200241008cc88013060c00a802700120404187400b801e33bc61e800b172a00141168b930bce0264195804d018a3cfc3448d1f05e62852005cc7f000a38746508183004e332400481091a3e070c04e40098442400c38f86f70092019a002c00519de003c5fe800519de002c5ec8c7f0322009c023808901262e4c5ca8009020201940338ca10dea1c4402580731a3e183c14e8d491aa6285414d85910ada30bc0358045007d00265fe800519de002c5ec8c7f0322009c023808901262e4c5ca8043001200840848d1f00e6328403680c10e360ef43af8077007202e409b8135082e006203bcd3d185e035436584b309de10142374073800a33bc3078d490366184403b80071aa900266778191008e08742f3804b0e1e1c446ef873100da098465081790012095a025c75b02b235241678d3c8067022c68f400b800a33bc005800f8c26350a005c0050bce002c00781b502f1003e005817d00620014044809319de2ff463f85e717262e54650804b00da1c6c38880730172145c20b80190646003c09a81291d6e00ca039c1591a7a0b3c0bc400b806200146778bfd18fe002c650804b02fe01b438d871100e6056469e83dd0816020a039cc7f000a33bc650817f17fa012c036871b0ebe022404980a70bce2e4c5ca80b900ee00842028517082e34f4017856900320e4c13983bd0022084a005c0050bce02ac0bc400597fa31fc5c98b95000a2f64018800b0402332470f87270e261bb40398d43010201fc65080ab2166022c6a483dd1a3e157c69e8197005e35c2040c17d035a020203fcffb030a36846a44073800a2f64005820119922ff470f860d1a92071439386ed0bce))) (q (q (ReplayFast.packedGroup 6 0x1b2c3b98487056e010a006c04f0086050c006800f1f8a0072001c00d0662000a002c0050086052400682a106aa2392002c12d1ca61b2c262804f04120d546a582f105420cc4472801f069e0ed432985231cda19dc4ea8409000a006200fc01f06b2009a00fc6dd0a5205240a380370076010c178835702de007a01dc529004e00d436e814900860cc401f8e531a960eea01bc1490086051c09683511ca60474474402786ba051c1a988db11b2194c1728d8e803f236c47288e9099617a2006c00d0029007600386cb0c6e00747be80d1012a365472487c10fae009c00a81cb003e0e644054027809e010c2888007009a1b3400782fb093614c42cf8010803b1b2c0278043000e00a417d801d11d21eac12f83330bae006200ec7f50029006605488e0802f144400a800f1d6500560098007002e1b6c027804305f6006432e834f06b20054365814311b628141948c6b0731005600386db009e010c17d814311b6235c5028329002a0dcc470875701f21dcc51686390935006602780430032050c46d839b11b100661a9804f05661b6c027804309a60ee412c8331023d005e7be80070026013c02182fb06b60d541ae80d10032005c36540199efa1444290847509aa3f1435786b10122016a00bc6db012a3e143c58995125a1d6419483728027004c1ad804a8027015400b8529008a3b3c0278043005203a4011851100220064018834f005e10cc013846307f2004c4404019855e012a00bc3590095001e019803b009e001c4c1801706b6094200bc0071306005c1aa801c802f24ec4a5801d0066005c01d804f00860b8c003898306ba02a4494896f0daa005200bc03b009e010c01980071306005c4a5814311ce0d74494803704f5005e01d804f000e260c019835504a1001e01d804f008600cc00b8019000e24ec17186570286239c386894b06a224a402881de800f0064019801d069a0d5c787804712960a8c0038928803b00ec019804f04a1006600b803b0a2220c402088e71efa007405280a901a203cc4b780ad00b2192c32b893b069a0d5c16e894b12521b2c33f8fdb0e9a1f8c4bb8d9520b6006202cc04111ce00ec0528831003a03cc05680a912de3df406880170a223aec4bb82b920b6036c00886cb071a116c03a40418076013c0218143006500ee02c897f041200cc2708149024e010c1e88e5306ba0d54365803b12961304020832909da33d44b78047015101664bf803301ca260a024c0490055001e19381d304a632a2002c00700090156003816880a3001c07e404f800e0c62026c0070191012e003806e8093001c1614047800e0eda022c007076500fe0038234807b001c449403b800e267a01cc00720f100de003826c8067001c4ac4031800e24ba017c007127d00b600389568057001c4a84029800e2372013c00712a5009600383608047001c48e401b800e02c200cc4850021004e35986af012d0046013801306aa250401480130046258c00d8019004a0ca40084019804a0b9400c4011804e008c4b18f7d00260c4401480110056386c158402b800e006c1844023804a1b7c013802900260524462835d090e008c36584b71d4a30da013c02711bd00a60088930804f00940a3801312c6006c01780248027004c4b34021800e050428b807b112500460098967004a00841508025004200441ad8027131200a44b1802b069e28ac01286d501d628fc26a8783075228f42eb800080570cc40124027800e0d6c01286d5035e015c1a78a3f059628aa010c02106b62902010c0210036009a010c0210049008e0128259123d004e00386a10dca25940118fc50056004c0968511059204e2015c6c10049004e01580070d42008c2888893063200940168463002600be1508027804e27aa016c007004614a418c80ef0d421b947e28025004e29045158a3d20be28fa015c00700461a842888893004a2504194802b001302a421080088057001c0128329102e1a84288889308d2257458c85d70fa2000472a81411fb6002c48f402380460092014c1490049009e0a18025800e253a011c0e512c500860a3896280330b8c4f5401586522c6412c8c6a80272904008c8df0022257c009801500322cf406789e88033004c4af8011002a02840a489ec802b001c3738487002a0d3400c80210da208fc1658b0e80332ce459e829716190056243801515de2ce40768b3c802b121c00a80190043028459d40198ca60b9436886371f0a12d461280d1089e28844b8401595e208fc57640138026121c1ad83551262250432982e509921b2a009c01100260d6c00a4003800e1ba4001401595de05244e0401386aa0e6c5868149139d00460088013002a257c17d8a3f0032290c3688023143a0d3c01040238a121b44329805e804303ac51540198bd6104200ac2fb0da23df4068801500323e143654019800e1b4400c8aed069a0d5c37286590bfa2c2c1948d5680333df4068904b012a2bc4724834d0fae0e6458740159efa03441ad801515da02541aa8e4904622b7a00acf7d01a20bec3688f8506aa0e6c5854013800e0c6434e86d113ce262431b8f7d01a2412c04a89ed1b2a0d6c3e0857d1381004600384d50a1a3b2446f84d508ea14840938f5d0bca11a435789a68017007405f80a501e5001e008800703d100262ec8001801200046a8800b047233bc00980151aaa) (ReplayFast.packedGroup 4 0x239449c82291301003e021800500120004003c10d028e23a2002c007001e002400082a10022001446d40118006000400482a1086e2362007c0070002013c47282a100110036027820880070024003800f00060024150800101ca23a2005c00d001300240548007000200a4026804b001600b4104834f005e19f4092832f06b2008c3ee81450e8a010c3e8805704e1002e009804c801300040148009006600ac1af85290091002601580010052001c1af80070a16013436784cb1f7e012c3cf8e4b1d360d3c017400180020abc0258003000205d4004814901ca010c41b84871e5e1b2c00589710152028c5108333017603444dc89e505b2322a005c4870d9603c4157800705ca3e547c2841901a200e400840098002002402984870086033c0034009827620dc4c0801709aa0072000c127003e00041ad804d001214a40a486d701ca010c4a68e530d9600d4165400986b600640264001803e00c449688050652009c02181491272144400a893d004a00f4004893308a2175c49a80010042002a013c031009e24e4072893d000600c200fc34d0062007c07283551279007e1a68031127214441aa8351007a3dfc49e8919089a09642f680710fce1ee431286410bae02a44994019800e003e00682a111ca0d341ad89491302413c19480af0fca)) (q (ReplayFast.packedGroup 1 0xc00480010292002c4724003801200040218005000e00340218005009e000c00480011272260427f801b0d9500360218005001a013c0018001001e) (ReplayFast.packedGroup 0 0x480030286))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25067 : (runProg 6 (evenMask 217) (s25067,get4 s25067 0) p25067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h56 h62 h70 h72 h78 h90 h94 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u80 := (R u16 Z777 16)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have good : Claims4 f s25067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3996 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u70 Z1124 70),(R Z5055 u124 124),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u109 Z1931 109),(R Z7144 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2839⟩,⟨⟨(R Z190 u72 72),Z4552,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u26 Z1308 26),(R Z5409 u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2175,(R Z7458 u94 94),Z2175,Z2175⟩,(R u109 Z3143 109)⟩,⟨⟨Z565,(R (R Z4798 u8 8) u72 72),Z565,Z565⟩,⟨Z1445,Z5701,Z1445,Z1445⟩,⟨(R u45 Z2330 45),(R Z7688 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3432⟩,⟨⟨Z991,(R (R Z4897 u8 8) u72 72),Z991,Z991⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6460 u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2576 49),Z3707⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4023 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1161,Z5252,Z1161,Z1161⟩,⟨(R u70 Z1985 70),(R Z7239 u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,(R u56 Z2861 56)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4620,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u26 Z1324 26),Z5524,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2222 43),(R Z7535 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3211⟩,⟨⟨(R Z617 u80 80),(R (R Z4818 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u95 Z1506 95),Z5753,(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7738 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3506⟩,⟨⟨Z1009,Z4954,Z1009,Z1009⟩,⟨Z1775,Z6682,Z1775,Z1775⟩,(R u56 Z2646 56),Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4104,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u95 Z1188 95),(R Z5282 u124 124),(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z2038,Z7411,Z2038,Z2038⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R Z347 u72 72),(R (R Z4740 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1388,Z5551,Z1388,Z1388⟩,⟨(R u43 Z2243 43),Z7595,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u62 Z3268 62)⟩,⟨⟨(R Z772 u80 80),(R (R Z4850 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u95 Z1604 95),(R Z5829 u124 124),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u113 Z2510 113),(R Z7782 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3575⟩,⟨⟨Z1032,Z4993,Z1032,Z1032⟩,⟨Z1841,(R Z6809 u94 94),Z1841,Z1841⟩,(R u49 Z2700 49),Z3859⟩⟩,⟨⟨⟨Z139,Z4472,Z139,Z139⟩,⟨(R Z1222 u8 8),(R Z5360 u124 124),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2076,Z7432,Z2076,Z2076⟩,(R Z3047 u124 124)⟩,⟨⟨Z500,(R (R Z4776 u8 8) u72 72),Z500,Z500⟩,⟨Z1418,Z5655,Z1418,Z1418⟩,⟨(R u45 Z2297 45),Z7641,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3300⟩,⟨⟨(R Z933 u90 90),(R (R Z4870 u8 8) u72 72),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u95 Z1620 95),Z6334,(R u95 Z1620 95),(R u95 Z1620 95)⟩,⟨(R u49 Z2528 49),Z7844,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3635⟩,⟨⟨Z1091,Z5016,Z1091,Z1091⟩,⟨Z1880,Z6879,Z1880,Z1880⟩,(R Z2783 u120 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4004 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1134,Z5203,Z1134,Z1134⟩,⟨Z1955,Z7191,Z1955,Z1955⟩,(R u56 Z2844 56)⟩,⟨⟨(R u1 Z207 1),Z4560,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u26 Z1312 26),(R Z5451 u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2179,Z7479,Z2179,Z2179⟩,(R u109 Z3151 109)⟩,⟨⟨(R u16 Z582 16),(R (R Z4803 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5714 u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7695,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3460⟩,⟨⟨Z995,Z4928,Z995,Z995⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6526,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2591 49),Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4029 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1175,Z5258,Z1175,Z1175⟩,⟨Z1990,(R Z7248 u94 94),Z1990,Z1990⟩,Z2893⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4648,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u26 Z1329 26),(R Z5529 u124 124),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R u107 Z2227 107),(R Z7569 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3236 u31 31)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z4823 u8 8) u72 72) u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u62 Z1523 62),Z5763,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨Z2435,Z7755,Z2435,Z2435⟩,Z3524⟩,⟨⟨Z1019,Z4961,Z1019,Z1019⟩,⟨Z1782,Z6738,Z1782,Z1782⟩,Z2670,Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4120,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u95 Z1192 95),(R Z5289 u124 124),(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨Z2047,Z7418,Z2047,Z2047⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R Z351 u72 72),(R (R Z4744 u8 8) u72 72),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1395,Z5561,Z1395,Z1395⟩,⟨(R u43 Z2247 43),(R Z7601 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u56 Z3273 56)⟩,⟨⟨(R u16 Z796 16),(R (R Z4854 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u95 Z1608 95),Z5856,(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u113 Z2514 113),(R Z7787 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3593⟩,⟨⟨Z1036,Z4997,Z1036,Z1036⟩,⟨Z1853,Z6825,Z1853,Z1853⟩,(R u113 Z2714 113),Z3863⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4494,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1238,Z5372,Z1238,Z1238⟩,⟨(R (R Z2098 u72 72) u120 120),Z7440,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,Z3070⟩,⟨⟨(R u43 Z519 43),(R (R Z4783 u8 8) u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1422,Z5664,Z1422,Z1422⟩,⟨(R u45 Z2301 45),Z7650,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z957,(R (R Z4876 u8 8) u72 72),Z957,Z957⟩,⟨Z1625,Z6402,Z1625,Z1625⟩,⟨(R u49 Z2532 49),Z7849,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3652⟩,⟨⟨Z1096,Z5024,Z1096,Z1096⟩,⟨Z1884,(R Z7073 u94 94),Z1884,Z1884⟩,(R u56 Z2793 56),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4010 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,Z5216,Z1148,Z1148⟩,⟨(R Z1967 u6 6),Z7201,(R Z1967 u6 6),(R Z1967 u6 6)⟩,(R u56 Z2849 56)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4572,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u26 Z1316 26),(R Z5461 u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2203,Z7488,Z2203,Z2203⟩,(R u62 Z3173 62)⟩,⟨⟨Z599,(R (R Z4807 u8 8) u72 72),Z599,Z599⟩,⟨Z1466,Z5726,Z1466,Z1466⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7703 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3489⟩,⟨⟨Z1001,Z4938,Z1001,Z1001⟩,⟨Z1746,(R Z6582 u94 94),Z1746,Z1746⟩,(R u113 Z2605 113),Z3722⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z4038 u8 8) u72 72) u124 124),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u95 Z1179 95),Z5263,(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨Z2018,(R Z7263 u94 94),Z2018,Z2018⟩,(R u113 Z2937 113)⟩,⟨⟨Z318,(R Z4698 u124 124),Z318,Z318⟩,⟨Z1362,Z5535,Z1362,Z1362⟩,⟨(R u107 Z2232 107),Z7575,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u95 Z3244 95)⟩,⟨⟨(R u109 Z659 109),(R (R Z4840 u8 8) u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z5776 u124 124),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R Z2484 u80 80),Z7762,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3546⟩,⟨⟨Z1023,Z4968,Z1023,Z1023⟩,⟨(R u107 Z1815 107),(R Z6784 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2678 u124 124),Z3800⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4234,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,Z5302,Z1201,Z1201⟩,⟨(R u56 Z2052 56),Z7422,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u43 Z3007 43)⟩,⟨⟨Z459,(R (R Z4750 u8 8) u72 72),Z459,Z459⟩,⟨(R u95 Z1403 95),(R Z5569 u124 124),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u43 Z2251 43),Z7619,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u62 Z3277 62)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4860 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u95 Z1612 95),Z6186,(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨(R u113 Z2518 113),(R Z7791 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3613⟩,⟨⟨Z1041,Z5004,Z1041,Z1041⟩,⟨Z1864,Z6844,Z1864,Z1864⟩,(R u113 Z2726 113),Z3873⟩⟩,⟨⟨⟨Z175,Z4512,Z175,Z175⟩,⟨(R (R Z1253 u72 72) u120 120),Z5384,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7444 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3076⟩,⟨⟨(R u107 Z545 107),(R (R Z4788 u8 8) u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1426 26),Z5679,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 Z2312 45),(R Z7657 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3339⟩,⟨⟨Z970,(R (R Z4882 u8 8) u72 72),Z970,Z970⟩,⟨Z1643,(R Z6414 u94 94),Z1643,Z1643⟩,(R u113 Z2552 113),Z3671⟩,⟨⟨Z1102,Z5031,Z1102,Z1102⟩,⟨Z1890,Z7103,Z1890,Z1890⟩,Z2807,(R (R Z3975 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4015 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1154,Z5247,Z1154,Z1154⟩,⟨(R u70 Z1976 70),Z7227,(R u70 Z1976 70),(R u70 Z1976 70)⟩,(R u56 Z2853 56)⟩,⟨⟨(R u65 Z232 65),Z4592,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1320 26),(R Z5491 u124 124),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2212 43),Z7507,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u62 Z3181 62)⟩,⟨⟨(R Z613 u80 80),(R (R Z4814 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1489 u31 31),Z5742,(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7728,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3498⟩,⟨⟨Z1005,Z4946,Z1005,Z1005⟩,⟨Z1768,(R Z6597 u94 94),Z1768,Z1768⟩,Z2626,Z3739⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4047 u8 8) u72 72),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u95 Z1183 95),Z5271,(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z2025,Z7292,Z2025,Z2025⟩,(R u62 (R u26 Z2959 26) 62)⟩,⟨⟨Z341,(R (R Z4735 u8 8) u72 72),Z341,Z341⟩,⟨(R Z1381 u31 31),Z5541,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u107 Z2239 107),Z7586,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3264⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R Z4844 u8 8) u72 72),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u95 Z1600 95),Z5802,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u113 Z2506 113),Z7766,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3569⟩,⟨⟨Z1027,Z4974,Z1027,Z1027⟩,⟨(R u107 Z1828 107),Z6796,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2682 49),Z3829⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4376,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u56 Z1210 56),Z5339,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2060,Z7428,Z2060,Z2060⟩,(R u43 Z3019 43)⟩,⟨⟨(R u78 Z486 78),(R (R Z4772 u8 8) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1414 26),(R Z5578 u124 124),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2272 107),Z7628,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u56 Z3281 56)⟩,⟨⟨Z906,(R (R (R Z4865 u8 8) u72 72) u124 124),Z906,Z906⟩,⟨(R u95 Z1616 95),Z6302,(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨Z2522,(R Z7796 u94 94),Z2522,Z2522⟩,Z3619⟩,⟨⟨Z1068,(R Z5009 u124 124),Z1068,Z1068⟩,⟨Z1873,(R Z6852 u94 94),Z1873,Z1873⟩,(R u62 (R u56 Z2749 56) 62),Z3877⟩⟩,⟨⟨⟨Z183,Z4532,Z183,Z183⟩,⟨(R Z1302 u90 90),Z5392,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7451,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u107 Z554 107),(R (R Z4792 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1431,(R Z5690 u124 124),Z1431,Z1431⟩,⟨(R u109 Z2325 109),Z7680,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3359⟩,⟨⟨Z986,(R (R Z4889 u8 8) u72 72),Z986,Z986⟩,⟨(R u95 Z1660 95),Z6434,(R u95 Z1660 95),(R u95 Z1660 95)⟩,(R u113 Z2556 113),Z3677⟩,⟨⟨Z1110,(R Z5044 u124 124),Z1110,Z1110⟩,⟨(R u109 Z1918 109),Z7132,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2835 u120 120),(R (R Z3984 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4001 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u70 Z1127 70),Z5198,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1939,Z7165,Z1939,Z1939⟩,(R u56 Z2841 56)⟩,⟨⟨(R Z192 u72 72),Z4554,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u26 Z1309 26),Z5443,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2176,(R Z7459 u94 94),Z2176,Z2176⟩,(R u109 Z3145 109)⟩,⟨⟨(R u16 Z576 16),(R (R Z4799 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1447,(R Z5706 u124 124),Z1447,Z1447⟩,⟨(R u45 Z2331 45),Z7692,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3433⟩,⟨⟨Z992,(R (R (R Z4902 u8 8) u72 72) u124 124),Z992,Z992⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6478,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2579 49),Z3708⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4024 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1164,Z5253,Z1164,Z1164⟩,⟨(R u70 Z1987 70),Z7244,(R u70 Z1987 70),(R u70 Z1987 70)⟩,(R u56 Z2862 56)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4626,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u26 Z1325 26),Z5525,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2224 43),(R Z7538 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3232⟩,⟨⟨Z618,(R (R Z4819 u8 8) u72 72),Z618,Z618⟩,⟨(R u95 Z1507 95),Z5755,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7739 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3517⟩,⟨⟨Z1016,Z4955,Z1016,Z1016⟩,⟨Z1779,Z6694,Z1779,Z1779⟩,(R u56 Z2647 56),Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4109 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u95 Z1189 95),Z5284,(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨Z2043,Z7413,Z2043,Z2043⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R Z348 u72 72),(R (R Z4741 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u95 Z1391 95),(R Z5556 u124 124),(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨(R u43 Z2244 43),Z7596,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u56 Z3269 56)⟩,⟨⟨(R u16 Z783 16),(R (R Z4851 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u95 Z1605 95),Z5831,(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u113 Z2511 113),(R Z7783 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3579⟩,⟨⟨Z1033,Z4994,Z1033,Z1033⟩,⟨Z1847,Z6814,Z1847,Z1847⟩,(R u113 Z2708 113),Z3860⟩⟩,⟨⟨⟨Z141,Z4476,Z141,Z141⟩,⟨Z1228,Z5362,Z1228,Z1228⟩,⟨Z2077,Z7433,Z2077,Z2077⟩,Z3063⟩,⟨⟨(R u78 Z503 78),(R (R Z4778 u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1419,Z5657,Z1419,Z1419⟩,⟨(R u45 Z2298 45),(R Z7643 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨(R Z934 u90 90),(R (R Z4871 u8 8) u72 72),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u95 Z1621 95),Z6336,(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R u49 Z2529 49),Z7845,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3639⟩,⟨⟨Z1093,(R Z5018 u124 124),Z1093,Z1093⟩,⟨Z1881,Z6880,Z1881,Z1881⟩,(R (R Z2784 u120 120) u126 126),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4006 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1137 70),(R Z5205 u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1964,Z7192,Z1964,Z1964⟩,(R u56 Z2845 56)⟩,⟨⟨(R u1 Z211 1),Z4566,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 Z1313 26),Z5453,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2197,Z7481,Z2197,Z2197⟩,(R Z3153 u126 126)⟩,⟨⟨Z589,(R (R Z4804 u8 8) u72 72),Z589,Z589⟩,⟨(R (R Z1463 u90 90) u124 124),Z5719,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7696,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3464⟩,⟨⟨Z996,Z4932,Z996,Z996⟩,⟨Z1731,Z6550,Z1731,Z1731⟩,(R u113 Z2602 113),Z3715⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4030 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u95 Z1176 95),Z5259,(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨Z1996,Z7253,Z1996,Z1996⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z4676,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R u26 Z1330 26),Z5531,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u107 Z2228 107),Z7572,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3237 u31 31)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4825 u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1524 26),(R Z5765 u124 124),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨Z2456,Z7757,Z2456,Z2456⟩,Z3531⟩,⟨⟨Z1020,(R Z4963 u124 124),Z1020,Z1020⟩,⟨Z1784,Z6779,Z1784,Z1784⟩,(R (R Z2675 u120 120) u124 124),Z3793⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4194,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1193,Z5291,Z1193,Z1193⟩,⟨Z2048,Z7419,Z2048,Z2048⟩,Z2999⟩,⟨⟨Z406,(R (R Z4745 u8 8) u72 72),Z406,Z406⟩,⟨(R u95 Z1397 95),(R Z5563 u124 124),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u43 Z2248 43),(R Z7602 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3274⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4856 u8 8) u72 72) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u95 Z1609 95),(R Z5867 u124 124),(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨(R u113 Z2515 113),(R Z7788 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3594⟩,⟨⟨Z1037,(R Z4999 u124 124),Z1037,Z1037⟩,⟨Z1858,Z6827,Z1858,Z1858⟩,(R u113 Z2718 113),Z3864⟩⟩,⟨⟨⟨Z165,Z4496,Z165,Z165⟩,⟨(R (R Z1250 u72 72) u120 120),Z5374,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R (R Z2099 u72 72) u120 120),Z7441,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,Z3073⟩,⟨⟨(R u43 Z522 43),(R (R Z4784 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1423,Z5667,Z1423,Z1423⟩,⟨(R u45 Z2307 45),(R Z7654 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3321⟩,⟨⟨Z959,(R (R Z4877 u8 8) u72 72),Z959,Z959⟩,⟨(R u16 Z1637 16),Z6404,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2549 113),Z7850,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3654⟩,⟨⟨Z1097,(R Z5026 u124 124),Z1097,Z1097⟩,⟨Z1885,Z7078,Z1885,Z1885⟩,(R u56 Z2795 56),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4011 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1149,(R Z5219 u124 124),Z1149,Z1149⟩,⟨(R Z1968 u6 6),Z7216,(R Z1968 u6 6),(R Z1968 u6 6)⟩,(R u56 Z2850 56)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4578 u124 124),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u26 Z1317 26),Z5463,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2204,(R Z7492 u94 94),Z2204,Z2204⟩,(R u62 Z3176 62)⟩,⟨⟨Z605,(R (R Z4808 u8 8) u72 72),Z605,Z605⟩,⟨Z1471,Z5727,Z1471,Z1471⟩,⟨(R u109 Z2360 109),(R Z7704 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3491⟩,⟨⟨Z1002,Z4940,Z1002,Z1002⟩,⟨Z1754,(R Z6586 u94 94),Z1754,Z1754⟩,(R u113 Z2614 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4039 u8 8) u72 72) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1180,(R Z5265 u124 124),Z1180,Z1180⟩,⟨Z2020,(R Z7264 u94 94),Z2020,Z2020⟩,Z2946⟩,⟨⟨Z320,(R Z4700 u124 124),Z320,Z320⟩,⟨Z1368,Z5536,Z1368,Z1368⟩,⟨(R u107 Z2233 107),Z7576,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u95 Z3246 95)⟩,⟨⟨(R u109 Z660 109),(R (R Z4841 u8 8) u72 72),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u62 Z1534 62),(R Z5780 u124 124),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R Z2485 u80 80),Z7763,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3563⟩,⟨⟨Z1024,Z4971,Z1024,Z1024⟩,⟨(R u107 Z1818 107),Z6788,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R (R Z2679 u120 120) u124 124),Z3818⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4236,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1203,(R Z5304 u124 124),Z1203,Z1203⟩,⟨Z2054,Z7423,Z2054,Z2054⟩,(R u43 Z3009 43)⟩,⟨⟨(R u26 Z469 26),(R (R Z4768 u8 8) u72 72),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u95 Z1404 95),Z5572,(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨(R u43 Z2252 43),Z7623,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u62 (R u56 Z3278 56) 62)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4861 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u95 Z1613 95),Z6227,(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨(R u113 Z2519 113),(R Z7792 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3614⟩,⟨⟨Z1044,Z5005,Z1044,Z1044⟩,⟨Z1867,Z6845,Z1867,Z1867⟩,Z2734,Z3874⟩⟩,⟨⟨⟨Z176,Z4516,Z176,Z176⟩,⟨(R u26 Z1255 26),(R Z5387 u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z7448,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z3077⟩,⟨⟨(R u107 Z547 107),(R (R Z4789 u8 8) u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1428 26),Z5681,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2314 109),(R Z7658 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3351⟩,⟨⟨Z983,(R (R Z4883 u8 8) u72 72),Z983,Z983⟩,⟨(R Z1647 u31 31),(R Z6416 u94 94),(R Z1647 u31 31),(R Z1647 u31 31)⟩,(R u113 Z2553 113),Z3672⟩,⟨⟨Z1104,(R Z5033 u124 124),Z1104,Z1104⟩,⟨(R u45 Z1892 45),(R Z7109 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2813,(R (R Z3976 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4016 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1155,Z5248,Z1155,Z1155⟩,⟨(R u70 Z1979 70),Z7228,(R u70 Z1979 70),(R u70 Z1979 70)⟩,(R u56 Z2856 56)⟩,⟨⟨(R u65 Z233 65),Z4600,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1321 26),(R Z5496 u124 124),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2213 43),Z7508,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u62 Z3182 62)⟩,⟨⟨(R Z614 u80 80),(R (R Z4815 u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1490 u31 31),(R Z5744 u124 124),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7732,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3500⟩,⟨⟨Z1006,Z4947,Z1006,Z1006⟩,⟨Z1771,(R Z6598 u94 94),Z1771,Z1771⟩,Z2628,Z3756⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4048 u8 8) u72 72),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1184,(R Z5274 u124 124),Z1184,Z1184⟩,⟨Z2026,Z7399,Z2026,Z2026⟩,(R u26 Z2962 26)⟩,⟨⟨Z343,(R (R Z4736 u8 8) u72 72),Z343,Z343⟩,⟨(R Z1383 u31 31),Z5543,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2240 107),(R Z7588 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u62 Z3265 62)⟩,⟨⟨Z724,(R (R (R Z4846 u8 8) u72 72) u124 124),Z724,Z724⟩,⟨(R u95 Z1601 95),Z5806,(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u113 Z2507 113),Z7768,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3570⟩,⟨⟨Z1028,(R Z4976 u124 124),Z1028,Z1028⟩,⟨Z1833,(R Z6797 u94 94),Z1833,Z1833⟩,(R u49 Z2687 49),Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4384,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u56 Z1214 56),Z5353,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 Z2061 56),Z7429,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u78 Z492 78),(R (R Z4773 u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1415 26),Z5580,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2273 107),Z7629,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u56 Z3282 56)⟩,⟨⟨(R Z930 u90 90),(R (R Z4867 u8 8) u72 72),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u95 Z1617 95),Z6304,(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u49 Z2524 49),Z7825,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3620⟩,⟨⟨Z1070,Z5011,Z1070,Z1070⟩,⟨Z1875,(R Z6854 u94 94),Z1875,Z1875⟩,(R u56 Z2750 56),Z3878⟩⟩,⟨⟨⟨Z187,Z4534,Z187,Z187⟩,⟨(R Z1304 u90 90),Z5403,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7455 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨(R u107 Z556 107),(R (R Z4793 u8 8) u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1432,Z5693,Z1432,Z1432⟩,⟨(R u109 Z2327 109),Z7682,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3384⟩,⟨⟨Z988,(R (R (R Z4891 u8 8) u72 72) u124 124),Z988,Z988⟩,⟨Z1669,Z6442,Z1669,Z1669⟩,(R u113 Z2557 113),Z3680⟩,⟨⟨Z1113,Z5046,Z1113,Z1113⟩,⟨(R u109 Z1924 109),(R Z7140 u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2836 u120 120),(R (R Z3986 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4002 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u70 Z1131 70),Z5199,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1943,Z7167,Z1943,Z1943⟩,(R u56 Z2842 56)⟩,⟨⟨(R Z193 u72 72),Z4556,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u26 Z1310 26),Z5446,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2177,(R Z7460 u94 94),Z2177,Z2177⟩,(R u109 Z3147 109)⟩,⟨⟨(R u16 Z577 16),(R (R Z4801 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1456,Z5709,Z1456,Z1456⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7693,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3437⟩,⟨⟨Z993,Z4925,Z993,Z993⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6480,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2588 49),Z3710⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4026 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1167,(R Z5255 u124 124),Z1167,Z1167⟩,⟨(R u70 Z1988 70),Z7246,(R u70 Z1988 70),(R u70 Z1988 70)⟩,(R u56 Z2864 56)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4628,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u26 Z1326 26),Z5526,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2225 43),Z7566,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3234 u31 31)⟩,⟨⟨(R u45 Z634 45),(R (R Z4820 u8 8) u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1517 u94 94),(R Z5758 u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7740 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3519⟩,⟨⟨Z1017,Z4958,Z1017,Z1017⟩,⟨Z1780,Z6710,Z1780,Z1780⟩,Z2652,Z3763⟩⟩,⟨⟨⟨Z88,(R Z4110 u124 124),Z88,Z88⟩,⟨Z1190,Z5286,Z1190,Z1190⟩,⟨Z2044,(R Z7414 u94 94),Z2044,Z2044⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R Z349 u72 72),(R (R Z4742 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u95 Z1393 95),Z5558,(R u95 Z1393 95),(R u95 Z1393 95)⟩,⟨(R u43 Z2245 43),(R Z7599 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3270⟩,⟨⟨(R u16 Z784 16),(R (R Z4852 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u95 Z1606 95),Z5842,(R u95 Z1606 95),(R u95 Z1606 95)⟩,⟨(R u113 Z2512 113),(R Z7784 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3589⟩,⟨⟨Z1034,Z4995,Z1034,Z1034⟩,⟨Z1849,(R Z6820 u94 94),Z1849,Z1849⟩,(R u113 Z2712 113),Z3861⟩⟩,⟨⟨⟨Z161,Z4482,Z161,Z161⟩,⟨Z1229,Z5367,Z1229,Z1229⟩,⟨Z2080,Z7434,Z2080,Z2080⟩,Z3065⟩,⟨⟨(R Z509 u90 90),(R (R Z4779 u8 8) u72 72),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1420,Z5658,Z1420,Z1420⟩,⟨(R u45 Z2299 45),Z7647,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨Z936,(R (R (R Z4873 u8 8) u72 72) u124 124),Z936,Z936⟩,⟨(R u95 Z1622 95),Z6342,(R u95 Z1622 95),(R u95 Z1622 95)⟩,⟨(R u49 Z2530 49),Z7846,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3641⟩,⟨⟨Z1094,Z5021,Z1094,Z1094⟩,⟨Z1882,Z6883,Z1882,Z1882⟩,(R (R Z2786 u120 120) u126 126),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4007 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1140 70),Z5214,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z1965 u6 6),(R Z7193 u94 94),(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R u56 Z2846 56)⟩,⟨⟨(R u1 Z213 1),Z4568,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1314 26),Z5456,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2201,Z7484,Z2201,Z2201⟩,(R u62 Z3169 62)⟩,⟨⟨Z593,(R (R Z4805 u8 8) u72 72),Z593,Z593⟩,⟨(R Z1464 u124 124),Z5720,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2356 109),(R Z7701 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3465⟩,⟨⟨Z997,(R Z4934 u124 124),Z997,Z997⟩,⟨Z1742,Z6554,Z1742,Z1742⟩,(R u113 Z2603 113),Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4031 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1177,Z5260,Z1177,Z1177⟩,⟨Z2006,Z7255,Z2006,Z2006⟩,(R u113 Z2924 113)⟩,⟨⟨Z300,(R Z4684 u124 124),Z300,Z300⟩,⟨(R u26 Z1333 26),Z5533,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u107 Z2229 107),Z7573,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3238⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4838 u8 8) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R Z5771 u124 124),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨Z2482,Z7759,Z2482,Z2482⟩,Z3540⟩,⟨⟨Z1021,Z4965,Z1021,Z1021⟩,⟨(R u43 Z1789 43),Z6780,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R Z2676 u120 120) u124 124),Z3794⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4218,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u95 Z1194 95),Z5298,(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨Z2049,Z7420,Z2049,Z2049⟩,(R u43 Z3002 43)⟩,⟨⟨(R u65 Z440 65),(R (R Z4746 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u95 Z1398 95),Z5565,(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨(R u43 Z2249 43),(R Z7603 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u62 (R u56 Z3275 56) 62)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4858 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u95 Z1610 95),Z5978,(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u113 Z2516 113),(R Z7789 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3595⟩,⟨⟨Z1039,Z5001,Z1039,Z1039⟩,⟨Z1862,(R Z6830 u94 94),Z1862,Z1862⟩,(R u113 Z2720 113),Z3866⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4502 u124 124),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5379 u124 124),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R Z2100 u72 72) u120 120),Z7442,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,Z3074⟩,⟨⟨(R u43 Z531 43),(R (R Z4785 u8 8) u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1424 26),Z5674,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 Z2309 45),(R Z7655 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3322⟩,⟨⟨Z960,(R (R Z4878 u8 8) u72 72),Z960,Z960⟩,⟨(R u16 Z1639 16),Z6406,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2550 113),Z7851,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3656⟩,⟨⟨Z1099,Z5028,Z1099,Z1099⟩,⟨Z1887,(R Z7086 u94 94),Z1887,Z1887⟩,(R u56 Z2796 56),(R (R Z3895 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4012 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1151,Z5221,Z1151,Z1151⟩,⟨(R Z1969 u6 6),Z7217,(R Z1969 u6 6),(R Z1969 u6 6)⟩,(R u56 Z2851 56)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4580 u124 124),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u26 Z1318 26),(R Z5485 u124 124),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2206,Z7497,Z2206,Z2206⟩,(R u62 Z3179 62)⟩,⟨⟨Z611,(R (R (R Z4810 u8 8) u72 72) u124 124),Z611,Z611⟩,⟨(R Z1487 u31 31),(R Z5729 u124 124),(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7725,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3495⟩,⟨⟨Z1003,Z4942,Z1003,Z1003⟩,⟨Z1755,(R Z6588 u94 94),Z1755,Z1755⟩,(R u113 Z2616 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4040 u8 8) u72 72) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1181,Z5268,Z1181,Z1181⟩,⟨Z2021,Z7288,Z2021,Z2021⟩,(R u26 Z2956 26)⟩,⟨⟨(R Z321 u8 8),Z4708,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1369,Z5537,Z1369,Z1369⟩,⟨(R u107 Z2234 107),Z7577,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u95 Z3252 95)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4842 u8 8) u72 72),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u62 (R u26 Z1537 26) 62),Z5782,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u49 Z2495 49),Z7764,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3564⟩,⟨⟨Z1025,Z4972,Z1025,Z1025⟩,⟨(R u107 Z1819 107),Z6789,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R Z2680 u120 120) u124 124),Z3826⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4242 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u56 Z1205 56),Z5306,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u56 Z2055 56),Z7424,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u43 Z3015 43)⟩,⟨⟨(R u26 Z475 26),(R (R Z4769 u8 8) u72 72),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1410,(R Z5574 u124 124),Z1410,Z1410⟩,⟨(R u107 Z2269 107),Z7625,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u62 (R u56 Z3279 56) 62)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4862 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u95 Z1614 95),Z6298,(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u113 Z2520 113),(R Z7793 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3615⟩,⟨⟨Z1064,Z5006,Z1064,Z1064⟩,⟨Z1869,Z6847,Z1869,Z1869⟩,(R u62 (R u56 Z2736 56) 62),Z3875⟩⟩,⟨⟨⟨Z181,Z4520,Z181,Z181⟩,⟨Z1293,Z5389,Z1293,Z1293⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7449,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3078⟩,⟨⟨(R u107 Z548 107),(R (R Z4790 u8 8) u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1429 26),Z5682,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u109 Z2323 109),(R Z7659 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3352⟩,⟨⟨Z984,(R (R Z4884 u8 8) u72 72),Z984,Z984⟩,⟨(R u95 Z1656 95),Z6422,(R u95 Z1656 95),(R u95 Z1656 95)⟩,(R u113 Z2554 113),Z3674⟩,⟨⟨Z1106,(R Z5039 u124 124),Z1106,Z1106⟩,⟨(R u45 Z1899 45),Z7114,(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2830,(R (R Z3982 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4019 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1158,Z5249,Z1158,Z1158⟩,⟨(R u70 Z1982 70),Z7236,(R u70 Z1982 70),(R u70 Z1982 70)⟩,(R u56 Z2858 56)⟩,⟨⟨(R u65 Z237 65),Z4604,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1322 26),(R Z5507 u124 124),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2214 43),(R Z7522 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u62 Z3183 62)⟩,⟨⟨Z615,(R (R Z4816 u8 8) u72 72),Z615,Z615⟩,⟨(R u95 Z1503 95),Z5746,(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7736 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3501⟩,⟨⟨Z1007,(R Z4949 u124 124),Z1007,Z1007⟩,⟨Z1772,(R Z6599 u94 94),Z1772,Z1772⟩,(R u56 Z2633 56),Z3758⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4054,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u95 Z1185 95),Z5277,(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z2032,(R Z7402 u94 94),Z2032,Z2032⟩,(R u62 (R u26 Z2965 26) 62)⟩,⟨⟨Z344,(R (R Z4737 u8 8) u72 72),Z344,Z344⟩,⟨(R Z1385 u31 31),Z5545,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2241 107),Z7592,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u62 (R u56 Z3266 56) 62)⟩,⟨⟨(R Z750 u31 31),(R (R Z4848 u8 8) u72 72),(R Z750 u31 31),(R Z750 u31 31)⟩,⟨(R u95 Z1602 95),Z5810,(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u113 Z2508 113),(R Z7778 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3572⟩,⟨⟨Z1030,Z4978,Z1030,Z1030⟩,⟨Z1837,Z6801,Z1837,Z1837⟩,(R u49 Z2688 49),Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4398,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u56 Z1216 56),Z5357,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2063 56),Z7430,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u78 Z496 78),(R (R Z4774 u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1416 26),(R Z5585 u124 124),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2275 107),Z7632,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3283⟩,⟨⟨(R Z931 u90 90),(R (R Z4868 u8 8) u72 72),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u95 Z1618 95),(R Z6314 u94 94),(R u95 Z1618 95),(R u95 Z1618 95)⟩,⟨(R u49 Z2525 49),Z7828,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3632⟩,⟨⟨Z1089,Z5012,Z1089,Z1089⟩,⟨Z1876,(R Z6855 u94 94),Z1876,Z1876⟩,(R (R Z2781 u120 120) u126 126),Z3879⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4536,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1305 u90 90),(R Z5405 u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2155,(R Z7456 u94 94),Z2155,Z2155⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R u107 Z557 107),(R (R Z4794 u8 8) u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1433,Z5697,Z1433,Z1433⟩,⟨(R u109 Z2328 109),Z7683,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3385⟩,⟨⟨Z989,(R (R Z4893 u8 8) u72 72),Z989,Z989⟩,⟨(R (R Z1677 u80 80) u94 94),Z6454,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,(R u113 Z2558 113),Z3683⟩,⟨⟨(R Z1119 u6 6),(R Z5048 u124 124),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u109 Z1925 109),(R Z7141 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2837 u120 120),(R (R Z3988 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4003 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u70 Z1133 70),Z5200,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1949,Z7172,Z1949,Z1949⟩,(R u56 Z2843 56)⟩,⟨⟨(R u1 Z206 1),Z4558,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1311 26),Z5447,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2178,Z7475,Z2178,Z2178⟩,(R u109 Z3150 109)⟩,⟨⟨Z579,(R (R Z4802 u8 8) u72 72),Z579,Z579⟩,⟨(R (R Z1461 u90 90) u124 124),Z5712,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2334 45),Z7694,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3439⟩,⟨⟨Z994,Z4926,Z994,Z994⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6486,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2590 49),Z3712⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4028 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1172 u31 31),Z5257,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R u70 Z1989 70),Z7247,(R u70 Z1989 70),(R u70 Z1989 70)⟩,(R u56 Z2866 56)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R Z4640 u124 124),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u26 Z1327 26),Z5527,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2226 107),Z7568,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3235 u31 31)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4821 u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1521,Z5762,Z1521,Z1521⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7750,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3521⟩,⟨⟨Z1018,Z4959,Z1018,Z1018⟩,⟨Z1781,Z6712,Z1781,Z1781⟩,Z2664,Z3767⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4111 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u95 Z1191 95),Z5287,(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨Z2046,Z7417,Z2046,Z2046⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R Z350 u72 72),(R (R Z4743 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1394,Z5560,Z1394,Z1394⟩,⟨(R u43 Z2246 43),(R Z7600 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3271⟩,⟨⟨(R u16 Z787 16),(R (R Z4853 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u95 Z1607 95),(R Z5854 u124 124),(R u95 Z1607 95),(R u95 Z1607 95)⟩,⟨(R u113 Z2513 113),(R Z7786 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3591⟩,⟨⟨Z1035,Z4996,Z1035,Z1035⟩,⟨Z1850,Z6824,Z1850,Z1850⟩,(R u113 Z2713 113),Z3862⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4484,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1232,Z5368,Z1232,Z1232⟩,⟨Z2086,(R Z7435 u94 94),Z2086,Z2086⟩,Z3067⟩,⟨⟨Z512,(R (R (R Z4781 u8 8) u72 72) u124 124),Z512,Z512⟩,⟨Z1421,Z5662,Z1421,Z1421⟩,⟨(R u45 Z2300 45),Z7648,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z941,(R (R Z4875 u8 8) u72 72),Z941,Z941⟩,⟨(R u95 Z1624 95),Z6350,(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨(R u49 Z2531 49),Z7848,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3651⟩,⟨⟨Z1095,Z5023,Z1095,Z1095⟩,⟨Z1883,Z7069,Z1883,Z1883⟩,Z2787,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4008 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1143 u94 94),Z5215,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1966 u6 6),Z7200,(R Z1966 u6 6),(R Z1966 u6 6)⟩,(R u56 Z2847 56)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4570,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u26 Z1315 26),Z5457,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2202,Z7485,Z2202,Z2202⟩,(R u62 Z3171 62)⟩,⟨⟨Z594,(R (R Z4806 u8 8) u72 72),Z594,Z594⟩,⟨(R (R Z1465 u90 90) u124 124),Z5724,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2357 109),(R Z7702 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3488⟩,⟨⟨Z999,Z4936,Z999,Z999⟩,⟨Z1745,Z6561,Z1745,Z1745⟩,(R u113 Z2604 113),Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4032 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1178,Z5262,Z1178,Z1178⟩,⟨Z2017,(R Z7261 u94 94),Z2017,Z2017⟩,(R u113 Z2928 113)⟩,⟨⟨Z315,Z4692,Z315,Z315⟩,⟨Z1360,Z5534,Z1360,Z1360⟩,⟨(R u107 Z2230 107),Z7574,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u95 Z3241 95)⟩,⟨⟨(R u109 Z657 109),(R (R Z4839 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u62 Z1528 62),Z5774,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R Z2483 u80 80),Z7761,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3545⟩,⟨⟨Z1022,Z4967,Z1022,Z1022⟩,⟨Z1807,Z6781,Z1807,Z1807⟩,(R Z2677 u120 120),Z3799⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4220,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1197,(R Z5300 u124 124),Z1197,Z1197⟩,⟨Z2051,Z7421,Z2051,Z2051⟩,(R u43 Z3005 43)⟩,⟨⟨Z455,(R (R (R Z4748 u8 8) u72 72) u124 124),Z455,Z455⟩,⟨(R u95 Z1399 95),Z5566,(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u43 Z2250 43),(R Z7604 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u62 Z3276 62)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4859 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u95 Z1611 95),Z6182,(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u113 Z2517 113),(R Z7790 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3596⟩,⟨⟨Z1040,Z5003,Z1040,Z1040⟩,⟨Z1863,(R Z6839 u94 94),Z1863,Z1863⟩,(R u113 Z2725 113),Z3868⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4504 u124 124),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5382,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R (R Z2101 u72 72) u120 120),Z7443,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,Z3075⟩,⟨⟨(R u107 Z542 107),(R (R Z4787 u8 8) u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1425 26),Z5675,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u45 Z2311 45),(R Z7656 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3325⟩,⟨⟨Z968,(R (R (R Z4880 u8 8) u72 72) u124 124),Z968,Z968⟩,⟨(R u16 Z1642 16),Z6410,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2551 113),Z7852,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3668⟩,⟨⟨Z1100,Z5030,Z1100,Z1100⟩,⟨Z1888,(R Z7098 u94 94),Z1888,Z1888⟩,(R u56 Z2797 56),(R (R Z3974 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4014 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1152,(R Z5232 u124 124),Z1152,Z1152⟩,⟨(R u70 Z1973 70),Z7225,(R u70 Z1973 70),(R u70 Z1973 70)⟩,(R u56 Z2852 56)⟩,⟨⟨(R u65 Z231 65),Z4588,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1319 26),Z5487,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2211 43),(R Z7503 u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u62 Z3180 62)⟩,⟨⟨(R Z612 u80 80),(R (R Z4812 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1488 u31 31),Z5738,(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7726,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3496⟩,⟨⟨Z1004,Z4943,Z1004,Z1004⟩,⟨Z1756,(R Z6594 u94 94),Z1756,Z1756⟩,(R u113 Z2617 113),Z3737⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4046 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u95 Z1182 95),Z5269,(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨Z2023,Z7289,Z2023,Z2023⟩,(R u62 Z2958 62)⟩,⟨⟨(R Z323 u8 8),(R (R Z4734 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1374,(R Z5539 u124 124),Z1374,Z1374⟩,⟨(R u107 Z2235 107),Z7578,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3258⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z4843 u8 8) u72 72),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u95 Z1599 95),(R Z5793 u124 124),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u49 Z2505 49),Z7765,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3566⟩,⟨⟨Z1026,Z4973,Z1026,Z1026⟩,⟨(R u107 Z1827 107),Z6794,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2681,Z3828⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4340,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u56 Z1208 56),(R Z5311 u124 124),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u56 Z2057 56),(R Z7425 u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u26 Z479 26),(R (R Z4770 u8 8) u72 72),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1413,Z5576,Z1413,Z1413⟩,⟨(R u107 Z2270 107),Z7626,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u62 Z3280 62)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4863 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u95 Z1615 95),Z6300,(R u95 Z1615 95),(R u95 Z1615 95)⟩,⟨(R u113 Z2521 113),(R Z7795 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3616⟩,⟨⟨Z1065,Z5007,Z1065,Z1065⟩,⟨Z1870,(R Z6851 u94 94),Z1870,Z1870⟩,(R u62 (R u56 Z2748 56) 62),Z3876⟩⟩,⟨⟨⟨Z182,Z4524,Z182,Z182⟩,⟨(R Z1301 u90 90),Z5391,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7450,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3105⟩,⟨⟨(R u107 Z551 107),(R (R Z4791 u8 8) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1430,(R Z5684 u124 124),Z1430,Z1430⟩,⟨(R u109 Z2324 109),Z7678,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3357⟩,⟨⟨Z985,(R (R (R Z4886 u8 8) u72 72) u124 124),Z985,Z985⟩,⟨(R u95 Z1658 95),Z6430,(R u95 Z1658 95),(R u95 Z1658 95)⟩,(R u113 Z2555 113),Z3675⟩,⟨⟨Z1108,Z5042,Z1108,Z1108⟩,⟨Z1913,Z7127,Z1913,Z1913⟩,(R Z2834 u120 120),(R (R Z3983 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4020 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1160,Z5250,Z1160,Z1160⟩,⟨(R u70 Z1984 70),Z7238,(R u70 Z1984 70),(R u70 Z1984 70)⟩,(R u56 Z2859 56)⟩,⟨⟨(R u65 Z239 65),(R Z4612 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1323 26),Z5521,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2217 43),(R Z7534 u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u62 Z3184 62)⟩,⟨⟨(R Z616 u80 80),(R (R Z4817 u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u95 Z1505 95),(R Z5751 u124 124),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7737 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3505⟩,⟨⟨Z1008,Z4951,Z1008,Z1008⟩,⟨Z1774,(R Z6600 u94 94),Z1774,Z1774⟩,(R u56 Z2645 56),Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4080,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1186,Z5279,Z1186,Z1186⟩,⟨Z2035,Z7406,Z2035,Z2035⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z346,(R (R Z4739 u8 8) u72 72),Z346,Z346⟩,⟨(R u95 Z1387 95),Z5546,(R u95 Z1387 95),(R u95 Z1387 95)⟩,⟨Z2242,Z7593,Z2242,Z2242⟩,(R u62 Z3267 62)⟩,⟨⟨(R u95 Z764 95),(R (R Z4849 u8 8) u72 72),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R u95 Z1603 95),(R Z5825 u124 124),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R u113 Z2509 113),(R Z7781 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3574⟩,⟨⟨Z1031,Z4991,Z1031,Z1031⟩,⟨Z1840,Z6808,Z1840,Z1840⟩,(R u49 Z2694 49),Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4400,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u56 Z1219 56),Z5358,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2066 56),Z7431,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u78 Z498 78),(R (R Z4775 u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1417 26),Z5654,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2277 107),Z7633,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u56 Z3284 56)⟩,⟨⟨Z932,(R (R Z4869 u8 8) u72 72),Z932,Z932⟩,⟨(R u95 Z1619 95),(R Z6316 u94 94),(R u95 Z1619 95),(R u95 Z1619 95)⟩,⟨(R u49 Z2526 49),Z7832,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3633⟩,⟨⟨Z1090,Z5013,Z1090,Z1090⟩,⟨Z1879,Z6876,Z1879,Z1879⟩,(R (R Z2782 u120 120) u126 126),Z3880⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4544 u124 124),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1306,Z5407,Z1306,Z1306⟩,⟨Z2170,(R Z7457 u94 94),Z2170,Z2170⟩,(R u45 Z3121 45)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4796 u8 8) u72 72) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1444,(R Z5699 u124 124),Z1444,Z1444⟩,⟨Z2329,Z7687,Z2329,Z2329⟩,Z3388⟩,⟨⟨Z990,(R (R (R Z4895 u8 8) u72 72) u124 124),Z990,Z990⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6458 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2574,Z3684⟩,⟨⟨Z1122,Z5050,Z1122,Z1122⟩,⟨(R u109 Z1930 109),(R Z7143 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2838 u120 120),(R (R Z3992 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25067 ok25067)
