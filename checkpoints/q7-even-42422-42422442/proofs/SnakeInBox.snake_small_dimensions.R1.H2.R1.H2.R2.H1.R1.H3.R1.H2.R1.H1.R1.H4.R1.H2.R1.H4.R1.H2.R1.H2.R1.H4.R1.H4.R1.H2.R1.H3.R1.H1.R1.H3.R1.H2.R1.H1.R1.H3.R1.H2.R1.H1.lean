import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s30212 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 57349) (lf 57349)) (node (lf 10551960982613777399822) (lf 86871619387416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 119311039013001) (lf 9298239993616737894484) (lf 119311039013001) (lf 119311039013001)) (node (lf 1876069) (lf 8707628904894762926116) (lf 1876069) (lf 1876069))) (node (node (lf 79791760605869320014209028) (lf 3539297) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31339370061863) (lf 954875276826345500) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405532717199) (lf 8559919828922833928200) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906726059) (lf 129749620342832) (lf 15906726059) (lf 15906726059))) (node (node (lf 113809185431691) (lf 426019) (lf 113809185431691) (lf 113809185431691)) (node (lf 11409866894) (lf 7527136365566029725736) (lf 11409866894) (lf 11409866894)) (node (lf 134704738771093) (lf 828739301008605196) (lf 134704738771093) (lf 134704738771093)) (lf 62129454063665)) (node (node (lf 116558232961156) (lf 9663905808) (lf 116558232961156) (lf 116558232961156)) (node (lf 2056371) (lf 1135039055815114804) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 114359142055956) (lf 1826971) (lf 1826971)) (lf 16980549869))) (node (node (node (lf 1335443) (lf 3211583) (lf 1335443) (lf 1335443)) (node (lf 123705863905425) (lf 105563317338136) (lf 123705863905425) (lf 123705863905425)) (node (lf 15772278987) (lf 14966423564) (lf 15772278987) (lf 15772278987)) (node (lf 15906676933) (lf 107763145932836) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793767399558) (lf 3408241) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 92919941079177) (lf 16912449564) (lf 92919941079177) (lf 92919941079177)) (node (lf 62127843434513) (lf 7231862342004387381256) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091627) (lf 16375513136) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44531361898509) (lf 927853686511222860) (lf 44531361898509) (lf 44531361898509)) (node (lf 11216124835161333661736) (lf 9371954888128416448552) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 778263) (lf 765699907113009166) (lf 778263) (lf 778263)) (lf 16443662515)) (node (node (lf 31337759301641) (lf 9297915697060171284496) (lf 31337759301641) (lf 31337759301641)) (node (lf 175926223028272) (lf 8855365002464456196160) (lf 175926223028272) (lf 175926223028272)) (node (lf 6241755165) (lf 11141382182) (lf 6241755165) (lf 6241755165)) (lf 3227907))) (node (node (node (lf 11074084997) (lf 3293509) (lf 11074084997) (lf 11074084997)) (node (lf 1400995) (lf 10603446300) (lf 1400995) (lf 1400995)) (node (lf 114912724082885) (lf 127557510103144) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781927) (lf 127554489745446) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143932939) (lf 3359103) (lf 42333143932939) (lf 42333143932939)) (node (lf 10994736873683535806474) (lf 1134993975837884446) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 132505178595529) (lf 134149546344456) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298240007368016167084) (lf 13959299134) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 88520417992841) (lf 1135023665269669972) (lf 88520417992841) (lf 88520417992841)) (node (lf 31339638464533) (lf 9298077842039919706156) (lf 31339638464533) (lf 31339638464533)) (node (lf 2023623) (lf 87970862841876) (lf 2023623) (lf 2023623)) (lf 1135041812513980628)) (node (node (lf 119309428007061) (lf 8265006115321614434320) (lf 119309428007061) (lf 119309428007061)) (node (lf 125907840344261) (lf 8265069196502723313736) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826975) (lf 130852622024752) (lf 1826975) (lf 1826975)) (lf 3293455))) (node (node (node (lf 13355786375) (lf 3391829) (lf 13355786375) (lf 13355786375)) (node (lf 1324080283297005574) (lf 1144008871808172060) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 8117504253868195217548) (lf 14161428530) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108474212521) (lf 8560172049193664806954) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95117487743109) (lf 1335324) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403915789) (lf 116558836432926) (lf 59926403915789) (lf 59926403915789)) (node (lf 8265082710607389065360) (lf 10738565132) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114718443) (lf 130857453863016) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013707411) (lf 17047249022) (lf 12013707411) (lf 12013707411)) (node (lf 135252279705766) (lf 12885426228) (lf 135252279705766) (lf 135252279705766)) (node (lf 14564270233) (lf 93468420816916) (lf 14564270233) (lf 14564270233)) (lf 2072827)) (node (node (lf 2080595979) (lf 113259361976336) (lf 2080595979) (lf 2080595979)) (node (lf 15503843527) (lf 123158993305676) (lf 15503843527) (lf 15503843527)) (node (lf 942183) (lf 13959954512) (lf 942183) (lf 942183)) (lf 3522845)))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 1106053) (lf 1106053)) (node (lf 8191075032088930599054) (lf 8855193843688383250456) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7969930299079227113608) (lf 131956428636256) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258149) (lf 936838887815643172) (lf 7047258149) (lf 7047258149))) (node (node (lf 84122371432581) (lf 3178857) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112241161) (lf 1135019264605519900) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125265038) (lf 8781289765007005958152) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224444023324234301610) (lf 13153894448) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671497359) (lf 918839882200645667) (lf 10671497359) (lf 10671497359)) (node (lf 15973269646) (lf 105564391079976) (lf 15973269646) (lf 15973269646)) (node (lf 134704470204565) (lf 97865930522636) (lf 134704470204565) (lf 134704470204565)) (lf 132507192107241)) (node (node (lf 1677910023) (lf 7379409277394614468624) (lf 1677910023) (lf 1677910023)) (node (lf 1581229) (lf 1144052852273938484) (lf 1581229) (lf 1581229)) (node (lf 1663131) (lf 134150351650836) (lf 1663131) (lf 1663131)) (lf 2089087))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 1008894837821472912) (lf 9298077831044803428376) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 42336231399437) (lf 14966489108) (lf 42336231399437) (lf 42336231399437)) (node (lf 15369543845) (lf 129753378816036) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885804043) (lf 3277173) (lf 2885804043) (lf 2885804043)) (node (lf 101716168319113) (lf 8855193846986918133790) (lf 101716168319113) (lf 101716168319113)) (node (lf 62128917192781) (lf 8560036922513145774088) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307900154029) (lf 114361155321906) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175837705) (lf 13691805772) (lf 26939175837705) (lf 26939175837705)) (node (lf 91882494649641645356941328) (lf 139649252048936) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 103367511432038938879508502) (lf 10738581518) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 68727329415253)) (node (node (lf 10330573028832560988180) (lf 8855211853688846254096) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953518240) (lf 8855392024062220468288) (lf 12953518240) (lf 12953518240)) (node (lf 16980386013) (lf 882798996190953514) (lf 16980386013) (lf 16980386013)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3424585) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338053) (lf 954855485616750620) (lf 29140078338053) (lf 29140078338053)) (node (lf 112713566560397) (lf 134155385176180) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454227529) (lf 828755793683021866) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 42334217707533) (lf 3506559) (lf 42334217707533) (lf 42334217707533)) (node (lf 1400971) (lf 105563719991326) (lf 1400971) (lf 1400971)) (node (lf 132505178595473) (lf 6272559594774731063308) (lf 132505178595473) (lf 132505178595473)) (node (lf 9298240007367613317292) (lf 129755526299716) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 114908697043081) (lf 15033172035) (lf 114908697043081) (lf 114908697043081)) (node (lf 11363446580124630417428) (lf 9298086849239174463532) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1777753) (lf 6272631656766815633428) (lf 1777753) (lf 1777753)) (lf 8523800679)) (node (node (lf 119309428007049) (lf 9371810759746200797200) (lf 119309428007049) (lf 119309428007049)) (node (lf 117111747289221) (lf 9298113886230101524552) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348696) (lf 11946688562) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457297))) (node (node (node (lf 1122313) (lf 3539285) (lf 1122313) (lf 1122313)) (node (lf 1384615) (lf 138546787024924) (lf 1384615) (lf 1384615)) (node (lf 8707854109071898083468) (lf 14161576004) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8855486620552901755048) (lf 9003056036550084984874) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 774698310208405636) (lf 954849988058832926) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739125925) (lf 131951999451166) (lf 130303739125925) (lf 130303739125925)) (node (lf 8855446076609772716176) (lf 7231862344203410636812) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 17114718415)) (node (node (lf 29139004465171) (lf 7822104113566684741648) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 13690830900) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 7674647256766074994708) (lf 761883) (lf 761883)) (lf 2056435)) (node (node (lf 1269907) (lf 123154966773776) (lf 1269907) (lf 1269907)) (node (lf 1646665) (lf 8855392031758801862734) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 15839002732) (lf 1990885) (lf 1990885)) (lf 3473695)))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 1597573) (lf 1597573)) (node (lf 999886538786652302) (lf 8264916047727113371672) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8560262142083443753096) (lf 139654083887216) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852564549) (lf 7674647265562168016932) (lf 7852564549) (lf 7852564549))) (node (node (lf 92919001391241) (lf 3342697) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833158153) (lf 13825064988) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750412365) (lf 765699906710355976) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722466349) (lf 13959299120) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13892706443) (lf 1080969474624847936) (lf 13892706443) (lf 13892706443)) (node (lf 35737416605713) (lf 9371864816135868874792) (lf 35737416605713) (lf 35737416605713)) (node (lf 9002984002601856041108) (lf 7674728317161321299980) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 132507124990184)) (node (node (lf 10268893319) (lf 8855148803294062952464) (lf 10268893319) (lf 10268893319)) (node (lf 16913006764) (lf 8855337980866691924032) (lf 16913006764) (lf 16913006764)) (node (lf 6510321749) (lf 936838893184614436) (lf 6510321749) (lf 6510321749)) (lf 14093884496544365527102))) (node (node (node (lf 1409392645) (lf 3473729) (lf 1409392645) (lf 1409392645)) (node (lf 1008911880453030032) (lf 131951596797976) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 59928820162573) (lf 14161281072) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927719) (lf 828753594659766310) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 828755251310133384) (lf 7822194193255813709854) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 53331750363153) (lf 97865662087176) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104396091597) (lf 134152364916786) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10035244958226898321416) (lf 13825065027) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1466515) (lf 11543150636) (lf 1466515) (lf 1466515)) (node (lf 2023641) (lf 101164599672846) (lf 2023641) (lf 2023641)) (lf 64328208916533)) (node (node (lf 101715094462613) (lf 927820693310439440) (lf 101715094462613) (lf 101715094462613)) (node (lf 1630403) (lf 123158187999296) (lf 1630403) (lf 1630403)) (node (lf 1135030266232471756) (lf 1098971778305130538) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3293449))) (node (node (node (lf 7231862348606289805445) (lf 3457357) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125905692598437) (lf 1134999473395925020) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912724033677) (lf 1044951123033391140) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282128667113555558440) (lf 11408900138) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81000833945388945089052676) (lf 9663963152) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 8855337962174994251806) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353741) (lf 81373255860236) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574799) (lf 8781695128555888640080) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 936828446616682632) (lf 16107044931) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416606375) (lf 9371900847131911159852) (lf 12416606375) (lf 12416606375)) (node (lf 6510288969) (lf 8707601874500905631764) (lf 6510288969) (lf 6510288969)) (lf 2089207)) (node (node (lf 7969822186296669536392) (lf 109960827043856) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8412670170696942895236) (lf 131954818023496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1013431976714764496) (lf 12349341752) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408153))) (node (node (node (lf 40133852209157) (lf 3539291) (lf 40133852209157) (lf 40133852209157)) (node (lf 1368199) (lf 1008911876090232860) (lf 1368199) (lf 1368199)) (node (lf 100949364644900102929465358) (lf 15973736558) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925227) (lf 134151828045866) (lf 1925227) (lf 1925227))) (node (node (lf 918828891648401540) (lf 13087522846) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15906218149) (lf 94569274638376) (lf 15906218149) (lf 15906218149)) (node (lf 1990867) (lf 90169349013516) (lf 1990867) (lf 1990867)) (lf 62129856946257)) (node (node (lf 46732801155093) (lf 756683904920027152) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953443865) (lf 13825065012) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007643) (lf 9002839851673342902292) (lf 1007643) (lf 1007643)) (lf 14020088513050675347548)) (node (node (lf 10478164980977407000588) (lf 139647641436176) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135754527527676485877828) (lf 123159127523406) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990887) (lf 6789149506826970382372) (lf 1990887) (lf 1990887)) (lf 3195173)))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 1597575) (lf 1597575)) (node (lf 106113677910161) (lf 1134990677303001112) (lf 106113677910161) (lf 106113677910161)) (node (lf 5302214667) (lf 1044951121154342920) (lf 5302214667) (lf 5302214667)) (node (lf 16443580645) (lf 8707691955289546227748) (lf 16443580645) (lf 16443580645))) (node (node (lf 6198790635083801870468) (lf 3309933) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57728186064937) (lf 15033171996) (lf 57728186064937) (lf 57728186064937)) (node (lf 62127843434569) (lf 1071944681372106760) (lf 62127843434569) (lf 62127843434569)) (node (lf 110016382146554406048989228) (lf 1071986461069115440) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7600770206283894702214) (lf 1135012670153392192) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 62126769446953) (lf 9298113868637915480104) (lf 62126769446953) (lf 62126769446953)) (node (lf 974937) (lf 9003074034455920082956) (lf 974937) (lf 974937)) (lf 132506990739664)) (node (node (lf 10671546503) (lf 7822176171160722800656) (lf 10671546503) (lf 10671546503)) (node (lf 174830805049374) (lf 8855355995265201438784) (lf 174830805049374) (lf 174830805049374)) (node (lf 6241820749) (lf 1098968479770247204) (lf 6241820749) (lf 6241820749)) (lf 140204511772894))) (node (node (node (lf 4630683653) (lf 3178821) (lf 4630683653) (lf 4630683653)) (node (lf 352291) (lf 900806791724777500) (lf 352291) (lf 352291)) (node (lf 100344827885064449117683724) (lf 116010826072120) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257831) (lf 101166210285606) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 3441021) (lf 13624500363) (lf 13624500363)) (node (lf 1044936279962468488) (lf 9371720695450234617886) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 123709085573325) (lf 114358336749576) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104127590573) (lf 127555697705016) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10035389090457605734408) (lf 14227767331) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64325255864371) (lf 7527172396562072010796) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728663) (lf 127552879132686) (lf 1728663) (lf 1728663)) (lf 139104664461525)) (node (node (lf 101715631349909) (lf 1143993478645448720) (lf 101715631349909) (lf 101715631349909)) (node (lf 97926681079912863791333380) (lf 7600977402648716738632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778271) (lf 107762877497392) (lf 778271) (lf 778271)) (lf 3244301))) (node (node (node (lf 2617368583) (lf 3440975) (lf 2617368583) (lf 2617368583)) (node (lf 1026915284316102818) (lf 927836086473162780) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 121509793800333) (lf 14161362986) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789404841) (lf 101166478721066) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81000834017453136398098436) (lf 10200834072) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59926403964941) (lf 9298077834343338311710) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085524113) (lf 882793497290637324) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192058063) (lf 130855843250256) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1204243) (lf 16913031292) (lf 1204243) (lf 1204243)) (node (lf 16577405095) (lf 138550008840236) (lf 16577405095) (lf 16577405095)) (node (lf 14564368585) (lf 6789167512429386874900) (lf 14564368585) (lf 14564368585)) (lf 8389615723)) (node (node (lf 2080612379) (lf 112159850332176) (lf 2080612379) (lf 2080612379)) (node (lf 5302181895) (lf 8855365009061525962828) (lf 5302181895) (lf 5302181895)) (node (lf 1013431976446263456) (lf 1071964474192019524) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391773))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 1008916274136809500) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405666967751) (lf 720652915320127496) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449960491) (lf 936849882931986480) (lf 7449960491) (lf 7449960491))) (node (node (lf 9961376916589078724614) (lf 11544059948) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11476983951) (lf 1080956277062271016) (lf 11476983951) (lf 11476983951)) (node (lf 102762974726248130400632900) (lf 6789167508031340363788) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 62129856716849)) (node (node (lf 117108257235077) (lf 918813493921284112) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288604825) (lf 14227767348) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810635) (lf 9932619796) (lf 1810635) (lf 1810635)) (lf 14020088513050675347548)) (node (node (lf 1279072873654419468) (lf 918817891967795224) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 114912455614601) (lf 139651802185806) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925315) (lf 765702099828031524) (lf 1925315) (lf 1925315)) (lf 3162407))))) (node (node (node (node (node (lf 90117) (lf 3195179) (lf 90117) (lf 90117)) (node (lf 10551960982613777367054) (lf 9371657641756916432920) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128107132035209) (lf 9372026969911710318676) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315726437) (lf 93469494558756) (lf 7315726437) (lf 7315726437))) (node (node (lf 84122371432583) (lf 3162467) (lf 84122371432583) (lf 84122371432583)) (node (lf 26940786663433) (lf 1008918473160097820) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125297862) (lf 8781280757807751200776) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846282987) (lf 134148203724848) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365063) (lf 1335348) (lf 87420906365063) (lf 87420906365063)) (node (lf 15973302438) (lf 7822284270745919422504) (lf 15973302438) (lf 15973302438)) (node (lf 134705007206597) (lf 936825693676109836) (lf 134705007206597) (lf 134705007206597)) (lf 13577312605488510795824)) (node (node (lf 116558434312324) (lf 1143993478645252112) (lf 116558434312324) (lf 116558434312324)) (node (lf 1400987) (lf 1144046255204073524) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 127553281785876) (lf 1728715) (lf 1728715)) (lf 16980549853))) (node (node (node (lf 1597587) (lf 3244351) (lf 1597587) (lf 1597587)) (node (lf 123708011454617) (lf 7822320290746845429784) (lf 123708011454617) (lf 123708011454617)) (node (lf 13893197963) (lf 116009215361044) (lf 13893197963) (lf 13893197963)) (node (lf 15906676901) (lf 8560226089090658467876) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454317793767399556) (lf 3457393) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447402149) (lf 17046683676) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750395977) (lf 8560027915313891016712) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057873101) (lf 7674674294856513683506) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 26939175854089) (lf 13690830883) (lf 26939175854089) (lf 26939175854089)) (node (lf 11216124826914660876304) (lf 131952670539816) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 974919) (lf 87970460073998) (lf 974919) (lf 974919)) (lf 16577880243)) (node (node (lf 31337759285257) (lf 774698304234946576) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441187619047669808) (lf 113262583201856) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369885) (lf 93469226172458) (lf 8389369885) (lf 8389369885)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 3342661) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 1134993975837704220) (lf 1466531) (lf 1466531)) (node (lf 130306155323595) (lf 129756533358700) (lf 130306155323595) (lf 130306155323595)) (node (lf 15503777959) (lf 129753513033766) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559941) (lf 3383707) (lf 15944059559941) (lf 15944059559941)) (node (lf 10994736873683535806474) (lf 7379562407478526738462) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912858284177) (lf 720654015100207116) (lf 114912858284177) (lf 114912858284177)) (node (lf 8855504637150434525356) (lf 15838576702) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 114908697059465) (lf 1144030864524427348) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864357) (lf 7822347323339725979692) (lf 64325255864357) (lf 64325255864357)) (node (lf 1630359) (lf 936836693356052500) (lf 1630359) (lf 1630359)) (lf 138554908639444)) (node (node (lf 101715631349897) (lf 8855301925681393827856) (lf 101715631349897) (lf 101715631349897)) (node (lf 125908377215173) (lf 8855365006862502707272) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843297) (lf 134151156957232) (lf 1843297) (lf 1843297)) (lf 3375377))) (node (node (node (lf 11208351879) (lf 3424597) (lf 11208351879) (lf 11208351879)) (node (lf 1324114368224616482) (lf 112155286732828) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 8707800064226900869260) (lf 14966734898) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789159081) (lf 8707746001783609655338) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112709673787525) (lf 548892) (lf 112709673787525) (lf 112709673787525)) (node (lf 11068532859376786243596) (lf 9298113863140357341214) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8855378520966094717072) (lf 6272631652368769122316) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16040943823) (lf 134155988795496) (lf 16040943823) (lf 16040943823))) (node (node (lf 7748434236364146507923) (lf 684626310076760080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135252279705750) (lf 13422362676) (lf 135252279705750) (lf 135252279705750)) (node (lf 1008925627771322520) (lf 936830091722620948) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 17114816755)) (node (node (lf 10671579283) (lf 9371873810140984098832) (lf 10671579283) (lf 10671579283)) (node (lf 13893165191) (lf 131955086458956) (lf 13893165191) (lf 13893165191)) (node (lf 106994141370981130044981282) (lf 1071984265401319528) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007)))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 1138821) (lf 1138821)) (node (lf 999887088878043286) (lf 92369177608216) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8560226109437932765320) (lf 138553498501216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852630117) (lf 1044925280483147812) (lf 7852630117) (lf 7852630117))) (node (node (lf 92919001325701) (lf 3211625) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339370061861) (lf 1144026463994478620) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092016033906830) (lf 7674512142180183867400) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 1044949469739221040) (lf 1941613) (lf 1941613))) (node (node (lf 113810124972175) (lf 918839888039215168) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416605737) (lf 7822320299542938452008) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406084) (lf 8707691942095406694412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132507192107217)) (node (node (lf 2080563207) (lf 7526983229984559317008) (lf 2080563207) (lf 2080563207)) (node (lf 2072769) (lf 7527172407557188288576) (lf 2072769) (lf 2072769)) (node (lf 2056347) (lf 765702107344224292) (lf 2056347) (lf 2056347)) (lf 69826975227967))) (node (node (node (lf 1409359877) (lf 3375425) (lf 1409359877) (lf 1409359877)) (node (lf 1008911880453079192) (lf 113259898847256) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 59928551710733) (lf 116009483894820) (lf 59928551710733) (lf 59928551710733)) (node (lf 9003074085041038983332) (lf 130852890460196) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160357) (lf 92369580261406) (lf 128105521160357) (lf 128105521160357)) (node (lf 53331750395921) (lf 91268592222216) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091621) (lf 127555295051826) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44531361882121) (lf 954876381639639118) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 918828887084269612) (lf 1466419) (lf 1466419)) (node (lf 1777875) (lf 90169483231246) (lf 1777875) (lf 1777875)) (lf 68727329415221)) (node (node (lf 10330573028832560988168) (lf 94567664025616) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 565315) (lf 116561118134336) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 936842191719497770) (lf 14832804045) (lf 14832804045)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3539273) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 1008898681950502940) (lf 55528894341157) (lf 55528894341157)) (node (lf 130305886871693) (lf 1728672) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129453998121) (lf 93462649503786) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 42333143932933) (lf 3539327) (lf 42333143932933) (lf 42333143932933)) (node (lf 1925291) (lf 9371810767442782191646) (lf 1925291) (lf 1925291)) (node (lf 123709085556937) (lf 666609713886167052) (lf 123709085556937) (lf 123709085556937)) (node (lf 1957999) (lf 130855037943876) (lf 1957999) (lf 1957999))) (node (node (lf 114909770817677) (lf 15033983072) (lf 114909770817677) (lf 114909770817677)) (node (lf 11363716797751741530132) (lf 8265096202707324796972) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6510288981) (lf 738671705970737172) (lf 6510288981) (lf 6510288981)) (lf 17114783987)) (node (node (lf 6789122479188201341064) (lf 7527172381168909221904) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8412670172896167502018) (lf 9371900862525073948744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457348688) (lf 936849888300892216) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490065))) (node (node (node (lf 13745036271623) (lf 3473751) (lf 13745036271623) (lf 13745036271623)) (node (lf 11342766215) (lf 139646432870428) (lf 11342766215) (lf 11342766215)) (node (lf 1695823) (lf 14966980688) (lf 1695823) (lf 1695823)) (node (lf 1049465172316979368) (lf 127554758180906) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918813498284261508) (lf 10603487262) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11611234445) (lf 9298239963929923944478) (lf 11611234445) (lf 11611234445)) (node (lf 696403) (lf 7674584201973245181964) (lf 696403) (lf 696403)) (lf 9372026984762366017742)) (node (node (lf 15944596496389) (lf 83572547584016) (lf 15944596496389) (lf 15944596496389)) (node (lf 35737953542185) (lf 1135019264605519924) (lf 35737953542185) (lf 35737953542185)) (node (lf 679963) (lf 97866467393556) (lf 679963) (lf 679963)) (lf 2056427)) (node (node (lf 1269899) (lf 131951059927056) (lf 1269899) (lf 1269899)) (node (lf 57729796874309) (lf 116562057658446) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876163) (lf 15973220462) (lf 1876163) (lf 1876163)) (lf 3490079)))) (node (node (node (node (lf 1138823) (lf 3244337) (lf 1138823) (lf 1138823)) (node (lf 88521357598865) (lf 94568200896536) (lf 88521357598865) (lf 88521357598865)) (node (lf 1663051) (lf 139654889193596) (lf 1663051) (lf 1663051)) (node (lf 7852564517) (lf 97867541135396) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187435657) (lf 3178861) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999397) (lf 1135020364117164060) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843434573) (lf 87970057420808) (lf 62127843434573) (lf 62127843434573)) (node (lf 68726792429645) (lf 1062977062656868400) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10671480967) (lf 1080971125838446656) (lf 10671480967) (lf 10671480967)) (node (lf 62126769446957) (lf 113260972589096) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002017000365523092) (lf 107761535320076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1085498367919587536)) (node (node (lf 1253527) (lf 86871082516496) (lf 1253527) (lf 1253527)) (node (lf 69823350956063) (lf 109964048269376) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321741) (lf 1044925284241702948) (lf 6510321741) (lf 6510321741)) (lf 14093884494345342271550))) (node (node (node (lf 2483134469) (lf 3506497) (lf 2483134469) (lf 2483134469)) (node (lf 1335331) (lf 138548666662936) (lf 1335331) (lf 1335331)) (node (lf 59928551661581) (lf 14966587440) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927463) (lf 1044926379994775590) (lf 16040927463) (lf 16040927463))) (node (node (lf 10403045515) (lf 3375485) (lf 10403045515) (lf 10403045515)) (node (lf 1044936279962468516) (lf 8264916051025648255006) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 62127843385361) (lf 101164197019656) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104396091565) (lf 12348538936) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10035389073414974177288) (lf 13826023502) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1990835) (lf 1135001672419278892) (lf 1990835) (lf 1990835)) (node (lf 1777815) (lf 8781532962685419290638) (lf 1777815) (lf 1777815)) (lf 13724936101522781798452)) (node (node (lf 101715631349911) (lf 1080943082922737680) (lf 101715631349911) (lf 101715631349911)) (node (lf 1663171) (lf 131954281152576) (lf 1663171) (lf 1663171)) (node (lf 794719) (lf 11409817642) (lf 794719) (lf 794719)) (lf 3326217))) (node (node (node (lf 1006706695) (lf 3490125) (lf 1006706695) (lf 1006706695)) (node (lf 125905424130181) (lf 1144006672784883740) (lf 125905424130181) (lf 125905424130181)) (node (lf 130306960662733) (lf 14161313828) (lf 130306960662733) (lf 130306960662733)) (node (lf 13282160193960348811304) (lf 8707664936990316838954) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 81000834017446539126980612) (lf 10939924496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416811) (lf 109961766567966) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709085556881) (lf 738678309214519308) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826438324303) (lf 127557308317776) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 936836693155233932) (lf 16107724912) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12416606359) (lf 123156845821996) (lf 12416606359) (lf 12416606359)) (node (lf 6510288921) (lf 90169885884436) (lf 6510288921) (lf 6510288921)) (lf 2023655)) (node (node (lf 7969822190145161576584) (lf 7600977371862391160848) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8412670172895966150788) (lf 138551887888456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8302034753247350751392) (lf 107762877497406) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3424537))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 22541666230281) (lf 22541666230281)) (node (lf 1892519) (lf 12885426204) (lf 1892519) (lf 1892519)) (node (lf 100949364644900102929432590) (lf 16375513171) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976939) (lf 936846584397054000) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 13087604776) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 864783491727261736) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728659) (lf 91268860657676) (lf 1728659) (lf 1728659)) (lf 62129856946225)) (node (node (lf 29139004465157) (lf 79168327090192) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953526441) (lf 1135020364117164084) (lf 12953526441) (lf 12953526441)) (node (lf 104576584825608356753915930) (lf 101165002326036) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1711436586065756268)) (node (node (lf 1279072873654468628) (lf 711652306021744664) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 99135164195684672269221896) (lf 131955220676686) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892547) (lf 7674593222366639472676) (lf 1892547) (lf 1892547)) (lf 3227941)))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 1204363) (lf 1204363)) (node (lf 123705863954577) (lf 7527136356769936703512) (lf 123705863954577) (lf 123705863954577)) (node (lf 13893214411) (lf 14966390792) (lf 13893214411) (lf 13893214411)) (node (lf 15638241477) (lf 101166076067876) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379382255801213173892) (lf 3342701) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128457) (lf 16107044892) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535523123217) (lf 10738532360) (lf 44535523123217) (lf 44535523123217)) (node (lf 110016824881924623630434348) (lf 1099008059235991600) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1187857) (lf 918844288233209928) (lf 1187857) (lf 1187857)) (node (lf 62125695639569) (lf 8855446054063609479208) (lf 62125695639569) (lf 62125695639569)) (node (lf 729111) (lf 129751768203276) (lf 729111) (lf 729111)) (lf 7852679219)) (node (node (lf 1302679) (lf 8264898028930557345808) (lf 1302679) (lf 1302679)) (node (lf 1581121) (lf 112163071557696) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 11007164452) (lf 8389369941) (lf 8389369941)) (lf 140204511707358))) (node (node (node (lf 4630814725) (lf 3195205) (lf 4630814725) (lf 4630814725)) (node (lf 417827) (lf 918821190502694940) (lf 417827) (lf 417827)) (node (lf 100344827939109294114947084) (lf 122607895838776) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577847527) (lf 107763280150566) (lf 16577847527) (lf 16577847527))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1044936279962452104) (lf 954849988058710046) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 132505178595533) (lf 9003056017858387312648) (lf 132505178595533) (lf 132505178595533)) (node (lf 130307497500845) (lf 129754720993336) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 79724190736521) (lf 14228414548) (lf 79724190736521) (lf 79724190736521)) (node (lf 29140480991253) (lf 109962706092076) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827015) (lf 129751902421006) (lf 1827015) (lf 1827015)) (lf 138554908754148)) (node (node (lf 119307817394325) (lf 7379562399781945344016) (lf 119307817394325) (lf 119307817394325)) (node (lf 97926681115941660810297348) (lf 8265060189303468556360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843423) (lf 114359947362352) (lf 1843423) (lf 1843423)) (lf 3293453))) (node (node (node (lf 9597689991) (lf 3457359) (lf 9597689991) (lf 9597689991)) (node (lf 8412490009117514285188) (lf 1080958476085461020) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130305886822541) (lf 14966669354) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108608430249) (lf 1062942977796063274) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 95117487743115) (lf 10201096216) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055082509) (lf 8265069173412979130398) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178546321) (lf 936836692819181580) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194343) (lf 134154378182736) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 17046683683) (lf 3422724115) (lf 3422724115)) (node (lf 12013854871) (lf 139649520484396) (lf 12013854871) (lf 12013854871)) (node (lf 14564368537) (lf 765693304674533396) (lf 14564368537) (lf 14564368537)) (lf 8523833459)) (node (node (lf 1946378259) (lf 9298077826646756917264) (lf 1946378259) (lf 1946378259)) (node (lf 13893181639) (lf 113263388508236) (lf 13893181639) (lf 13893181639)) (node (lf 843877) (lf 13154648132) (lf 843877) (lf 843877)) (lf 3440925))) (node (node (node (lf 79791760605864921497911300) (lf 3473761) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833174565) (lf 1080973869248479260) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405666967695) (lf 6051162634893771505672) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040960235) (lf 1044936275599491120) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593089371192508422) (lf 13087637548) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040419495) (lf 11274715176) (lf 16040419495) (lf 16040419495)) (node (lf 102762089264516544363790356) (lf 8707628891700623392780) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 62129722695761)) (node (node (lf 83572884127876) (lf 927820693310242832) (lf 83572884127876) (lf 83572884127876)) (node (lf 105565532782744) (lf 1135023662652096564) (lf 105565532782744) (lf 105565532782744)) (node (lf 2056413) (lf 7674728321559367811092) (lf 2056413) (lf 2056413)) (lf 1711436585663037532)) (node (node (lf 1302559) (lf 1080947480969052184) (lf 1302559) (lf 1302559)) (node (lf 128106595147913) (lf 123159530176596) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990851) (lf 6789167521225479897124) (lf 1990851) (lf 1990851)) (lf 3211559))))) (node (node (node (node (node (lf 90119) (lf 3244331) (lf 90119) (lf 90119)) (node (lf 88521357615247) (lf 756688303771942936) (lf 88521357615247) (lf 88521357615247)) (node (lf 128107668906121) (lf 138552693194836) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852597349) (lf 828752495148138532) (lf 7852597349) (lf 7852597349))) (node (node (lf 92919001325703) (lf 3309923) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727649128487) (lf 1080976068271767580) (lf 57727649128487) (lf 57727649128487)) (node (lf 8191291231262545068174) (lf 76974940848136) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943819) (lf 507952) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956871) (lf 548916) (lf 9731956871) (lf 9731956871)) (node (lf 130853293572238) (lf 8265006128515753967656) (lf 130853293572238) (lf 130853293572238)) (node (lf 121510330671253) (lf 9395634188) (lf 121510330671253) (lf 121510330671253)) (lf 13577312605488242360368)) (node (node (lf 1677910035) (lf 711647909451644944) (lf 1677910035) (lf 1677910035)) (node (lf 2056363) (lf 16912449588) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 9003074038853966594068) (lf 2056403) (lf 2056403)) (lf 16980484317))) (node (node (node (lf 7158066364012550996100) (lf 3277119) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454609) (lf 109961363914776) (lf 123708011454609) (lf 123708011454609)) (node (lf 8634004080183119200394) (lf 122606285127700) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443547845) (lf 114360215797796) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 101716168335497) (lf 7084306415907579953182) (lf 101716168335497) (lf 101716168335497)) (node (lf 62127843418185) (lf 90169080578056) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873069) (lf 101167015591986) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361898505) (lf 13691543628) (lf 44531361898505) (lf 44531361898505)) (node (lf 11216124835161333661712) (lf 9298239969427482083368) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 581655) (lf 936836692953399310) (lf 581655) (lf 581655)) (lf 9224480056519836713138)) (node (node (lf 10330428896601853558792) (lf 7379472327789397770256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 175926222979120) (lf 9298086860234290741312) (lf 175926222979120) (lf 175926222979120)) (node (lf 15101305045) (lf 801734202898137130) (lf 15101305045) (lf 15101305045)) (lf 3293443))) (node (node (node (lf 10000375941) (lf 3375433) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 1144001175226662940) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 129757338665068) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266164902) (lf 134151559610406) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (node (lf 1342130965958639626) (lf 7527136360068471586846) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 132506252353743) (lf 8781289767206029213708) (lf 132506252353743) (lf 132506252353743)) (node (lf 9298240007368015970476) (lf 114362363281476) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 114909770817679) (lf 15033172003) (lf 114909770817679) (lf 114909770817679)) (node (lf 64325255864341) (lf 8855364991469339918380) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023575) (lf 1098966279941685268) (lf 2023575) (lf 2023575)) (lf 2023543)) (node (node (lf 119307817394313) (lf 105562780467216) (lf 119307817394313) (lf 119307817394313)) (node (lf 117111478853765) (lf 113263120072776) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 1310768) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408145))) (node (node (node (lf 13356032135) (lf 3473749) (lf 13356032135) (lf 13356032135)) (node (lf 10847144904496058220550) (lf 131948911951900) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854109071898132620) (lf 14161477688) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080992019110461640) (lf 107763548586026) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112711552868493) (lf 1597468) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611234469) (lf 9371900839435329765406) (lf 11611234469) (lf 11611234469)) (node (lf 8855446076609906966672) (lf 738667307924226060) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114718439) (lf 130857722298476) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 7084234350616960499728) (lf 1220629) (lf 1220629)) (node (lf 135252279607446) (lf 927853678659469364) (lf 135252279607446) (lf 135252279607446)) (node (lf 761931) (lf 1062930883168043028) (lf 761931) (lf 761931)) (lf 17114816747)) (node (node (lf 10671579275) (lf 116557896908816) (lf 10671579275) (lf 10671579275)) (node (lf 15503777927) (lf 138552156323916) (lf 15503777927) (lf 15503777927)) (node (lf 1892581) (lf 1099005863165591656) (lf 1892581) (lf 1892581)) (lf 3408159)))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 1204357) (lf 1204357)) (node (lf 999887088878043278) (lf 9297915701458217795608) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 8560262138234951729288) (lf 139653010145376) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693637) (lf 1062939679261065252) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370117) (lf 3228009) (lf 110511187370117) (lf 110511187370117)) (node (lf 26940786647049) (lf 1008919572671741980) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712209) (lf 81372987424776) (lf 1712209) (lf 1712209)) (node (lf 68727060930637) (lf 1062963868517138480) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892722831) (lf 918839882200670272) (lf 13892722831) (lf 13892722831)) (node (lf 26941055115281) (lf 109962437656616) (lf 26941055115281) (lf 26941055115281)) (node (lf 8117540287063797563540) (lf 101164465455116) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 132507192074449)) (node (node (lf 10268893331) (lf 7600770206279531741200) (lf 10268893331) (lf 10268893331)) (node (lf 2072749) (lf 7600959383852160712768) (lf 2072749) (lf 2072749)) (node (lf 9224371956932425629850) (lf 90170691289124) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884496544902529118))) (node (node (node (lf 2483101701) (lf 3408193) (lf 2483101701) (lf 2483101701)) (node (lf 1008911880453079184) (lf 116558433779736) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 59928820162629) (lf 122606553661476) (lf 59928820162629) (lf 59928820162629)) (node (lf 1892455) (lf 134151425392676) (lf 1892455) (lf 1892455))) (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 128104447385737) (lf 9297915704756752678942) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843418129) (lf 1044909887320358920) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057823949) (lf 129754318340146) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44533509398541) (lf 13825064995) (lf 44533509398541) (lf 44533509398541)) (node (lf 11289920812058490978322) (lf 954857684640104492) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1827033) (lf 93468018163726) (lf 1827033) (lf 1827033)) (lf 68727329300533)) (node (node (lf 10330573028832560971784) (lf 9297933711458680799248) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 581699) (lf 9371900858127027437632) (lf 581699) (lf 581699)) (node (lf 16980353237) (lf 1044928582776586282) (lf 16980353237) (lf 16980353237)) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3375437) (lf 13221666949) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 1080956277062172700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 121510062301381) (lf 1826976) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282160193960349040680) (lf 882798990016774186) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 42334217805837) (lf 116559171977283) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 7600959365160463040542) (lf 1417261) (lf 1417261)) (node (lf 132505178579145) (lf 7231790286609372577804) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574827) (lf 134153572876356) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 114909770817673) (lf 16107044899) (lf 114909770817673) (lf 114909770817673)) (node (lf 11363716796102272647188) (lf 8855392013067104190508) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5973385289) (lf 7231862348601457147924) (lf 5973385289) (lf 5973385289)) (lf 2023667)) (node (node (lf 7969714099905612644488) (lf 7822320286348798918672) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 7822338331541218279556) (lf 8855446071655795523656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457315920) (lf 1062950677867495480) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522833))) (node (node (node (lf 40133852209159) (lf 3359067) (lf 40133852209159) (lf 40133852209159)) (node (lf 11342766215) (lf 927847081589604380) (lf 11342766215) (lf 11342766215)) (node (lf 100949364644900102929465414) (lf 15571083368) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080992019110232232) (lf 9003074050948594499626) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 918828891648401546) (lf 10940039198) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 15906218155) (lf 138549069316126) (lf 15906218155) (lf 15906218155)) (node (lf 1745107) (lf 8707601870102859120652) (lf 1745107) (lf 1745107)) (lf 1974385)) (node (node (lf 29139004497941) (lf 9297843639466133225488) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953542169) (lf 1144026463994478644) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007691) (lf 7674674278363839266836) (lf 1007691) (lf 1007691)) (lf 2072701)) (node (node (lf 15944730714125) (lf 9298239956233342550032) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120437257) (lf 9371900865823608832078) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876131) (lf 16375873652) (lf 1876131) (lf 1876131)) (lf 3522847)))) (node (node (node (node (lf 1204359) (lf 3162419) (lf 1204359) (lf 1204359)) (node (lf 106113677910169) (lf 9371720692151699734552) (lf 106113677910169) (lf 106113677910169)) (node (lf 5302231115) (lf 116009215262728) (lf 5302231115) (lf 5302231115)) (node (lf 6778560549) (lf 7674674287159932289060) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261177481) (lf 3195245) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727112224777) (lf 1080980466318344220) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523155985) (lf 936836692550746120) (lf 44535523155985) (lf 44535523155985)) (node (lf 68726792233005) (lf 1071984262045827120) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13892706439) (lf 12886237248) (lf 13892706439) (lf 13892706439)) (node (lf 62125695672337) (lf 9298086847040151207976) (lf 62125695672337) (lf 62125695672337)) (node (lf 729171) (lf 114358605185036) (lf 729171) (lf 729171)) (lf 132507124990160)) (node (node (lf 10671546515) (lf 9297870661063897497616) (lf 10671546515) (lf 10671546515)) (node (lf 174826644299806) (lf 7600977398250670227520) (lf 174826644299806) (lf 174826644299806)) (node (lf 8389402717) (lf 1062939682751217700) (lf 8389402717) (lf 8389402717)) (lf 115457101795695841518534718))) (node (node (node (lf 4630618117) (lf 3522881) (lf 4630618117) (lf 4630618117)) (node (lf 303139) (lf 139648178307096) (lf 303139) (lf 303139)) (node (lf 100344827939109294114947140) (lf 116010423418930) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577798375) (lf 11140464678) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 1044928033423917192) (lf 8855211861385427648542) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192721) (lf 8560172030501967134728) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057627309) (lf 107764488110136) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10035389090457605750796) (lf 1080980466318344227) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339638579237) (lf 1144008871808237612) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728711) (lf 8781587005880947834894) (lf 1728711) (lf 1728711)) (lf 13724936101521842143284)) (node (node (lf 101715094462601) (lf 9664102416) (lf 101715094462601) (lf 101715094462601)) (node (lf 1613893) (lf 138551351017536) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 97867272699952) (lf 778319) (lf 778319)) (lf 3178765))) (node (node (node (lf 2617319431) (lf 3359055) (lf 2617319431) (lf 2617319431)) (node (lf 125905692565637) (lf 94561490010140) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510062301325) (lf 14966620196) (lf 121510062301325) (lf 121510062301325)) (node (lf 13282160193960214593576) (lf 97867943788586) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 81000834017453136398098442) (lf 9664225296) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 8855355976573503766558) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178579089) (lf 765699906978791436) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826438291535) (lf 8781713142954398154832) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 936836693155233928) (lf 16912449571) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16577405107) (lf 131952938975276) (lf 16577405107) (lf 16577405107)) (node (lf 5973286937) (lf 747678906165018644) (lf 5973286937) (lf 5973286937)) (lf 2056315)) (node (node (lf 7969822190145161560200) (lf 8265060158517142978576) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1630279) (lf 139651399532616) (lf 1630279) (lf 1630279)) (node (lf 1013431976714764448) (lf 1310782) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522841))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 40133852274697) (lf 40133852274697)) (node (lf 15503515783) (lf 918844280247222300) (lf 15503515783) (lf 15503515783)) (node (lf 100949364644899552838074382) (lf 16376291444) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315742795) (lf 1062947375842476080) (lf 7315742795) (lf 7315742795))) (node (node (lf 17043571204107) (lf 954857684640038947) (lf 17043571204107) (lf 17043571204107)) (node (lf 15906218125) (lf 918826688061014056) (lf 15906218125) (lf 15906218125)) (node (lf 1744981) (lf 765688905688498188) (lf 1744981) (lf 1744981)) (lf 62129856913489)) (node (node (lf 46732801187861) (lf 864770297587531792) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526425) (lf 1144027563506122804) (lf 12953526425) (lf 12953526425)) (node (lf 1827037) (lf 1062930883168157716) (lf 1827037) (lf 1827037)) (lf 1711436586065756252)) (node (node (lf 1279072873654468620) (lf 864774695634042904) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 99135754527527676485877768) (lf 9298239990318203011150) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892515) (lf 8560036937906308562980) (lf 1892515) (lf 1892515)) (lf 3309861)))) (node (node (node (node (lf 1335435) (lf 3506485) (lf 1335435) (lf 1335435)) (node (lf 123708011454623) (lf 7822284261949826400280) (lf 123708011454623) (lf 123708011454623)) (node (lf 15772262603) (lf 116009215295500) (lf 15772262603) (lf 15772262603)) (node (lf 15638241445) (lf 1062939679261179940) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454313395251101828) (lf 3285391) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57728185999369) (lf 1135039055815114780) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192783) (lf 6125057697579801018376) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016824868412175078228012) (lf 15838576688) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 9346855575561) (lf 927851487487967304) (lf 9346855575561) (lf 9346855575561)) (node (lf 62126769446929) (lf 123156577386536) (lf 62126769446929) (lf 62126769446929)) (node (lf 974931) (lf 130851279847436) (lf 974931) (lf 974931)) (lf 16577896691)) (node (node (lf 1237127) (lf 8855193839290336739344) (lf 1237127) (lf 1237127)) (node (lf 35738356228145) (lf 7822347334334842257472) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241820701) (lf 765703206855852070) (lf 6241820701) (lf 6241820701)) (lf 1148555360443678942))) (node (node (node (lf 9463472261) (lf 3227973) (lf 9463472261) (lf 9463472261)) (node (lf 1351843) (lf 927828389891653660) (lf 1351843) (lf 1351843)) (node (lf 100344827939107644646129676) (lf 116011631378500) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911047) (lf 8560226090190170095654) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 1342096881098178570) (lf 1080950779504132126) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 114912858316945) (lf 129751499767816) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104127393965) (lf 130854232637496) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 88520417992845) (lf 14227767363) (lf 88520417992845) (lf 88520417992845)) (node (lf 64324987412517) (lf 8855355984270085161004) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023647) (lf 765699907515662356) (lf 2023647) (lf 2023647)) (lf 138554908754132)) (node (node (lf 101715094446217) (lf 7527136352371890192400) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926681115943859833552900) (lf 8855355999663247949896) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827023) (lf 127554087092272) (lf 1827023) (lf 1827023)) (lf 3326221))) (node (node (node (lf 10134560903) (lf 3539279) (lf 10134560903) (lf 10134560903)) (node (lf 1026913085091496068) (lf 11543085084) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130306960629901) (lf 1728560) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789388489) (lf 11409014826) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112709673787531) (lf 13087473688) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926672416805) (lf 8855364983772758523934) (lf 59926672416805) (lf 59926672416805)) (node (lf 132506252353681) (lf 1062937482385784844) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114734831) (lf 8781713156148537688168) (lf 17114734831) (lf 17114734831))) (node (node (lf 10134659219) (lf 17046986878) (lf 10134659219) (lf 10134659219)) (node (lf 16577355943) (lf 918839882200645684) (lf 16577355943) (lf 16577355943)) (node (lf 15101272265) (lf 7674611227969055965204) (lf 15101272265) (lf 15101272265)) (lf 17114833147)) (node (node (lf 1946378251) (lf 8265069165716397735952) (lf 1946378251) (lf 1946378251)) (node (lf 15503794375) (lf 116561923440716) (lf 15503794375) (lf 15503794375)) (node (lf 876645) (lf 1044949473497514064) (lf 876645) (lf 876645)) (lf 3473693))) (node (node (node (lf 79791760605869319544422404) (lf 3490145) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 13422362652) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717255) (lf 630578717843881992) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846266603) (lf 1062950674377408560) (lf 16846266603) (lf 16846266603))) (node (node (lf 87420906365067) (lf 105564055535668) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040419471) (lf 1134999473396023336) (lf 16040419471) (lf 16040419471)) (node (lf 102762974726248130400632852) (lf 93467883945996) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 62129722695729)) (node (node (lf 954846693886673028) (lf 1008885487810871312) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466539) (lf 15033172020) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 107762072190996) (lf 1810587) (lf 1810587)) (lf 16980599029)) (node (node (lf 10551960965571011592206) (lf 10200776728) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128107132035269) (lf 9298167936022699835476) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990819) (lf 765702100767555620) (lf 1990819) (lf 1990819)) (lf 3227943))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260715) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357582479) (lf 7822176175558769311768) (lf 88521357582479) (lf 88521357582479)) (node (lf 8560262142083443769540) (lf 139652204838996) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047258181) (lf 90164114620452) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187370119) (lf 3342691) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999399) (lf 13690830876) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092566125297806) (lf 720654014831771656) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15772246187) (lf 1062957271447273520) (lf 15772246187) (lf 15772246187))) (node (node (lf 113809185431687) (lf 1597492) (lf 113809185431687) (lf 113809185431687)) (node (lf 15973302414) (lf 8855301938875533361192) (lf 15973302414) (lf 15973302414)) (node (lf 134705007206549) (lf 8707664920497642422284) (lf 134705007206549) (lf 134705007206549)) (lf 13577312604388730732592)) (node (node (lf 2080579607) (lf 7084261372214724771856) (lf 2080579607) (lf 2080579607)) (node (lf 137450900242586) (lf 17046683700) (lf 137450900242586) (lf 137450900242586)) (node (lf 2056395) (lf 129752305074196) (lf 2056395) (lf 2056395)) (lf 1139548161054703836))) (node (node (node (lf 1089541) (lf 3326271) (lf 1089541) (lf 1089541)) (node (lf 864779649745617040) (lf 112160387203096) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1679437) (lf 14161182740) (lf 1679437) (lf 1679437)) (node (lf 16443547813) (lf 127554355527716) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885787659) (lf 3195253) (lf 2885787659) (lf 2885787659)) (node (lf 128105521160359) (lf 8264898036627138740254) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535388905489) (lf 747672308155727880) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127639757) (lf 11945885746) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44533509398543) (lf 13690830915) (lf 44533509398543) (lf 44533509398543)) (node (lf 11216124835161333628944) (lf 138549740404776) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 974871) (lf 1071944681774759950) (lf 974871) (lf 974871)) (lf 2007157)) (node (node (lf 10330573011789929414664) (lf 7527046280379342618640) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526433) (lf 8265096213702441074752) (lf 12953526433) (lf 12953526433)) (node (lf 15101305037) (lf 828755800662409258) (lf 15101305037) (lf 15101305037)) (lf 3326211))) (node (node (node (lf 11074117765) (lf 3408201) (lf 11074117765) (lf 11074117765)) (node (lf 29140078370853) (lf 864783491727163420) (lf 29140078370853) (lf 29140078370853)) (node (lf 130305886871749) (lf 134154579869812) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908841) (lf 801734195516145706) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 3473791) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417387) (lf 8265006123018195828766) (lf 1417387) (lf 1417387)) (node (lf 123709085573265) (lf 6051198665889813790732) (lf 123709085573265) (lf 123709085573265)) (node (lf 9298226494919463764140) (lf 127556503011396) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 88520417976457) (lf 15033720928) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987297813) (lf 113261241024556) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002143725928598) (lf 10738630676) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523800691)) (node (node (lf 119309428072601) (lf 9298023783451228373008) (lf 119309428072601) (lf 119309428072601)) (node (lf 125908377247941) (lf 116561655005256) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600517712) (lf 936846589766008882) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440913))) (node (node (node (lf 7305658333200028598407) (lf 3490133) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10847144904496058220550) (lf 426012) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854107422429315212) (lf 14966784056) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080992019110461608) (lf 114360618450986) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 112711552835717) (lf 954849988058570782) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 123155906297886) (lf 95119232770189) (lf 95119232770189)) (node (lf 8855446076609906933904) (lf 6789140486433576091660) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16040911055) (lf 134156257230956) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944596496403) (lf 7526956208386795044880) (lf 15944596496403) (lf 15944596496403)) (node (lf 135251876954262) (lf 1080976068271767604) (lf 135251876954262) (lf 135251876954262)) (node (lf 1007709) (lf 9932505108) (lf 1007709) (lf 1007709)) (lf 2089211)) (node (node (lf 1302683) (lf 8855446040869469945872) (lf 1302683) (lf 1302683)) (node (lf 8486430125394151096454) (lf 139651667968076) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925349) (lf 15570567272) (lf 1925349) (lf 1925349)) (lf 3440927)))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (node (lf 999887088878010510) (lf 7822194189957278826520) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8560262142083443769480) (lf 138554572243056) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693605) (lf 11006246948) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261111941) (lf 3309929) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727649128485) (lf 1080977167783411740) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535523156041) (lf 738678308946083848) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727060930605) (lf 1071971067906097200) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10671480971) (lf 927847087293972544) (lf 10671480971) (lf 10671480971)) (node (lf 62125695672361) (lf 112161460944936) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002018649834406036) (lf 9395748876) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507057856721)) (node (node (lf 10671562903) (lf 8264852992934283558928) (lf 10671562903) (lf 10671562903)) (node (lf 16980123821) (lf 8265042170506912530496) (lf 16980123821) (lf 16980123821)) (node (lf 1810525) (lf 90170691403812) (lf 1810525) (lf 1810525)) (lf 14093884496544902398014))) (node (node (node (lf 4630585349) (lf 3440961) (lf 4630585349) (lf 4630585349)) (node (lf 8265006124671624741008) (lf 123155503644696) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 44535388872717) (lf 116009618112550) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047274535) (lf 93469628776486) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 128105521160329) (lf 7527046288075924013086) (lf 128105521160329) (lf 128105521160329)) (node (lf 62128917192777) (lf 9127198728) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823917) (lf 130853829984306) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44533509398537) (lf 13825761358) (lf 44533509398537) (lf 44533509398537)) (node (lf 1378164161560985618) (lf 1080958476085526572) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1777863) (lf 9529851918) (lf 1777863) (lf 1777863)) (lf 68727329169461)) (node (node (lf 88520954929301) (lf 918813493921480720) (lf 88520954929301) (lf 88520954929301)) (node (lf 1614019) (lf 8855446067257749012544) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 1062942981286101034) (lf 16980353229) (lf 16980353229)) (lf 3227913))) (node (node (node (lf 13221798021) (lf 3391821) (lf 13221798021) (lf 13221798021)) (node (lf 95119098552453) (lf 11274616860) (lf 95119098552453) (lf 95119098552453)) (node (lf 130306155323589) (lf 116009482977316) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807456308923179341512744) (lf 1098971775351783466) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 80999653353768227677749252) (lf 864780748316999696) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 8265042151815214858270) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724066449) (lf 8707529812508821061644) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826572574823) (lf 8707908152260916215888) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 720655664502898824) (lf 16107462768) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11363716797751741415444) (lf 116559775957036) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 5973385241) (lf 7674584206371291693076) (lf 5973385241) (lf 5973385241)) (lf 17114783975)) (node (node (lf 7969822190145161576596) (lf 8855337954478412857360) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8412634141899923931268) (lf 123158724870216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890896033) (lf 1098979474886524984) (lf 123709890896033) (lf 123709890896033)) (lf 3375385))) (node (node (node (lf 13745036271621) (lf 3391835) (lf 13745036271621) (lf 13745036271621)) (node (lf 15503532199) (lf 954868679756480540) (lf 15503532199) (lf 15503532199)) (node (lf 100948774286038799349235726) (lf 15839518828) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080992018976014504) (lf 129753781469226) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 918828891447050372) (lf 10603749406) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11611185293) (lf 139648580960286) (lf 11611185293) (lf 11611185293)) (node (lf 1728707) (lf 8781388846397831544844) (lf 1728707) (lf 1728707)) (lf 62129856946281)) (node (node (lf 46731190542357) (lf 711647907975233552) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638497305) (lf 954876376337989684) (lf 31339638497305) (lf 31339638497305)) (node (lf 614427) (lf 8707691946493453205524) (lf 614427) (lf 614427)) (lf 68727732084845)) (node (node (lf 1279038238836817932) (lf 138548129792016) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729259970569) (lf 8855446074954330406990) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 747687701318516772) (lf 1925351) (lf 1925351)) (lf 3178789)))) (node (node (node (node (lf 1335431) (lf 3227955) (lf 1335431) (lf 1335431)) (node (lf 123705863954585) (lf 10200973336) (lf 123705863954585) (lf 123705863954585)) (node (lf 7181295691) (lf 950349690455752712) (lf 7181295691) (lf 7181295691)) (node (lf 15906709733) (lf 8560118002699601379364) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261243017) (lf 3244397) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339370061833) (lf 14227767324) (lf 31339370061833) (lf 31339370061833)) (node (lf 53331750412361) (lf 1044923083607834632) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016824881924623630630956) (lf 15570108464) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13892837519) (lf 13087801408) (lf 13892837519) (lf 13892837519)) (node (lf 35737416572945) (lf 116559507521576) (lf 35737416572945) (lf 35737416572945)) (node (lf 729159) (lf 127552744914956) (lf 729159) (lf 729159)) (lf 132507124957392)) (node (node (lf 1237139) (lf 7084306408210998558736) (lf 1237139) (lf 1237139)) (node (lf 174830805057599) (lf 8265060184905422045248) (lf 174830805057599) (lf 174830805057599)) (node (lf 6510321693) (lf 1071946882005975076) (lf 6510321693) (lf 6510321693)) (lf 1148555360443678942))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 319523) (lf 756691601501437980) (lf 319523) (lf 319523)) (node (lf 100344237589254090412032012) (lf 122607493185586) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257863) (lf 8560118003799113007142) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 8560118005452542083208) (lf 94568603549726) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912858317001) (lf 8560226073697495678984) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104127590605) (lf 114361557975096) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10035389090457605750792) (lf 1080980466318344259) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 31339638579221) (lf 105564659515436) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023635) (lf 8781695092272004923406) (lf 2023635) (lf 2023635)) (lf 139104664576213)) (node (node (lf 88520954912905) (lf 1134986279256490000) (lf 88520954912905) (lf 88520954912905)) (node (lf 46734412161093) (lf 139650862661696) (lf 46734412161093) (lf 46734412161093)) (node (lf 1040479) (lf 101165807632432) (lf 1040479) (lf 1040479)) (lf 3195149))) (node (node (node (lf 4764803079) (lf 3408207) (lf 4764803079) (lf 4764803079)) (node (lf 774711505958748292) (lf 918828887084204060) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 130306960629957) (lf 14966636582) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789404873) (lf 8707691958588081111082) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81000834017453136196747268) (lf 13087408144) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926403964965) (lf 112160789856286) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353737) (lf 87970325856268) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194347) (lf 129756331606096) (lf 16175194347) (lf 16175194347))) (node (node (lf 936836693155217544) (lf 16912769148) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12416508055) (lf 9372026947921477763116) (lf 12416508055) (lf 12416508055)) (node (lf 15101272277) (lf 765693303735009300) (lf 15101272277) (lf 15101272277)) (lf 8523849851)) (node (node (lf 1269787) (lf 8855355968876922372112) (lf 1269787) (lf 1269787)) (node (lf 5302198343) (lf 8265069198701746569292) (lf 5302198343) (lf 5302198343)) (node (lf 1013431976714698912) (lf 936856485370658884) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375389))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 40134926016521) (lf 40134926016521)) (node (lf 1384489) (lf 927851479636181020) (lf 1384489) (lf 1384489)) (node (lf 131405666967755) (lf 16376389748) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315742763) (lf 11945787440) (lf 7315742763) (lf 7315742763))) (node (node (lf 43432789811215) (lf 954857684640227372) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062944631225090188) (lf 954855485616848936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135043605) (lf 6567806579146423091212) (lf 64327135043605) (lf 64327135043605)) (lf 62129856913457)) (node (node (lf 117108257235091) (lf 900799095143366672) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416524441) (lf 1080980466318344244) (lf 12416524441) (lf 12416524441)) (node (lf 1810643) (lf 1098959680723992596) (lf 1810643) (lf 1810643)) (lf 1711436586065690716)) (node (node (lf 10478164980977407000588) (lf 900803493189877784) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135754527527676485861384) (lf 138552290541646) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990891) (lf 91270471270436) (lf 1990891) (lf 1990891)) (lf 3326245)))) (node (node (node (node (lf 1597579) (lf 3522869) (lf 1597579) (lf 1597579)) (node (lf 106113677861009) (lf 8855301930079440338968) (lf 106113677861009) (lf 106113677861009)) (node (lf 13758980235) (lf 14161117196) (lf 13758980235) (lf 13758980235)) (node (lf 16443613413) (lf 11006361636) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793297612932) (lf 3375473) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168335525) (lf 1144046255204073500) (lf 101716168335525) (lf 101716168335525)) (node (lf 53331750412305) (lf 738665108900970504) (lf 53331750412305) (lf 53331750412305)) (node (lf 110016824881924623227781164) (lf 15972810800) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 26939175854093) (lf 13423370312) (lf 26939175854093) (lf 26939175854093)) (node (lf 11215908654132547092496) (lf 9298167911833444024360) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 679959) (lf 134149814779916) (lf 679959) (lf 679959)) (lf 16846332147)) (node (node (lf 1253401) (lf 92368640737296) (lf 1253401) (lf 1253401)) (node (lf 175926223028280) (lf 8265069192104676802624) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389369933) (lf 91270202916902) (lf 8389369933) (lf 8389369933)) (lf 3162371))) (node (node (node (lf 10000343173) (lf 3260741) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 1008893184392282140) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114897932) (lf 122608701145156) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911015) (lf 114360350015526) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559947) (lf 3539325) (lf 15944059559947) (lf 15944059559947)) (node (lf 1342130966025822242) (lf 10603626526) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 123709085573321) (lf 130851011411976) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298240007368016167116) (lf 134152767569976) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 114908697059469) (lf 14228676692) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987412501) (lf 112161729380396) (lf 64324987412501) (lf 64324987412501)) (node (lf 1826967) (lf 87970862727188) (lf 1826967) (lf 1826967)) (lf 134706416615636)) (node (node (lf 119307280490633) (lf 7600923328666862616592) (lf 119307280490633) (lf 119307280490633)) (node (lf 117111747322053) (lf 112163608428616) (lf 117111747322053) (lf 117111747322053)) (node (lf 2089183) (lf 129753110380592) (lf 2089183) (lf 2089183)) (lf 3244303))) (node (node (node (lf 11208302727) (lf 3375445) (lf 11208302727) (lf 11208302727)) (node (lf 1026915284114751620) (lf 1135001672419213340) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898132676) (lf 1826864) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789388457) (lf 7674728333653995716650) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112711552835723) (lf 286748) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926672416781) (lf 113260301500446) (lf 59926672416781) (lf 59926672416781)) (node (lf 8855446076609906966728) (lf 1098966279404814348) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194319) (lf 129757942218856) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 17046683715) (lf 10403094675) (lf 10403094675)) (node (lf 101167016493206) (lf 927847081589604404) (lf 101167016493206) (lf 101167016493206)) (node (lf 15101272217) (lf 8707628896098669903892) (lf 15101272217) (lf 15101272217)) (lf 16980599019)) (node (node (lf 2080595987) (lf 8855364976076177129488) (lf 2080595987) (lf 2080595987)) (node (lf 13490512007) (lf 8855446073854818779212) (lf 13490512007) (lf 13490512007)) (node (lf 876647) (lf 1062963872007028816) (lf 876647) (lf 876647)) (lf 3490077))) (node (node (node (lf 79791760605869320014209030) (lf 3514795) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112241189) (lf 927853678659469340) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813078204559) (lf 7231754255613330292744) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906726091) (lf 12348489776) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956875) (lf 116559171977268) (lf 9731956875) (lf 9731956875)) (node (lf 16040386703) (lf 7379562412976084877352) (lf 16040386703) (lf 16040386703)) (node (lf 102762974726246480931749908) (lf 801717702841729036) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 62129722499121)) (node (node (lf 116558434312338) (lf 1080943082922541072) (lf 116558434312338) (lf 116558434312338)) (node (lf 1466523) (lf 16107044916) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 8707800032884510294036) (lf 1827019) (lf 1827019)) (lf 16980599021)) (node (node (lf 10551960982613777399830) (lf 1134990677302804504) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 114912455598217) (lf 131955623329876) (lf 114912455598217) (lf 114912455598217)) (node (lf 8929278100447367282850) (lf 7674611236765148987428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326247))))))
set_option maxRecDepth 524288 in
private def p30212 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x415603a81aaa0a70c741d2505182de06a2827c0c719c141360638cdca0031e3c80085c8a09713742eb50498b521752823c345034d17162a884af0b894116278858ca08702b401250418992122281fc5a709a2174281ec16d03e540ee03a81a69fb70edc6eb475f8d421d7c3c34fc383e63f0c7ed5039839e074c01f8fbea06f07cc7e188c09f7f17047df805b041d3efe2e090071f7e078c01250358aa212c42e35033821a3c327f9c5971fe5403608482308fc720ac41988c310fe1f8c43e900d03fd3e9e2768fa6a0633fcc0c3888103fe1fb641b87eca05f169c26985d2a05b165c2a98ff3035240ae43c87d3915a1f4a814c8b7116a1dda813c82b1066230c43f87e310fa07fc2b485c89f9f3f3c0ff50258b823bd2811c5c11f811d962df820b0b161e623b1c7650ec617fa810c04502f6006c077501f8b7e1d9c3ce501d89da16ac287501b89da143a285c3bf0a15406605e81f4a02f13b4285501590fe21f2809c1f31f8f3f443e84eff83b2061c7e381fe81473bfc0d440a18142002405150118fc6230c807c82b0741403628d85c8a0171b8437285fea01305bc7ecc4eb1fb1400e2db90029fb716dc7ed50078b8240160cd820aa007172443a88c31fb71f8c4608fda9fbb168c7ee41e583ca03f4104500190ea3ffe46188c09ffb05d47f14ff78b823fda7fdc8751de13fe616585fe9fef066c77a4fdd87263f727fac27306cd3fce2a985c89fe31e3c46088c310560e7a7f7c3930b7216547e48fe1116a146445b88770b913fb61ed840e9fd722dc45a4fe99172218c27e4fe790ce21fc45e877490c30fdc423c861116e211a7f2c7751e263bc2431c8ad10c53f8e2ce8f1b89d6152c27e8f1b1de13f862db87571f921e3c45a88b711893f7e43088b70fa13f762db87571f9222d445b87e5118a3f6e0ff85270f1d3f6627e8863115a1f6c0f94fd78eea1724789cf1311693f5639387748fd721fc3f54fd39e2a07ca7e8c8b70fb13f3e1cf8fcd8fc6230c4154fcb83261d441b14fc98eae1dd27e3c1f31f8b1f8c7e1c8c30fad3f060c78ef48d9316ec3644fbf83ca082a126c03b04993ef62d583bf0a193eee2118f068ff301ec3fc88af0f593ee632186410a8d3ede3b38fb58ea21e627d9c04501dd3ec605780e89f5f189428487429f5b18643334fab8bee1cea7bfc2f51efd03c644d87f081db03b400580f09f53189439d42c181520b027d3c5a50a1d3e961d5843307793dfe02280ef1efe0e427d1c58d015a11240774fa19eae1fba420c87310813e7e7bb87ee9f3b112c22e858c9f371e041c84f9983720dea7cbc1611f2b01140bd4f938c6a17fa1efc3df00493e461d584f707753e3e2ac85469f1b185c3334f8b809a14240c04685809a1a127c4c80f0dfa0c82446c8ab11193e1e0f581e900491ede45887b69f0b187412fc23d04bd3e0e40287a304c91e7e3cf80069f0309a415c4f7f8f0a1dfc05648a7914e22c444543d3875e116c1e94eeb8756184427b83bc902b08f4775445788ae111c2c647d5915e20523d5c1ab0f561f527bec5e3112622bc4414f7b875e0f4a454c89d1151095e11e804705de095a7bac67704723dd2400c801115e20e27bcc3250f6e226e45888108f531ea444d4f77915e1fe27bac0a708663d1c1614f73847a013c314825c8d3b182c1d5803508660ef4397869c8ffb224c34c47a38f461ff27b8cf6f0cee202c443c5e30f52221a7b7c677057d3db635f867d8cfa19fc2c64f6b8ff222bc4074f698bfe009413a85ff004a1d4c7b3c19d06c93d96390873a9ec7029c16882bc9ec322c44014f5f847a189c12c47b59eae1ed27aec3af009e18a41e74f5b875e013c31483d084c708dc1314f59847a187412c4f57915e2002234c53306c9118e234857908c53d5634e8f5381ae226644c87bb90e61eea7a8c7b9107b22ac41e4f4f847a095a7a6c23d009e18a412d4f4b912e1fce45587f29e931ed441c80d702ea0ef27a3c6991e8b200445788928d9316942ab85d28d8b1b142f386c884cb08e402c82649e871f0c7a0c8c30fc53cfe30d86649e7b18843c34f3b95d227ac07b8bf29e731c8439f4f37936a279439789ee882301542084f3595e2192c59d4f33972628941b68b629e630ae4158861d0cc93cbe05c858c8cdf19bc5694f2d8b76157426c85d28cdf2aac3258ae88cdb19bc2f2866c9e5716ec27685570a8d328e142827919453ca62dd84b908361212793c5bd1e113c9634186ea9e471dac3b485fe9df33be41088f2183ca0092208c62f04cd102e208852f08151a161d785090c4a0f4a341c6850d06163278fc56103a13c762b081d29e3721dc32ac8b710c1194e32a85db0ca53c662ce84fb03e23c5e43188ad0fb53c563ec8f13916e21da788c415086d3c3e211848a8a43149c290878e9e1b16f41ed841b096e1212785c5bb097e3c261ed84889e0f0f6c2dd84bf09093c163b3879a9e0716ec26585a70ba13c0620d845e9dff1f8c46187ce9dfb1e3c77dc7eb10fe23220eac6870b19072e0ea853303953be60ca81e304211ade30c86648d4f1a9c35b85fe9def0c7425680c702693bd60f3820a9de7241c48185fe9de316cc2a585910b913bbe2c985cb095212ac4f54eed8b2612ac21b40ad815a02c42c64eeb8096097a650c235049931fe6508033005a31fa650cce900523282774c04501d5) (ReplayFast.packedGroup 6 0x1f2e43f87ca8fbf21fc3ef47a191561e823d7c8ab0f5d20ee458883a8fe322c43f8486f91622252428c8a510a11f2645287c8903722b440d47a7916e1e9a427c8b7109d206645b8818901b22dc406486b918621aa414c8291121210e41488428f8321cc3e047b190e61ec2412c89d1049178e45785e28f3f22bc3cf45e39106178a436c8850bc515ce438857290d721b42b947a790de15ca294c86b0a51001e3d380068f431e8400350f98c5e099e11b82668b8b16cc2e241ff8b7207fa87bc5530b8f16cc2e3450b8ab216ac28550f5831e082a3c9c5b70f2540be2dd902ea17b130485e50498b7e4122775c0391dd53ce63138f389e0b16fc7824f0f8b7a3c3a12ec23d04b90f2e1d783ca87a30ebc1e8472589e21c920b1c4f302c5096611e825884b708f412d45d78b76175a2eac5bb0ba9174e2dd85d28ba316ec2e8451389da144a286c4ed0a1914462768510884b0ecc21243cd875e0f321e7c3af079d12162de84848bb316ec2ec43e787620f9a243c5bd090d120e2de8482891316f4244448b8b7a122a3cbc5bf0f2d1e6e2df879a841f170410742098b820822106c5c104191e662df8798a1b7157486d4f038aba3c0a879c18d039908462e08210a1e30f742a350ef89521a3476b50ed83fa15bc23750eb8f562202874c2730c89439e2678408a1cb17c433350e38b7a0f6c2a350e1839e074c0bb808883cb17040f250df87f6151a86ec19b06c53fa63978fe8a1b716ec2d384cb0ba543660c98f1e90fb1cbc43e50d7917a214e43f88529fd313ac2d18fe8a1ab219c45e503f8b7640fa869c1d903e543463ab85a30ee93f5e2d98fd69fd31dd40ba8fe89fe716fc3b38798908f211c1f841038b663fca07ec0fd02060092867c40b0812186431b866690fb168c43e45c98b661722866d013034922d645b88b50ee9432e2dc818703fd43261158dc4a18f059480d50c5897a117a424c8ad109140ae81581a4a17f1aac85f50c38d960c0a3f0c8370fc143062d4905ca09716a482550bf8d4217fa85ec6df1e11230646185b711821e3a85bc5bb2091205e4558816a007031c642489ba006146c28c889aa163063c2e0857d02120822825c5bb0436412a7dac5bf1f692d5e0c782130b822d5a105c5c104153ede3ae8f438b823ed2422c85510893c262e081171e1113ee27584fa9e0317042d4855f042e1752759c4ab1a292d5e084820e8f3b05b484583a487473acc59b8f431e021e742d485bb03b207ec3b083a316ae3edc29890bc9f6f16ec8588af096af2bc42dd83191f6e2d5a1d1caf1216e0e4c5aa83190746061c50950b18baa174411384d921613ace7a18f010f3a16a42dd81fb217614c47598761217b1e645ad4eb39e862bc459b90b71d6542ee2dd85d50ba242e626e8226a16f0dc45094eb39e863c0459b837b07263aca1d1c5b90745425e84b8dbca16b3f4441650b3913e1c127a1c79d0abe16a42dd85d504423d0c7db8b5aa12f01dc73d81c319593d0e7808b370f3a2bc47a1909121663c0c07689ab212e2cfa859caf1216319b459d8b550c963a5a7a1c3930b5216ec2e881d90b72131426889ab168e2cfc18b80f704023d0c84350af8b3a41e2856c3d707e942ae42a87c2a15308847964fd982ea07ca43ec1751fb11e765a98f01166e2bc48548b550f3a2cc23d2c00710e61e923cec3190b2e16e43b0836b21560e945ad88330b7e21fc3a8887d0f3a172c374849d168d42a6854906716b542a62cb8f01166e07642dc8af1072642a2855c3930b72165c0ec90a98fc6429c59850318b2e07642dc9030a14f0dac1cf50a5830e06a2287c4ed0b5a143a851c393073d428626d81548fb321dc45b87d903e9427e0c98f1ca13b064c2a3509b8ac2024c0ab8155015603bc0248045081242662a181cca1273f443e24f019e02424c55b4f07821a3c1a433c87f10cd425e0638d048f9b20dc3e65095834a1f4c3e3485591862152849cb3715e2424c1b58b30a1272cdc7e08ff704360dec4d58af1062e39fa848c319062e26a20d6c03d01d106960d6851b03493f062dd82171f813c067808ab6a11f15c42b381f2a11b1334231508b835242263e9882e9e032cc459b8af11e022d4a285c4ed0a15421e063849502693ef62768fbc9e030dac83885b30b2e3c02842c3c108c5228e45288a2a10716bc35887868ebf16343c3875f0d621092840c179004941fe2d78786a06b066c8064f019e0204244d54f01862e0e94419887f10fa172c7789035091a12d424f84ab169e2cec5aa8b47167e16b41df86b11e0140360f38ef58b823bd48068210a0a3153c828507d90fa21fc41983a4a0f71304793507982de07ca7e7c5b91f9d41de7f5882ca0eb168c0b6903d1f8e06a244dc5b711353fc62db8ff0a0e70bec1af50718b82066c0f38210a0df150c2a08362a0db16fc7db506b88361632834c7370bfd40062d985950eae40021b0c5bb1f6d0d7e1af854506c13bf63ef887f1179226e77e81fe9007200c44d831e9f9b064c2ad81ce874707fc7e683a2a0cf1b742df87510eba1e72832c16503e540162be85752009418e0498f1ca0c316ec82540898112020c012505f86ea40e227cc4eb076e13e2370c6e10e971d2c3a785fe8a1f156c287505d8b76135c2ae85d0906b20dc41a505b918e216e452885aa0b31ac426a84649ddb3bb482bc56f03e9)) (q (ReplayFast.packedGroup 6 0x150c206410787c6041c2424dfd85ba37f2914c5f70e7d489e0f1819504154896397889ca4471fdc1dc510583c644128f4c0c323d14886248921f882a11c290cd0570875445e2c3879aa207066488b4fbf894a10541eb8fbe90cb129420a910310c9459e2d392188ecb459c2ea85310a661d928b3c57d0af6459c3cc49e38b6e16d44f151fd8b4e47f290ec55d09b2176290dc1d92195486626985d6a42f031c2d081f4a42b157426b85d8a4270edc6ed516b87ae45aa7f3cfe709f9484676d8ea9067a3892907c6950eed48362f8873ea417012c904c62704bd028e0c380a321953dee0268f7aa2d701d48b546378ace172231ac6370c6a151a430c4a510c1481e516855317f5481611c82cf049947ce8f985c685e7188c179825ea4070edc27d5201a1aa3f228ffc59b0b3e2f728fec4d10bad47ee2ae85d49ba70edc6e94f619ec220428fcc4b50b95434e2cb90d2a13f025c1bb909ea3ef05b445b51f58f521a627a2c6991e8a0b0a8f9c8c110e947c603981a4830716bc358845e82ff060c006817e903f13f4434881f069547be08b8f0ca3c716748f18ef0a3db13540a84a0f969e2cdc1c58a13166e2974507821d156e07642a78b5910fa2cc28f5c54d10c947a606380bf0772001e4218006941f2cdc1c58a0ea3cf011c0744a0f941e2d3c5a98ef110ee2d64509865522c62cc28f2c7571fd1478e43b8fd121a53f4e7e98102a3c3453423951df8af217428eec7d3034d476e2468718967312ac2588b38a3b30ecc2c651d78dba3c128eac077026d474e2c885c6a3a31ba480f4f6784d23d9c1af83310049473e023825ea39b09a4159465b8cb619842ff51cb8c3e19ec2ff51c99ea20ee28bbc0f722ee11c28e3c0f703f947163468a5696970a3473f4a0fa38a283c2a98b4aa38b153c2a58a108fef210c3fb51c3a2c23c428e0d01b202e1e1c0bc83cf8c420f3a8dfc3b702ea22928dec85508dd46ee8b980f3041d46e60ec81fea36f0f9c2a351b581ee44d27a4cf49087546ce3eb8f4110aa45f68be81fca3630f8c08a8f28a35f421c379843aa35b186435b91ab8be21cea8d4c6250795469e3468d1aa34b40542e4471f8e3e1cea8d1c0ab01d1468613482b6a33f064c0e9519d87b6120a86cc09706ee43628cdc87722273f447f59112a33315b421d5197a02a172a8cac41510d5464e29885450399464626a8718a31f0f5c87651198b22152c25183b722314636108918b821e044c01247fd8bc61ff28c4c67510d5461e36f8882a30b02440e551838122074a392c3330e4946063148f7aa2ff216c43d517d8a4a11ba8bdc3b5081945e6368847308e214948bbc56f03f945d61ed84e4a2e73ffc42a87570da21e342918472a28715642d686b1099a3ef41df9142a2e315042454861876e166443084faa2df01241e7516d88da416c3c6516b830e03dc0d391698fa61f9a8b3c545041544060b8910122c5459642483f2a2c7166c0b8872f09f945861da81650a19457e29281aa88cf161c233464584de1d4c32240438086026a8aec0bd08cd456e0798210a2b310ec8abc8510fb9455602d809aa2a7026c8a8c01502f5453e238914d90b61fa28a5c7570f194526021803d08c5451e1da845ea28b15bc21b514388be118c20f9141808a03a27efcfdf034944fe2b6878ca27b15c43c74f718aae3dc278cc1e70421216600d817a8fcf1f9c42c8f18a18f1c9c863513b8d061204212513987b6121289bc41f08c144d61eb846ea267010c1e651318c3e1b02897c41d0b1944b605580ee9ec706747b14fbb82023eea895c10d090d44a60868154a24f061c0ec81fca24b1b7c24351238eae1dc2890c77f0b19447e2cb85c903b2447643a8f4103f921961db84fb086a2144432511b81e611c288cc4fb0caa21dc2e348478b320edc42384faa22f065401251158eae1e3a889d08f0ee9444605d8024a21f22e43ba510d8c4a0f3a6bdc3b71af51d0e20d84828e7b1d0c2f4873c81e332840788328a217105423751098ade11ba883c609194144160ca816290db18243f98ca08f4b1e9443651038dde11b2880cfdf034d43fe1348308a1fb09a41b24f6784da3d9a87dc04f0f2f18a412f475d8eba1e5a876c41508d943867e88894a123165c87b5041886a15b43bb502d809a0f3a813c10920e14026134835e9fcb110c2c64fbf8da211b27d2c3db080d3e6601f80430a1901860ce80610a8d3dd60b285109ee316942e84f6f809614427b1c19700493d2642a884c9e370eac7a44f198b6a43b277fc55b21c11e761b6879c9df308e47b84eef8b663bba651c19b1f7d230e2ca8fe4916f16cc81648b18b66409a457c5b91dfd22b62ce90088fc716cc3f148ab8b823be2452c4eb1e3122762c88f1a912b168c81e489185b23dd2442c30b2121220e2de9040849b185412642c1846e0b0243fc60d1f4921ce1d38f9890e30a0c65144118512104241bc2391ec5173611c8f6e840316e41004261846e0982197c5b30b9908ee11d832e865b08ec19642bd84720af2161c23905850afe11c82be858b08e416243b987560ee21ddc3ab07750ef61d583bc88df16d423744fd89d613f227fc4eb09fd172e2d985ca8f1f16dc3c741fd8b7207f2101c5b904051e462db87908f1b16dc3c647958b6e1e5223ac5b508e911ce2da847288db16d423644718b6a11c240fc837103d) (ReplayFast.packedGroup 6 0x14c4234532b8d2a032421d532989222e828bac40d22ea102a993c5311fe54c96313873aa6470ed428953218d2a1dca914c5e72451273e25189cea63f0b2c1648f68a63b0dcc87e531b8a6214cc87e53199f32073298bc705114620c298ac55d097e3fb2989c88506222bc2988c31906262bc2987c311074946663bb856723313cae3a983e11e5543ce34687729d37036c07080249d0f156c0bb90f29cdb3ad475d84331a19398e29585390399393e72782dd059e39b2727ce9b05ae393a726ce4d05be0b447314e4d9d0e0b647264163831a058a033c19100cd4bde2649128a5e3496c12c86270f0d4266297909893bb024c97b92f0810312b4254849313b901fe03f800101014c360c9809106ee074a985c7512273064c1bb90fc9e1f044478744c3821a130c89c53098aba12fc2e94ab58d1a1a5455a5307821a1ba424452038b32480a949c3b525e93dae1428f6aa203153c88048618a9a2182461c72f118549d6168929297872ee45e14bbb893a2eea7eec1d91fb9458e2d39274993f02bc64f424d8a9e458a11ac235049921fe01a887ea277063c89d52eb8aae4baa939c55f24e51d9610e8764a5170dd40c9928aa60b05d48f1489b8eae0e4c44d5303a022080243dc5c5095e21ec4518706a603088c0fc513b842a40927c7c4ed1f1d02d62c680b522754bfe43e85711fd14bf60f385c10ec216bc2c652fb882a4a3a97cc10d09bd4bde2f985eb0cd621c43334669812219a27f3c72f1fcd4bd62ab85a5202d4bce1d783b10be617ac2ae84d9080e102404a86669da3169c2ea4ecf899e32b2654c3af0bf617ac2ad873b202d32767678e8b0de63b42438c4db19591f6664e87d910e237d41468ca8a5e30ebc1d88561081948ae9158f1ca5df1e3c976c52703fd060e26a8182a13b0cd4685c9211cae0b747244921859e0b5c73e491d8ea2427248dc91b0922128c48e491b9242125c48d4183875e0ecc0c14cad875e0ec40498561081121966808d0b05a633e23eccc9d195a382c13e8e32884716443ec91d2820304042118484908f0f5c2d08555076e05bc27d884710be215443252eb8b4a1432974c0c5018e2aba456c54f11591dee18a92e88ee71dcc2b3877aa5d31a3c38143d3809218841e952e7894e2e3a208c6db0dae17fa11bc23708214b960a480e8a5c741f47784c45985a311416e8c32a5874b0c40252e18cf20afa96fc28f05b62bc296ec2e118dd4b6e62f8c2105a2316a96cc6190cd54b5e30e82ad0082096a96ac3a314b94a661689298a5a70c0431f86ea8807100c3344891837208aa38dc05f00b60c12196c60d1121056e38d815b06594b4633b82c2a59f19cc34c52cd807e0272965c14d03a101ee029807aa5930244963c26905614446138911086430c84962c81325871e8c13152c181120742318c0550c614afe05482c2a57b015413352bb8fde4ae67bb8262a56f19e41614f7b8a123dea95ac05904cd490e33b92430fdd4ace3f78f7704c118c63188266a5631aa42ff52af815604628e9c54b23a54ab63ec85caa55716ec2e0822ca553099c953c64f254b20a43ff5297a52e0c7a951c55f0ba9034601a83b91ea20342950c02d19414a7e7a58698a533029c94c529d8066328294dc3ff1eb94a6633c8323252f3d841614f6b80b218bc1918f6b04cd177e2ed85df0d314a5642187b2a527029c16148b782da0dbc45b52918abe0884817528f87ae125c237528d893a11c2945c55f0446073a926c11720e13a8e2a88bd09ad335a46b68e1506763a8a708c03d027649325e1cbc3177a125c5ec4d69a51635a41a08e10a5170cd419b8d4e977312a45dc4bbb892612645dd4bb9893a12bc5dc4bc38922128c5e152898cf61afa943cd471b360d046e852859b0238941a08eb689071b641f08482a50716ac20d84bb0d5a4a061e3845ea4ff154424b85c68167057c0598024a4fb15441975263893a1b44653878d0a32148c2e3917f08d9329e46388c910b6405423685170b8d0ba6340862305d21b0a64fc2e7008e03ba64ecc9f051e0a1414d8c9c993f327c14a827f194d327e9318c9e9e6b3cd45aa527b807e027a666c037007600cc66652798f9a220293bc0c7027149d625c85d0a4e7088c85b5271808e3d3a937c0c5132549b673b8e7f06720cdc19a8ea11ace482c7074f3d8b5a1ce479e9016a4d73f440f75269867a3622933ce0f19e20b7c7145265866a366a72ece5d1d0a0b3c16982d11c3e3b0c1798d0ea4c70a246f752619cee384c16e8eaca4bf006c0c0525d815a0664074525b8c46096292cc0450301495e2d080cd03ed07e62d285570ba907be0f7856903f149562d686ab0e721e1a929c4710aca171a928c5930b8d493e0768ce0a49b02ac0754eed90ee213c7e885971dd9492e38c924b09c1001e00383baa4971c6423d8710a493012c28952478096013c28652458bda003c2fe817b0e76406a921cf57057d2cce599868f0d1a2caa599cb6b0d222cca920c56d08d948fe390923d8c3e1cea91ad017246a406a91dc3a70ba948e639d86250a1948de80d901702c248d6026817aa467139c7de84e4a463122424385430b1208427dec5591f793c8633f842483330114024850c81fb489c07e9227041e08340cc8f20820b03fc082802485e7011c17947998ec61b863cc86e10f3548be2a985c8a45b079c106522b8a66))) (q (q (ReplayFast.packedGroup 6 0x51be1c986d10f2551b628d885ca8d715a42e5485d81ee21742385469a76a154459d45218402080c2b88520a8cf12c493e54658616518e1b583a49183091c1858e08916b22d441648b1918220aa3c9cf411ffe1e443c9857125d918de1c9882b106622c47ff90150c6e148243dc64b10f5518639793c8961721d42e54999933201d4585545f8c3a20529fed3fd17d5517630f8740a79f48249e7825e887f0ccc21f50478eae1dda0d5d047035542162679084a8b740549da543b859202ea245c41b091538f6a1d8e3d172150ee257943aa8b304140a8510990aa3d0407b820304021494884531f830e080a7c0c6631f01195e32e8656857309a408282b106be0ae418083330c3a4c7a32bc6570bfd476627791d8971b26ec24f8b8ca8ab51544dd84b51721515e2588497137d515625884af1385514e2ca8fc8a11b1ac4846545189e21cfaa27c33102c5513608684bd090f106c243544b9e261dda135c68f0eed019e1358066a8930c4418b8af0a88f01a40e8528384e60c0a25dc663080d120e27685bd083612ec2419282a0d716f4835517d893e03dc42a8f410ae215b48be43c9879214328bcc0f722f14cce02582b082230444999430984e60c22a22c83b111545de07b91768e0f0c543835177a2ee149423954438dd24e4620d84b723394a0e9419390a08b17fc7919044a8831054a1fc0f722f9494e3f48f4110b621d4929542f8782117a441c3e11105461e1ed9186a0b316bc82c5165892e459493f4e3d895e50ba711c269283932de65b8e2304fa38f2a1ec27100cd50ee24e8b8ca08714e40c89042a8730f842a3532989524ca2a1bc34503e550d60b784fc8043003c010817aa86706640775431815a03baa17c497174150b66cd82791b4150ae7f89407a80e0e7aa14c161284f012c0c054258c660c0aa11c6b70f0d50861708dbea83f12bc197541d85720ac432f825ea83718a41e8510d8a1a443480d541981e61b2c99a54178c6a19ac96c861b202d46968d28832a82b012c7a75413905a0e92a08c2c70601503e2b081792789503618583a2a817090c11f8366a813053c0ab80f3091a11baa03c82d1fa2423aa02c6b109aa1c52830c5a920c1500e0ec8fcea8031c9c7d340a383b205b405153ff8e6e1c929fec0f31e194fee0799344a30f04348c353f98b7a106c94184831e461634083c1071f0d4fae39393eb20394fde7e890d2a7eb03fc0aa53f38ea2407c1b382fb070d4fc61eb848f07e54fbe310861f202d4fb67e693eb82ca434a42ec85d0fda07f29f4c5a30d2a4f4c9f3cefd0eed4f963938510a7c717bc36053e18122055a9efc68b10ca0b6416f8e489fcf166c7f353dd874242d40fa53db8c7219aa9ecc56503e94f5e85a93d2a7ab134c36453d38b4203340fa53d189aa118a99ec1ab01e64cf29e7c3c70a254e1e9c38876952b2a5418c8a48a6270c741d0499d8b4e13442e94885910a4c4c988899ca79b03140fa53cb86260e929e4c68f0ee540a6814882ca78f06640754771886a4dec3b853c5878a3e640cc924700a1404680881fea3331a342d180c7095a07d43ee87e110a222fc8cc518f891e463a9e1d00b0f354f063a88364a2af10548ab8436a77f12e42e953bd8552095a922c02124894eee1e392f4a59b074c0e7836504e24b328b2d16510f14ee62ff86a3083a0b2c34453b78e7a161c2bd871f078e187c22f53b58b2a17229d9c4790a8d4ec6374879a9f5314347d4901aa083167c82053af914622ea9d6c3b527054eae6e28c9b051a366a8d9c0f7082a46cc0fa517b87aa45ea9d4c2c705ed4e9e3f0885ca74b0e4c6ea53a386320e928acc0c722b2485a885c49122154e3620a938ca1e31d4c878514d81ee10548a653a18b7a0f6c278874d0a8d2c6e18b8b1aa73f3e640e843cb8c420f2a9cec19306ee07429cdc59f241d4e662628f70a72f09a415a53958aba12fc2e8514d840645349c646878d0e10929c9c4951e214e46791858ca71f01a49c4538d892a11ba21ed37b087946d6253841523694e2e346869113593e9e2ab8fa6a71315741ed84bf08110f7e1d883dea70f3fac3b953858f8604da9c1c16525d54e062ab819926bd4dc61be9370a62b191c034931489130f6c244537f895a0324348843aa6fb1a343b8537b876a1c9c97a537989ae4dde3318712a6eb131c3644fe782e23f9a9b9c6170cc94dc607983008ff308dc02a87f8a6df0c2c1d2536d8e72406a2fec5ed0bfa1cea9b5c6af0c4e0bda8d5c5e523554da62f585fb0e754d562f29354a6cf17ac2f986648983130408c536583260d92503cc5518520cec6314969940e01dc4b45181809e46029b1c04b04b91c1e3488706a6c3012c99c535f8aae3e9c88692ea9ed33d8c2a3443f84860cc47b444398872159421f535d85760ac431c86b6a64f4c9c2ea535b86a20c029acc6210cfe1afa9abc6170cca4d562f786bea6a714c429983629f57179c7d55351a67e48f29a7c05b01314d361388364a69737ac6e286f71bcd4d2673f8ebd0dee3ae29a3c52d0b194d161348300a6871c8499253418c3e1884289533f8bd217dc35f533d80d2055299dc49124a14ce6311825ea66f189c12e448b87c6122a99ac2c7060d430e3c682c704d2430a895c4c90dbe44aa787c2c70605122678784892667045401253318c52473a997c2cf1b354cb635285fe88d3) (ReplayFast.packedGroup 6 0xb646d1551b9b5e0b446df551999ae33741698cd4a7b303dc0ec80c5062204d43e187c5287e3f449ec548b84e2522a1fac82f10921f4c1fa9054a3ef0db48fb55179e9a1442a8ac21b1fed544e88681d08f270e4c3c952ad818a4ab2a88c7ed11961fa442d80f70da244fa8efc55d097e477c8ce550f8c2a0eec3fbc7f7046949260279248aa1b08c4a23822caa1701d424d8132a7830dd49e0550987ae126c239532b882a4caaa83c1d920220e84293882b105a3ffc7e8908f0f1d483e2d1920eaa0b165c062831124f1540e0b784faaa030e4c81854ff84323c7286bd0d70eed10f63ee87e110a222fc3bb87730ada10f2a7ed3d30ae24e6aa1ac59d2869443e4318571221d45c60b6836d22e207bc3ed8fd10fa620b40d2812f074945c6096812b21130e9484481a4a22f1ba488b9170817f02fc3cf8839077953ee01e809b29f3004c07554f782ca07ba0f8c59d02de07c2a7ad09303dd53ce18b8136a9e316840639392a9df16b42c6489b83b2226aa76cefd21a152063d087bf01f5511e0c78f18841307641c981f50fae3d047ff91b90a4e44520f2c18f042607941048088a4f349e42e55363874a04dc1b49446a36707640638495236542ae27b87749e3b042491647cb8f9620ca765c18f1e3937ce31393629a6f090c11f835e996f181ca404245848a37cc1448cb6848b091414a8cb69a671054855846e991334dc69983ef191132fe65f8ee107de3b2a63fc02f18fd53ae30b86bea9d30efca7384610cf60bd436054e78b560efc22f502ba0561722a72c41326fd538e33b80a701ae1ed416154e1848609041c352cd83264b32a6fc885166e537c5838315132d537e186830f1385537655f94db95da1cbc570491d8b7e2472a6cc72f164d535ea6b8d8c9bf30b646fc53e38bca4f8aa6bcda305aa335aa6acbb517561cbc5b054d3927e241c3978958a087303c5bf872f17fd06360c6904288ef1a0c23b8424a9a30e4c0ec87571fe2149c7e7549f8abe08849864083832607441b280830126522a7ecc59d1fb151b62509176a77f085ca674605805618141f784f70776511432841b3838e06cc2a34f9f805a4af47cf8ca0841b087410652198b46031c82388bd0fbe214c90c50ed90aa3ffc87685230f192d3634a868d16994d062d393be84d7168c1354fd382da3f4a8d2d1a50741494639390d0a25f44bc2ff513d8972121a78ec2170abe083ca4f820a8fc70dac9d14637905618dc3f18fff0a3244f2043c191010e3c72807c3930f26403a8b7c6ad0bfd45962a883d722c944367cc910c9f0716947cc935e9447066c77a49cd89224944a36887485833e0c1604999a682144c80d845b0ab245ba4b4c969133201e403989cc92d325a451143d18c360f4295fc677257d533e2af85d88d870b3436154cd814e4b42a65c6b508c54b9e97389c0a993004c005809ca59f1bcc96754c78de24b3a202c1c9080a0282133c7ff1016099c00282c2915f0e4c45754c58c3619aaa61c4d90aba1742a60c221254541562aa9054a97f15841ef8025010e1022a5ec165251552ee36f87148413050c0f18208a883088c9514fdf9fbe480a8abc8551e820764a2051378b423e9c97a8165076a455c0f744cf812615842d583bf1f7a133ca07840902ee0f7c06e9136a97352e41a0833b1d4952e66b983351ad552de13e828d1c6952d66a3833b1b91015e02b807c87bb0f7420654b38c321ceaa58c6f70dfa3b927c6d3551f1952be43a94ad8da2524a3cac1930f2916462c885930b2e2a023cac21f0f2952ae7e888770b9552a67b9825d0c3a1032a53c4ab01925296a429279a4f204d27eacfd51f4d528e96182bca9430234012549f83a6073c02d803f0165527627984ed030144863c29120a6334c6474b86f51d214c6637c86f71da549562ad8179263141a62d6925520d21e1aa4dc607046e0ee441d87faa933070c04c5497893e513a1fac51b0a4a0fd29e2c559278952563f088bf1f9122c63ab839303b240441d085271161524e42a8fff227d50060b29400a923156c91cc5ab24724072a47ce911d6e0a2c7124d4d8082187412e4ce9851e4a72666c0a501a5331e6668d4d198e00e46744d4d806200d46a64e179c0a385c1428df0a91b0dbc509548b9f7246daa44c4110e21521e0b688aea87f21547a0943e9f4b12dc7d254858b2612ac2e545178a2e11b2a36c5b50b264652855d0ab210d51ae6c48ebf068238b28d7c15f02f51d0627684f10e8144fe23984710a4644fa82dc6df28991e561ba906288eb127c8bb887528d651b2101c20304021494293856f0ae211d482d879490bb105424a80f70b42031c0ec81fd10ba1f943f4884f0f9246ba107c18f042e083aa41c619235619aa78dc60d08663c6aa40c3ef077151fe08d9455171e12cc5d7547d863a41f48fc547b8a9a3fa2a3cc5191fc151de1c9836d073d51d610f930ca787165c2e4504d81da4132290c16f115d122e1c98520822b045424547638ec64f0a290cfff1e8214828bbc8551e8245da8eac31723a9494e3f4925310b6145c239546d8b960cbc2b2946ca89f16542e5535983d2513a392c74d0e49111e2239358a4071534901475fa3b21d7a92ec4ed24b947062d691c09e3700d478d489b8b2a226a8dfc54d237d211e2498846a2e345c480f54738e2e113c3885471883a1a22a25c5952895)) (q (ReplayFast.packedGroup 6 0x2d0634684ad2431210659d8d2121b621045a08f2d01da2cfc52e89ab166e031c18e8cd69b870db45984b419a4216a46e18b58935b436c5a0921d01da413c4d64dc38dda436c2d486c51bd21a3459f4db98d1a377c2498f07168d22164428cd69a4348545aa48419676210452e49a98d1a3482420c55d216e0e6c6dc90db108248744d3c6c51352269c9c58de89b73436c08d80ed1b6b413c59f4db182fe351a6d6c3d70da203dc8f091c690fb0db443e4da786da05c48524da58aaa40ea6d1c0f709360f5c0c3916920a9367e1e69133039536767818b3e9a7f169ca204cc3818e330a39ac4c70e6934f692392089a43046c8264b39804600440bd935e934b2ce44d384a3134907fe0ec90d31f8a07fa66acf15242d07560ea8386996f1c648e5871699233f1c0d34b459ff20c1a57bc03f22a528160558ee8805f00bc65b49f9843e460a454c0910459229e71b828f1c61223e0fe88750a36171a1e6c04d079921f60b88fde9083485482e85a5141d120e2d58482907f076443e48398be219aa3ffc35706b2522a3eac0f722ee4e123d9c21d1fed1e7e7af92491e9d1cd611094ce8e6743045098b3116762adc2aa904b1356297403a816d034a1f447e8865503de02f40638b3f09a21ac47b88463169e0ed42ce95028a4316742904459898a1162384ca5b13522cf45a286538b4246ca328c1d9030e41d2302c1f921723dc22f0c3d71a6511662d091b3168d08e630b87090d8101f60248fa280f701ec03e82d905a64aa4166823884cb0d642a342399b1a36e49988cd680f701f416992a900f636320a4c2390152014c3cf407b80f601f41698dbd00fa0b643459519059a54c203dc3b500fa0b6416992a9059a01ec1f483ef07d605241328d8d08b2095c7a7804118f111661548c9286b700f4a9441499b1a012c9058cd7192636ec0a480ed01d21154009801b013606040df9016858b156c80b426580fa0b4c69f92a900fa09941698d8c84cb01ec1f583ef0c1a01f416c82d30d16549c6e184f719ae324c6dd8db704ae05241a28277054254746cf84270c5e3bac41f88411152223c39a868f0c9901ee03e82d905a64aa403d8d8d04ae335a0adc28908b101ee03e92a900f600bc13b860d05b20b4c6c68c930542194c6cf862f13f2099203dc07d05b20b4c95482cd00f617843178d8d19ae367c023829f054248246db8c931b86056c1a283391a7e36d40b0835b030205ec2ad81d280f709dc306807d05b20b4c95482cd00f6363466b8653008e324c9048dc30c0a19447c28d3e80f709dc399860d00fa09943d9888b111e20ec3d883b9084e09dc03e82d3255236346cf82c50542046c03d8c928f6709dc30686508e6718343fd92a50ffd194e1668d8d19ae348c020952e88b318bc1f7802f0c1a526c11b8691254d056e306802f053a056c1dc86950d221ccc453865282b720fc42088a9111e1ccc347865280fb1ecc6d3941b1b52183422c92a91b161a2c166952702b60aa41558c912a36368c6d6807d2a32369495a415b9b6218341f48f4f04ae0964025804119aa187469e8c91086636b427b803910723ddc3ea8d211b6228141448d9d06a2056a502caf50a162bda3d9d41b08b24aa46c5868b059a0da43d995271b623d3c12c804b0082187469e8c91245636b41a2829d034628126d2c88b1a7a011c6d247b3a552362ca0d8da90c1a11641f482770d160b34a8d8da32a32011c9048db1239e18746d686fd0ca6222c41d80391a7a1ecc6488095012e5474285817e807300e47c8541ba552362c3cbc04f059a1e5a7c2c88b1b4b20ec3d94d21867e36941a882371b3911669548d8b0d160b34a8d9519008e3d3c16692a91b161a2ca8d9519008e368c9048db10c163484648827708b2205430e86291b5a36a41f786fd288a1ece01783ef077632dc27a84270302006c7d94459859a4aa46c5868b2a3654640238d21192234f403e8da91eba506c22c93ce80fb00ac13b82cd2552362c345951b2a32011c6d192091b62182c7c288411086223c3d992b51b4e068c03e83ef1b5a54c630e91cea56b09dc14f82ab1b3a36b431783ef0dfa193a7c2c02b059a4aa46c5868b2a36546402392091b62182c7c883ef1f0a36b2690d2a91b161a2c166804125ae36b4301951b1b46546437e952d04ee0a846ce862f0c9a22247bb92b51a4254be09d91a2aa5b0b34a95c0411e9d54a6a6480e8a5530b7416b8da280b309fc31780592551056e0ad8da480fb01f403f80530236468c6905527859a189c8e7951b2a314af67bb92bca54b20ec41483b90d22193a540d527150127e6952865092cf259c06480cd12c5259e4b380c513f1549e06489e4aa43549c06280c9150d18c6a8f82c51b8218c4020952105a23244094952793b203344c05521aa3e33826e0cdc119aa0b3c6694dc185b60b446c54631859a4ce4a8e42c5aa3e54741668da319ae0b546c69521058a013c99c42c5859a0b546c686230f0a1b1c7d5867b1b8219c46e18db905aa36341668623102a34fc01880a72672010464986110c46205469f925b04ee0b1440287a3107a18c47c88d9f07de0a8c6de5445a88a194aa90ccd705aa363431182cd2a4254963c0873b2a4717dc3635521859a188c40a8d3f2672370c924804f1b7213dc4f280c501922a02a8fc2cd01d95476166951b01da5462a8dd51b05be) (ReplayFast.packedGroup 6 0x2374008801f0032436c48f809b00ea3fdc47881192455173e1068933133a322404c8953075e00442fc85f30032089c2e785a71a9a1d9c8d989610dd6247c04d93670da232fa2e7c99d041a089c46b89171266322404c8953063a128447280110bf2007c2f5892901d6031c68185cf209a256435f91a68133235c46e88e50022007c00c909f013224a4075891f0136031c03a8c84841b322400c801f041a1ecc08c420d9266235c6448d27133a2374472820d11e2061c0ec81fd0fd2216c6d689531a6a21744b089291e063c1448f86cb2a1136b646b909f013224a48da891e9a6b1e2447281d9133a23740c388d7191224cc2fc85f312a61bac250885d0da236b469a92a51251349e07980f711e208360f3820c991332244788841191223c446b899d11ba252c499849f076613bc693895925fa413447289290b5a4244063893f10ee05bc9354d2791ba252c46b849f1a4e165487b8881106a1f3488e891711ca453c4798073026603141c488faa29f235c46e894b093e165469390f7110220d43e6911d122e09a41b9830306fa0d7a88ed11d11e601cca79511d8bf217ec2f985eb04d23c3c77988fb06da4c3a693c3b309de1b2c472909110ea21dc42a8fd1243e11c4494856f25fa2564661c895120d322646b899d11ba252c499849f01ee061c47281d9223a42424cec933003e006494e8119133a23c446b894b093e03dc4728597111e1b2c87f88f3266a23ec062830d24f1223e2cb81d9093e03dc9299177111d267649988d7253a23c407b8019003e04642fc84ef076217cc2af8c8919864a9c4ce914f1a4d4a9e2af8cc3133a4a9c4a94cc391ca235c008801f198624a2644c8d7253a23c449988e519124a9c4a9909f0ca624a2953c55f09de0ec43688cc5923a2582644d29d11e2088c48b855f1266006400f81190bf213bc1d885f3191233148a7c91d0dd5331647281d911ae03dc836909f12c224a41c98415092a453c1004c8991ca235c07b8011003e322484f892901d6031c6624c8981ee0ebc4a9831d09423cb4a368d3512521f0c2658137123e4d9c0348c88a54b132c48f529da53a3f044a5529da53a41b44b0529da276245c49988d7093e0ebc83888e501e6165ca8285cb11f621dc1c68feb12b24da486894d30ab6454c288892924eb059452c522b81ee321a661c0eb198541e62cb9078955f040c43b85a3075e0ecc7e88feb03ea2abc3bb51e1843e472e1ba83a893bb158498689dc81330ebc00883b10032157425d84d7013146ce1d780110766007c2d384cb08c2117c17a80e8a3370ebc008802302f64baa8c1ce291a360b54737509f875e00441d9801f213d46061688ce0a2d30b5c62d515b89aa0394a6551538b5632a287ac4ef0762156c48e40998132102285cc4dd04361b22859d2eb24164bd284fc5a709a2117c84f846089770ebc1d8855d09ae12ea84fc6b501d1426e26f8ed6a11304a494c458b8b161e1a661c0f71985413e1b893a2a027076480990a4a09b1d846a64fe78a9e3f9a824c55b0a1935362e081e723b132b62d28ca8855b0ab46a6491b891a32b448d4f4b8ce6183c34b8f4b254140ee0fa81331ff7075c8ad4ff98f42208a7efc9f11f8b2bbc5f3865317f13e8e2d690169f23169c2e84f8587160e243624f15829603b2783c6af26593b2e2d485d09cf7040c0b6919a9a0319dc93a4cf988a203aa673cd0119ce0b3c67c484587ae0edc20a93f1108a11ba718d015289d370e80a81029b7305d46b94db58c5e528a399c6d12165116622c873299ab05b48444733a0da2d6a22ccb5908b20e2c59b8dc30e6522160308f9901311cce1c58b3708b229743998885156d1cce598816d03f6545439989ab16aa414c416882f1fa21f4c0f781a5018e01d466a4d9d8cda3cd46f34d2182a20b24a19445988b2284a43ec07510f909ee13d8e7a88b3367452e81d924e60e8c59b8d210726157c2d48b3108b22d54101831d168e403c98195070d9603cc0b281751e1644f49ce910d169d11662d4903f0ba2116459f4d9d94ba49cc1d18ab706ee34dc47d8eca9a4326ac939949f25a933566ce8b3a8e67067c598836d0e652d2626e86c895731d341998362955f1a2c8ae4a5f99aa521252cc0c7290a3c540f749ad86ea467a4d4c7931ff5269e7e893ec840712841014885830e0e4ca01484181e641c2384c84116761c2452e90db1c6203b493992151b6a269a384cb3b10822cdc384888514ba38c469089ad1162427ca2489aa910b297471889ab14b226a471890db01da2cdc84f888503ce4ba252cd0db1c6226ac076904f21ea2aba4d4d0c107211c2659d88411e0e210459d87090abe26a48248a5893532cec86d80ed10821c240cf89a903f24854a678ce10d8a37a42198ddb23020ff41ff8d9b1bce326c14a8609253a1fd43d8807f018e296c3468a5e94b3408c55c49a9a0462aba384d0db167e2cdc7c885790b52485438489ab16aa136486d86c51b722d62384cb371f2216a490a90db023603b438484bf135212b45aa49a999b636ec063831d14b51c2608d86c50e123e1452c89a916913e1624a8f849f23157c98490a90ba6123426b8b55168e26ac7c2ca5d1e5b03dc18e885d0a4a34ca101c39304053c1e85485a9072138de249868d0eae411c36890ed116538c686d84d92135348684f83a284071b44a8880f70405)))) (q (q (q (ReplayFast.packedGroup 6 0x85c951511d86d60db450550f98aae3ea287bc55b1f51431e1f48f1c916b22d482947558b461d542bd8fd11fd607cc8638774a1cb530c11350cb905a0e82856c19b02120842848c091057541e61c992ed22293146379885c98331e048984c17982e0a3c1468c18982f305c14d8c5085670acc13d8af0a09b1fbc7ab82bc8f6b1ed4069502f80820aa4a4c4ff589da13cca134fed96621cbc5a74fdb8bbe1932149c29315f539f6022949c9caf1e047ed452b8a564d1a700c21302a5332616682d3102a3322432d3df10ca0b4472b4cfba7be39f2676cced05b60b7c1688e0099db338c67682cf19f5338e16982dd19c5222e444888b1eee1edc87c800101ad3f6e30f87409f270dc457d4bbd896212d45de44f98a9a13e27c1c561012e3fb229acf831a263b142188ec888ff16f429a847f0b193e0e7c18ed7085e346a7c1c42d086634527bece591d6a3aec1968d0c9e5b211c11648978f46225a78fc74d1f250cbea25832e99cf339c78f8e0505a237ea78fc2db05aa39226e0cdc129ad1fa618a87e8955f11ec6f04637872618da370c7670dc100ee01d8aae9253167c494485d8b46411a042c55510b9019e04280669e3b00eca874ef383264f02768c54f2a053b3e2ab8f8299d30b6c67446578c2a195a719c2d3257d08e633d823898ff01a463f4e178a9e50d2202c2af080900e630880389beb1c74a594d358ed234d2343c0b90d0d37c61d591e89bdf12848bc4de38ece4fca6ecc55b238136b62d593ce8e0f12b43834d7b8b3247aa6a1c551283d34d63a693fe9a4f1d4c7fa4d038b4a4e02662c04b02f5195e01d83bc8783195c266871308be0f042084cc38566070c15a48bb895652922b6c5a1117615bc2b693e7242d22ee2d080c708764564428857111761dda653c1d9279932661398364991300f48d147258ed21c9259cc03d015e4b92585cf5f2a2d2abe30a9223046927e6002800325663282401c67910060afa090c03308620484069468386fe1a0a4efc2dd05be334a453c33b067e38b21e4c5ab07910a062718ed109cd09ee453827b1c2e0a041438e0a914f277c453828b052638ca4efcdf11bde0a646fa427b84f209fc13d49dda4d2354a4cec49113bd24fe30792a092670dcc1d44929892a4caa48fce911a2a0b7c76b491b9a2a3b5c1708e2491f737ac6f086f11bd123ce2f490e491bb08841064191830200940c88efe914b0dd40c9855b13f121c63ab93e88f43165c73d416782ce1e8242ec49b22d5211e2d485d71d96157c113475d8a621d723f4c0c50269008e0bd851280230ebc008802302f64da4288472984623fda2fdc5ad209917e603481328b9f089490e45c783b208022c9c4a12a2114862cf8e3689df524c58543b381263c7a1d8c85111764e6a12dc593082a329c876878d10ea14642e341f191021f340994183aa1a48b20bec60b0d321ca47be401f8c9642b200cc019003e409c478401f91ca0ec412d88dd030e007c00c83af00220ecc01181d90306252c269902f0b4e4f5486d854908c224fc0be891f017a05bc45281f11a861f6c1f691dc8307096c46e859709de076412d88dd003e006483689610a42060c4ac875720f22abc2d5893e8a4325841d889330bf217cc4a986eb0da237aa1d8c8e520da0ec2277cfd110ee48ba1d8c96104b6237400f8019075e0ecc0ec83b11296134c2d3822508c2245c05e839321961f942908fd1127e4e0c0f743b184b623742a981d90bf217ec2f985eb076225649da8ef30977438443b43b184b607ec2e1838b0455096e00f801912664a44767894b123e154424b825b043e245c47285970b8e21d41d8896128de226c4a9818312b1096e00c801f2522252c12d88e5076317e42fd85f30bd643d449f93051de5096e4998019003e4a444a58ecf123e125c2f985eb076223cc33585cf075e00442f5915b09aa096c6dd8ddd051e36421d8c9330032007c948894b1d9e247c24b80910762060c26a93e111ca454c05e81d9084624fa1d8c961123e24cc1d785f90be6254c9b386eb0da237646f183ef1931007e00c89331252007c25d894b1236164c5ab88f10fd2247c438856112a6277427783b1043e172c48b887528de33123f4c933125212ec4a58551082a4cec43a887710aa3f44472928f231e076407986cb27a64cd447d44bb803e24a400c8933075e17cc2f582210976247c247906d293e23cc33585cf09ba1b247ed893e8b9f258449985f90be6254c37586d10c96378a25dc87125e5083626e94ce803f24cc00c88dd003e252c10689290922239484888771fa23c74478890703b2164c81e420d91ba24a44998019003e252c24888e5212221dc7e8820d043223c40ec8cc307162562106c9330032007c04cd0270455007e47288dd1252007c48b809912a64bcc48f8847233624fa04cc22509ba48540fc891f091e026200fc9290b4223741d783b1003e254c26e919b127e153c0b7820d091e247c2ae84bb081223cc0348371034a1f447e8865503de10bca81420d91ba466c49f816f0022008c0be84dd0b420ebc1d880991a86247c10d855d0976102447888f300d207641b890cc813323741d78011004624fc0be816f1af5007e46e89290dda4bcc48f8847167224fa00cc93311ae267464488e5041a245c04c89530942173c00c89291e5a3fdc47840198b9e24cc4ce8c8911ae) (ReplayFast.packedGroup 6 0x178c9e680c50f5a15bc0f7903b24f244d42378173061a015a0e9d00502d62f745d581d320da301c44d8c0483a72eac0e98f0520ce4c2c3748ff98b2e2de45f58b1717fe1f8c24e91971065074e5d581d3071a40641bb9139201209a498d8ff90a821d4c19889e501224e747988181009a439a0e9cbab032607ec2e19055045a0e3480c837720124c6c0e781d30662022c0c05055871a40641bb826926360244158941d00964e7280cc59707462de458b836b180e2c5c31b936ea00b05ac5ee900522762b82802d1e113ca0e2c1c481d90b2e30145a78ca70fae3f447a088772786513ca33851b093e2f1c9fe81fc9ff307642cb8bff169e12d49564e31818a49e26a0c4cd26ed239e71888bc82d705ac54b4749a03241620b5c16b0b8640d42e1816b045628b40bf8bab0e921e244738b788e932eac3a48c0691d3301ca808ae091cf040c43c87d310ee3f442a9859702da0db46a081ef035240ac85281f3073200a40c2818911d2239c0ee8ff88e9354043a48d469cf71274a494ae390ee4f0a0b5ca2d02d63fdc10c89e5020621dc7e88b7902da07bc0628389169d05ae516838b15c5059e0b5816695c72de4081859715c621dc7e881d9112a3012571cae329b639ea78cc5431e31328e9e6857104d52aee1c68b4e92531b44946474982da2aea1fac0c503dd02fe82988310f9220bc3e9831d00ea0fd482a81a5027204bc3248185031205ac05f41e1a00a47ea0efcefb085506ae10b855f135a328c01f928a8057061c1c9875728ee1cac396836d105620b44178ff11f9e3d043c98feb0fa614643a481df03c24c7c82381ab214a19cc029802b0f490ec61d889289e234e348bd8f1087eb01d41fa83a4a2ef05740bd484d844a07e23b8c6d10eae167c346841521da21344598770803f155403c801ea12b0e147bbc3830d0e16322f6c5ed0bfa457a50ec55f042e063c0e6489380ea0db484a81388fef169c8354005863a0c5c33b860b0d32224c7bb8f5725a2001413046578fee195a228d2eb08a23dc2441c6d9110527d650e917713e9447688e8f92a70b055401e81528b2316442e4538380820bda7c9ca171f262d828ecc0190b7a476275fc01b24b1313e27681992861305e60b8c4e9d4b3afc7528e13230b0d0c75848398bd220e21bcc21f06f24612972cded068e351a75fd2e51c360cf475f53819bd233846d9832d1bb53656004801301dd1fe61f787f89697354418142918522386c707829719490a461488cb3051632ba148c291169516660578d9489f3166427c536d9aa21c529b3c7150c661c626a8c6df0032104200dc01b001a03ba6a5cd511a954d7e27694eea68f2bc46e28da126560a147ac8de6a65750b46e24e079ca20b747374d0b9c06460c70749219a1624826c7ce471b1d381600a80090301373603d8dcc924324847024dfd8ab6391a6dfcdfd1c0d36be25283b7087133760fa80bd13bd335e03d8cdd19ae36fa6cac03d01dd337603d8dae99af0b3c6ca49df99ae277c6ca82db19b9335e6c6942119ad33966768ce49c8f16b487d8d3d1f4535962d6851299f70b7c7234ccf868a3432665cccb05a20b646b24ccb99960b4c667486590ca33ea7d8cd3d202d37ee13482b11bf6051c01e8fb0a3070b3c1698e289bf30b3c16d8cfc99eb4cac7074ce5a30633941708df899cb339416b8cf49c970b5c74e4e079c96381a6fdc2b10602051c6444d0b9a1637ea70cd2ed258d37ee6fd82d31c3135466a482d31aa14776a5c91dd1aa54cee31a866aa6633ee431a827aa65b006c00680e8916f061c45b532b9ca20b546824e819d3a0b846824e4b9d020b5c725525f8016497a984c0af1f654bce6788e0f05a2380a976c1b7254b00fc0bd4e5ba8d6387670e8343068a354a70ecd73068e386a6fecdfd1c3a0b3c72d4dfd85a637f28e9c627239d41e69368e59059e0b4c1688e1b1d760bcc6864e4984d254aa6e5c2d71ac924864908e489a93357c6ab82dd1a910f4602483d09b8f499c16e82db1a3536d65ac8315136d1d3e1c18f9c8dcb1b943a7901e8ebb1d7485b49f993f236d23fec8bd0fbe07ba3a3cd911b960cd46e346758e5e37b228ec60b0ff910ae1c991150e8e1d2428e87570b6e168c0ec8fdd116241e410487e51fd61e9c42e86750c160b7c21587fca0f3076483c51898afa15ec95250d7895a1a3486b50c5883643127fdc597279a3feca8247598eb246243bb41f183e2474a8a2d2471e9d214e06387df10a6451490b52e986320c5c4f552e5866a0ce471652bf82be060295ac0ad1f6502d605a8210a56716b49b652a983364632889c5a32225457e97a902d1f4d3c5e0ba8fd91a473c5c9014c87874e3712097c55510921f4c8af83f2824f348c093812f190d348e64981251a454a9e6dd8c950252336a952c351070d4a86304829519411fe614480290ff14a762d5906aa50316a4984479980321e64375526b8c460bc440a4f619ec20c8a934c597295607ba86bc56f0ae2435c21d5207a40e152c2a78a2ea4a71a345aa522d8b0e15ec940522b83360842911c3ef1e3948762ab9234a3d708fc1208302a2a300248a851e981ca11928eece1b066e384a8e0c26f06c928760ba816d143921660058858a367064c8d3d48b06cd466e7dc8366a2f30dcc8e6517782e229ba8b5d3ef0e22456630d8619202d453e3a891d0a263)) (q (ReplayFast.packedGroup 6 0x3352474c5872a2a279449d8a2d043202fc8388969059a0b1c0bf8b790e7a05b48b887251ace0c5c58b82691696180432f86af04a223a417b82b5084e38424b4c09f072123a63768bdd09a21ad46ae8d7f108319dc7a385cc831306243d245878b0e027c81a4587813e41b45d58a2d11d22fea05fcbff017e210404f85870e673f045704587975641b460383930e66279418e82030b0e2faa399c55f0442527c58b8319116230142d490a90ba62f1c24684c70c962faca378732908302fc5fd8597013e2eac07384a90b9622043e6883510ee3f4443a8969141e2d5c4f288411ded283e603809f17562fec0738ae103b21e4c24593d30d9603cc99a8b4e92d34c2c58b87e316f1161e0ec900f07424c0c365882d01e63f4489e858692870e4c9ee4537812244e41bb82690a6214da4a0c7e311ef51b441548cd88364e4437186e7274217fc353942e8cb744e47c1874d0cb521c685a81ee817f02fc5ff4831a1ca47ea2c3d21717b902fe5168587043202fc4388b7906da20c2438c21920da301c5708187072621c4a014831aa2a279418e907101e61db4926838d08b24f2c062882d10623f443e481ef026a05b42508b6e90974f5c9e5458797fe28b404f82190b0e481c05f8bfb10962794118831d1fee2b840c3879d16f1212e08188771fa2409c57081d927a62aea3aec6cb0eb9176608b8f288b23131c37493070a82407a05fcc05017e170c90380e7084e164443b8feb17fe1a3442e85d8817f027c2ec8bab180a2ffc5168bfb127a24e44258ae12a2a27945a08bdd1e062f1c25980bf10e30db45bc484b8b4624e449e8fdd00562de23d5c6571d89197625980be8bc70bfc1bd83648bb341b46034219813e2eaa00fc01f00f21eac425420d843e083204fca97013e44ec57085e317ba027c10c81d9119a07643ca8389178e128c93e88771fa24f4c5a742198432027c5fd8223299e13744f285e317ba031c1c4924e8433027c10c927317f5086610c91cb013d086604f85e317ba088c10f8bfd13ca031c1c4894083c30dd47e540ef843a078204fca97145a086404f80ef03ce087410585330bb2137443841018d5e197438c40ef81de21c41c5810090e3178c5ee89e5018e027c10c921507520e241b980ed12d22d42080c5e30432027c08086df23be11ac5ee80ef13ca031c8368871168504062f18bdd20da03bc4f2810110e30e241cd8a0f0bc62f745708c0503b221c22b6c00929f10406572865317d903be04f82190bc62f742d0822509ba0ea42ec838906d215245708ab103b2061c06681f50fae1f6c7a087d3267a449a04fc09f0f66086204fc38b145a30145ff809f13ca178c2b68bdc813f2b8410c85e312862cb41128c0717fe23dc5f584c7021a44a49c28153071203bc6ca8fbb0202027c2a18541263923de1128bdd092623dc5e484d907121b143848b191bbd23de368849303b21d5c87687d711ed2cb61b0821896332d343488c00928708642f18555044a0ea41c4836906e62ac44a18dc518020c3c58c4ab188b22ac43288b2c96a3028463c4b4393ca2f745f68bcb098a129c03a8d1529f632e24a1cbdd0d8a2d346f4494197ba1b140768b4d1a35086610c8a96926b0dbc8f8492b818e22ea10cc38b043123fe06692688adb1a34256856c843328b42f188ff17ba3fdc10c89e517f624ac5bd816d14b124ae7fb821913ca521443b839b11ea0e2450748ff945a30145fd8ae1020621dc7e881d911ef22545bc48f59fd63f44a7e48cd94be27922f1c8cd0bc61ecc57048cd8716178c46690db11ea4a442af928b06ea26b401f8181002a0cc4804809c91eb2a5c2f188cd23fa169c99381d9180a2ffc6038a2d0eae2de444a87e1071222fc1358b4e919b178c10e8ae10736178c1118f030712283c1c5822513ca301454b8a2d178e168c0ec80c5030e07d43ed8b790fa605b46d243d18e32117c1e884648f5b09ac9d7877a8e474a2c4d6816500d207bc849813883570dd469b81aa8cd3168c1358efd2799178e213858781ce2fea1e0c59723f10e8e062831127b908cea62871883a7024c33440e781ce2a5a0b5c6d50a39039e0b5900503a62b84073924d16ae279482a907101e6165c5ee823320da0e8c2e588810f9a20d40c9819f07820c74829813706d201a47fc8269263614de804939d0662060402587ac878324d45f443a3975a2e72119d24d003241c40798b5703ce1d8411994e106ee44e413490090a6e1d4c391833125fa1a9c954841d20fe022c2ff8f390c320ada119c597071a0e8ca6f8e3081cf475c3768bdd15c22d5c4f2907101e649340c9819f1756300c39e87250466039c5bb88f4846708cc4668943128223fc2f1892a81cf0b1c073837704d22d2c128865f2399039e35a82c7249a00647fb907103ce064c073918b06624d64693838702ca21cc2bd85870ed60d7c1e082ff0e2a1c4424694c522ba49a2073c6b501ce0bdc7b9825508c62d2ca4484cd27b523d65ac8b2d11ea23dc5a185e316a1300e9268b5713ca41c40798abb16ef541424f8bea926f09a498d900901220cc415c9333273903fe06e841f03d603fca1d4935926a24dc5bb8c030bc6300282ac4b5093e2fa25d6cba9175a52bc2e550198d4645ba3d6c08b0561178e24f944f10ea524c36a86d311021f3443b8feb1fa221543ab859728a61ddc395872d0a3a) (ReplayFast.packedGroup 6 0xe4c0ec892903fa05f46bf8fd91fa2527c41690a7164d24a60fe83d9072605f4110929109ea2da45c294d106d2064c8318d9f1ba62d8a1ecc17d0442157c85b817d0442157c0fe859d0736545455f8aed0eae4bfc5ff83d90a32153446284dd0722064c569878d0ba60b1c83186cb23120c0a466c175163109560fe839b04aa07641c98b2d0fae3f447a08793105a0804365839f01e643fc88e4255919a09541cd837b223a13d40bf8db9157d233627a817f02fa0e6c49488cd0eda16a4830904b157e23b485d8175071a14c4299845904d225a41b34929919a05f427a817f2a2a2afc5748175125225561c68ab692530c4c6b348cd83fa05f4a8a8743957e2bb4500865b8eae3f9a2dac01902090f6611083d9216253021ecd29115ae2ba471b873515bd07f683683d915de07640be85b5146a157c5c38fd90fae3d0449489f103fa304481f8be70ca63c5c5fc8bd50dbe43043a1907a83fb41b41ec8aef125227c40ec8b871fb23f4441681750b6a28d44ae896102fa1f8c59481fd17ce194c78b8c0117f22f5407984bf0cb61b8c78541fda0da0f645778b8703b23f647e8882d125227c482983690b6a28d40c987e3165209a41b2875320120ccc3ed88630fae3d040ba895d12c205f42ce85a7119a2d6c1638be906020c0c07986cb03fa51b428d8bf909f6106c25c9146919b05f42d3906d07b22bbc0ec8b871fb23f44416892913e2414c1b485b5146a064c3f18b2904d20d942a087e1117e1f743e4855f12ba2584a308c1312aa123425084b317f223345ea495582fa41b43f493d901e63ca45fc4929a0da0f6457781d9170e3f647e8882d0fae3d042da8a3502fa4a44110949f17ce2ca478b87e317aa304426c8093218205543a1cc1301e64bfc28d81fc8e631b7c3a145b5a0da2ddc5c343d982fa3f041ec817520da256c0be84f5146a05fc2a792ff182609544f891710b6a30448608d8117aa134443e8be68b6b0db42a781750b3a0c748298cd50f3a20b403a806b030a3f4432a81ef1c2e3b443988df0891716d48ca43d9a0da2e1a12ad51502fb415427a82551de221dc4408fd1106a05f41ec848b02ea23a49828aed071a2adc5d6853728ca2aaa245cef110ea152c2ce839b157e0e4c44d89a9091646945c286cb01e643fc99a940d15f50f6627a839b168505f612a905515ca063c5ab907101e63bc443b86551fa221d442a854b0b3a49340be817511d23f647f181ef09f615bc0ed8731076a24a41c6895513de2fdc24f928f08de0f646f84929817a108c5bd80c52a422784947892913a242344f54b7b93562d1c52c928f12522cfc59d908d16a9108e5ac80c513dd05f677888771fd63f4443a859d136a24044828b7116f6127c166838d29262e1436986d50da21d5c3ba8777084605f25bdc9b516e22dec5984255a0aa0954573839316fa07647ec87d71e8246e4293820101e605d4a15879306d61b2c87f8b1c84ab079c2e08b7d02ea251c4a584f50736409c7fb9071249a066c51189e901e62fc47c08b53058e0e34605873d25fe1cbc01d85490a9a362463a832b179e06e40db90f11d4a40241c3906f1e460954a544f81862203147a381ef18121f747e887c9105a04d409883a5093601a41b4836b179e3e0458e5055a0da30345c39055260a2bba82ad06d181a2e1c4748c1302ea0e345ad8ef120da21dc7e881ef018a409c4f8500b956e5404509500591524e727fdc37d06c53fe6048939c945b031c691441799fa33c41a6c2d71a3500ee2ce817525fe1cbc2a690d1117a22e43ef8867103607bc27f8a2d069a0314063836b007505ae24d83d7226a54249c6841702d53f2e5ff94129f771d5ca3d4d239a4607ba443c6d30daa221a7c8c44501d93e0e1b683a4874707641c983a29e8f12843f486d129261f0a7a1c3932a0d1e463ab87d70fc21e421d1c3a308b11d0e25c87429c63149c415882d1ffe3f44847878c915b16744564ddf87ea11623fec0c50ffa09aa243c117090d22b6456910f1c2d2ffe0ba8bfe9b4f045ca234c51a316511a3e0c4f502fe351c0ba816f14311e467ff88bf18a21e4207cc7c101f135fe2ce872f28f247925bbc1d90a9e2dda27ed20109f935761cd839098f31d9c7a14b518d964c2c3748c7913d62c8c5a8946298f31f8c4cf946d1625300e5f187e3161d300606394f51ded108e77888771fd6213c2ce842314b253c42b890aa97ff1cbc8894bfd8e5e302a430c64b10c12fb607985c68f971f2c8ea43f78c960fda5f4c6bb25612f2e47a882c97930c4c18e89aa978f12cc2508ad328862b7a5d6d0d324de07ba211c4ab018e108a5bdc49f1ff52dde6d38fc71fb12dbe0668ad696a30c749748b22969f18842054b43845605fc5a1816f1a8d2d365738abf0b920db483e4b43945e28049828a16968337141ce8dd4811f023c15a4b2d8b3a3f640f98b1982de285a572c39b20692aee084830088ab111422a858c95631ba400c900a945b05d4397834a93370c7418c899a941f05949ce48e982ea4892465c4d31f211fb6357865f0e31161e3b68219871a1162051d06d0432161c05f86ed013e23a4516893d12722b846038187072646e43f688cb085630142d490bb0a922de41b680a292d30ccc1be93451696358409e86ab199523a651682190b0e02fca8a89e511d2430455d8bc7062201d45bc893b86da))) (q (q (ReplayFast.packedGroup 6 0x2b4a197d1d702090ae62b78894849f0f541eb8f8f179d04161cd906d000a02fc718855b020a30246088597049e2ba431b839316fe07fc1cf816506d20dac0c98fcd03a222a4591424f820a30248368c111c622d5c4f58953129e001405f855b03ce511c6d380f3108a2fcc9ac849f255254141e48b5517c60e3458d8c0e820b001405f8e3120da0e6c78b8e85020a08b46ea824f0726264c18e8dc4849f165c57789f1078251f443b8369134d04162ad8f290b2e064c2ad8105113618dc1c981ff07420e7c0b2831906d207440488b27071a4c42082c5970ab623c44768abf020a0cbc44088350fc62aac1bb82690122402415883311c8e093c15c432f8b96350c24e84a915a62b7c8198ad685730ddc04882b8820b23b447881930ab62bb430587570b56133c5698551095e350c197887711021a3c7f588351e3243443f182c70e4e2aac9a2901b06ee4c340bb81049e53165c5778b871e52172c6a1849d09522f545fc903317cd3ca643b88811fa220d486987e302ca3fe45944e85981a2df457387910726302c1c68b5306263a1278ccab711362d6278bc005017e38c45ab818f0ab6369c00c8f291e324d649198f170b5a0e343b08bc9120a0f24a078bb91d213c5e6d38019288e03cc0c7855b1e2e12d418e83c1110220d43e693629e2f079c4698f170792463278ccda70032063c0bc81771e321d844824f299b4e0064a23894713d22fc4422831d094248cc7484f19a88e408c42281b9048608f42fe8ea51205182e576860b15ad3c5e4f7860b13b138c61cd906d15ca08ac7188a01274a28d2718cae520da3c5c7188f192a022dee5bd8b869e330e6c1158103110220d443b8fd110ea3ffc1288abf15de37449e591f702da0dec8058527211e430a78bc39b20da2b941158eed95ce4e946064e3195d22dec5bf4df187360da488e8ddfa0124c6c91b44358d1a213c7f584351ba74dec8794db98e4a349c6cfcf2303aa17fa6bfc8591ece3e6402591a08f23168c0ec8fdd29a21e44a1b4d77a3623e1c3fb48b184424dd23c8c3930f2222c26bac3931a4535c61c9948706da05b42b385189adf376c6cd82770cad356e2cb949710ea21dc8be8d599fa23fac9f58774968b35445a24105828204140bc81d09aab3dcc2884d23830e0db47e74cd5891e44d2305c5970c1530060bc83c895c70db42aa865095632ac480f41ffa1a607fc7e8851b15c52ffe2d181d929a23f742158345206d2dee0c391f6910b13b44424b77863a3e0a420c3d708e71d5c239949310ae1f3c42081a90a4e45b2242c1171e3212125a1c1a50ade46f43e74b1ba90a24a452c8877076a05947f592510a2126a618e8b1a920b079c4824969a90a296452f892910ee05942b883b51fd64f943ba4929818e3bb4a424905a9c24632466cf23225d21160bb8179231518ae248862b24412106276856f08261d542c6481f818e435c8cc479d8e561e923a1d4070a333fc41cf85270a32422a315d17f0b95182e25485cb10ee171e7e8884f1fd60ada28bc8f5105a4f2a265c4150926145a15bd0f30e4e1a3415b877687b343ec7b742b7a082423c1da8f7484ab0f0c2884201847e090418041fd8cfa1b020bec54d091e2112002c1fd000a0e4c0ec825502fa167415b8d7f1fb20e8c3eb8f410f26506410042b782fa09542ce81fd000a2404482808b170a077e1c683a281170e4c10488b1023e0c740ef85c6800b00141c6817d07b23f0455f81750abe0954002803b0ec21db408d84f5073611646ef80c50fba3f443e488a3105a0e941b4836b155609a489c90090ea61d34198808b15d242dc423903f1e2a3412045c55f011643649ce8ad300d212cc09c408b8dda23b447885a924b20604025808b009a0adc323870715ae1a9c23184cb28450f66002838d119a05f412a800500761db41cd84591bbe03143ee8fd10f9220b41d28369223a4c6c128907101e604d42468eca84a32afc1b68a0080771db41888218800b09540fe817d000a09447e08abf15da00ec7e5832b06d20dac8048aaa84a3233427a817f1ace001627a873d04aa07f40be859d063a0c5c6ae82c7000a2e145768957181e2c9c7e08a33249a1c94838826922e22fdc0798f0f16961b2c35782510cbe18aca4983b510be3b42002c255062e07f40be80051f822afc555803b06560ddc804400583fa1d5c12a8d5d062e0c7427a873d02fa16740bf88cd0e863fdc926907101e6044c1ec80050c16031c69181ef0fae1f8442a88bf208e1dd4345872f15f62dc45b18415092a4de436584708c172da47f38a26800b233427a817f058e0954188831d03fa05f41cd84270d6a1344305911d073a09a46bb8d5b1aea00146aa460b919a13d40bf8757058e1674305837b04d23c3c365879d03de1f5c3ed87e11ffe1f4c45f878d0eea149c3979051142d1e7608d80bd025204b417b902f1971182e6b78d591ae2182c42043d98e7a410c6c4425583fa05f412a89b507b23f044c981d907263f643eb8fd11e821e4c41682010d960e7c079836b21fe267a1ecc255136a07f40ba817d0b76167427a839b12d605fc2a788af06da4bfc4c989ef03ce066c83885a90ec20e3408b810f135627841ec89eb184e35cc3af858d06f61c9c9148269103e1094195903f0a620d9a1ecc36d06264f2c3688e310f39095612a817d0442157c85b81fd07b2) (ReplayFast.packedGroup 6 0x10d49a288572235182e57485a50aae182c26385d08c172b5c71b8ade8bc3015c26e8f708b8f0db45c344659df6486a1f1c7670aae13b49a08227123a30043fb83e31f0d0f1634685a30e06171c45043b193e2086c0fc432f95d21a342d18a01065e0f148478777117e20d41d843c59fa220b41d8c25107490cbe0b68abe8117168c045430b8b463f447f594f71fa9096e1cd80570c0a2f8c5748a310b4222bc127ca3102da2dfa0ffc96b02da26d208aca2b02da2dc2082c0972219022626689a729cd020e2de87532871015e12781ff0112015c1cd8083023608b408291d7065e064c4548aef12c225745fc81d90dbe297c5f385ab0906045492a8f8683ff022402b8083020a475c19788a90ab607fc127c0570736020c08d822d065e37541c98dc516820c5c6e88377155507fe2cb849f0b9621d457793d922ae2d6c5f38d5b071a304a044c0570736020c08d822d020a475c776408380ae0cbc0c988a90ab6041412785970106096c044830b076216b469a83c50c6e0e4c2ad81fe878b16b447888ed15be043426491250dbe108444185ff217e456438943b1820a015c19788a90ab60ec456f889b17ed0ec608684c9224a1b7c2108579266a45ac36387148617093c041825b0112165c02b832f032622a42ad810520b603fc00c8adf125e0f1212dc057073608b49d2899281130224041824f0b2e015c19781931152156c12d85ad061618dc1c981ff83fe0e7c0b283690766544a185c5ad15ae25542cb84910b9621dc42780cd238623fa12dc0890106093c2cb810500ae0cbc0c988a90ab60c2c12d889b0c6e0e4c5f281ff073e3754248816506d24b2c760425b8b2e23bc5768ad70eae124412d85cb0d961b5443b8feb11ea21747e48ab70d161a4c39582c7266a1c5477c81451b650226082808300ae0cbc454855b07620e343588e470112090447688f9072636fa044c105065e22a402b824f01060ec407f846b0032165c0c9855b01120f1631b839303fe0e7c0b2836926b24b02044c4cf08d600642cb8ad30c1649fc24b887510ee21547e8808901e611bc2b784130e91022669a80ff0ab60f149ac83c9256602240128b4507ca50f21e2c16502ee49a404480bd23d90ec626a85ab08d600641cd839122b60b1c07286b5078e0bdc2328719047a3dcc20e8f1f22710c2e55f889b1709020e127810523ae015c19788a90ab62bbc5c389f106162f9c0418bf9021a13248c391250dbe2f542bc90ff266a128c8a28b2911822d6a041c10523ae0cbc454805715de2e1c1858be703b2165c23584910b9621dc7e890d327a605945ad82c7076209a41388b2906d60e344ae89610326156c2768c130eaa020c1c3857d0b023e1c7d4940f0e9a522a041c35118ce020a1d8cf0f28221b2c079862a81070d741a88082861707648eb895d12c2165c2ad84d520b603fc2678bf917aa49fc43b8fd121a607d40b280bd26b20f240449458849f04148eb80570dda25244a28c0d16fa27a45738bff18160e34082832f1152475c606805715ce0e4c5be894512921bb45ff8c0b049e2f842d081d90ab6391c5a980cd27ba0c2c58e83772591093e69a85ad128e252c0c9855b071a1ac47238b531b7e0df41658d270bfe1ce41e382c480af093c2cb8ae520e203cc19788a90ab6369c1d885e1078a015c5ed84ab163654145fb838d168d015e83880f315ca093c1978da71152165c1d885e10032079c42293592552009c0cf8005093e172c43a88771102215442787cd169a031c45d8415271a4beca78813308760c5c30683bb252a015a5a6c32f1152093c2cb83b1093e2b9483880f30b9621d4a4986cb11021f3441a95051b4e17841e28019108a064c2ad8b3f1e1e4d8c1348317161d17864978597093e172c43a94930d9647aa1e2cda7003241c40f3855b108a4d641e492a88763369c00c907101e62d5c0f385c10326156c27688d313c221149ac92a90792276424885cb10ea215488592fb07aa27442a383c5011a4f143a68511081a16b4a59424f865e2d5c4f48947129641c407981e71152156c6d3884517e24d6495483c917c212541278c0b0b5a0e349e28b53179e0c442f0424f865e369c5f88b5713d241c4454894b128e21142ad81e726b24aa41e48be1092a2b9407985c103261d5c90c83b10d162d4c1638b170af60e1c5a681d1273a0d5458e824f062e34ca5a6ce1127052c5e0cc924705ed2b96082832f11522b942cb8b1720e203cc0f381930ab6475c6d3896112ba2fe4422849f26b2172c954887511020f2442a88350f9a2f9c9b192fb062e2f5486c8b28962f2d5c8eb89f095cb04148eb8c0c934f107c7de83bf099a05dca5f495397964c3a4a7c41519a922a6197800517f6039c2cb88a913ca12ac063819314be2964a4281d902ca21dc4408ae11fa21f34838903b01e601a493c8317162e0ddc98d939c915300145bc8bfb0b2e0cbc0828b5715c2475c603863707260e7c1b58537162d0cbe002839b01460cbc572822b129e28bc5008a350b2e226c31b83931152285c1cf81ff06d244741a0838d2636363a4a7c39b15ca08ac082894f12a6165c2a9950102062d341288abf10ea21dc0b691f710aa3f44815852503de07cc0348129017a15bc4c9940925ee2b7a4a9c94f15ca2df46b88ae6929f2b941978c0d16f62bba454ca3320622bb2305cadf07ae)) (q (ReplayFast.packedGroup 6 0x19c836819b000e24945138be717ca1d5c5b4836d00de2cfca90930f061620b2037c0190b4a155c27685bb058e01bc97a92371b724fbc31493a880df46ac0b440078196015c2ab85a5003e54540609071021e4f1c0f3806720da16ec0639245000e2e1c51a8bf918260db48b88953226e2d6c8d582c702d1001e02b8067018e168483880f30dda001c5198bf7170a105424a836d02da44dc0f787270fae1f6c3ee8fd12926206c3e987c910a220b41a781a5210e10ec987828d1e95001e02b85a50aae019c063924520e203cc0cd84ed0b761d5c18587d110ae03d42b781db03ba001c24a938d2432487c89b83d50d161b2c2a38df50e21001e06385a100ae0014515892d126204545b881ef06da45c43ee843d034a2144349806f00ea01ac003843681eb015c0638757003216840f3819b0b4a155c27685bb242e4fa43ee87e1087a214445f868b21a21c9c97a92371b720ed4314939327522d1a065c01f00ae030483880f300ce54544ec89e103fe032c1c6876d218211644e89521129e4e9c0f740cb80ae007c060951500ce006446981ff12d641b44f889b506da1d0c4ec85a113c2155c2d29071021e4f1c07981e7033613b42dd89ef0eae03d42b581db03ba032c18581ef10ae1f8421e894f117e1a2c34a89d121a226ac878872727524bd439292370c52367a065c9ef03fe26d44b5906d13c627844f888d511a2234c4ec85570b4a4f1c00c84ed0b76548406589ab058e04144e890f102d24bd439292370786367a0b4c01926d63eac2129044820b155424783d7129e11cc42b885b0daa1b4c3c591130a521cb4395818881eb16844b589b503fe0db444a87d70fb6122c3e9851f0a2a06a2060c0670032066c2d28557042e083c364922724aa42dc26b85ed2315019e08b86df098a48c200fc01f056e04141d181d900ae030412d906d00ce249c4918be317ce2da418e839304063d0c80783a120224c0c5ed816502d205cc36586cd0d9e20ac417851b0a4a149c0c580f301ea4bac7858fff10921e3c1da8bbf0eb612cc1f886490f49019e02b906d0eda076490b87dd1fa220b40ef8c1112c225745c380670fc62ca20efc5a10eda077a12dc0c1078a3c1498586cb0dd2096c21a8be316d22f6c47b8c02878b015c1e28be508ca2f9a1e2c1d90b42031c1e28c0f18260c744a143c58b42015c232881f182103060ec89d911a223544f585a1078a27bc83689f1136a0e4c2388f43201e40449ee930302d205cc368818b01825202238c38d17910f1602b855708ca27c4782930b0d961ba44cf89e10632124c1e244358b46194c40f8bf28747007c1cd822703f2015a197c3930b8e28d2082c2b7003e015c2d2855715ae264c57485a1065e207c128819306d2007c4c98ad7018e23b447880570b4a155c5768abf06d62aac03387dd03de059408281d080cf44e42a08761063a031c25685a10b4a155c27685bb0f92214477b813901e601a4033939d02f23e1c1c6858d29ca1162197c0c7095a1684829882d10663f4421a42b7803e015c836832f056e1db49cc838d01da1164a908d0f07263f7a15bc32f03b20adc02b906d003e32b423889ef17ca304c2d080c707260e8c12d93dd0dbe0c5c7878269164d11c619781d900ae41b415b8371003e16942ab85a308ca27c45f3895d1f8a485c063843d0dbe1a2c34a8b5b058e4cd458b811088cb168c0ec83931fba1d5c3938fa702ca3f0a197c2b700ae007c56b8993018e0cbc576838d007603b4682432f818e168402b906d15de16942ab832f15be125489b872721a222f43ef843590a645840f7432f91da23c41b8819300ae169436f84c5065e503c244437182ee4d62197c057098a1b7c8368aef0b4a155c27685bb15a6129c90c868b0d2a2adc787871304d2505a15bc39b0c0a015a12dc9ef17ca194c5fb401f80ae1694a60801f0bc2096c15b81d9065e289c51985a120da28d41c9838d14260c4c06693dc865f076402b8187065e41b41b8838d08b20c4c42590110726171a1b8cbe71aea2da2197c1d900ae2f945c285a106da05b445781f318261f5c3ed8f050b2221543e986cb17ee132c85242b78bc2007c12d805715ae2bb45008251157e05b41c68459019a21c49e5425ba0da096c608401f80ae1694a6085a30bc2015c2ab832f03b20dc400f8a270d1a136450982c7142e1e4451a8f050b221b2c5158493082a0f1421a831910ae282c9fd8470803f1784197876d003e35740ec82c716d222543eb8fd11e8220b489393fb1805007e02b832f08ca061c2f083710eda0e6c00f8f050b221b2c15b839089b3168c066843d27a50ade0ec85a300ae155c16384d91fa2213c7f58895056e124c5b844d987361f944168857224e413c079934515f6447458984cb0ca1007e02b85a50aae0e6c2e385d103f220c428b848d098e05145ea8b5b17f2155400f82c7268a2ca2232c5a3115e50047ee437183b228c41b88fd1112a2dfa1b8cbe300ae25344a88a3108ca30442c88bf3082a3c1436581d90b72168c2d285570fca20b43e88857224e463c0798bd109b2182c5918371074a093c5bf81f3214a43343ed87e10a2a01a4146881b0ae605441a780bd0ede10f2305c269268a0254a088d2088cb10ac1c98464865f168c2f0805715ae09445748517156e0b1c3058aef1e0a164419786cb15be0c6424984151556) (q (ReplayFast.packedGroup 6 0xd3e0248cf884fb09f47cf418b8b06062a1a6c39b22390cbe2f2920c86130b7c67142eb827a468a170d4151615029617080a4856f12548ab425b85d64c22128c02d2541093e09d8c88848b167476842198c1233a2104c09f14dd07fe2ad8c0083bf16aca7441a98b3e10f20c6c53f0319062e2bc8476824339f47bf40a5814a048202cc60900b1062630f9524830b01a412241738b46329a0b4c0ad278d04e603a849b197104766a883091689045679184112771044e7dc8b4a818316942dd92eb1f4e03041e391ab1f5603d2082cd9f0ea6466a07ac1eb083e4112038c5a5243a07a40cb8070818316942ab85bb09da3e9c87c83c90e9a1c847b191a6811743ec8594057a206241201dc075093604e2003c2211691001601d8005000e015c39980a28077001c002803b13ca015c05f906d180e028c2af893d1272022c60285a9207e2f742e884c50ca62faa01dc005000e015c05f906d180e1bb4051893d12724a445ab822109ba2f7457090610b420e4c602842b0412232405e87eb17da054a003c03b00ae3f04003401f83321144996817a800f015c01d819b000e16942ab84ed0b760e6c92681e70032007c97e838d0ec234d420e8e4729c201c439c85ff04e61d4c31a8d2706ca0cc41bd92a91f320ad200fc03b000e015c2d285570736491400f84d100da0e42038c5a50aae13b42dd93bb246e36e2036d24d003241c40f3819b0d6a0b1c58b918b0662349c1c3922d1e45007e02b800700764934a8a8427000a3c0c00f89e117e624b44988a2b16e22f141b6865c803f015c2ab85a5073616ec003803b248a01b42e8848d1e0641c407981e72a2a01c4060894d12a230446078a3116fe093c5e8836d00ea0f5c5a1801e8183015c2ab85a50ba212340038f03073616ec01d924500da41c40798427063a0304368949310561f0c44f9053026e1c141b48df1223a01a4323900926864682060c00512b6257c51a8bd50b8e1972038c0570aae16942e8848d0b7625ac4f783b113d626d40ff89d10aaa1b441b6884080db41c4089810f249a00640f3819b0ea23c143728de30722030417e833106662fa458b817a807701b402b80070aae01c401d9163000e015c78181d900ae155c0039291207e41b407a89e117e62fe45e2831d072612cc7a183a120224c0c0b2882b105e146c292852725d63ffc42483b50f1e0fcc2b3811d27b903d602b92910eda03d44f58bd109364f641c68b5481eb03d425093d9043103d683689f10da211c4807403b80ae155c0038071180201b43b084ed11e223b47818d7715be2b4c02b806d20da2bbc0038557207e2ba436880712522264c01d8abf11da23c43b0876d0b4a16ec1c6845924ba031407a8aab0cda19bc1b5909681eb34d43b085a50aae13b42dd913906ee1d4c8048f3d1a3a1a0c2ff407180ae001c2ab806d207e0e6c038822721b64d0408a805720da07643b6810501ea086208ac05713262afc5008ad3007601d449d4105982228c46ba8b7e81eb0c4c07a882b105e1f4c08a8a350b8e041208acf4328de0452082ca35170e2f540c3816d0aaa06a207ac3a5065e0e82036c00700ae155c81f8071000e015c2ab839b01ea01b40fc9163044e041402b8465181e2fdc10189ee820b015c2ab85a50ba2123400391631e0607e44f88c1117f22f545c380f702d22ca43e587e280db3c1437486cb0ea203d4038800700ae16942ab85bb020a064c985940b00da1c9c0b98165030a303c5fb8b8513de250459341858dd21b2c0ec85a3222607cc41687d716a22dfc4da946d16e105ce2768fbd21ee1c848d941059e0a1ba436586e501ea01c400380570b4a155c1cd8227248a436c03687270d6e06240828a3317ee27bc6d18bd2820b04140b9818520a506261cd8369223a16942ab92451e0a1ba400c8751201235fc19990f8830b20ac416946d022a444a0b9ca31049e2fcc0428bd0820b25ac4da8ae313a103d6038800700ae16942ab899315d20c7407a810515de17440fc8f0322c6123456f86d1157e05a4555866f262e1f8a0b4d13906ee09a43a9874d1e6206dc87b4105800e01c457680f50b46264c47688f100ae155c276839b1e0a0f8c0368bc70d962b7c393930b123a2afc55583d50fc60dac41588b510aa490207ac99311de23ac2138057000a0e6c1138a0104a2436c32e8ad2819709a47b38f99248e0ac2060c4ed1f7a0f241f38f6880e3015c2ab88cb000d01b63a893bb0e4a2ac200fc55502da1d5c2db85a3112a433483a87d70fc201b4038851f0a4e06147ff88bf0ae61d643c690d108321b54396879c800f015c00f95150b4a155c27685bb249a079c838810f278e001c3b68761071a163472384590d0e1094a90867f082d001e27680570b4a007c0f39071021e41b42ab9515278e03cc9268fc1000e066c2dd85d1091a138c8788f250182032c5f18be717b62f94513917316d220ac5bb40cb818e34740638d0f0b42015c2ab85a50ba212349268fc103f60e6c1c882cd058e33f49708807104a0e64065881f0da22fda065c5a1181e2fcc127913703de1c9ca4a40c18aae16942e8848d13b227ac4f089ef0ee20ec2003c057003e019ca8a9071021e001c2ab85a5278e079c27685bb0eda0e343b08e4708b21634a908687084a33c467e86a10699001e06580570aae169400f9515018241c408793c703ce) (ReplayFast.packedGroup 6 0x436c04f83cd08e62bb4111855f268213f600c81aa88e74794239854d11662b4c5e2818f23750f36111855f2682006486d903f079a12268f2854d17a110e64c287570f5a1b4456f43cd83562baa15bc1751b121cbc51942218f6628020fbc021000e122423b85a9000a0f3427e843907c602fc249855f03ee42a41108b6117662e4c5cd85d302ea1a442528d7b098e10545d141f7800a2d842c981d9000a05d40fb87d70fba1f2442888a3176627145cd83150d2236bc15b8707095a49dc5c99315174510e627e85a9000a10e428d88b121522ecc5cd8b9317461a442d080cd094a10547a48fbe8a3710e4166855709fa16a42dd8005143e286c34880cd0ec2313c2ab85a929863cf468d878122bd10e62ab84fd0a36164c16680ed03b2001428f89bd13861a449e987dd10a23dc468d848d0f024a4c21c451f859a164c07685650ec2155c2d48005122624445cc8653032634d45d08f2b1e7a4e542ff915f05961b8c2108f9b0d11146e0fd8227216d13f62d4800509fa530451044fd83f616a41ea84932546001428f851a885300145d543cd88ee001421485d103f60f34002849316c216a42ea855f000a4d042e9848d138a13f41e18ba28bab02fc2af81d9000a146c7ec84fd0fae3d0442a8def22c62e8a214c005085217469488a20885307ec23b83cd059a022c0fd80050ba210a44e245d18f024bd42278846885303142ab85bb059a1d8420b84290acb0c546824429818a155c8b1876103b216ec0028429174203dc24d85650fae1f74a1f87c9082604d49af838319d9159607b80c503b24f342b2943f0f86371c09a43cd800a0f3446e8a208b8f058492c45b9a9da05ca2dbc0051389164e00280c5019a26f223bc2cd07210086003802108ee30322c8c1b71c4502260ff808888ef145423b8a348b0f1a5468d4573859a046c062924e88ef2e1c93993010e7a027c11181d902ea11dc232857324ae304c3f088bf264115ce4f8929117cd1196166811b018a351466f932d24b10f0e0ec80f70fd21f0c3e2943f1fa215949e641a98d2a06a210ac37d201100860108c0c80cf08540c7905e80431454010913b15dd00863d98a02800f019c003846516b62cc45a9816d000a2cdc0c3819f03b216ec22c806d112a027c3ed87e10b4a155c42687d3117e43443938fa725ea487491b802102ba057c1d784ed135636e46d283c3167511961c48067000e14542658465071a15ae0028bb488cb00145b087570b4616ec0cf81d9000a01b444a8917122a028c3eb87e109da16942ab8f4110aa22fc89390d10eee03cc393921d00e21c9497a9237032e07a45cd8465020a4cd41e186cb0dbe2e4c8c78ba2800f001c5a983890996001e2c380068a37001411089c482d313b40b444fd800a2eca214cf031721001e03380070852146c1119301013e16741c48b590e123fb42a694bd09f914a62af8223135a01a4945816513de4a443ca820d293e2f945e98c0f10c22c9a292c38916b1146e0038389142513fe2368a328853019c003838f87122d6a003c2b9000a14542498bb50eae168c0ec85b9000a001c1c794d50e7a02fc8688c7302ea479445988bd10d615343ef8867172607dc27f8f0308510e3e00285a5298227140ec8005071e2e6c8cc8bb2871f157c0ec800522c62e8c1c78bb2800f157c002903f11ba001ca6a90d1117a1f7c4e281d90a35001e2af903f000a3dc400384c50a3f2e6c3298ba2885310a45cd4007800a001c4e2451ba42e3f645ee44e3800a2e4a245c37f06c511b639794ed1fb10e3e2c986d1238e37bc293885b118e452a060c6cb1e1d019e03380c109c61db41c78458857300145b040c180ce00141c68b3680df106ca7340678916019c037838916a501be3d98abf0f662bb40b687b30b4601bc04f94dd0a9e13f4577406f8b461ecc2d2884d15de264c037905d15d2207c7818ad680df21344c985570b46067c569807501822ba4037881f15be458c56b40c1909a264c2ab903f15ae0e8c1cc900280df0f5c259816d0da201bc2938da50f9e1f4442a8fd1057211b2037c75722da1e342b790e1118901b62a792fe80cf122c002806d00ce2ec2036c0051591019e0028b37033e019c05194d5115a2ed2033c5150aae16940cf8005176a168c0338bb30baa3dc410d89c5103e2e6c25c8f0317462e4c3688f031ee212e42ab85a50baa086c922801109da16ec0f38071018246ac35b8faf15ee3c9465f4067833e019c85c85a50aae49140cd81e720e2043c03693c700dd01b62ab85a509a201b228bc74d0666437228ac005176d138e1c78b52891700142458b3709c6284489d8ab289c7122c5098fc1156d13662ad819321ee406c3a6872106c5122e2458ae70916132c89d8a2e899700145d84493800a2882245c3890913001456480051f82288223bc72f182511ce39790d088e31bac23d830088cb2ecc3468b9a83c71d4c8e040b58b8202d20cac19503c63bd2228c3770ab640147e6443d9cb610ee91f91dc886b0ddc49b442b9cee0cec7074419859a339c4908f9d01d9105e07685ab24b910463ab826a87e31b4473d43e38b3a16845ee43d5898a211a1e6c4d1108d0f1689983cd14390ec685f8786874b1d8467887811a360b5c7bb8cfc856b155c2d2901722be3d7430d82b4825f4eb409743a395ee3b3a1ccc5570b4a066407588591a05)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c2003c105000e0e2c15c4007820a0084003801f16fa0b341c887b3013e05bc2ce854f033e05fc39e8d8929ba07640c381f31a8e1f5c3ed82251e821f4c79b8d67224e048c0d3401f800e04140108b7d059a0e4442685570f66067c55f81d9030e06a400f89b70eae4fa44d7903f056e26ca00fc55700220b341c881f9074e34dc4268f71018a06ac00f8b6b1e2a194c6828b731b6a13145c0401f8aae0044166839103f20e9c69b808b109a1694038903f003e3eac60c8dc71a0906ae06281d90eae16e49f4866906161c9c3f28071238e2d9c2628b64835307642ab8b89137203140b987d703523d045b691c722c62dd20d2c5ab03310416082838b020a00840b6819f034a0e9c0d581f91b6106ae00382cd020a06941d38ff706e600840b6819f0656351c19894151b92366c19e8247035506960038105004206941d8809f00da302a0d5cb1f154e2c840ec81aa8763001c010819f02da041427683b1034a1064010836f07850ec61668d731cfe0ec470d94150847331419890088833001c0108105034a34dc0b6907103ce53fc0798c0d13d2252c60580c50eae07bc3fe87dd0fc230243e488bf21a2483c3938be10a16120c5e7950b17e10f0e010819f000e30345738b1d181607643ab93e903562f8439385ab1bbd06960b6819f034a027c0bf873d1b121cbc3e082251ace0b3439e842313de396c668831501da473c1798c0f0c3a134438c41a5859a05b40cf808b034a0dbc20c82cd109a21648a0808b0aae1ecc69b8011078640fc7818071235a2bdc39382bb15562c9c59485b9133d0f0e4269521078510666a991dd1ace0b3c1be8d6083fb4fbc0fe41a5859a022c42684ed0b7606941c0837f06fa10621d8cc67059a0b7416d82cf1d76343472c9021074b0e143a7434b850637da195cd47190e33140bd8d9b008a0b6c670424590b245020d5d4ed112906962d2855724760b34045884d0b76386c73f907905b60e1420b8d0c820b008400384cb059a067c0028515020a54540d2836906de2c2456481d90356028c59687d71e8209a48049371224d06ae1c88557011609a415890b7029a3dc20d2c1052a2a05b40cf8005034a028c2a78ac903b242947e38b2c834b0b3408283910b5216ec3b0800509da155c04594c3216e3dc479e88cb098e052c8af83a5026303345cd4105859a0e440b6819f000a041411389c5159203140ec818703de1f5c3ed8f410fa6471c6d28ba325022e4a082c2cd072216a43b0816d033e00146a6907103ce066c07994e1020a0da41b78517161227140f180c503de1f6c3ee88630f92069405182451c2e0ed4393813107622eca098c0c5000a0c543f48f47026212cc5d1806927122e4a0d2c1e70ec253842d48d4d0b760b3427685570116105c9af81ab0e7223342ff84210749041683880f302da067c00281050146271406281ef0fb61f4c43181a5048a01a403a83b517264e248608ba31e8e2eca082c1e70ec253840cd85a91a9a16ec0b6819f000a13b42ab8d3526be06ac3938739020a0cac1a5881d0fbe08360f780c5138906ae2ab81e729c2353491b8071070e49343434021835600845be41f7aa563d3c02581ca81ff0f647a7402183ee0e2c0fb843929fe06ac0108007041a2b9c0ec80ff0f2a11cc1ba821f1f9a05946058be10eae495c77e920e81ff00840d581f7087208343ca80ff08e7027c6058fbb179d03fe1ba8d370326087c8a980ff1dfd11b62f49522887310e41c581f6887306ac0108007087211cc0d5820d091207da21cc1ab13d206ac6058007041a07dc0d580210eae13f40ec85b90cd21c9c236809f22a616ac16283c706ea064c21c44fd83ee06ac244d13b15cd11ce60581d90eae4fa45f0446d88da2df2232c55b21f634f41624439928e3024392811504431d4c64c420d835628ba083c4bd0836041c83541f7899606ae010800703ee0e2c0d5401f8aae007a0d5c1ab041a08821e6c6911a3508360ec820d079a2e143ab93e916d10f36106855f252240fc5bf8b85056f1d5c13588bd0fbe05cc4da420d8446076415b9301013e0f3408d8795041a10e4294817528c2479445e854d0fbe495c5df44398912303a1e6c2cd01da1cf42b98f372a42347a15bc2230abe4a4481f90db079a0adc04f873d208605d4244846513d90ade15b83cda5220f344f782230abe169c2e9848d018a0c5439143cd83b2168c3ab826b117a1f7c832928a856f088c2af85a70ba612349a0903f25220adc4f68bf5018a03dc94589ad02ca01a40f7909302650ade2af903f252227ac3ab82230abe169c2e9848d268240fc94881fb018a0c2c3e289ad1e7617e2110ca170442027c0bf873d056d088611082cd109a03b44b383c3859a022c0fc8cf1074e343468283431b8e062468f422183b2088427f809e8443155c426903f14623dc48b1848d12d60f0c51541ab871608840d58fc1157d06ae0d59301079a10e416686ed0d8a027c0ba873d1f82537456c80cd0d22361475f8d1888730b3437686c5013e05d4397868f059a1cf46c28ebf22762dbc68c43cd83564c041e682cd0e7a3f04a6e8aeb15b2083406680ed1a3d0f36980809f23ca15341118fc115d2485456941aba602088c2af85a725224d042e9848d079a06ac5c284fd087106ae1e682230abe4d0400c903f03562af21e6c2230abe169c2e9848d2682) (ReplayFast.packedGroup 6 0x83c08085ed0a421942080c217277e2a5c00a8a8709ae29f41e29212816b06dc88640a386ee09a43b08d351e7a08545a5403b8c5600ec0028015014627f45438aa3152202d43468693249a290205ac0a3000a27f4376811b002a0d841c6813901da1164113952119c1028e01d80050bda2a4400289fd098a3dc40518017002a001454390c114ce21f453e403b800a046c00a803b0dda02d43b6838d08b203b44fe95210272089c67040b58076001400a8a87154614841b0403b800a046c00a8101093602d43b6838d08b20c444fe8a8714ce548403a836d10fa00ec4498a97025e1f1a05ac005016a169400b40b5802a1784002810107d211ac00c811b0b760e444fe88e114ce005c03a836d09da155c30283990746079c0cd8cb3058e0dec3ff82b51e1e46ac9b58f2301690406002811b002a04043b6838d08b203b4188822514ea032468242258b52001482e8a9a820311ac00c811b002a1784112921520ba135c11385a507a212541f9873d09ae41742be857b0aee15742dd819b0e4a43c4a708f0702024db21f9c3d1000a046c0768d15019229721e8c005150d08960028a7c802b41b4364906d002a34fc53980150b4e53044c08225002a157c8b1903f1a7e2a442f682031545089600a85a72262290200ac01522ce08941e8849313f90f4600a88cb0a9214cc2989167043608942698f7101460f44002859d02de2b245b0901306d20dbc1b2826916110f46465853122ce086c1128a6714e6290428c8ff31545028e0518a9686c315ac550420d952600145d2405d84e6509200ac5a71e06170c00a805d0972458c2eb8f710a62152410e838b013e474410689fd142e280441f8a32841b027c0038a411542299c53e8981030e01d4880405d86c2017204dc1d9030e1c1a02ec6c913fa00547818a7d13022a442aa807509360f5c02e87651482061c07b80850fce059442483f3076a4bac04f817114cd01764c08f03002a01741c58a9b1546260453e8a9109362a8432d809f03f2087436680798712297202ecf0314fa01d48fe903f043a0e2c2ab8a411542027c0c3910114cd00562d3801500ba12e48b185d71e5a14bc2ec405d81360014510809b000a083411381f900f23c0c02e420d813600547db86c8813729cc4fe820d013600547818981108e12341138a7d0bda2a445208075063a080c3ea875d154508364fe801501360e347db813994ce1974551409b802a169c781903f0d6213442ab809b08360f4204dc015207e155c04d8a7300f21ac41c68761166e41fc3938a2102de385c43487e10419026e781800514fa26044fe8a9109361934002898113fa3c0c53e8075002a40fc2ab8a9709a21ac40bf8a6702e235b464584050e3101760b789c517262e8c0428ac8802b41b431585a7002a12e48b185d70a5e176411340159e06001400a8019013607e41138a7d0bda26044fe8075063a32bc0f385570b4e3e6402e409b800a005e32d8a96802b40fc2978731002a13440028f0313fa001453e898102722a4200ad03f0a6647f411384d1213e3c0c0f383910d6a452404d8015002e4632384d2d3060d191e39786471f91166e0028a6715422a5c39e859b0e5e3f847418745062e44e4527405d8136005400b805d23191c1e2a790af02de3242382c45f05ea1182381c987000a25ba372cac3000a28e2367c9bb000a25da366c981148206ac548877b01ee45cc44f465b8cb62a82364c5c3000d1b069a190088d6f02bc183465b94ce27f432d8aa2852b324c6de82951b1907f627681fc8d4346bc803469f800a27f218cc00506320c744b8469b8d1a3fac6e986688d271d5c18e8393030e40449898569205119a64278feb2081069e34681a68ccb04240a7465d873617b40028a5d06da2604987882b20e203cc3248651822e2a42326c36d14cd192625094ac8c8f435427c451987260db40b88d230ae21462315c5c30413001c539407981460822039c07900e601dc512407993a201e44b5462994fa01e44fe461b895226f2305c1870aa6447a2fcc83b102109961ab82648bef10bc4f345ed976617860028a9a891f2f0c5e68bdf091e2fba0f9cbb903e517561f68f1c8027002400980e88ba71a6c2ee869e8ba30efc79f45b9808e4cb40bd8dac85cf02bc17391e6805f0fbc01745a180824cda2c9cb6b02da28a20d9c1b30461119e2bd84668ae700145cc4211831e08422b2cb07000a29322a6c34d06de2882075c45501d514a6317864c8a3f16ac8ac451b896e199228ad103042100e641e803881b30d9c3a68d5081ab10b432b400381aa000c06c44ff8c1e4a7c49f41258d32226409242c18cee0b6416042378f721e8c11b44fda57a2222092c0a705b2035a07dc053024a03ea265c11f1ed5122633b8473a3ea099a017d445005d10e60e1823087630ec42558bbc885f26744eb44198c5e193c4148266825700d4096842f23920362068c12b085e03421d8c3b10952273a1e1c3eb085e181c06843b193ae12bc4e5439f8c2e1b1a195c6bf29d62d3a015c02b1f9241dca3b430b873e1e4c41542b7856e26a45d7831b16090ade4f3899b138107ce5dd8bc1094a2f5a0d5ca9b0da22a420d4c5211521069e2cf9046826304c452d8a850d2a2a72098c13108b21a4454441318d1e4712082c0c5019a276a038c5e90bee1b02010cd4b1a920b3c6e5401f800a)) (q (ReplayFast.packedGroup 6 0x2cdc07980c50fd204d418685ed0d620c245af8af3227e1b2c6a0430982ea0fd2171c06d093e0a7215cc54b0f1201b4002801912321d5c7f488fc847701ac6d3823a856b05d488c429d800a2e8a11dc1d7000a01b408d823b01820e3459b85970b960314035944701e621d442a88771fa20a742719057251d0a76002806d174505be035855b01821d8408d806d0b8200141c68b37082e031468a40c18b2e172c43a878900da01ac0028019047e243ca2380f3292603041c8416b96ae233a00cc06d000a2edc0eb806d049e0d8403594471b4e006442280f30ab601b40cf8597000a05bc24f84ef0da22d840b582231f7a2e6a127c06d06c201b40028bab0a9647945b042238b2e25a20b5c11b0b2e001411d85cb10ea21dc42a8fd11fd6411ca2987270e56144480e83b512522e54484890d17164a3c0b5856f0445075e0eb806d0b6d08eea2b8b8c83bb12d430d41db893e2e820ebcb5700d506862a88b0c826f49946e440c38dde3a3a03acc851a1a0a7468b406da27601ae03585c303ae1ca2035d06d071601ac036824f02da040c43b8fd103ae27bc1fa852480db2e14035c1a100d6093c08188771fa205b40f78597211e3fac3bb8389112a076c2b7806d013e1e84395872d0e4e21e43e981e711021f3440c88751ffe21540eb81fb000a41c492680f303ba0fd449a8a5901862d6c5a3813700ea2cfa0eec9ab056a5482035c2e3170e41c4079924d0336093c035816787122cc2035c757020622043e688771fa221d442a855303f6165c00280c5044607bc2b781dd16e2127c81d846f00d60eb429191f3072a208c480816683430c24127810310ee3f44185816d03de030c44a81db00da027c3d0872b0e5a165c8478feb0eee296443c87d3126a0fd444087cd103221d47ff81fb000a41c407982b9071e04de293855320021e341ca882310421fcc40b886f194208ec96794c70692068409b430b8612093c838924d01e60c2c5c1808507122cd2185c10310ea2dfc1f88b708613093c08188771fa2075c2cb830902da2254847856f249a27c44f5926313c10c26127810310ea075c4dc89b320e2493407983f113610b8e0eb89b485731c9c6d283891676142c59f42b591ae234c241850b13c24a3c4e8425589da4a72127d06d071628d4519907101e6285c0eb81fb0b2e001446c88db12d64934515849f09de513c36886d50da621d443b88551ffe3f447f5904721a21cac3968887104e0e5488a852308de4e342b782230a39069e47381a6849b0534203423982120c1a0ebd4ff0b86288c0eb8239020621dc7e88597207a0ae211cc00529fe288203ac5ab0a162cec03a8da522ca059499140b58ab602d2112c2770a9903461f680d084030b7c11241f383e6123a0c5c57f0315064624a8f10823b06440bd40f58402047200ec01d01e9089e13f89f883ab1dac0ea422599920c22111c5a32799087608b80192315086e25189ba82fb0e4c0be4217831e40e2107ca45000a2b2a104c2cd25ae370466b824f04720c12101cdc71d02499a0fcccf51bf24bca0d5cac7000a28fa0d4c015176105f641586371e823ffc2b4856725dd05c61188dc482df28846d38ba282732a8c5ad808513e104c60028015153104be2ca8fd682031b848a7801881ef12c42558b8a810b168c04240ef80f637a2064c10d222d028e16d8d9a8137156412a408b802a3022042c3c110ee3f447f58ca280ef343473f82df1d7500568368014802f341400b8e9c80cf10cc6f4403b8192161a00bc4331d1100562e18007002a00ec4c08aa3002e16a4a6089fd2986299c0338f7103f21374263821b0356290403b884d14e501de1b683930615019e53e89fd14ce2a1c54b817f02e20edc6be91a9079600ae3b08786802f2a1c550859f14ce2a8c00b85cf109a29f43238a96802f2a842cf8a671546238c46f8a7300ce27f400b802b03f2086c520406791ba1cd40d485ec8077170c003803b00ce07e41c5821d260200545508a410712299c4fe8f71023603b452e808b2a4201dc26b84c514fa0e8c5488075010a368c1a08c7a80cf170c00380670eda00ec04d8223013e299c39e867480ef1db403b409b802a019c8ff803b013e2a8c54389fd0eae299c397824d10c622e43bc869500f1019e01d80150146027c04d92730abe088c4ab8be512b2533c5c280ef00ce2bb2077c0c70ca607648df8bf7097e2f4a04dc03b014600541c5809f07c628cc5f2816f0a9e031c0f78a2d0fb62f4c4318e1709f60ed404d80ef29b9026e0b78a2d17a6194c04d938f17ed028e1c58aa080ef1b140988d1a8077170c104803b0abe046c00a85bb000a2a8c54381010b523c047658a4100ee2a5c05185ed04062a443b0838d097e05a46ec8a5d0f0254841e640a380760014551810100ee2a5c7808a410726157c765848d11c243049cc8a7d152203dc88487c323aa028c5274077800a3c0452083930abe3b2c246811b002a2a1c03b85ed063a080c1d08a91105a0e3425f880d0caa29745338a7d09f2480ca908691068e0b8a03bca410abe046c86083d514fa2a4407b910902fa217c03480772406283c5274101807600540028a8715460d840808f7103f2123410b8a41072604bc2f6831d0d36432a097c4d7098a29f454883d7236a453442d8527118e4452080c005020229041c9859a82030d8400a8005150e) (ReplayFast.packedGroup 6 0x1d443b390e30f361b2c0f840138eda170c04d855b0712004c86c809702f2021c23290fb04be18742d59174810f0dd40c98ab9012e0e2415d81e10cc203b439d850a80270e24046809b0076156c170801280771db439389810a161b14076803b150d004e1ba8193011a026c55c83711a6e021c3b6838901fe004c2858e2d1d4a1b141be8e4e81ff0c2c532401386ea064c55c873b0c4a46ac7d68fab26d234dc1b8855b07120784076801303fe3e9401282eb0dd61ada043c55b0712073c04381f702f21db46e88d9b01fe37b4285898106861b14076803b14c503fe9b4923d004a03bc05789de8137156c0c984ed013616fc3a88ef30ece4ec4a45409b81fe0dd40c981e315721db42ad8389239609a404d8f3121f64c940db851081ff02340b787270eda293c1c4855b01fe0dd41c481e106b60a420f0c3750ab6064c1c4820303f23e147fd83830b5614f40fe416f93020d2c43b8feb07a902362ad808d28ea05bc86c809720da05943b683890b8604e4393850b0d8a03b410190fb102a18748ba41398272514c45e87df175905be2e1855b011a51d41c4816f08ca15d42bd85ab082e0ec427495211a2905be04683750326078c04d91ca82d70dd40c981e301370e248bc8dfb26e6080a046d1e10eda026c1ba8d3706e2064c55c8389011a1db42ad838901fe05ac28586c501da080a0b5c38902d605bc33681e10322389c75c8e9705162bea1ccc3631ff60e0420b81f883c338749768291133e0214591416f8cda37440fb8de71b360d0c0c8408d8e4e05ac09c876d0e76189430c923d0e4e156ca2988bd202a513c777848d219e101c04683df059203bc0db9491073227620b5c16b0eae04e20b5c12f0aa23a8c04289d081370dd469b819315720e242ad84ed0b7e1d9c3a8816f21ea0784779816b1e0a105c37482fb29160fcc285809b0d8a505467243f3a68648f467243f18aa615444fb43e38bfe0e2408a82cb01da07e21a4c59506910f5e59a813314290f360bc939e861716541e68f13061625ca1ead3c907a3514c54f43cd94ca29ac52a868f22450f2e2ca83cb2642514c54543cb94b6298452b875726f90d261a4922f12c5065e91a9237032e0d8a1e2c00715310ede2d582c4875b04342da416382c652fa15cc06d05710e8e4bc801913a90e862ad8f73248e4cdc1624399878252145f1406f896e01ba1c9cb7d17fa2fea1c7c48d0b950de663a8c6909ee309a1a5d467289e12d453d4349a89e4ed425a855313f50c2e25a944e86130dbc53340c189560302171c019000d0a0e13b8dc51b424cac14185a119350ae625584b515090a566a98d67051e360a149c29503ae323c14d8d92849f0a4c12794b706950a4e1278ca504f232aa127ccaf296e383a11dcb1d0032293a0f8c981148211d454841d7852a0a3c1468c96834f127425a897a82eb165c2e581751461064657d8b7f0c962d8a09cc1391821061e2a9818721d648ba0bac4a9144d05be3b3879b1de61d442df81930f2a05ba0b9c4a9034d05be374948a82d708843b141678cf61baa09ac7570aa604ba099c4bb0205031e1c5806a818312d456a406b813e00640358175260a537444e406b818201ac00c8ac103b2027c2a585970b9221dc7e88389279a2d62060c09f0a96165c03585c910ee3f44060817302cd01ae04f80c700d64c144da80c7813e031c982813307161cf439291d7013e031c77888771fa207642a584eb0b2e16cc4838903170a2e1c3ab87a7082644ac5b889cd16d204d410f819307120dd429b8221166207dc80c8cdc82670e2c09941359632478a099c09f1de221e4424813307121e541ba816b02ea04d20b5c09f23c6031a09ac21f0e7a05941bc81cb03ee01a409a866d1b9e36641498de4826b152c82184f716c62bec25783f68267027c0639305013e031c778887727ee2c6404f40c7813e00641c594dd1ffa030600c8abe80d7264c00cd06d00da00145db806b031e17042cb81e704761584099813500321d842fd85ad26be503c20980c1290a12ac0638877109e10dc1da850d02ee2412060c23b0266030409a80190bf601b4002806b03ce046c0b5890b0b8216b43b0856102d24d7c2cb838d288e42f459b8e4701e621143438b95018a406c24f818919da49e20b5c38d2285006609a813300d608ec2b0878900da001400c891902d6088c485416b8bfa142a060c13300d608ec2b081e70b8204d4060876126be104c0b585ad0b2e521425580c710ee213c21b83b524ea14320b5c06b047604cc06085ad281e17ec3b081350236063c03685c3000a369c48281771f7a48cc5cc81dd02dd030609a878900d601b40028019122212d46d380c0826b04cc035823b0f1201b4002816b003216b4a0785fb06e205ac628413380d6369c12781d700d608ec2b0806d0b2e001409a8b9d01ce127c20a9485018e0e34a23887510ee220459b80f310aa213c3e6937f125604cc5d4830d00d20644581413583ae3bc443b884f1fa221d442a824f026a01ac11d856100da165c00282b9071a511c59b80f3018a0c245ae84ab125607c4186806916be2bcc0c8c66303210ae60eb8ef110ea093c09a811b00da01ac2e1800509ca0e34a238b3701da03cc0628eb3172a19245cc413580d6369c21380e703ae3bc443a8fff10ee0ae444087cd1fa2215411d806b00da0014171838d288e))) (q (q (ReplayFast.packedGroup 6 0x64457d40118b2a1db434580110a6214cc2a48ffb276a07e443b81471fd623d41489047162100460c48725002201cc0fc9021027a144431080f480e70df407f868120de0d7c75286c70c42185c288871700e609c40b2927b091a0a4493480cd15e903a61d4803b043e004c3b6838901ba02145058afb1556076409940dd89da037429685310a664d4c2458ffb070205d206ec6a30d5a16ac26a8d37002203a406e80e308b610fc7b1901715720d8c8d58df5196d03a635186ad0b56135469b81f906fa03fc1af871705f218e478f91ed0cd60d8c7cc91771f7900ee1c480e90342156c01d82e1034b0e24076820303f206241be8ea514cd06862e18229149e26044fe8309061a36da01dc0e9002600ec3b685ab09b206dc1d08291149d00ee3b6803a81d3170c074811584520ea2074c0e90712156c170837101da34dc3b6820303f206241be868106be1b1c2f58621059209c4840851081d3004c69b876d0b8604541148193157203a403cd15300f103a62d584d902ca07fc1d08389025e080c05e80e924d2107c24693670466117a097c1931572454c2ad8d37203248f43a983b71ff60e6422d92da822b16ac00991d70eda0e2401d81150a6614fc2a1854505c2065c442812f077e1334204412f8eda46ac39392d905262ca43ab81a1025d0456009876d00760e2455c85ab1a6e088408a935300220b847d49019048a277a08ac5ab06620df41bf838123b2045480c83c719ae3d7c011403b9a6e0e240c9855b03ee454c55c803b00f3022491e850a8077064c55c919f039e34dc1c492cd29921d4c8a0901913bd007603680788027004c036838914ba41b400e837326361db4009806d0b8653fc89d8981069221dc7f5801d06e634dc2e0838900e20234065857b0b56105c15c83cb123e00ec274401d80263fdc1d3876d002601b400e8d3722760e241708071011b3fdc83894ff0712080c07681a505d500762ac801c80e70934206401d949e2a6c187808c80270e2400e8a5d002600741b98a4f190e0c3c54d401380e6004c3b6931b044e24ca039c01d002601cc2ac8595149e27f41848a410c52061a0bad25b1f3a07e2039c3890eda004c69b807105c200740398a4f010b0ea4101814705210076042837326360e2400981f1013621dc7e8808506e605d459f809b10ee3f4400e810306162cbc0b98b3482eb0e243b685ab0196040c0b28fbd203a46b48bc4103a1a62ada04dc103142500763b6801d167e026c43b8fd11fd605d40b2826b0e4e14441da830b165e2ccc2548668861705b4509426ba4a61dca0bac59521a6423c55a87768137040c0ba401d80221d442df8d370b56065c8d58fab01363ea41e485e9157200747b1409b8b5600443a8809a83e30214009826b03e1008e924802284d70dcc3b6931b044f0dcc1c4822704b343ec36084230a21089e1c483731a6e01c40fecdfb040507c64998084819743ec7d8408581960e9c04240cb8712004c0658af1027207c42ac866d1e6a3ae20f8c0850eda34dc1c48013019601cc170807107122bc409c8e1b1d7639fc1488279051e051c0a68e391d72343475b86390cda199c37f8431210a2cf209cd48d1661021600980850197032c1d3906d027101c636285ab00e104e6065807309ea16541c4839b027214c429985491ff64ed472e88771fa23fac47a81f121f63d3c12c925b04ae009c300886503fa208c41e83bd1c9a344a0fec395072e434c2089453068a2dfa0f8c1f9017a051c0fa82910ae207641358aa882730e24170876d0196004c03981390d8a080c0a3814b20420a440c88af521de2be20c8ce1d0f42282a09cc38905c21db400980111a6e032c03985ab00e2080c05e814701c603741488f6316522ae47d4816503de3f443f08877117e040c2088a0880e3004403893e3247a4fbc91b92350bfe3c8c0f48681070d032e1d48c870eda16541c481390a9215649da866d10ee379c7e8866f03b207d416f92df019637a209ccc4d07120b846cd82db05ba0b3c6708de91b663e1422e838303f903fe1be90728197496c6cd409b90b2032a039d06d0026170c1148073010b24cc62684ed07122bc46ce855905c2366c598948d1ba2321c14793472756379c1fd826480e7170c0098229071201cc1a4898110ee3fac49980850ab200ec17080ff2792366c1238a4c810b293c186808c80e7170c009822900e61564499876d0b8608a41c482e11b3602146e88c8705ba0b6c1678de919c236cc7c28071247a11744cc80af2281021604d8b7f010a26d204dc343068204e2039c5c3045224cc33680a11bce326c0c8866f03b201cc0998a0a80270e242ad80130136087c3ca94751b39026e836809b0ab6064c1ba876d0712170c55c81f108ca43ec99283d904be187417085ab012e45d20f8c09b03e2025c1ba92c683e30dd41c4801301362bc48e58389052206dc7de8b5b16aa05cc59f409b8eda004c0c983750712026c55c855b0b86119487d932507b24ce42ba857b0b56105c2748535167d026e009876d01360e248e5837503260dc455c81f11c32396c59841f18b8648f439d862526ba06dca4880ed134a13a49428535165505be7168ee31c8a39c430482268137156c1ba83890cda0b845788f351c4e3ae41458e9680274784009408d8b2a293c53e8a9b0d1e21ea009c08d0ab6064c276809b0026) (ReplayFast.packedGroup 6 0x6643c0838d00764b52004c5ad0ab61434024940f03fe0ebc2878781256634d43b08dfd002a064c276933b001216241c1837f1a4e17fc34486d70dc6137c0f987ff1972246c0c28af0801316b4a0781ff001600242ad850d075e4acc69a8761032613b49af80690bfe367c2108355236d01a62f780830849017e1b58a4e8077315496e8c20803b46046d9400d87160e2402f801d06e6003401d81750045017e00e8373001a0e245ac80f507510076006838900be2c9c036800d00be00ec593836907122d6400e94ff074e4eac6cd8069048e29a45608a190b2e061a02fc05f001a00ec1c48b5900e2496c7ac82570e2203fc593886500d62e12038c3a900be003400e803b07122d645938023010a0a4406e814d028e07e407f8681073e1c5a035c36f1465017e006838900be2c9c035806daa563d641d3808c80d700341c48b59074e37146cd830f048e2e0202fc00d003a53fc01d838916b22c9c011805f2a56496c7ac825705c21e7c03a85310a6615242c785ab15da3fec2e4886510ee3f44035830913fd01ae066859321a5017e1d48d37071202141488071028e14c42998ffb03f100ee8f0801c804701ac550401d871600740068aa0803b00341c480230716007400c85c3045224cc00c800d0076321c593830d136e265445b896c807700642e18114803b00341c4801d00470e2c5ac401d871600341ba81931572031c2ad801d0712008c01d805f21f64c941db83d90a22041499c816528be476c934405f86ea0e2407a403b818e156c1ba8389233e017c01d80ca80bf0dd40364023818e00342ad8375003a0e2417091cb004615d42bd85ab00be105c08289b715fa0c34682405f871215d42bd85ab082e04140fc820319e234341be8189066a4612011c19306ea088455c8d37018e156c00c8ca909b20f8c0db916b05221b2c36f89a1155a223c58a401d804600341c4838b16b201cc1b98c87003a017a03cc3431bd901ce00c85c300460452036c38b04d24024963917906fa082202fc9a1164a2bf450680c5096a05b4934402f8ab60f32011c38b001a0e245ac837503262ae4063855b2396008c13b805f21f6032c99283d9267215d42bd85ab0a22105c0828165036e517c6898d1b1a0a345c9348c85085a1bfc017405f810e05aa011d1cb001a0e245ac837503262ae4063855b05c2078405e80ed292205940db81ef05223f444d08b2510ee0f0200ec30d061e27b2009c3ad060d00363b6800d00d60e2452e801323ae003404f876d00d63bc443b8feb003a514c551401d8e5e299a009c00d013e1db40358ef110ee3fac8368a670e5e51841e8400d8712008c1b98013001a22940c840138046004c1b98d3704d240248bc833306fa197c5a5400d801a0e2452e801300460dcc006801d0712017c04d88771fa2040c0b2931b20120ccc3b6923900d9017e69b81931572156c3b6806d292201e402f40238026003400e86ed07122bc401190fb05c23d3c92d85310a66156c023813900e60e9c1c48f592a5602366438c9b0536379a039cffb1ef901b64d58223167d008e1c4800d15e22974011806d06ea0e9c04d8d9b265621dc1a88fd11b92040c19d8b3080db046c1c4801323ae00345788a5d0dda16541cd806d013604e443b8fd11fd6040c1d482911cfe386c0a68141028e523c6988d0d03da0c941eb8811208e1edc052406d8712064c2ad821f0f2a073c02fc16502063f4443b946880470e240068af114ba13b40118c8706ea0e9c6268d9b27564cac14780a106ae0d646f3855921bd008e2e181151a6e00341c48af1002613b43b685c30326156c1b88ab923960a440db84d9292215d42bc857d01da4cc4011936903121cec30c82b3196e1c4402f80ff05fe1b7c05d94a109c1008e2888e5b076a268c4948b2a802316e4076400d80261db42e1801100da53fc89d907100e600341b98517264a004c1b9838921f6475c2ca876d0b8609642a4855926a611a49da8331054621dc0118feb0b5604cc345924a801b0e2487d913b29fe3fdc1708f4f24b63d7c7ac8559001a008c2d5808d074e11a2046d07105fe1c4c92684e080e700447fb83a70a2e41c40f3913b29fe01b42e0801323ae13b41c481a50b5601cc046820326a611a41c082ff0b1a3e4438a40738b2a1db4345923d0266142c45e83f128b500461c4801106e601cc09781918eda05d698d82588267411c551407380220dcc1c4807301eb37ec07a412f802600441b9876d0712064c2ad8ab900e604bc87d93250a220f642c8412f80e600441b9855b28ea004c1c481fd0eda04bc07680f5842a07e2039c933002100ee72485ab06be0df431840118026475c008837500760e9c527838900e60b84a9585590c52326a039ca4f1b36091c533403b874e321c2768595071200ec1708f4f1ebe15240239249276a16ac43b8feb11ea2f9c82382df19c100ee6438389189a366c16782dd05b636cc6f4807319c20e0c1c293ab1f3a1662008c3890076004407a83a9149e27f4184813305c2496c12b935306fa2192099ce7f0522386c0a382db1a1903d68f0803a8023004c01d91d70b2a0e2400890fb05c254ac7a7925b1eb215249a98047276a4f4443b8feb11ea2f9c8238b0f06fa01d416f80e985b23942039c5951652411c45e8dc31415004601d83a9043e004c8eb838901d2004410180852042)) (q (ReplayFast.packedGroup 6 0x34600980ff07220bc472d4069802a00140998b0516060ad457f401381fe0e4417880d1002605fc0348531037e06ec15d82911fe6408c58480050322536452440698026034407f839105e20bb40348391059a1cf4752817502c2060401f835d05760a440b794d529b2001454a4133802a00140cc8b0480d303fc1c882f101a2004c099817f0e7a3a941bf838102c2060401f82bb052215940cb819300d218fc7dc93490aee160c0c3419781fe0e44178801301a21cf4752838106fe04cc392808705e21cf40ba925f02fe0bb417a82cd014a00545f481930b6207b40c385830cfe151c212847f08fa0c1a099c73d02d9004e04380d101fe0e4417882ed05ea0b34052813326aa4d44752817506fe0cc483680130cf64a24375862103da065c0bc82c5022215e4888830083db3ae470d8e591a1a08640f4c0a72099004e00993490bd9004e752833102ea05940cb817903d2473400941e985160a647134013866200542b2801306320adc5238b0114b2265a009c0a50025065e0bd8225007e0aec0c2c34d161105b60c28c668267021c07f80d107220bc417682f5014a16ac0998be9247a3a940ba837f07020cc43a9816d04de09d431f8197076e113c223818703d9065e28585ab02f6065c93d804d0a560a44221856503da4c6465f8f3282db01a42348193246d04ce04380ff07221aec05286e101fe0e4417a82f10d521da40f485f10b56034417686eb02da1c943908509034205ac230858903da17b498c8133066a3aba0f6d3491d72386c72c8d0d1d7a3adc147812d253105b62f880ff07221aa417a82f10ed207a437585ab05da110c22787250ed213b438e87210a0205ac2c681e7010e06841c882cd014a00542c0816d052200fc0308f8683d316ac00a841b04aa0dfc0f481e71d4a3e2c23084bd03c308b40e78dd081a303fc1c882f50c2e0344319867b251241b4375841b03c216ac2e88461096e4dca0f0c08701a218cc33d906d0dd603fc05286170bfe4a241c882f10e7a3a940b08181007e23cc9b982b105fe3c320d2d45528fe2702068c0d1034a1c8499f80ff0ed217c430b839105e20bb417a801503420e4416683870afa16240f481e71f161c140b6827708060a420d0ce0f1cfe0cd473b416d82da386c72c8d0d1d6a029c15e8fa1240905b60e7811b03420cd47538eaf02da39520e7c22d026d069639280d08343380c70f816d1c55066600280e7260a2a920c8c015146e291c5298a511fde292a0b5cc6718aa0cd463140d1810e03fc1c880a5002a05ac0688be90c7201a40d7819b0455034604380ff02d6005430b839105e202949aa86bf1e4619fc06885b128ba3a941bf818718ca319c7b64187830a163463a834318a5061662a834318ed034604386170d7e19fc07f80a526aa3c8c00a8f0507220bc417682f526a23a9419892ed05220344116822b02f2004a0bece2506863b6a068cea506624bb41bf84ed09ea0e4416685c105c641c42c6850502fa051406881851d6a3adc2ea8cb281a3380c7168cf11c42389465280a70c2203420c2c3431d9a347c6608edb1ce2185405380d082fb021c0528015108a08c20bace0f1cfe0d0c750416d873a200a0b5c0ff07220bc40b5935100f3374403c8d9a82d7021c17882cd014a109c5f4863900d20d7c23485390a7e064c1bf838108ae05fc27a85ab246e376c6cd82830cad04e600a83928267314c7078e270b1a1c042218e24803b00746e2412f98b231741688c1e822b38b416a8d1e820b041408a83370402355a08accfb19ed041666582d305b20cdc67f4103990a0b7c65740f590ca040c19b80f4820739d468382d11ca503fe00a906d001a0f1207acccb1abd03b600a8b7c81bb141c2d84081810203740768495093e2f7a076c5f701030204076849d09422752076c08113a612d45eb40dd97de10bc2558bd8819b0b5470d40c58d6601d2052c0a5018a2452063cd9b1b920cf46f640c5800a2382061c8a713b902ee39d8ea4814b0054006894681430e3403a409b9cfe39641698eba811b00145334087810e00544a54087801a23940028916810b05f48514083a96a366a03aca5d00ea41b4003407594ba00140068b3680e71d5c46140718592015a017c02f007501b6143852880d72e5c0028a828057001453f400f800a2602004c55b09da064c04187530bea17cc2f280090b5a01ac1ba83770742003c87886351f72151c31e83e500da143c162887302ee06f481680250fb201c49fa844f005501c6a3982810aca4c6474f8ee10e023b62036c19309da156c3a9800f0a8e18f47dc86350b5a01ac1bb83a106ea1e04388806d1c1e3a7c71a8e971d3a09fc377856480db064c276855b0ea6003c2a3863d00d60dd431a87810e223ee42d68377074201b42b294b11dbe1bcc770406d8fb2070c995400f8b5a01ac1bb83a10c5a1db40368781001e01c43198c6f18be315462b8c710c1e1bcc33982dd04f21a5c44b826280e331bc62f8c5518ae31b430182dd04fa306c0e18c4c801f18fc31c800e80db01ac1bb850f10e63132035c273032601a63a98364809301247458e930de23a52024c0490df61bd474c404981863a3201dcc9d0df21bfc76e402f8dee1c0476a400f8a761d4c874400982f216b40c9802f071a00ec1bb855b1f32003c004403b82f2143c2d68193005e0ddc1ba855b248e) (ReplayFast.packedGroup 6 0x12d424f802b04fa2a3a015c49f0055034607b8049002a0e8c0608081000a01240d3804904fa0204002897e818300ec15a80c1022e0c1a060c0f701020214024803b01a20f549c880c11315034606880f781020214024803b091a0e2407b811109560544784870282a3044424884ab01020014024897a822302040028049026203dc0408085000a0054256849518122a3485e8a3e81ef02040028049002a03dc08884a714f104460248081002a03dc002897c81ef0e2425584a30d9d02060248015071203dc04092e70956086a040c0f70712005401d804902a209ac13f80c50d1604440528015010104461c4801502a21234052808d095612444e389bf1e4e467485e80f30af2261c4ba82cd0c1627944b2940f06e2044207bc389002a00ec024815104fa2e5c4de80f7093e2e5485e80d082a3054c0a881a482a7054c4e084ad1811054e25584a9138505460a88153272207745cc41538796076c4e1415198122e5c9c883ca810329c4040800680930544042804900760ad41c48015047206aa0a8c049071206a2024c38902a217b4254804882a30ad401d823901a212441c482b504720c1c086829d14da021451e40d184fa0e240b78085173502060fe901e80930e24050803b05720124a2682f70212005437680d1093a0834246868b014a0234040815704560b3426780e6810305046f586f91b8901261c4803b04e2043417b403b8142020401d80490dbe123415c808d002a0e240458013096a12bc0ef810d02a605440e1924d0455077e36f801507121b3c1ec8703010a25d44de832b04e6106c0ef43d9a3de0e8a1eac3d5096a12c456843d5931212bc4c8408180760e240408049091a001c00a806b14e2106c0428485035500ee02486df010200541ea8c09095a129400a8389000e04c45388a79010a130c01d81aa87ab012436f84a9011501260408049002a0e241ea806b000e29c45468085092a06ac813897c87ab0e241ea8491093e2e6c002808512f2409c51d43d587120f540158b9487ab12ac1ea8005010a25ec8138a3c87ab0e245d142718dda12a424e802b04e1012613e808b010200541c483d507960014024867b04fa1bac1c480150796001412c82b92356142c1ec81391a3e3a84096897c87b312d424e89e087af00541e58085078e12d424e898c87ab09f415a80810cf61c24375863d0c6618ec00a82590712123415c8109079a0f542b083d70456055a1ebc5610a660e2404a85e287ab02341ea840e87970f2c5cf84a113810f2e25a849d137d0f1e1e584a1078d0cae046930501cd03460688005009109c6994849d1729020636e86e90cf61234046801507120f441398271065607cc04083d5812a024c1bd801287a3029408043cd802a034404283cd18122b4424b8adc879b00541e683cb09322b3a1e6c4af093a2b32195c27304e20cac0f943cb802a2b6c0428b9e879330ac611833b18690f1e00a898f010a270202fc00500bd0dae1c98f38826300544be408582620014046836b20da02121b5c3c726160f22042ca4f06d602121e4c085002a0e6c1e381fb014a2d0412ac25504590f1e098906d011a1a7c1b68084878305dc0124085800a021455140ed814a0ad49418226811b03b4046800d16c10efe356851f23210ed600a8a22876308ac6c842898c0618bc144864e83cb084c0f2866480930124546849914f10126257849d14ed00ee2c490ac805f012401786fd00750ebe023804102a10ea66848cd1067e347a1d0cd671cee0cfc75042cd9de21cbc9c3408b8bda00340454187859a061a043c2cd010d0e7e166846c80eb47a403a40cb859a032a1c4c38900e90e669d48074835b0b340d64011859a00421cbc2cd1f210e56166846487270b346fe4391859a45021c6cb1700e908a6114807486e71fb403a436f859a44b21b1c2cd1d7d006e166801a86bf0b346ca435d859a4ad21adc2cd23a50d661668e4686af0b34996434d859a30621a5c2cd29bd0d261668b38844f089c03a4331859a505218cc2cd1f350626166818880fb0b3403e430d859a3d7a185c2cd239d0c26787807485f30b3490442f7a66a01d217ad36b00e90bc6166933885df0b349b04209841201d2176c2cd25e10bae166926c85cb0b3492d42e1859a482a16dc2cd20410b561668fb2858f1aa403a42bd85e201d212fc2cd04bd0ae617a8074856f0bbc03a42b585da01d2159c2e500e9037e06f8074850f0b347a7427f8d4a01d213ec6b500e909e616686c684eb0bdc03a42738d7601d2138c6b900e909ae357807481b7036c03a40e181c201d212cc6bd00e903960728074830f450473e925f0b5602b2043cf4d24b649c40c34071810e01c20b1c08702c5015e04380568223021c0884217810e085a083c087020d095e04385148113021c0444255810e10d2126c087119909160438d9e8467021c4224229810e2fa208ec0870239089e0438f0683cb021c0f2418d810e0632111c087297d087e0439068842b021c8224209810e3a6a100c0871ec502ce04380b283ff021c7c340fd810e03f20fec0870e9507de0438f2283e3021c45541ef810e1a9a0ccc0870bfd00960438024832f021c26a85ab09da4fe20c8ce870759061e23392f0809b05ec0bf804d1f450606163807482df2b140028a3a81a338f45c78b9f09322eba009c0d1002603fc1c882f10875)))) (q (q (q (ReplayFast.packedGroup 6 0xd9a01dc013004e114c2278259056a0af4046838900764774040873d0a1a156c1bd8269060500ee15a82bd011a02ec390803a8177004c1398259056a0af4046873b0077030472d4027802609cc12c802b057a02347128d81068e0cec76d8f651d51004e01582bd014a0234009826b004e030c6a8870b0e42034400980c30e1602ec01d802b07123784062c0151121030e05d8027056a03061a883028177004c01380c1011a0af401380bb1cb6058497680788177009c009802b057a023405d870f018205f475b40c184d603147b240bb804e004c13580c51eca0af415d8291057a02340ba8389056a0ae40f6805f161100c62158d66804f030407880bb002600c401d870f0e161bb415a82bd0572023400a8389045a046c26d8026818302ec15e80830119009e0608027079e331a060c0c301ee044c1918813101e1fcc7ab80c1067632843048d82818303047014113852a0cec713829b194903de6848e5519623abc755829b253103c605d803100760af404680150712477404181c3029a08ba05dc01300620af404680bb01e203dc0de81a081ef00ec00a8389219103c638782b5057a0ae4061ce971c1e34147288caf03d2094205dc01300621c2c17b8013071200c438582b5002a00ec05d822d01861c6c38782bd0572023407881bd039e07b2078c03f10b213048aa40c38e161c3c37682b5057a0ae41498c9b1bd636cc8448ce08177004c135803109b640b4264811b01860e24387870b0dda00ec15a82bd0572005407880f70456051405d40f785260c8c409880f0fe63d5c11a8da9106e336205dc0a504d6031415a82bd05720234182814f037206ec0d780bb044e13c4752816b0e3a522a05dc08d0be202ea078c0130e16050c17b40c380260e2401d82bd002a030c078814d057a366a078c22d1b35030e387870b04d61bb415a82bd057200541c480f109b640b406140f1845a323c6cb8d8b19a60a4c84440c387121c3c38586ed056a0af415c811b09b6380c0608f57101e0c9404286e51c42389c1f78ca4818320dc15f867919dd00c600986ed007600ac15a82bd057200541c480c100621a1406180f101ee08ac11681b7023632e40898ceb1bfe385441b82971ec1044e14683231026203c3f98f57046a397c41b8d1081ef03040188389057a00ac01d80c301e21d1c04640f18d0a004c0628389007600ac15a82bd0572005444880f1037a0ec40bf8dab19b6375c27a88370066185440287f3107a086411a83bb1bba09dc1f4948281e3004c376803b00560af415c83891972055c63f8d911bae4a9c14686150e06021407840c3811a00547048e73066a39e44488dba806300ac15e808d0062044c7044031857a00ac0468d6900260e24376803b056a0ae400a80f719d637fc6a780a7106e00c44048f570f76203c6c880c3019e001419240f78056023407b802b1b01044e739833b1ac5030e08d8129045e070c65c40c180560af403f4013857a00ac08980a100264d4403fd2110119004e06082b5060e02849a883890026044c01d82bd011a005409880c680270284089803b057a023400a8389002608b49a880c680270284046801300fe02849ab807f0c2e02849aa81d30182044c15a82bd057202941fe80c302ce05bc18282a71f1905be0a2819082cf05e402840c3a67e0234a2e808103724cfca2e80c282a306e4063407f81820ad418380a102260af4046807f26a20202098c145045d01fe060803b002a0e2403f822b022f4d2c2f6407f81420af404680130372366c04680a1002606f40dc8389002a03042f68117057a0ae409881d700fd04c6016803318fa320437b8c8280ff02340508013037a06e42b0819f07d20ad400a8131194208d430085dd0c12184c0a88167057e20143d7807f196a3dec65d41679cc23dec7344151823645d47bd8de48263028408982b50fde1fd47ab87b102621afc33882bf1b6504c62b0819f07d2023400a86210c3e45d408d807f19620cf466040c3818e0232060c0a12512187c08982bd011a030406340818186384c0408eb081830284089803b057a00541c4822b2512187c0468ea5018206e40614117a5f213a2089c03b056a023400a838901420e049aa8013022608b41a8830106063ed4086816682270234050801326aa0e0401582b506a20c04181867b1f6a2abc3754111811a03b69728d9a80773fdc838803b01da028401582bd011a00541c48109022e139402482310372043e7128d8101ef0cec75440498026023201dd071040a081c08b810901ee03b42e0802b056a0af4052808d002a0e2411883870af616143b4803b009213840dd8d6881ef09ac07682b507121704052801503ce0e1c2c2876903ee35445a58643047219040d940d985fe0362076c2b5014a03b41a8830301ee09ac1998d5081ef0ad4076835106060c0408b867b01424d5483686ea81db0284052808d0336088455c8227002503467128edb068e3602060cea51d62384c0dc8081868e35aa035c1e502123802024c26b0226089a01dd0bd04d609fc0f385c1014a511c0878425042a17c436d80ec805700541c480f7005601ac060802b01020214024803b091a00541c4827d181212cc25080d1078e4e4456740d1800a00542438a8c818300ac0408005009204c2015c0f7010202140248389018200ac06883d7131609f44c8402b800a) (ReplayFast.packedGroup 6 0x45618a8313138903e608a8e70818704cc061406380c62c12042cead067e361a007ce551ac20cfc738400d802a547c23b822d072e4bf2003c007139200144c14007800e003c00689c4800f00543c4800712f9014e719812300a603e4404404f89da094c027804b010a027c0d781bb89da5142042c04b009e011c0dd8c1d182a30f4042829f055630c46178c41034704a43fc408589da305461c8c23034602344fa8005010a3fdc4f941bb9fea398a03dc07b05e606ea03dcc2b011a39f423b83c918460df41a3807b188e1e0462141bb85ce01ec62140199546006460641b398a631542c641b18c3e48f438f8f9d073d06be61e8c2309ee311a038c24100e106760ce934c83570c640094025847e00920d4cce504e9069e1a680128313062400941a584861c840cc419f85a612220c2c28508310476052811c80ef1b6403b4127a5722222082c1271b7634940918c9481eb059c7c9407787c2196432240638032291a012c0ab00c60092017c077061a00bc9a18369201100be017807706d20d6c04682e10f0204140d280f4820b1e0c3be8781005e01dc1b482f900160c3400a82e10c4e08f4390837f1e7213b41ac93c50a5a14cc234852b03c60a8c0cc824d084206140f9909a805f01dc17c835b061a023400a82e10c4e08f434581a7020a067c390837f07020a8c1378199035211dc3c18f3909da0d649e2852d0a561a0c12684210e22137c01785ec8353069c313868b00ee0b84046835b020a0e2c9a141a780ee06961be836920120c320cfc68b00ee0da41ad808d05c2189c082872108d20fcc1ac8f38820729cc065c019176101de065835b05f201041868077053e0aac0818e9d034a0d6c17c8041061a032c03b829f0556040c3cb8e97033e3a220d2c35b05f2010418680cb00ee0a7c1558caf020706940818cbc834b1e5c0d28d1b0252390c76f87f91d91069616f8d171a260b7c0adc15b19e5067e0ad8e34832333f41698d1a831701dc1d3835b019633846f482df1b8901de1ad80cb00ed061638c818b0e21032e3c0830d030a0644992871d0e7a032c2998477074e43f20c8c781031216ac39e41858f020c34499847682fb0aa4a964137826e0d720bac1872a3d05ce4e0801912e905be002836d13f9059e112818481e30054078414f874a096a096c431025a053c194800500061ee43de888d0f523f6a0a7c813102222344378fda828b1e1c83f81378b5a0d8a09ac005017f021452040898c324cea037c013071202248368595011a29cc045801911d202fc5db8ac90eae05cc09a8b9b1442156c09b88770b96171424e8b9300de2e8a09bc5951ab10226044838920da023453988e9003216540098bb715922eac3ab813514421b7c09b871510ee0e3a044c38920da023453988e90032165400980a517462edc5648bab0eae04d4510813710ee172c93f8491172602245cd41378ab6076400c83890b2a004c00a8fd11fd6434c0fa877502ca02f439384511aaa0e6209ac1d90b2e3f4c04641319be616840e8412b802602941048274822f00540028085035627cc10781351485044e00980a502fe21648a8837d02c2141c1c68024820304dc6e840f781ee1be437f8ee481ef3b5c3798ed881e306dc11840e78a021cf206bc3eb0c0e04aa060d1dd011902ee04687810101023e7018d61068e39c2034c35306fe082a028ce0f1ace0d1c7504049811a01a406140339c1e3a8419e8e7680570f343a34027806a0e2477584f710861ef406b800501ce2e9a009c049004e01440de803f0066004c015844f084e0af400a838902fe05ec27a815d201a03146f38dc51b36376c147865680a300cc0098049004e09f41c48051011e06e408b408f8066012415e8389272e0dea028c0490712023c1bd82bd0066023c05d87d90092009c0d881b90382004c13e8259058e00ac836844f014a014411486eb09e21d340604051884e0e2437391ab07ba0edc140805116ae030e5848085146d03062de93b28177012401381c10056004c163827304fa029431f82290f3213c42de847904c9023e01982bd272d014604682e3026500ce009827d04b209cc163804907a200ac15a8051011e0304019408fa35601fc7d64033802609f413982c700560e2402483d100a20ad4019837b00ff0a9c181405d98c6315419e8c7680a318cc28d86ea8067012404682bd02a2009a015c02b056a0af415c80510066009c009827304b209f4213802b057a01fc712873b0e7a23cc7d784f504ee1eaa019c01304fa109c01582b5057a0ae4052837f0702014402e8229011613c46358e251a2a399c74884570066029c41b8ec5100a20243f987bb046a0c6c06940519c4a34547338e911da608647d088368093004c12c827d009100ee2298fe4804f004c163827304b209f415a82bd014a02341c48027007602ec7b28e5b00a217c41a8810108e10146009802708a6113c12c827307120ae415e82b504fa00ec05d8f650a26023472d80a5002a08a431d863f0c661b9c31e830100a2170408484e706a603c41bd80c3011e151c279821c81e3158420681c320490146289801506a601440788131022103c600a80f103860442078c40d039a05142734051814a005406181c90ac2014427393590759030e00a837b0ac610049cb40bb88a6113c04691dd01021cec38e873d0a1a14cc2ad837b04d2)) (q (ReplayFast.packedGroup 6 0x28a0d7c00500dd03ae13a80eb0e31069e6f386fd1b8904e66f48de71bb60a0c6e28c9b027236820d1ca07011905460a88ea48343023400a822d01d9067600a822d2701065668d86fd1a2d064676486fd1d8d05e674e8d051d12394401a80a7299a10cc3da4177811a0d2c028416b8afa162a0b3c7850cf9049e093864e82bf11dc159414f8052538a095c13d01b6038412b41179986293c3ec81c304f503de0c885d28187070c154837a818301340dc9008809b00541158195201a14cc02640b9986e309419f8c48815b46bc16292be8127171c1628f9680431c54a0284c92129002601284770efa1e0c3c086190376045c0568093040602e43c087830efa045c05680a5011a342c490909d06824984010837f0e42171c7cb82d50012093205cc117040602b4046801506fa0e0c8ee81970b1a0b5404881a10562111417d80f70e2a022a056c1eb015a163405c8ce48127023409591dd004a11dc3c081170efa1e0c10180931f16057c03e4093802a0234095819723ba009423b8781022e1df43c18619014a0b5406084270e7e20e40498291018504ae01284770f02045c3be87830c320294046801506fe0df43908ce50e7e13b403e80c102ce08ac6e640c189da41242ad817702f206340604117811a05ac6378c5506fa45a2012c0a10049030631a80891f5a136c1114065802609d2012c0c10026023408b8ea506fa00942e38274804b023408b8ea506fa03040b08013004a1504032814f00f2004c1c480a5002a4bb41158275041204f4a1e4065811a0e24052801502563fdc8388233046100960468ea506fa03040b0801307120054032812b1fee41c40cd823106ca05e40128274825708b403c4065811a3a941be80c102c205b4009814f00f213b41c480150456064c2ad93650a8e0194095414f96ae053a08bd06d0182023439386190e821c7c39e8df51eca141c0b590dd0026029405b8117033a068a08bc389022e01ba0d1c1790781065e11581008183023472d80c10c3202847b241919132000a0c5c005014504d609a80a394e6028c5d540b7815a02da0bdc5c102f502de05b827480e32d5c0ca807082f7023400a822d189230b41a18c3a82df05bc53940bf817e29ca0aec0350c1a10cc7aa406f802a2ec403783608147023400a80050206028c564415b88522a5a0a7c37d1f2e06a209cc6fd0c5e0fbc27e8288810b371c02581911a36023401787971a3e053c09c8d1304be18741be8d171a120ce4686817d053e056c642404b85be0b44737808d005e3b9c0ae804b06fa02120aec2df0f2e3b240178ee7011a0b44737825f050e18741be8edf1d5a0ce475d817d053e32f40d18e42827302340258138829f0234198813986fa0ea204fc3130795008e046809f02721cbc0114057a20a015a08cc0ff08ed03662c681b3068e309a06ac3cd021d02de05b8f2e818b1ce439b80090331028e9828bb080ff20f443f401b818a497c05181b900fe006c05082e10f020e2c06a8e7d008a0d8c1c892bf01b203bc3c080a10efa044e073845502aa0bf404580f71d3a3a7c3788e9081cf31bc62f82dd18a9036600d81af280a135417e815481ab1e044ef80a0818b029400d87390e6e028c0dc80a10f0200240cc82cb01dd028e00d80a105c21e043c1838b002a02940bf84ed0e721cdc1bd826901463e5481a80c513bd028e0af815d02c20d9c693853d048901fe00d877d014a06f4952817f02ba058439c873703820b2c69381988037039c00a80a50e7a141c03f801b01460dec134915110b211dc009818106120e3408983010dbe05ec100819501b204641b9813f05e902ce10083668147006c1b4838903161cf41d3839b0dda01fc27684f523563ebc073808d014a454442c80a3008a3e5416d839102ba0584213811b077e065c26a873b0e3e1c740e080b3029e151c38a871907ce0bf41fd90a0816730b46198c3f0496091c12483270bf20ef2051c3690712062c1d38dc50146338200dcfab06d2069c00d80b307120e9c0c589de816701fc1bd826900363eac0d3873d0a0e46ac07380a522a211dc8368181061206a49a2838d0dd6120431380b30b7a085200dc07f0e7a141c27a8faf01ce00547ca885900360d5c9e38389056e109c1bd82311add006e03f8045235e3e547d581a70e7a141c27691ab1f5e0354170847700360e9c86281a719ae31141c2845503a63ed479241d391f6022a06ac07f1f2a05747d7801507120adc0c0837b201a4d14062813b039d01fe39e8faf1f5606f40dc807f034e03541ba8477056e073e39e84f51bb607346cd93ab218e46b206ac4f501fe11dc0c08db31bd2376c67085cd100221fa03fc73d02ee073c1ba8faf0e7a06e40de84f508ee004c15b818100fe03540e641cf8dda06e47c5837508ee004c0c09380839b366c6ed93ab1936488c6f340d58dae1b6c052870d0c321cf47d781a503ee13d40e08f95037206f46f08d9b1bd2376c9d580d48383057c1c3407f860e01fc09f871480ff28143888715099a01fca4141af814a1df43c081af0e2a0704183813f039a0dec052830700122814a38821e839b1c4432c82a7043e0c14a388a0483831e040d787110c321c540bf925f065e070477484cd06ee19aa0e0c13f060d06be3c0877d014a1b6c36b821f24b2057c2e3838682471a04009878504f203fc00986ab08ed) (ReplayFast.packedGroup 6 0x240468e6b1cde39440158e711cca1bf401a804300b60124002807f028634b47bc8ccc80ff002400a8173045a36ca02dc0090082000499b8e711ca202f40488389011a046c08f8db31a5a4d3c07881c31ac20d140384049800603dc3dc872f00fd010e0048e511cd6004c73786fd1cca0e2405e8e670e32118c2b980d6800302f4020809100260e241568009011a09dc15482a100e200047358e6f18b239447178c5b0dfa180c2658d2d00b636cc0a080f11ac20d1419b8e711caa1c841bf8049008604b47334049871203c400a8231038a025c0428f3900924d0a042c1c51e7216ac2864043a5360ffc226844100863d6c2c6877d292100ae00480bd008202440098e6f084e10c42198e6725363992000c0bd055201c415082770082024400982ad000200ac74b8e351d3a18bc33b80850c060224239409185e20132015c6ed0542000471a82ad1d2e18bc13b80150712004c74e802b05821bec6978e91028611ec273809702e1000605e82a900e209dc15682d10026024404a86ed0056000404c86fd0c5e1c0476b809f258a0c7a04fc0130712005408d811f1bd234ec23d84e7012e08c204cc6ed05a2004c1c480a7011a005476f86771a021bfc94b8f571da6046c08f8de71a7203c423d8d8309ce3c6c1ff819080030b4400980a7000a0e7418e80991dbe340440288090f461eec1308001019d026637e8ec2812b02441688013014e02f4154807104ee0ab400a80991dbe132c3178d3b25860b0c95b85dd1dca027c21380950a6a050c23d84e107d2049a04fc62f06420014445806c812b004c1c482ad011a00542138f5d2536025404b87191dae28c41b681528133024416880bd055201c41508277055a0214680880510161e8c3d482630bb602242ef409185a2004c05380bd055201c415082ad1c82390c37e86030cee02147a280898cee0b6421384311eba4a6c1f48ed31c7e06147484085855a0a841968e891d8e38ec3018d01100a2234036407d808203d499b80a3036e01dc01a84331ea61a6203bc08d1d9a0d146be4071801239fc72c82d1002609d475d82ad1d721bf40388f73065a3ad2038cebb0c061bf433b8277054238e43178185033e0fa42138f5d1cd9015e0468ccf19a1013e0048d0b2306392a026c009010a3a740748d04801f003c1d482d10741012e3c08e57036101262d6910c801300240c0402b82623b8476f86f31d2d008601a887f1ea2033a006c08d18ee06cc1a38c28801300340268319001a00bc0048202801b01340254009809a012c00680af070a011402680a500e238140ff84770f0639f401782d507221e040bf801b0042052c0a380e700fa2d5c004840b2122013c0244021809a11dc3c0802f01ce01340068045014a01c470281ff08ee1e0c3c080af072239f416a802f070a1154015811302aa0bf4010402b815e003416a8e7d008a013405280711c0a07fc1c2845502fe11dc3c1818d0722006c8318b57020e1e041be802f011a02440df80890e3200aa006c02f06fa02d4038804d005e003439e87812452039c3c1838306fa02bc1c2808d00fa163403b906b088a015c041804d07060df405780a5011a0054116822b01c6058c06a4057809a0df40578385014a023400a80570116038c018809f021d01de046951f084a03240458031062629cc1718134801b013423b87830f0200bc1be90670132186438c80b500ee003204cc02f00e21e041be906703461e0c05780a50e7e06ec38e800d00ee52ec38a82fb212a038c0594077829613542648c45212900360268383015e0e14a8f8007035a01dc0068c4508a901de02680150e2a0bf40c1822d020901c608c8071005e1e0439c87370f06039c276838506fa02941c1824500fa14342998d2680e313b401780af070a013400a8477008a0e441be85070f020e0c07381d500e2006c02680a5005e023400a80c5032d013e1c2808d048e013c1a48c1708a9013e38c808b061e382470686fb1c1501361c5811880970e1402682b30096013c935907f08ed013e02682b308ee013c02682b30f2e0e0c6b283b50269013e0258099009a0acc3cb83b7204604d2025c37d009a026402582b305de0bc41728041009e11dc3c282e90c461a04052808d0e4a066405c80772129012e060804d056602640258dc48183013464f8ce101330134159837d01320cc40608476813304540af80bd009a0acc3cb838507060df404682c9059602640c991d70742021431182e505e2048c13c9249035e17045ab82e31b4e1d7c1bc8a80835f029400a8254832704540af804d05660df404682e900960e8204cc193002a02620c9c0150461045602682b308ee01341598385014a00542d7908305da022c0c5825505660df40469027022a0e820c5c22b204e08c20afc04d070a0df4046815f031641fc17983a882bf057c026418b809a0df40468c9f07510136026818082a3023400a822b018d0136046837d010211dc0a8804d018d05461be808d02a20202098d4b11d3a1bbc37e8e9e816b02346308c530676309a03ac36901ea062c05181930ab604c48ee80750a1a1e0c23b81ae80eb064c2ad81d11f9a005405286250a063d943c080c520da0b8c11683b3028e053405a8203083a01d2051c0f50316156c04680a31aaa396a051c0f5000a02340518b0900f206dc14840a3800a0cc47b981af1f46))) (q (q (ReplayFast.packedGroup 6 0x28439e855b031203fc011801b00023d948cf83510c32189409c402581fe008c00d8001001200940098db31b364eac6f49243006d009607f80230036004423b83572a3e01ec3b0907f0896116c97e83b724b20682011c2b706b60bcc23b951f0ec241fa00dc01b01fe005411680110002008c07f801b006a037c0128011002a08b4955804109da16ac824834f089202840f393b70b1900d6012801b006a0106050873c807b005463c822c806b03fc00a822d18f2000400880ff002a08b40c780350ab607442b6802500360024171803d015608149e3857b0f063eac8d58387034a18641a88116807b156c009818f001202940f882110afa0e3201ac01b002203fc00a822d0002008e0dc8022804b006c00880ff002a08b401a81b9004900d607f8015045a00440468e5b0102071c000939d18f20d44171824f149d00ae000808d194a32341a38cc0804b000400a8023804a0a4415d823a803703fc95580110002023423b951f0ec2061c00d8e5b2106071c9ce8176803703fc9558015045a079c025803e8023006c01a801b07120d5c7ca83a7071600f41ad82f30022008c015403d811a10f401f40358712002407782f30069006e00480150462006c01e82b705e603ba01ec00119363134004808d1b3603b4943808306fe0dec1a882771b42015413087fb0fe200dc02580ee806f000464d8013127e37a200dc01504620004046885902fe3e5c1c88ee909ea0adc21393ab1b36031c32b85091bb50006046801b01fe00040208037009200f47cb8100807b03fc00080370092010400d808d00f2013c020801b004a015c07f8001006e012473e8013007a0024046801500b207846268dc51bd2379c1bf85c70dfa0e04283808b016e03aa02cc0ff000200dc02480a5037e006c10b405781fe000401b8049009e010401e801b011a036c08e8161020100de020801b00ae386c6b98037009e004c00d8ebb1cfe010470d80091cb200942e68eb9100a0a3c4364057809e004c020808d00ae38a41a08d8680af010400d804f0012015c7018e0f1c3e0e7401285cd1c4e3d5c14c8f8880af013c04683411ace0a2c0048d610082006c6bc839d004a17346c18f571f11013e020803f0082000402781470069013e020800101fe006c027847700861e040bd404f808203fc00d808d0356396a021c4770efe05d2020c0010036002415b82f30136000415b82f306b600ac1568009011a0d14027804300820b4c735404380020bcc15b835b01fe006c0468d6700860baa027c08d00020adc179835b00560d1419c80ff1b0e3ab4021c47707020512020c08d00020adc179835b00560d1419c830b0bce179407f8009014a0b4c37e8d611caa11dc1c09429043e022a000c0ff003600040048cfd1a1a010c02082ad1a0a024468b80131a3606540278cf305424cdc68f805701ea06dc670404f8c0619dc14c862f04ce20a403640438002006c686808d19e20d0419a8cd11a1205849768ce0805700247388ee705a63a8200dc02b277a006c1c483a7006900fe0048d0b009e381a00dc08d005600fc00d93bd0086051c0414043805600fc09d800926b500d60048034807f00ac9de801b001200fc02c8db31a8e366c01b837b04ee0a941578dc51b42379c167804280b300ac01f93bd0036023402c8069010501661bb81b5039200ac01f93bd007a006c0468d9b0106312c626835106aa01846d08547013a0fa41fd83db07f2379c9578de11a520f5c02c403f802a10e2015c02b007e0dec00081c319c1010e31792bb220d000e0048002807f002401f401b801206f400d802b06f600fe1c4817d03f1006e0de8f9700860dec1548049007e006c0a8403f837a00fc3504049828e03c2021c00907120e9c0be80359b664cbc6e2402b80120aa4001c1f900c9000600480bd0002000c03240278712023402f806e8043002407c4003817a000400481f8800302f402082ad0122004c000825d266e3dcc300802b014e010c013811b009219dc0108003006a14d2024c11b014e3b7c76483c31dae00d60a68034804302347508e8902ba1cbc01040278056029c0008f7300824cdc05e809107120ab400a804901e2016c061806300e203d40e2806700ee144437e84331d42009c6b34067811a3b8c1a28d8280c700ac02d86770092029c020800104ba18047b980bd01220e24061807d00e1016e05e804101220e2402480f100024cdc009808d1dce361c1a280c300e1012601582ad017a0104048801300023dcc12e8601008600d2001c6770026000c3dc87bd107a1ea434c805b032100d66e28de91bce376c33b86fd006a10cc0924043808200047b980bd0122004c156804300c637a40d3804880c7010c00080bd008202441c4808d002a03c421c807500e1012600280130712002400a80cb0339010e0158041000209743008f73266e02f40488013055a046c0218049002e14d40c8814d00cd012600280a700260e2404680150092064401a80d30f721ef441e87a907720ef427a805b1dbe192c031813280b7023433b86fd0d3a3b8a024c013017a00240bc4043817a0ab402080910712004c0008f73000a01240a68dc50086376a024c71908c614d45cc404382360014015804100023dcc05e8091002600d402184330a6a05346f44043814e3de4069402b808200047b99337017a02440098389055a) (ReplayFast.packedGroup 5 0x2c1c480bf000b002c0028389014201ba005c08d01fe11dc008800d0016006400a800f002e1e041778021068633c400f80be802b003402680ff002a002c00c8891001a00241778dc08033002c006801101fe11dc3b080070b82079c7fb821310b205fc9af907102163c84026400f801221946868e5905de0332005c0ff001e0dfc006801108ee001c0048017025e4b6c0fc816722420244311800b0d863c84264810d075d005e006804c801f003407f8477009a1e04007400d802e03fc23b801906b61e5c6b28011008e0dbc006816b245604d200cc00d007d005e006801106be03fc23b87610012029473e8045026e0d8c16d81ff0aea15fc62d8c6f072a0b5c0d9400d802203fc23b808d002a0bcc3c0800d024217040b688911899003607f84770f021e1417980110ec2001c004808d017600ac047899906fe0f4c00680b11e4211ac00b8019027a052c0688051059e34ac7108d53015203ec1f680390f7d006607f847705e61e04088401781fe11dc1798781001202340478e2d059e0142006c08d001a006c2c6401181fe11dc3b0808d0b5e004400b82f308961e0400c80bb06fe00347ce801b81b231d200cc011002e116c07f84770f020bcc00380e30b5e1d840468e7d012602b402e8f9c802f004407f84770ec241fc1ad803e8023000c00380ff08ee16bc04387610002002400a804d025e4b6c01782ef001e0dfc01d8157204e06bc0c5400f8012003c046400781fe006c00a822d0206006400b84770ec2006c00a822d03ce007417180070462063c0088009014a0234188802306d2017c838851703c60e1c07994a7150e16bc0f78ce506d61e1a011c01d000e005c188801908ee006c00a822d05c608c40088009261e4b8c419815b202a0e4ca42946719ca2a1c53e87810a15006600a801d0789005e050801b002a08b4838801b002a08b400e82e31532006c00a822d003a0b8c1188001014a023400b802700320d840398a970ab608cc9ce401780360054118822d003a0b8c00980070022000400481a900460ddc7b98a4f00260b8c000800914e60c5c6828e9d1ca232bc00b814e8047343465981291cfd007601e801b802200046708c9b003600740948dc4803b41b4003401b801200741c44011806a109c01280ff0046006c0088001011a312c62680372326072c84c808300d20d4c2a3855b026900de6cd8001193600246d98037002602849d58de91f5e19dc27f86ed039d00de6268009008603ba01ac02501fe008c00d8001011a547c050873d09ea00d404180370d0a1c7c30c81cc806f004439e855b01fe008c00d808d002a313404180dd02d100d600880252a3e)) (q (ReplayFast.packedGroup 3 0x2d5c00b800d0336002c1c48007014a0dec00f800301c2008413680fd027a07c2010c0091575007e0058389002e0dec00680070012007614f8aba802f005c002800b0712023400c816f0037003400381fb0012396400580131d7600046598011802204246984019800e2d5c0064017801a001c5ab80050016004c1c4800700020024052808d02de39fc1bd82771ace39446578e9d02fe454427a8015056e03947cb82090066383c0ac8685005a24fc74487ef07563c740a483ed1a5e04fc74840158002001c0058caf00123944009811b0352341414f82ab014e00a471a8e97046e033a008c0a900a5003e63c82e2801b) (q (ReplayFast.packedGroup 2 0x2c001800d0712001c004801d06f5000e001801702ca00340058389000e02940468005001e05bc73f837b002a00c41bf812b00d1003e0018001002e0594003800d0426072c04680690061000e006800f000e002c001801702ca00341c480a5011a00640b7801b06f600841a8826d220a082200bc00d000e) (ReplayFast.packedGroup 1 0x16000c003800d0002029415b806a8003003463c800b0712001400681fb0026001c0008009011a0b8c0b78e7f1d7632cc0088e58800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30212 : (runProg 6 (evenMask 217) (s30212,get4 s30212 0) p30212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h60 h64 h78 h87 h88 h90 h91 h93 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u29 := (R u93 Z1466 93)
  have u95 := (R u93 (R u91 (R u87 Z1609 87) 91) 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30212 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z748 u16 16),(R (R Z4934 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1881,Z5858,Z1881,Z1881⟩,⟨Z2522,Z7419,Z2522,Z2522⟩⟩,⟨⟨Z167,Z3764,Z167,Z167⟩,⟨Z994,(R Z5166 u78 78),Z994,Z994⟩,⟨Z2038,Z6726,Z2038,Z2038⟩,⟨(R u113 Z2714 113),(R (R Z7663 u88 88) u95 95),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z330,(R (R (R Z4457 u60 60) u90 90) u124 124),Z330,Z330⟩,⟨(R (R (R u87 Z1195 87) u88 88) u95 95),Z5374,(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R (R u87 Z1195 87) u88 88) u95 95)⟩,⟨Z2197,(R Z6972 u88 88),Z2197,Z2197⟩,Z2859⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (R Z4765 u60 60) u78 78) u124 124),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u94 (R u93 Z1499 93) 94),(R Z5648 u90 90),(R u94 (R u93 Z1499 93) 94),(R u94 (R u93 Z1499 93) 94)⟩,⟨(R u109 Z2321 109),(R (R Z7282 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u94 Z3202 94)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3608,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z821,(R (R Z5018 u60 60) u124 124),Z821,Z821⟩,⟨(R u109 Z1930 109),(R (R Z6100 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2554 113),(R (R Z7473 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z192,Z3827,Z192,Z192⟩,⟨Z1018,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1018,Z1018⟩,⟨Z2059,Z6786,Z2059,Z2059⟩,⟨Z2762,(R (R (R Z7687 u64 64) u88 88) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z357,Z4624,Z357,Z357⟩,⟨(R Z1223 u23 23),Z5411,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u43 Z2221 43),(R Z7055 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u113 Z2928 113)⟩,⟨⟨Z573,Z4797,Z573,Z573⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5770,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2338 45),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1970,(R Z6274 u16 16),Z1970,Z1970⟩,⟨(R u113 Z2616 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z256,Z3880,Z256,Z256⟩,⟨(R Z1065 u23 23),(R Z5245 u90 90),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2081,(R (R Z6883 u64 64) u128 128),Z2081,Z2081⟩,⟨Z2782,(R (R (R Z7807 u64 64) u95 95) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z384,Z4686,Z384,Z384⟩,⟨Z1321,Z5486,Z1321,Z1321⟩,⟨(R u107 Z2238 107),(R (R Z7180 u16 16) u95 95),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z2997 u90 90)⟩,⟨⟨Z607,Z4863,Z607,Z607⟩,⟨Z1769,Z5797,Z1769,Z1769⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7340 u16 16) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R Z5101 u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1991,(R (R Z6530 u64 64) u128 128),Z1991,Z1991⟩,⟨Z2670,Z7613,Z2670,Z2670⟩⟩,⟨⟨Z285,(R (R (R Z4178 u60 60) u78 78) u124 124),Z285,Z285⟩,⟨Z1114,(R (R Z5300 u60 60) u124 124),Z1114,Z1114⟩,⟨Z2097,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2097,Z2097⟩,⟨(R u87 Z2828 87),(R (R Z7847 u64 64) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4728 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u91 Z1408 91) u95 95),(R (R (R Z5614 u60 60) u90 90) u124 124),(R (R u91 Z1408 91) u95 95),(R (R u91 Z1408 91) u95 95)⟩,⟨(R u107 Z2277 107),(R (R Z7226 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u45 Z633 45),(R (R Z4886 u60 60) u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u107 Z1827 107),(R (R Z5829 u60 60) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2496 49),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z772,Z4948,Z772,Z772⟩,⟨Z1885,(R (R Z5863 u60 60) u124 124),Z1885,Z1885⟩,⟨(R u49 Z2526 49),(R Z7428 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z178,Z3793,Z178,Z178⟩,⟨Z999,(R Z5170 u78 78),Z999,Z999⟩,⟨Z2047,Z6745,Z2047,Z2047⟩,⟨Z2731,(R (R (R Z7672 u64 64) u88 88) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u87 Z334 87),Z4557,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R (R u87 Z1199 87) u88 88) u95 95),(R (R Z5379 u60 60) u124 124),(R (R (R u87 Z1199 87) u88 88) u95 95),(R (R (R u87 Z1199 87) u88 88) u95 95)⟩,⟨Z2201,(R (R Z6991 u64 64) u128 128),Z2201,Z2201⟩,Z2867⟩,⟨⟨(R u43 Z521 43),Z4775,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u94 (R u93 Z1547 93) 94),(R Z5652 u90 90),(R u94 (R u93 Z1547 93) 94),(R u94 (R u93 Z1547 93) 94)⟩,⟨(R u109 Z2326 109),(R (R Z7292 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z825 u78 78),Z5034,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1950,(R (R Z6232 u64 64) u128 128),Z1950,Z1950⟩,⟨(R u113 Z2558 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3847,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1029,Z5204,Z1029,Z1029⟩,⟨Z2063,Z6801,Z2063,Z2063⟩,⟨Z2770,(R (R Z7722 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨Z365,(R (R Z4640 u60 60) u124 124),Z365,Z365⟩,⟨Z1227,(R (R Z5416 u60 60) u124 124),Z1227,Z1227⟩,⟨(R u43 Z2225 43),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2952⟩,⟨⟨(R Z588 u16 16),Z4809,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1676 u88 88) u95 95) u128 128),Z5775,(R (R (R Z1676 u88 88) u95 95) u128 128),(R (R (R Z1676 u88 88) u95 95) u128 128)⟩,⟨(R u109 Z2358 109),(R Z7325 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z900,(R Z5082 u78 78),Z900,Z900⟩,⟨Z1976,(R Z6288 u16 16),Z1976,Z1976⟩,⟨Z2640,(R Z7568 u88 88),Z2640,Z2640⟩⟩,⟨⟨Z263,Z3885,Z263,Z263⟩,⟨(R u93 (R u87 Z1082 87) 93),(R (R Z5274 u60 60) u124 124),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2085,Z6904,Z2085,Z2085⟩,⟨Z2786,(R (R Z7829 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨Z392,(R (R Z4699 u60 60) u124 124),Z392,Z392⟩,⟨(R Z1328 u30 30),Z5492,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2242,Z7189,Z2242,Z2242⟩,(R u43 Z3016 43)⟩,⟨⟨Z611,Z4867,Z611,Z611⟩,⟨Z1775,Z5805,Z1775,Z1775⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7352 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3395⟩⟩,⟨⟨⟨Z141,Z3715,Z141,Z141⟩,⟨(R u91 (R u87 Z967 87) 91),(R (R Z5125 u78 78) u90 90),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1995,(R (R Z6650 u64 64) u128 128),Z1995,Z1995⟩,⟨Z2677,Z7625,Z2677,Z2677⟩⟩,⟨⟨(R Z294 u78 78),Z4231,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1128,(R (R Z5307 u60 60) u124 124),Z1128,Z1128⟩,⟨Z2101,Z6939,Z2101,Z2101⟩,(R u87 Z2833 87)⟩,⟨⟨Z465,Z4745,Z465,Z465⟩,⟨Z1413,(R (R (R Z5629 u60 60) u90 90) u124 124),Z1413,Z1413⟩,⟨(R u45 Z2301 45),Z7242,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4895 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1837,Z5839,Z1837,Z1837⟩,⟨(R u113 Z2508 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z776 u95 95),Z4961,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1889,(R (R Z5870 u60 60) u124 124),Z1889,Z1889⟩,⟨(R u49 Z2530 49),Z7438,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z184,Z3800,Z184,Z184⟩,⟨Z1003,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1003,Z1003⟩,⟨Z2051,(R Z6766 u16 16),Z2051,Z2051⟩,⟨Z2750,(R (R (R Z7677 u64 64) u88 88) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R u87 Z342 87),Z4574,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1215,Z5396,Z1215,Z1215⟩,⟨Z2205,Z7016,Z2205,Z2205⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R u107 Z547 107),Z4780,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),Z5757,(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,⟨(R u45 Z2330 45),(R Z7301 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z829 u78 78),(R (R Z5051 u60 60) u124 124),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1959,(R (R Z6246 u16 16) u88 88),Z1959,Z1959⟩,⟨(R u49 Z2588 49),(R Z7502 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1036 u88 88),Z5216,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2067,(R (R Z6838 u64 64) u128 128),Z2067,Z2067⟩,⟨Z2774,(R (R Z7732 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4663 u60 60) u124 124),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R (R Z5440 u60 60) u90 90) u124 124),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u107 Z2229 107),(R (R Z7136 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2966⟩,⟨⟨Z594,(R Z4831 u90 90),Z594,Z594⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5780 u60 60) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2381 u78 78),(R Z7330 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3357⟩⟩,⟨⟨⟨Z87,Z3675,Z87,Z87⟩,⟨Z922,(R Z5086 u78 78),Z922,Z922⟩,⟨Z1982,Z6330,Z1982,Z1982⟩,⟨(R Z2652 u60 60),(R (R (R Z7577 u64 64) u88 88) u128 128),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z269,(R (R Z4037 u60 60) u124 124),Z269,Z269⟩,⟨Z1098,Z5281,Z1098,Z1098⟩,⟨Z2089,(R (R Z6916 u64 64) u128 128),Z2089,Z2089⟩,⟨Z2795,Z7834,Z2795,Z2795⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4711 u60 60) u124 124),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u91 Z1388 91),Z5498,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u43 Z2247 43),Z7198,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z615,(R (R Z4873 u60 60) u124 124),Z615,Z615⟩,⟨Z1781,(R (R Z5811 u60 60) u124 124),Z1781,Z1781⟩,⟨(R Z2482 u128 128),(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3433⟩⟩,⟨⟨⟨Z156,Z3741,Z156,Z156⟩,⟨(R u91 (R u87 Z979 87) 91),(R Z5152 u78 78),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z2020,(R (R Z6708 u64 64) u128 128),Z2020,Z2020⟩,⟨Z2681,(R (R Z7632 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4244 u60 60) u124 124),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u94 Z1139 94),(R (R Z5324 u60 60) u124 124),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6945 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2843⟩,⟨⟨Z475,(R Z4752 u78 78),Z475,Z475⟩,⟨Z1430,(R (R (R Z5635 u60 60) u90 90) u124 124),Z1430,Z1430⟩,⟨(R u45 Z2311 45),Z7255,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z693 u16 16),(R (R Z4902 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1858,(R (R Z5844 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2512 113),Z7401,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z811,(R Z4989 u90 90),Z811,Z811⟩,⟨(R u45 Z1905 45),Z6010,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2550 113),Z7449,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z188,Z3816,Z188,Z188⟩,⟨Z1007,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1007,Z1007⟩,⟨Z2055,(R Z6776 u16 16),Z2055,Z2055⟩,⟨Z2757,(R Z7682 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z348,Z4582,Z348,Z348⟩,⟨Z1219,Z5406,Z1219,Z1219⟩,⟨(R u43 Z2213 43),Z7032,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨(R u107 Z556 107),Z4793,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1598 u23 23) u27 27) u29 29),Z5764,(R (R (R Z1598 u23 23) u27 27) u29 29),(R (R (R Z1598 u23 23) u27 27) u29 29)⟩,⟨(R u45 Z2334 45),(R Z7305 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5064 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1966,(R Z6254 u16 16),Z1966,Z1966⟩,⟨(R u113 Z2605 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3876,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1040 u88 88),Z5221,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2077,(R (R Z6873 u64 64) u128 128),Z2077,Z2077⟩,⟨Z2778,(R (R Z7762 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4681 u60 60) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1311,Z5473,Z1311,Z1311⟩,⟨(R u107 Z2234 107),(R (R Z7166 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2989⟩,⟨⟨Z603,(R Z4837 u90 90),Z603,Z603⟩,⟨Z1754,Z5789,Z1754,Z1754⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7336 u16 16) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3683,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z931 u90 90),(R Z5095 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1987,(R (R Z6446 u64 64) u128 128),Z1987,Z1987⟩,⟨Z2661,(R (R Z7596 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨Z273,(R (R Z4109 u60 60) u124 124),Z273,Z273⟩,⟨Z1105,Z5290,Z1105,Z1105⟩,⟨Z2093,(R Z6925 u16 16),Z2093,Z2093⟩,⟨Z2819,(R (R Z7841 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z406,(R (R Z4724 u60 60) u124 124),Z406,Z406⟩,⟨(R u91 Z1395 91),(R (R Z5506 u60 60) u124 124),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u107 Z2270 107),Z7217,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u45 Z622 45),(R (R Z4880 u60 60) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u43 Z1802 43),Z5819,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R Z2486 u128 128),(R Z7380 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3452⟩⟩,⟨⟨⟨Z161,Z3760,Z161,Z161⟩,⟨Z990,(R Z5160 u78 78),Z990,Z990⟩,⟨Z2028,(R Z6715 u16 16),Z2028,Z2028⟩,⟨(R u49 Z2694 49),(R Z7646 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4358 u60 60) u124 124),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1186 87),(R Z5348 u90 90),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2176,Z6961,Z2176,Z2176⟩,Z2850⟩,⟨⟨Z500,(R Z4760 u78 78),Z500,Z500⟩,⟨Z1456,(R (R (R Z5640 u60 60) u90 90) u124 124),Z1456,Z1456⟩,⟨(R u109 Z2315 109),(R (R (R Z7271 u64 64) u95 95) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3183 u30 30)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4913 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1870,(R (R Z5851 u60 60) u124 124),Z1870,Z1870⟩,⟨(R u113 Z2516 113),(R Z7411 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z749 u16 16),Z4936,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1882,Z5859,Z1882,Z1882⟩,⟨(R u49 Z2523 49),(R (R Z7422 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z172,Z3765,Z172,Z172⟩,⟨Z995,(R Z5167 u78 78),Z995,Z995⟩,⟨Z2043,Z6728,Z2043,Z2043⟩,⟨(R u113 Z2718 113),(R (R Z7665 u88 88) u95 95),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z331,(R (R (R Z4458 u60 60) u90 90) u124 124),Z331,Z331⟩,⟨(R (R (R u87 Z1196 87) u88 88) u95 95),Z5376,(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R (R u87 Z1196 87) u88 88) u95 95)⟩,⟨Z2198,(R Z6976 u88 88),Z2198,Z2198⟩,(R Z2864 u64 64)⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4767 u78 78),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u94 (R u93 Z1500 93) 94),(R Z5649 u90 90),(R u94 (R u93 Z1500 93) 94),(R u94 (R u93 Z1500 93) 94)⟩,⟨(R u109 Z2322 109),(R (R Z7286 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u94 Z3203 94)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3609,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z822,Z5023,Z822,Z822⟩,⟨(R u109 Z1931 109),(R Z6170 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2555 113),Z7474,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z193,Z3829,Z193,Z193⟩,⟨Z1019,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1019,Z1019⟩,⟨Z2060,Z6788,Z2060,Z2060⟩,⟨Z2763,Z7691,Z2763,Z2763⟩⟩,⟨⟨Z359,(R (R Z4637 u60 60) u124 124),Z359,Z359⟩,⟨(R Z1224 u23 23),(R (R Z5412 u60 60) u124 124),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u43 Z2222 43),(R (R Z7056 u16 16) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u113 Z2934 113)⟩,⟨⟨Z579,(R Z4800 u90 90),Z579,Z579⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5771 u60 60) u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2339 45),(R (R Z7320 u16 16) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5071 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1972,(R Z6278 u16 16),Z1972,Z1972⟩,⟨(R u113 Z2617 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z258,Z3881,Z258,Z258⟩,⟨(R Z1067 u29 29),Z5268,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2082,(R Z6885 u16 16),Z2082,Z2082⟩,⟨Z2783,(R (R (R Z7814 u64 64) u95 95) u128 128),Z2783,Z2783⟩⟩,⟨⟨Z386,Z4690,Z386,Z386⟩,⟨Z1322,Z5488,Z1322,Z1322⟩,⟨(R u107 Z2239 107),(R Z7182 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨Z608,Z4864,Z608,Z608⟩,⟨Z1771,Z5798,Z1771,Z1771⟩,⟨Z2435,(R (R Z7341 u16 16) u88 88),Z2435,Z2435⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R Z5119 u78 78) u90 90),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1992,(R (R Z6532 u64 64) u128 128),Z1992,Z1992⟩,⟨Z2673,Z7614,Z2673,Z2673⟩⟩,⟨⟨Z286,(R (R (R Z4179 u60 60) u78 78) u124 124),Z286,Z286⟩,⟨(R Z1121 u30 30),Z5301,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2098,Z6933,Z2098,Z2098⟩,⟨(R u87 Z2829 87),(R (R Z7848 u64 64) u128 128),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z455,(R Z4733 u78 78),Z455,Z455⟩,⟨(R (R u91 Z1409 91) u95 95),(R (R (R Z5622 u60 60) u90 90) u124 124),(R (R u91 Z1409 91) u95 95),(R (R u91 Z1409 91) u95 95)⟩,⟨(R Z2294 u124 124),(R Z7232 u88 88),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 Z657 109),Z4888,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1828 107),(R (R Z5832 u60 60) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2505 49),(R Z7389 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z773 u95 95),(R (R Z4949 u60 60) u124 124),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1886,(R (R Z5866 u60 60) u124 124),Z1886,Z1886⟩,⟨(R u49 Z2527 49),(R Z7429 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z181,Z3794,Z181,Z181⟩,⟨Z1000,(R Z5171 u78 78),Z1000,Z1000⟩,⟨Z2048,Z6758,Z2048,Z2048⟩,⟨Z2734,(R Z7673 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z335,Z4558,Z335,Z335⟩,⟨Z1212,Z5384,Z1212,Z1212⟩,⟨Z2202,Z6997,Z2202,Z2202⟩,Z2869⟩,⟨⟨(R u43 Z530 43),Z4776,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u94 (R u93 Z1549 93) 94),Z5753,(R u94 (R u93 Z1549 93) 94),(R u94 (R u93 Z1549 93) 94)⟩,⟨(R u109 Z2327 109),(R Z7294 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3229⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z826 u78 78),(R (R Z5039 u60 60) u124 124),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1953,(R Z6234 u16 16),Z1953,Z1953⟩,⟨Z2574,(R (R Z7487 u64 64) u128 128),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1030,(R (R Z5205 u60 60) u124 124),Z1030,Z1030⟩,⟨Z2064,(R (R Z6805 u64 64) u128 128),Z2064,Z2064⟩,⟨Z2771,(R (R Z7726 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z366,Z4650,Z366,Z366⟩,⟨Z1254,(R Z5435 u90 90),Z1254,Z1254⟩,⟨(R u107 Z2226 107),(R (R Z7081 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2953⟩,⟨⟨(R Z590 u16 16),(R (R Z4810 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5776 u60 60) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2360 109),(R Z7326 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3660,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z901,(R Z5083 u78 78),Z901,Z901⟩,⟨Z1979,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1979,Z1979⟩,⟨Z2647,(R (R Z7570 u88 88) u95 95),Z2647,Z2647⟩⟩,⟨⟨Z265,Z3886,Z265,Z265⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5276,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2086,(R Z6905 u88 88),Z2086,Z2086⟩,⟨Z2787,(R (R Z7831 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z394,(R (R Z4700 u60 60) u124 124),Z394,Z394⟩,⟨(R Z1330 u30 30),Z5494,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2243 43),(R Z7190 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z612,Z4868,Z612,Z612⟩,⟨Z1778,Z5806,Z1778,Z1778⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7356 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3397⟩⟩,⟨⟨⟨Z146,Z3721,Z146,Z146⟩,⟨(R u87 Z968 87),(R (R Z5126 u78 78) u90 90),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1996,(R (R Z6672 u64 64) u128 128),Z1996,Z1996⟩,⟨(R Z2678 u124 124),(R (R Z7626 u64 64) u128 128),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4241 u60 60) u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u94 Z1129 94),Z5308,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6940,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2834⟩,⟨⟨Z470,(R (R Z4748 u60 60) u124 124),Z470,Z470⟩,⟨Z1424,(R Z5630 u90 90),Z1424,Z1424⟩,⟨(R u45 Z2308 45),(R (R Z7247 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4898 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1849,(R (R Z5840 u60 60) u124 124),Z1849,Z1849⟩,⟨(R u113 Z2509 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3547,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z808,(R (R Z4963 u60 60) u124 124),Z808,Z808⟩,⟨Z1890,(R (R Z5872 u60 60) u124 124),Z1890,Z1890⟩,⟨(R u49 Z2531 49),(R (R Z7443 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z185,Z3810,Z185,Z185⟩,⟨Z1004,(R Z5176 u78 78),Z1004,Z1004⟩,⟨Z2052,(R (R Z6767 u16 16) u88 88),Z2052,Z2052⟩,⟨Z2751,(R Z7678 u88 88),Z2751,Z2751⟩⟩,⟨⟨(R u87 Z343 87),Z4576,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1216,(R (R Z5400 u60 60) u124 124),Z1216,Z1216⟩,⟨Z2206,(R (R Z7021 u64 64) u128 128),Z2206,Z2206⟩,(R Z2889 u88 88)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z4781 u60 60) u124 124),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1582,(R (R Z5758 u60 60) u124 124),Z1582,Z1582⟩,⟨(R u45 Z2331 45),(R Z7302 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z830,(R (R Z5054 u60 60) u124 124),Z830,Z830⟩,⟨Z1962,(R (R Z6248 u16 16) u88 88),Z1962,Z1962⟩,⟨(R u113 Z2602 113),(R Z7507 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3873,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1037 u88 88),Z5217,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2068,(R (R Z6847 u64 64) u128 128),Z2068,Z2068⟩,⟨Z2775,(R (R (R Z7747 u64 64) u95 95) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4664 u60 60) u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5441 u90 90),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u107 Z2230 107),Z7155,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z2968 u60 60)⟩,⟨⟨Z597,(R Z4834 u90 90),Z597,Z597⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5783 u60 60) u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z925,(R Z5087 u78 78),Z925,Z925⟩,⟨Z1983,(R (R Z6346 u64 64) u128 128),Z1983,Z1983⟩,⟨(R Z2653 u60 60),Z7584,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z270,(R (R Z4038 u60 60) u124 124),Z270,Z270⟩,⟨Z1099,(R (R Z5282 u60 60) u124 124),Z1099,Z1099⟩,⟨Z2090,(R Z6917 u16 16),Z2090,Z2090⟩,⟨Z2801,(R (R Z7836 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4712 u60 60) u124 124),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u91 Z1389 91),(R (R Z5500 u60 60) u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u43 Z2249 43),(R (R Z7201 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨Z616,Z4876,Z616,Z616⟩,⟨Z1782,(R (R Z5814 u60 60) u124 124),Z1782,Z1782⟩,⟨Z2483,(R (R Z7370 u16 16) u95 95),Z2483,Z2483⟩,Z3434⟩⟩,⟨⟨⟨Z158,Z3756,Z158,Z158⟩,⟨(R u91 (R u87 Z980 87) 91),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z2021,(R (R Z6709 u64 64) u128 128),Z2021,Z2021⟩,⟨(R u49 Z2682 49),(R Z7637 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,(R (R Z4304 u60 60) u124 124),Z300,Z300⟩,⟨Z1140,(R Z5342 u90 90),Z1140,Z1140⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6958 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2844⟩,⟨⟨Z476,(R (R Z4755 u78 78) u90 90),Z476,Z476⟩,⟨(R u91 Z1444 91),(R Z5636 u90 90),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u45 Z2312 45),(R (R Z7256 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4904 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1859,(R (R Z5847 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2513 113),Z7405,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z812,Z5013,Z812,Z812⟩,⟨(R u109 Z1918 109),(R (R Z6028 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2551 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z189,Z3817,Z189,Z189⟩,⟨Z1008,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1008,Z1008⟩,⟨Z2056,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2056,Z2056⟩,⟨Z2758,(R Z7683 u88 88),Z2758,Z2758⟩⟩,⟨⟨Z353,Z4592,Z353,Z353⟩,⟨Z1220,Z5408,Z1220,Z1220⟩,⟨(R u43 Z2214 43),(R (R Z7033 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4794,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1625,(R (R Z5765 u60 60) u124 124),Z1625,Z1625⟩,⟨(R u45 Z2335 45),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5065 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1967,(R Z6256 u16 16),Z1967,Z1967⟩,⟨(R u113 Z2612 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z244,Z3877,Z244,Z244⟩,⟨(R Z1041 u88 88),(R Z5241 u90 90),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2078,Z6876,Z2078,Z2078⟩,⟨Z2779,(R (R Z7765 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z380,(R (R Z4682 u60 60) u124 124),Z380,Z380⟩,⟨Z1315,(R (R Z5478 u60 60) u124 124),Z1315,Z1315⟩,⟨(R u107 Z2235 107),(R (R Z7169 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z2994 u90 90) u124 124)⟩,⟨⟨Z604,Z4859,Z604,Z604⟩,⟨Z1755,Z5791,Z1755,Z1755⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7337 u16 16) u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z932,(R Z5098 u78 78),Z932,Z932⟩,⟨Z1988,(R (R Z6448 u64 64) u128 128),Z1988,Z1988⟩,⟨Z2664,(R Z7608 u95 95),Z2664,Z2664⟩⟩,⟨⟨Z276,(R (R Z4111 u60 60) u124 124),Z276,Z276⟩,⟨Z1107,Z5293,Z1107,Z1107⟩,⟨Z2094,(R Z6926 u16 16),Z2094,Z2094⟩,⟨(R u87 Z2820 87),(R (R Z7842 u64 64) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4725 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1400 91),(R (R Z5507 u60 60) u124 124),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u107 Z2272 107),(R Z7219 u95 95),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u45 Z625 45),Z4881,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u107 Z1815 107),(R (R Z5820 u60 60) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2490 49),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3454⟩⟩,⟨⟨⟨Z164,Z3761,Z164,Z164⟩,⟨Z991,(R Z5161 u78 78),Z991,Z991⟩,⟨Z2032,Z6716,Z2032,Z2032⟩,⟨(R u113 Z2708 113),(R Z7647 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4360 u60 60) u124 124),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1187 87),(R (R (R Z5349 u60 60) u90 90) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2177,Z6967,Z2177,Z2177⟩,Z2852⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4761 u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5641 u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2316 109),Z7272,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z724,(R Z4917 u78 78),Z724,Z724⟩,⟨Z1873,(R (R Z5854 u60 60) u124 124),Z1873,Z1873⟩,⟨(R u113 Z2518 113),Z7413,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3521,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z752,(R Z4939 u90 90),Z752,Z752⟩,⟨Z1883,(R (R Z5860 u60 60) u124 124),Z1883,Z1883⟩,⟨(R u49 Z2524 49),(R Z7424 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z175,Z3773,Z175,Z175⟩,⟨Z996,(R Z5168 u78 78),Z996,Z996⟩,⟨Z2044,(R (R Z6730 u64 64) u128 128),Z2044,Z2044⟩,⟨(R u113 Z2719 113),(R (R (R (R Z7666 u64 64) u88 88) u95 95) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z332 87),(R (R (R Z4459 u60 60) u90 90) u124 124),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5377,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2199,(R (R (R Z6981 u64 64) u88 88) u128 128),Z2199,Z2199⟩,(R Z2865 u64 64)⟩,⟨⟨(R u43 Z516 43),(R Z4771 u90 90),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u94 (R u93 Z1501 93) 94),(R (R (R Z5650 u60 60) u90 90) u124 124),(R u94 (R u93 Z1501 93) 94),(R u94 (R u93 Z1501 93) 94)⟩,⟨(R u109 Z2323 109),Z7288,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u94 Z3204 94)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3610,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z823,(R (R Z5026 u60 60) u124 124),Z823,Z823⟩,⟨Z1939,(R Z6172 u16 16),Z1939,Z1939⟩,⟨(R u113 Z2556 113),(R (R Z7478 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3830,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1023,Z5198,Z1023,Z1023⟩,⟨Z2061,(R (R Z6792 u64 64) u128 128),Z2061,Z2061⟩,⟨Z2764,(R (R Z7696 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z360,(R (R Z4638 u60 60) u124 124),Z360,Z360⟩,⟨(R Z1225 u23 23),Z5413,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u43 Z2223 43),(R Z7062 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2942⟩,⟨⟨(R Z586 u16 16),Z4804,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5772,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2356 109),(R Z7321 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3652,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z883,(R Z5072 u78 78),Z883,Z883⟩,⟨Z1973,(R Z6280 u16 16),Z1973,Z1973⟩,⟨Z2626,(R (R Z7566 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨Z261,Z3882,Z261,Z261⟩,⟨(R (R Z1068 u23 23) u29 29),Z5269,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2083,Z6898,Z2083,Z2083⟩,⟨Z2784,(R (R Z7822 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨Z388,(R (R Z4697 u60 60) u124 124),Z388,Z388⟩,⟨Z1323,Z5490,Z1323,Z1323⟩,⟨(R u107 Z2240 107),(R Z7186 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2999⟩,⟨⟨Z609,(R (R Z4865 u60 60) u124 124),Z609,Z609⟩,⟨Z1772,(R (R Z5799 u60 60) u124 124),Z1772,Z1772⟩,⟨(R Z2456 u64 64),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z959 u23 23),(R (R Z5123 u78 78) u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1993,(R (R Z6566 u64 64) u128 128),Z1993,Z1993⟩,⟨(R Z2675 u124 124),(R (R Z7617 u64 64) u128 128),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z289,(R (R (R Z4180 u60 60) u78 78) u124 124),Z289,Z289⟩,⟨(R u94 Z1126 94),Z5302,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2099,(R Z6934 u88 88),Z2099,Z2099⟩,⟨(R u87 Z2831 87),(R (R Z7850 u64 64) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z459,Z4741,Z459,Z459⟩,⟨(R (R u91 Z1411 91) u95 95),(R Z5625 u90 90),(R (R u91 Z1411 91) u95 95),(R (R u91 Z1411 91) u95 95)⟩,⟨(R u45 Z2299 45),(R Z7234 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 Z659 109),(R (R Z4891 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1830 107),(R (R Z5835 u60 60) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2506 113),(R Z7390 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z774 u95 95),Z4950,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1887,(R (R Z5867 u60 60) u124 124),Z1887,Z1887⟩,⟨(R u49 Z2528 49),(R Z7430 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z182,Z3795,Z182,Z182⟩,⟨Z1001,(R Z5173 u78 78),Z1001,Z1001⟩,⟨Z2049,(R (R Z6763 u64 64) u128 128),Z2049,Z2049⟩,⟨Z2748,(R Z7674 u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u87 Z336 87),Z4559,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1213,(R (R Z5387 u60 60) u124 124),Z1213,Z1213⟩,⟨Z2203,(R (R Z7000 u64 64) u128 128),Z2203,Z2203⟩,Z2872⟩,⟨⟨(R u107 Z542 107),Z4777,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u94 (R u93 Z1554 93) 94),Z5754,(R u94 (R u93 Z1554 93) 94),(R u94 (R u93 Z1554 93) 94)⟩,⟨(R u109 Z2328 109),(R (R Z7295 u16 16) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z827 u78 78),(R (R Z5044 u60 60) u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1955,(R Z6236 u16 16),Z1955,Z1955⟩,⟨Z2575,(R (R Z7488 u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1031,Z5206,Z1031,Z1031⟩,⟨Z2065,(R Z6824 u88 88),Z2065,Z2065⟩,⟨Z2772,(R (R Z7729 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨Z369,(R (R Z4661 u60 60) u124 124),Z369,Z369⟩,⟨(R Z1278 u27 27),(R Z5437 u90 90),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2227 107),(R (R Z7106 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2964⟩,⟨⟨(R Z591 u16 16),Z4811,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5778,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2361 109),(R Z7327 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z906,(R Z5084 u78 78),Z906,Z906⟩,⟨Z1980,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1980,Z1980⟩,⟨(R Z2650 u60 60),(R Z7571 u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z267,Z3951,Z267,Z267⟩,⟨Z1095,Z5278,Z1095,Z1095⟩,⟨Z2087,Z6910,Z2087,Z2087⟩,⟨Z2789,(R (R Z7832 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨Z397,(R (R Z4709 u60 60) u124 124),Z397,Z397⟩,⟨(R Z1332 u30 30),Z5495,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u43 Z2244 43),Z7195,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨Z613,Z4870,Z613,Z613⟩,⟨Z1779,Z5807,Z1779,Z1779⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7358 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3399⟩⟩,⟨⟨⟨Z150,Z3733,Z150,Z150⟩,⟨(R u91 Z970 91),(R Z5150 u78 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2017,(R (R Z6688 u64 64) u128 128),Z2017,Z2017⟩,⟨(R Z2679 u124 124),Z7628,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4242 u60 60) u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u94 Z1130 94),(R (R Z5310 u60 60) u124 124),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6942,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2840⟩,⟨⟨Z471,Z4749,Z471,Z471⟩,⟨Z1425,(R Z5631 u90 90),Z1425,Z1425⟩,⟨(R u45 Z2309 45),Z7251,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3158⟩,⟨⟨Z676,Z4899,Z676,Z676⟩,⟨Z1850,Z5842,Z1850,Z1850⟩,⟨(R u113 Z2510 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3553,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z809,Z4965,Z809,Z809⟩,⟨(R u45 Z1892 45),(R Z5966 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2532 49),Z7447,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z186,Z3811,Z186,Z186⟩,⟨Z1005,(R Z5179 u78 78),Z1005,Z1005⟩,⟨Z2053,(R Z6773 u16 16),Z2053,Z2053⟩,⟨Z2754,(R Z7679 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4578 u60 60) u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1217,Z5401,Z1217,Z1217⟩,⟨(R u43 Z2210 43),(R (R Z7026 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨(R u107 Z551 107),Z4782,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1593 u23 23) u27 27) u29 29),Z5761,(R (R (R Z1593 u23 23) u27 27) u29 29),(R (R (R Z1593 u23 23) u27 27) u29 29)⟩,⟨(R u45 Z2332 45),(R Z7303 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5055 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1964,(R Z6250 u16 16),Z1964,Z1964⟩,⟨(R u113 Z2603 113),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1038 u88 88),Z5218,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2069,Z6864,Z2069,Z2069⟩,⟨Z2776,(R (R Z7753 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R Z377 u16 16),Z4677,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1309,(R Z5442 u90 90),Z1309,Z1309⟩,⟨(R u107 Z2232 107),Z7160,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z2972 u60 60)⟩,⟨⟨Z599,(R (R (R Z4835 u60 60) u90 90) u124 124),Z599,Z599⟩,⟨Z1731,(R (R Z5786 u60 60) u124 124),Z1731,Z1731⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7332 u16 16) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z928,(R (R Z5089 u78 78) u90 90),Z928,Z928⟩,⟨Z1984,(R (R Z6348 u64 64) u128 128),Z1984,Z1984⟩,⟨(R Z2654 u60 60),(R (R Z7587 u64 64) u128 128),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z271,(R (R Z4039 u60 60) u124 124),Z271,Z271⟩,⟨Z1101,Z5288,Z1101,Z1101⟩,⟨Z2091,(R Z6919 u16 16),Z2091,Z2091⟩,⟨Z2804,Z7837,Z2804,Z2804⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4721 u60 60) u124 124),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u91 Z1390 91),(R (R Z5503 u60 60) u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u43 Z2251 43),(R Z7207 u95 95),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3105⟩,⟨⟨Z617,Z4878,Z617,Z617⟩,⟨Z1784,(R (R Z5815 u60 60) u124 124),Z1784,Z1784⟩,⟨(R Z2484 u128 128),(R (R (R (R Z7376 u16 16) u64 64) u95 95) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3439⟩⟩,⟨⟨⟨Z159,Z3758,Z159,Z159⟩,⟨(R u91 Z982 91),(R Z5157 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2022,(R (R Z6710 u64 64) u128 128),Z2022,Z2022⟩,⟨(R u49 Z2687 49),(R Z7639 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z302,Z4345,Z302,Z302⟩,⟨(R u94 Z1141 94),(R Z5344 u90 90),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2155,(R Z6959 u88 88),Z2155,Z2155⟩,Z2846⟩,⟨⟨Z478,(R Z4758 u78 78),Z478,Z478⟩,⟨(R u91 Z1445 91),(R Z5637 u90 90),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2313 109),(R Z7268 u95 95),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4911 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1862,Z5848,Z1862,Z1862⟩,⟨(R u113 Z2514 113),Z7406,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3569,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z813,Z5015,Z813,Z813⟩,⟨(R u109 Z1924 109),(R Z6038 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2552 113),(R Z7464 u95 95),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z190,Z3823,Z190,Z190⟩,⟨Z1009,(R Z5188 u78 78),Z1009,Z1009⟩,⟨Z2057,Z6779,Z2057,Z2057⟩,⟨Z2759,(R (R (R Z7684 u64 64) u88 88) u128 128),Z2759,Z2759⟩⟩,⟨⟨Z354,Z4596,Z354,Z354⟩,⟨Z1221,(R (R Z5409 u60 60) u124 124),Z1221,Z1221⟩,⟨(R u43 Z2217 43),(R (R Z7035 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4795,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1630,Z5768,Z1630,Z1630⟩,⟨(R u45 Z2336 45),(R Z7307 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3263 u95 95)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5066 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1968,(R Z6266 u16 16),Z1968,Z1968⟩,⟨(R u113 Z2613 113),Z7552,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨(R (R Z1063 u23 23) u29 29),(R Z5243 u90 90),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2079,(R (R Z6880 u64 64) u128 128),Z2079,Z2079⟩,⟨Z2780,(R (R Z7767 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z381,(R (R Z4683 u60 60) u124 124),Z381,Z381⟩,⟨Z1316,Z5484,Z1316,Z1316⟩,⟨(R u107 Z2236 107),(R Z7175 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R Z2995 u90 90) u124 124)⟩,⟨⟨Z605,Z4860,Z605,Z605⟩,⟨Z1756,Z5792,Z1756,Z1756⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7338 u16 16) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3688,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z933 u90 90),(R (R (R Z5099 u60 60) u78 78) u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1989,(R (R (R Z6490 u64 64) u88 88) u128 128),Z1989,Z1989⟩,⟨Z2666,(R (R (R Z7611 u64 64) u95 95) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z277,(R (R Z4112 u60 60) u124 124),Z277,Z277⟩,⟨Z1108,Z5294,Z1108,Z1108⟩,⟨Z2095,(R Z6928 u16 16),Z2095,Z2095⟩,⟨(R u87 Z2822 87),Z7843,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4726 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1401 91),(R Z5609 u90 90),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u107 Z2273 107),Z7221,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u45 Z627 45),Z4884,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u107 Z1818 107),(R (R Z5825 u60 60) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2491 49),(R Z7383 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3455⟩⟩,⟨⟨⟨Z165,Z3762,Z165,Z165⟩,⟨Z992,(R (R (R Z5162 u60 60) u78 78) u124 124),Z992,Z992⟩,⟨Z2034,(R Z6719 u88 88),Z2034,Z2034⟩,⟨(R u113 Z2712 113),(R Z7648 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z328,(R Z4430 u90 90),Z328,Z328⟩,⟨(R u87 Z1190 87),(R Z5350 u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2178,(R (R Z6970 u64 64) u128 128),Z2178,Z2178⟩,Z2853⟩,⟨⟨(R Z507 u78 78),(R Z4763 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u94 (R u93 Z1497 93) 94),(R (R (R Z5644 u60 60) u90 90) u124 124),(R u94 (R u93 Z1497 93) 94),(R u94 (R u93 Z1497 93) 94)⟩,⟨(R u109 Z2317 109),(R (R Z7277 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u94 Z3191 94)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4918 u60 60) u78 78) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1875,Z5855,Z1875,Z1875⟩,⟨(R u113 Z2519 113),(R Z7415 u95 95),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3522,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z755,Z4946,Z755,Z755⟩,⟨Z1884,(R (R Z5861 u60 60) u124 124),Z1884,Z1884⟩,⟨(R u49 Z2525 49),(R (R Z7426 u88 88) u95 95),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z176,Z3774,Z176,Z176⟩,⟨Z998,(R (R (R Z5169 u60 60) u78 78) u124 124),Z998,Z998⟩,⟨Z2046,(R Z6732 u16 16),Z2046,Z2046⟩,⟨(R u113 Z2726 113),(R Z7669 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z333,(R (R (R Z4460 u60 60) u90 90) u124 124),Z333,Z333⟩,⟨(R (R (R u87 Z1198 87) u88 88) u95 95),Z5378,(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R u87 Z1198 87) u88 88) u95 95)⟩,⟨Z2200,Z6988,Z2200,Z2200⟩,(R Z2866 u64 64)⟩,⟨⟨(R u43 Z519 43),Z4774,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R u93 Z1518 93) u95 95),(R (R (R Z5651 u60 60) u90 90) u124 124),(R (R u93 Z1518 93) u95 95),(R (R u93 Z1518 93) u95 95)⟩,⟨(R u109 Z2325 109),(R (R Z7289 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨Z35,Z3612,Z35,Z35⟩,⟨(R Z824 u78 78),(R (R Z5033 u60 60) u124 124),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1943,(R (R Z6230 u64 64) u128 128),Z1943,Z1943⟩,⟨(R u113 Z2557 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3843,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1024,Z5203,Z1024,Z1024⟩,⟨Z2062,(R Z6794 u88 88),Z2062,Z2062⟩,⟨Z2768,(R (R (R Z7711 u64 64) u95 95) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z363,(R (R Z4639 u60 60) u124 124),Z363,Z363⟩,⟨(R Z1226 u23 23),(R (R Z5415 u60 60) u124 124),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u43 Z2224 43),(R Z7065 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2946⟩,⟨⟨(R Z587 u16 16),Z4805,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u94 Z1663 94),Z5774,(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u109 Z2357 109),(R Z7322 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3653,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z894,(R Z5078 u78 78),Z894,Z894⟩,⟨Z1975,(R Z6286 u16 16),Z1975,Z1975⟩,⟨Z2628,(R Z7567 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z262,Z3884,Z262,Z262⟩,⟨(R u93 (R u87 Z1070 87) 93),Z5272,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2084,Z6902,Z2084,Z2084⟩,⟨Z2785,(R (R Z7826 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨Z390,(R (R Z4698 u60 60) u124 124),Z390,Z390⟩,⟨Z1327,(R (R Z5491 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u107 Z2241 107),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 Z3011 43)⟩,⟨⟨Z610,Z4866,Z610,Z610⟩,⟨Z1774,(R (R Z5804 u60 60) u124 124),Z1774,Z1774⟩,⟨(R Z2457 u16 16),(R Z7347 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3394⟩⟩,⟨⟨⟨Z139,Z3713,Z139,Z139⟩,⟨(R Z960 u27 27),(R (R (R (R Z5124 u60 60) u78 78) u90 90) u124 124),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1994,(R (R Z6568 u64 64) u128 128),Z1994,Z1994⟩,⟨(R Z2676 u124 124),(R (R Z7622 u64 64) u128 128),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z292,Z4229,Z292,Z292⟩,⟨Z1127,(R (R Z5304 u60 60) u124 124),Z1127,Z1127⟩,⟨Z2100,Z6936,Z2100,Z2100⟩,⟨(R u87 Z2832 87),(R (R Z7851 u64 64) u128 128),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z460,Z4743,Z460,Z460⟩,⟨(R (R u91 Z1412 91) u95 95),(R Z5628 u90 90),(R (R u91 Z1412 91) u95 95),(R (R u91 Z1412 91) u95 95)⟩,⟨(R u45 Z2300 45),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4894,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1833,(R (R Z5836 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2507 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z775 u95 95),Z4960,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1888,(R (R Z5869 u60 60) u124 124),Z1888,Z1888⟩,⟨(R u49 Z2529 49),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z183,Z3799,Z183,Z183⟩,⟨Z1002,(R Z5174 u78 78),Z1002,Z1002⟩,⟨Z2050,(R Z6764 u16 16),Z2050,Z2050⟩,⟨Z2749,(R Z7675 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u87 Z340 87),Z4562,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1214,(R (R Z5394 u60 60) u124 124),Z1214,Z1214⟩,⟨Z2204,(R (R (R Z7015 u64 64) u95 95) u128 128),Z2204,Z2204⟩,Z2878⟩,⟨⟨(R u107 Z545 107),Z4779,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u94 Z1560 94),Z5756,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨Z2329,(R (R Z7299 u16 16) u95 95),Z2329,Z2329⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z828,(R (R Z5048 u60 60) u124 124),Z828,Z828⟩,⟨Z1956,(R Z6238 u16 16),Z1956,Z1956⟩,⟨(R u49 Z2579 49),(R (R Z7500 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1035,Z5214,Z1035,Z1035⟩,⟨Z2066,(R (R (R Z6828 u64 64) u88 88) u128 128),Z2066,Z2066⟩,⟨Z2773,(R (R Z7731 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z372,(R (R Z4662 u60 60) u124 124),Z372,Z372⟩,⟨(R (R Z1280 u27 27) u29 29),(R Z5439 u90 90),(R (R Z1280 u27 27) u29 29),(R (R Z1280 u27 27) u29 29)⟩,⟨(R u107 Z2228 107),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2965⟩,⟨⟨Z592,(R Z4830 u90 90),Z592,Z592⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5779,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2363 109),(R Z7328 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z921,(R (R (R Z5085 u60 60) u78 78) u124 124),Z921,Z921⟩,⟨Z1981,(R Z6302 u88 88),Z1981,Z1981⟩,⟨Z2651,(R Z7576 u88 88),Z2651,Z2651⟩⟩,⟨⟨Z268,Z4010,Z268,Z268⟩,⟨Z1096,Z5280,Z1096,Z1096⟩,⟨Z2088,Z6913,Z2088,Z2088⟩,⟨Z2792,Z7833,Z2792,Z2792⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4710 u60 60) u124 124),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1333 u30 30),(R (R Z5496 u60 60) u124 124),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2246 43),Z7196,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z614,Z4872,Z614,Z614⟩,⟨Z1780,(R (R Z5808 u60 60) u124 124),Z1780,Z1780⟩,⟨Z2476,(R Z7360 u16 16),Z2476,Z2476⟩,Z3432⟩⟩,⟨⟨⟨Z152,Z3735,Z152,Z152⟩,⟨(R u91 Z971 91),(R Z5151 u78 78),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2018,(R (R Z6700 u64 64) u128 128),Z2018,Z2018⟩,⟨(R Z2680 u124 124),(R (R Z7629 u64 64) u128 128),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4243 u60 60) u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u94 Z1138 94),(R (R Z5311 u60 60) u124 124),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6943,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2841⟩,⟨⟨Z472,(R Z4751 u78 78),Z472,Z472⟩,⟨Z1427,(R Z5632 u90 90),Z1427,Z1427⟩,⟨(R u45 Z2310 45),Z7253,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3163⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4901 u60 60) u124 124),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1853,Z5843,Z1853,Z1853⟩,⟨(R u113 Z2511 113),(R Z7399 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3557,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z810,(R (R (R Z4988 u60 60) u90 90) u124 124),Z810,Z810⟩,⟨(R u45 Z1904 45),Z5970,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2549 113),Z7448,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z187,Z3813,Z187,Z187⟩,⟨Z1006,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1006,Z1006⟩,⟨Z2054,(R Z6774 u16 16),Z2054,Z2054⟩,⟨Z2756,(R (R (R Z7681 u64 64) u88 88) u128 128),Z2756,Z2756⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4580 u60 60) u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1218,(R (R Z5405 u60 60) u124 124),Z1218,Z1218⟩,⟨(R u43 Z2212 43),(R (R Z7030 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4789,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R (R (R Z1594 u23 23) u27 27) u29 29),Z5763,(R (R (R Z1594 u23 23) u27 27) u29 29),(R (R (R Z1594 u23 23) u27 27) u29 29)⟩,⟨(R u45 Z2333 45),(R Z7304 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5057 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1965,(R Z6252 u16 16),Z1965,Z1965⟩,⟨(R u113 Z2604 113),Z7526,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1039,(R (R Z5219 u60 60) u124 124),Z1039,Z1039⟩,⟨Z2076,Z6869,Z2076,Z2076⟩,⟨Z2777,(R (R Z7758 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R Z378 u16 16),Z4679,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1310,(R (R Z5470 u60 60) u124 124),Z1310,Z1310⟩,⟨(R u107 Z2233 107),Z7164,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2978⟩,⟨⟨Z602,(R Z4836 u90 90),Z602,Z602⟩,⟨Z1742,(R (R Z5787 u60 60) u124 124),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7333 u16 16) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z930 u90 90),(R Z5094 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1986,(R (R Z6400 u64 64) u128 128),Z1986,Z1986⟩,⟨Z2660,Z7593,Z2660,Z2660⟩⟩,⟨⟨Z272,(R (R Z4040 u60 60) u124 124),Z272,Z272⟩,⟨Z1102,(R (R Z5289 u60 60) u124 124),Z1102,Z1102⟩,⟨Z2092,(R (R Z6920 u16 16) u88 88),Z2092,Z2092⟩,⟨(R u87 Z2817 87),(R (R Z7839 u64 64) u128 128),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4722 u60 60) u124 124),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u91 Z1394 91),Z5505,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u107 Z2269 107),(R Z7215 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z618,Z4879,Z618,Z618⟩,⟨(R u43 Z1789 43),Z5818,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2485 u128 128),(R Z7377 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3451⟩⟩,⟨⟨⟨Z160,Z3759,Z160,Z160⟩,⟨Z989,(R Z5158 u78 78),Z989,Z989⟩,⟨Z2025,(R (R Z6712 u64 64) u128 128),Z2025,Z2025⟩,⟨(R u49 Z2688 49),(R (R (R Z7642 u64 64) u88 88) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z309,Z4347,Z309,Z309⟩,⟨(R Z1144 u88 88),(R Z5346 u90 90),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2175,Z6960,Z2175,Z2175⟩,Z2847⟩,⟨⟨Z489,(R Z4759 u78 78),Z489,Z489⟩,⟨(R u91 Z1447 91),(R Z5639 u90 90),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 Z2314 109),(R Z7270 u95 95),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z696 u30 30),(R Z4912 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1863,(R (R Z5850 u60 60) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2515 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3570,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z820,Z5017,Z820,Z820⟩,⟨(R u109 Z1925 109),(R (R Z6098 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2553 113),(R (R (R Z7467 u64 64) u95 95) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z191,Z3826,Z191,Z191⟩,⟨Z1017,(R Z5189 u78 78),Z1017,Z1017⟩,⟨Z2058,(R Z6781 u88 88),Z2058,Z2058⟩,⟨Z2760,(R (R (R Z7686 u64 64) u88 88) u128 128),Z2760,Z2760⟩⟩,⟨⟨Z356,(R (R Z4612 u60 60) u124 124),Z356,Z356⟩,⟨(R Z1222 u23 23),Z5410,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2218 43),(R (R Z7036 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u113 Z2924 113)⟩,⟨⟨Z565,(R (R Z4796 u60 60) u124 124),Z565,Z565⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5769,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2337 45),(R (R Z7308 u16 16) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5068 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1969,(R Z6268 u16 16),Z1969,Z1969⟩,⟨(R u113 Z2614 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z249,Z3879,Z249,Z249⟩,⟨(R (R Z1064 u23 23) u29 29),(R (R (R Z5244 u60 60) u90 90) u124 124),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2080,(R (R Z6882 u64 64) u128 128),Z2080,Z2080⟩,⟨Z2781,(R (R Z7768 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨Z383,(R (R Z4684 u60 60) u124 124),Z383,Z383⟩,⟨Z1317,(R (R Z5485 u60 60) u124 124),Z1317,Z1317⟩,⟨(R u107 Z2237 107),(R (R Z7176 u16 16) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨Z606,Z4861,Z606,Z606⟩,⟨Z1768,(R (R Z5793 u60 60) u124 124),Z1768,Z1768⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7339 u16 16) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z934 u90 90),(R Z5100 u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1990,(R (R (R Z6492 u64 64) u88 88) u128 128),Z1990,Z1990⟩,⟨Z2667,Z7612,Z2667,Z2667⟩⟩,⟨⟨Z283,(R (R (R Z4177 u60 60) u78 78) u124 124),Z283,Z283⟩,⟨Z1111,(R (R Z5295 u60 60) u124 124),Z1111,Z1111⟩,⟨Z2096,(R Z6930 u16 16),Z2096,Z2096⟩,⟨(R u87 Z2823 87),(R (R Z7845 u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4727 u60 60) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u91 Z1407 91) u95 95),(R Z5610 u90 90),(R (R u91 Z1407 91) u95 95),(R (R u91 Z1407 91) u95 95)⟩,⟨(R u107 Z2275 107),Z7223,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u45 Z631 45),Z4885,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u107 Z1819 107),Z5828,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2495 49),(R Z7384 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3456⟩⟩,⟨⟨⟨Z166,Z3763,Z166,Z166⟩,⟨Z993,(R Z5165 u78 78),Z993,Z993⟩,⟨Z2035,Z6724,Z2035,Z2035⟩,⟨(R u113 Z2713 113),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4446 u90 90),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1193 87),Z5373,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2180,(R Z6971 u88 88),Z2180,Z2180⟩,Z2856⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4764 u78 78),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u94 (R u93 Z1498 93) 94),(R (R (R Z5647 u60 60) u90 90) u124 124),(R u94 (R u93 Z1498 93) 94),(R u94 (R u93 Z1498 93) 94)⟩,⟨(R u109 Z2319 109),Z7279,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u94 Z3193 94)⟩,⟨⟨(R Z747 u16 16),(R Z4919 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1876,(R (R Z5857 u60 60) u124 124),Z1876,Z1876⟩,⟨(R u113 Z2521 113),Z7417,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30212 ok30212)
