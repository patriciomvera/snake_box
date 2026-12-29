import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s32178 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 199973) (lf 13081972341780) (lf 3589)) (node (lf 81439) (lf 15420049113160) (lf 81439) (lf 81439)) (node (lf 25685227179) (lf 34132786206) (lf 25685227179) (lf 25685227179)) (node (lf 24418845) (lf 15349983509524) (lf 24418845) (lf 24418845))) (node (node (lf 4758337232222555140) (lf 215373) (lf 8596416264948772) (lf 4758337232222555140)) (node (lf 30913938566) (lf 17061789061136) (lf 30913938566) (lf 30913938566)) (node (lf 5840189336398889988) (lf 26888671276) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64342693) (lf 28366643250) (lf 64342693) (lf 64342693))) (node (node (lf 23526186635) (lf 13421542128656) (lf 8597242509288496) (lf 23526186635)) (node (lf 31859235469) (lf 27420301336) (lf 31859235469) (lf 31859235469)) (node (lf 31863442061) (lf 24981304374) (lf 31863442061) (lf 31863442061)) (node (lf 66965199) (lf 11425707740168) (lf 66965199) (lf 66965199))) (node (node (lf 11416119813) (lf 15415081746462) (lf 11416119813) (lf 11416119813)) (node (lf 7932765715) (lf 17070915889180) (lf 7932765715) (lf 7932765715)) (node (lf 126681) (lf 27702369356) (lf 126681) (lf 126681)) (node (lf 65918651) (lf 13081970244620) (lf 65918651) (lf 65918651)))) (node (node (node (lf 83595) (lf 204075) (lf 15964972306468) (lf 83595)) (node (lf 7824008685366414) (lf 17483244043348) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8809174868251802) (lf 24979729448) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 15491736383648) (lf 55394384) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 71179) (lf 218453) (lf 13494293399588) (lf 71179)) (node (lf 7931189803) (lf 15412515335184) (lf 7931189803) (lf 7931189803)) (node (lf 5876288089845695494) (lf 17065815600174) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 16267907625) (lf 16795922131006) (lf 16267907625) (lf 16267907625))) (node (node (lf 7259959083209862) (lf 11841667356696) (lf 16243076159538) (lf 7259959083209862)) (node (lf 8468059663) (lf 41434140) (lf 8468059663) (lf 8468059663)) (node (lf 10892384841) (lf 14596199980086) (lf 10892384841) (lf 10892384841)) (node (lf 8813030826419378) (lf 16243065149448) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14592728181380) (lf 14041901471788) (lf 14592728181380) (lf 14592728181380)) (node (lf 92725) (lf 6345165384997918) (lf 92725) (lf 92725)) (node (lf 23374361) (lf 34146942036) (lf 23374361) (lf 23374361)) (node (lf 203659) (lf 15964430716942) (lf 203659) (lf 203659)))) (node (node (node (lf 37032581) (lf 212277) (lf 16790411339818) (lf 37032581)) (node (lf 85667) (lf 7469551592681488) (lf 85667) (lf 85667)) (node (lf 17062723119) (lf 15420031537192) (lf 17062723119) (lf 17062723119)) (node (lf 118501) (lf 29973585956) (lf 118501) (lf 118501))) (node (node (lf 3896777221) (lf 221537) (lf 8175028698899494) (lf 3896777221)) (node (lf 8245948021818506) (lf 28491950096) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 27030030985) (lf 27426068526) (lf 27030030985) (lf 27030030985)) (node (lf 121579) (lf 11015016163336) (lf 121579) (lf 121579))) (node (node (lf 9575653213214728) (lf 15419375140888) (lf 8176268870715454) (lf 9575653213214728)) (node (lf 23533014671) (lf 13767268129820) (lf 23533014671) (lf 23533014671)) (node (lf 109267) (lf 27697650746) (lf 109267) (lf 109267)) (node (lf 17075377129652) (lf 6906326220285964) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 19253271211028) (lf 17480965225518) (lf 19253271211028) (lf 19253271211028)) (node (lf 49638037) (lf 12803044305950) (lf 49638037) (lf 49638037)) (node (lf 65385113) (lf 15348101308424) (lf 65385113) (lf 65385113)) (node (lf 208141) (lf 11291507836948) (lf 208141) (lf 208141)))) (node (node (node (lf 39654023) (lf 220481) (lf 31724748908) (lf 39654023)) (node (lf 15692245060258) (lf 6132957760207888) (lf 15692245060258) (lf 15692245060258)) (node (lf 25684434078) (lf 7189592200469548) (lf 25684434078) (lf 25684434078)) (node (lf 27576901) (lf 14523476500522) (lf 27576901) (lf 27576901))) (node (node (lf 27560057477) (lf 207221) (lf 12254904869930) (lf 27560057477)) (node (lf 31856089771) (lf 23393754136) (lf 31856089771) (lf 31856089771)) (node (lf 54367883) (lf 14042952400948) (lf 54367883) (lf 54367883)) (node (lf 62248621) (lf 25274945544) (lf 62248621) (lf 62248621))) (node (node (lf 75283) (lf 26894700572) (lf 75283) (lf 75283)) (node (lf 8737020457) (lf 27400372252) (lf 8737020457) (lf 8737020457)) (node (lf 7755433910044820) (lf 15420836846656) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 31780469) (lf 11288805656588) (lf 31780469) (lf 31780469))) (node (node (lf 7616019) (lf 26221248570) (lf 7616019) (lf 7616019)) (node (lf 65366681) (lf 17063668121630) (lf 65366681) (lf 65366681)) (node (lf 114379) (lf 14522663851022) (lf 114379) (lf 114379)) (node (lf 217369) (lf 6203876797598740) (lf 217369) (lf 217369))))) (node (node (node (node (lf 9739) (lf 208165) (lf 16243068295188) (lf 9739)) (node (lf 10069198377856014) (lf 14183643782220) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 25416263323) (lf 14179586563112) (lf 25416263323) (lf 25416263323)) (node (lf 30122813644) (lf 29973626916) (lf 30122813644) (lf 30122813644))) (node (node (lf 20573393543) (lf 215375) (lf 11704343745572) (lf 20573393543)) (node (lf 14103629349) (lf 23123220496) (lf 14103629349) (lf 14103629349)) (node (lf 30791799493) (lf 28499290156) (lf 30791799493) (lf 30791799493)) (node (lf 31248999) (lf 29980457022) (lf 31248999) (lf 31248999))) (node (node (lf 23529857679) (lf 21915271184) (lf 15968197726256) (lf 23529857679)) (node (lf 8316454742348940) (lf 30104666136) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 16245364197516) (lf 48788534) (lf 16245364197516) (lf 16245364197516)) (node (lf 121577) (lf 6696731277808648) (lf 121577) (lf 121577))) (node (node (lf 4974933053049678340) (lf 23371471912) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 5516420955310679586) (lf 65073180) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 108183) (lf 33339535436) (lf 108183) (lf 108183)) (node (lf 66975479) (lf 16243066198028) (lf 66975479) (lf 66975479)))) (node (node (node (lf 6836920372497540) (lf 216367) (lf 12254388970534) (lf 6836920372497540)) (node (lf 30241272465) (lf 58769443) (lf 30241272465) (lf 30241272465)) (node (lf 49640620) (lf 27688) (lf 49640620) (lf 49640620)) (node (lf 52837) (lf 32804520052) (lf 52837) (lf 52837))) (node (node (lf 37558923) (lf 217431) (lf 16792828307492) (lf 37558923)) (node (lf 5372024291182269986) (lf 25002275856) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 54365831) (lf 8738529486074926) (lf 54365831) (lf 54365831)) (node (lf 12674634408824872) (lf 11013942417416) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 10876100109) (lf 26212330520) (lf 25550692414) (lf 10876100109)) (node (lf 10629947433176078) (lf 26862440476) (lf 10629947433176078) (lf 10629947433176078)) (node (lf 10892382737) (lf 55617590) (lf 10892382737) (lf 10892382737)) (node (lf 13096848487663668) (lf 8175849306094600) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 14430743) (lf 45172268) (lf 14430743) (lf 14430743)) (node (lf 15717386773) (lf 7471065300229150) (lf 15717386773) (lf 15717386773)) (node (lf 31765065) (lf 34156379256) (lf 31765065) (lf 31765065)) (node (lf 208131) (lf 11426513046542) (lf 208131) (lf 208131)))) (node (node (node (lf 39131781) (lf 213303) (lf 13492681738288) (lf 39131781)) (node (lf 7125357093) (lf 11976528377872) (lf 7125357093) (lf 7125357093)) (node (lf 17062196791) (lf 15420568410152) (lf 17062196791) (lf 17062196791)) (node (lf 117411) (lf 16795915315236) (lf 117411) (lf 117411))) (node (node (lf 10346576397) (lf 201065) (lf 25276489766) (lf 10346576397)) (node (lf 6588487181) (lf 34129116176) (lf 6588487181) (lf 6588487181)) (node (lf 31325522569) (lf 28499814446) (lf 31325522569) (lf 31325522569)) (node (lf 128747) (lf 6273006981097480) (lf 128747) (lf 128747))) (node (node (lf 21647138441) (lf 21918923804) (lf 21647138441) (lf 21647138441)) (node (lf 45962895) (lf 45636636) (lf 45962895) (lf 45962895)) (node (lf 109141) (lf 33334816826) (lf 109141) (lf 109141)) (node (lf 126583) (lf 11703822603276) (lf 126583) (lf 126583))) (node (node (lf 40185493) (lf 26221245494) (lf 40185493) (lf 40185493)) (node (lf 64318101) (lf 17063668116510) (lf 64318101) (lf 64318101)) (node (lf 48667) (lf 28355633160) (lf 48667) (lf 48667)) (node (lf 213265) (lf 12253580518420) (lf 213265) (lf 213265)))) (node (node (node (lf 43851399) (lf 202053) (lf 31180509264) (lf 43851399)) (node (lf 85543) (lf 7892176377756688) (lf 85543) (lf 85543)) (node (lf 34141461662) (lf 7190004517333036) (lf 34141461662) (lf 34141461662)) (node (lf 28625445) (lf 14526160865322) (lf 28625445) (lf 28625445))) (node (node (lf 14041896524426) (lf 199555) (lf 25277538346) (lf 14041896524426)) (node (lf 25412589197) (lf 39873560) (lf 25412589197) (lf 25412589197)) (node (lf 14651005509) (lf 7472854959427636) (lf 14651005509) (lf 14651005509)) (node (lf 16317982808236) (lf 5851894024521736) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 40708755) (lf 83484) (lf 40708755) (lf 40708755)) (node (lf 10700453750265896) (lf 33317486620) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 45651) (lf 55617600) (lf 45651) (lf 45651)) (node (lf 65400553) (lf 6204150601765900) (lf 65400553) (lf 65400553))) (node (node (lf 41760395) (lf 48842298) (lf 41760395) (lf 41760395)) (node (lf 65104024) (lf 26885001246) (lf 65104024) (lf 65104024)) (node (lf 128723) (lf 14526153525262) (lf 128723) (lf 128723)) (node (lf 212253) (lf 11427318352916) (lf 212253) (lf 212253))))) (node (node (node (node (lf 75397) (lf 204071) (lf 11429486808100) (lf 75397)) (node (lf 21650812559) (lf 53577292) (lf 21650812559) (lf 21650812559)) (node (lf 25684698795) (lf 12805997094952) (lf 25684698795) (lf 25684698795)) (node (lf 48671) (lf 28366159920) (lf 48671) (lf 48671))) (node (node (lf 27017941637) (lf 201041) (lf 6697147352768548) (lf 27017941637)) (node (lf 6587435529) (lf 23391656976) (lf 6587435529) (lf 6587435529)) (node (lf 30789700229) (lf 33331146796) (lf 30789700229) (lf 30789700229)) (node (lf 64869095) (lf 31197067368) (lf 64869095) (lf 64869095))) (node (node (lf 23529856647) (lf 15419373043728) (lf 13080343903280) (lf 23529856647)) (node (lf 6589011495) (lf 11978407427100) (lf 6589011495) (lf 6589011495)) (node (lf 11758050666648646) (lf 27669332022) (lf 11758050666648646) (lf 11758050666648646)) (node (lf 61984944) (lf 12112902512648) (lf 61984944) (lf 61984944))) (node (node (lf 28628560517) (lf 30107549736) (lf 28628560517) (lf 28628560517)) (node (lf 32664021683) (lf 13765120643102) (lf 32664021683) (lf 32664021683)) (node (lf 126663) (lf 8741145121177678) (lf 126663) (lf 126663)) (node (lf 33354337) (lf 11015017736206) (lf 33354337) (lf 33354337)))) (node (node (node (lf 9703941) (lf 201009) (lf 15965240741926) (lf 9703941)) (node (lf 30107057296) (lf 17484854656096) (lf 30107057296) (lf 30107057296)) (node (lf 8740697655) (lf 27400372264) (lf 8740697655) (lf 8740697655)) (node (lf 51747) (lf 14522669618212) (lf 51747) (lf 51747))) (node (node (lf 40705675) (lf 221531) (lf 15964957614116) (lf 40705675)) (node (lf 25144679083) (lf 15412515340304) (lf 25144679083) (lf 25144679083)) (node (lf 10890807817) (lf 14591905005614) (lf 10890807817) (lf 10890807817)) (node (lf 33481412297) (lf 9639001331720) (lf 33481412297) (lf 33481412297))) (node (node (lf 6581131785) (lf 20418691096) (lf 26355998788) (lf 6581131785)) (node (lf 46489259) (lf 30089957404) (lf 46489259) (lf 46489259)) (node (lf 13040392721) (lf 17484844941366) (lf 13040392721) (lf 13040392721)) (node (lf 33484564181) (lf 16785836384264) (lf 33484564181) (lf 33484564181))) (node (node (lf 41759383) (lf 13425308103726) (lf 41759383) (lf 41759383)) (node (lf 47539877) (lf 8948808938970142) (lf 47539877) (lf 47539877)) (node (lf 56994505) (lf 14518904167432) (lf 56994505) (lf 56994505)) (node (lf 198921) (lf 12943189632014) (lf 198921) (lf 198921)))) (node (node (node (lf 51718789) (lf 212283) (lf 25279676466) (lf 51718789)) (node (lf 5263725831013024772) (lf 13763241588752) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8470158879) (lf 55617576) (lf 8470158879) (lf 8470158879)) (node (lf 124651) (lf 29979921446) (lf 124651) (lf 124651))) (node (node (lf 4830535840239196682) (lf 203117) (lf 6909215927991334) (lf 4830535840239196682)) (node (lf 14641550861) (lf 39860248) (lf 14641550861) (lf 14641550861)) (node (lf 8177644761352328) (lf 8952247060316206) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 61707947) (lf 10188757149704) (lf 61707947) (lf 61707947))) (node (node (lf 23794621065) (lf 26218093596) (lf 23794621065) (lf 23794621065)) (node (lf 6697148857535630) (lf 16804892) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 6128983214411523092) (lf 14595394670656) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33353271) (lf 21511577612) (lf 33353271) (lf 33353271))) (node (node (lf 42283669) (lf 27691621430) (lf 42283669) (lf 42283669)) (node (lf 32930876053) (lf 8738527338591262) (lf 32930876053) (lf 32930876053)) (node (lf 38427) (lf 29972568076) (lf 38427) (lf 38427)) (node (lf 220433) (lf 16239310198804) (lf 220433) (lf 220433)))) (node (node (node (lf 6977933276680327) (lf 206151) (lf 16799269709932) (lf 6977933276680327)) (node (lf 5298136284355380230) (lf 11976528384016) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 35395) (lf 14041878653996) (lf 35395) (lf 35395)) (node (lf 62247653) (lf 16795916888106) (lf 62247653) (lf 62247653))) (node (node (lf 10607664647) (lf 211867) (lf 8316591358901290) (lf 10607664647)) (node (lf 23801973389) (lf 14176633782296) (lf 23801973389) (lf 23801973389)) (node (lf 5984586550283113540) (lf 7895479744502836) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 130791) (lf 6696318960945160) (lf 130791) (lf 130791))) (node (node (lf 7400970914441363) (lf 13423693290526) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 10700453749739536) (lf 52465692) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 42567) (lf 66649152) (lf 42567) (lf 42567)) (node (lf 17144231350488) (lf 8315212942824460) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 12803069781130) (lf 28496930880) (lf 12803069781130) (lf 12803069781130)) (node (lf 8471209515) (lf 7895476791712798) (lf 8471209515) (lf 8471209515)) (node (lf 128667) (lf 16795909548046) (lf 128667) (lf 128667)) (node (lf 220445) (lf 11702196261908) (lf 220445) (lf 220445))))) (node (node (node (node (lf 75399) (lf 216361) (lf 25276006436) (lf 75399)) (node (lf 7821947101064334) (lf 15421668114516) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8809175004832938) (lf 14180391872552) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 114335) (lf 58554528) (lf 114335) (lf 114335))) (node (node (lf 13763258682500) (lf 211285) (lf 8597103459721252) (lf 13763258682500)) (node (lf 10417878186084360) (lf 8738113142679568) (lf 10417878186084360) (lf 10417878186084360)) (node (lf 8036632260609156) (lf 24204830766) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 118439) (lf 15971288404030) (lf 118439) (lf 118439))) (node (node (lf 7258857692533894) (lf 26212317208) (lf 8598479459878960) (lf 7258857692533894)) (node (lf 6589009423) (lf 14039999593500) (lf 6589009423) (lf 6589009423)) (node (lf 11758050531118094) (lf 34124365878) (lf 11758050531118094) (lf 11758050531118094)) (node (lf 64349875) (lf 13081969196040) (lf 64349875) (lf 64349875))) (node (node (lf 14588969297028) (lf 12392634017836) (lf 14588969297028) (lf 14588969297028)) (node (lf 16655125145250) (lf 15414394376222) (lf 16655125145250) (lf 16655125145250)) (node (lf 111193) (lf 8741145926484052) (lf 111193) (lf 111193)) (node (lf 197891) (lf 11703823127566) (lf 197891) (lf 197891)))) (node (node (node (lf 18094597) (lf 199987) (lf 25277579306) (lf 18094597)) (node (lf 20003) (lf 66668158) (lf 20003) (lf 20003)) (node (lf 8740695599) (lf 32808) (lf 8740695599) (lf 8740695599)) (node (lf 58987) (lf 29979920420) (lf 58987) (lf 58987))) (node (node (lf 53302923) (lf 215393) (lf 6697147621204006) (lf 53302923)) (node (lf 25144678027) (lf 7472850127589392) (lf 25144678027) (lf 25144678027)) (node (lf 5911824443228325896) (lf 17478134038574) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 65393353) (lf 12938356202504) (lf 65393353) (lf 65393353))) (node (node (lf 9573450028423176) (lf 14044985595928) (lf 31724722256) (lf 9573450028423176)) (node (lf 25682075279) (lf 45111324) (lf 25682075279) (lf 25682075279)) (node (lf 108115) (lf 48791610) (lf 108115) (lf 108115)) (node (lf 33484556981) (lf 12938357251084) (lf 33484556981) (lf 33484556981))) (node (node (lf 10878118077574) (lf 14044991363118) (lf 10878118077574) (lf 10878118077574)) (node (lf 32932981427) (lf 7260371382986782) (lf 32932981427) (lf 32932981427)) (node (lf 65389273) (lf 14521856968712) (lf 65389273) (lf 65389273)) (node (lf 198925) (lf 15968188813326) (lf 198925) (lf 198925)))) (node (node (node (lf 3936775) (lf 213313) (lf 25550733374) (lf 3936775)) (node (lf 30783396517) (lf 17061789054992) (lf 30783396517) (lf 30783396517)) (node (lf 25684696735) (lf 17484844941352) (lf 25684696735) (lf 25684696735)) (node (lf 8530729332999330) (lf 15971282112550) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 27552717451) (lf 218023) (lf 8600952018882598) (lf 27552717451)) (node (lf 14641547789) (lf 20417892376) (lf 14641547789) (lf 14641547789)) (node (lf 20748875) (lf 14180391873588) (lf 20748875) (lf 20748875)) (node (lf 12814616116631596) (lf 11428943645704) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 12114126772360) (lf 26221245468) (lf 12114126772360) (lf 12114126772360)) (node (lf 6589012497) (lf 24981304348) (lf 6589012497) (lf 6589012497)) (node (lf 29718055573) (lf 14183613110336) (lf 29718055573) (lf 29718055573)) (node (lf 66973427) (lf 6203738284902412) (lf 66973427) (lf 66973427))) (node (node (lf 56967833) (lf 30115938358) (lf 56967833) (lf 56967833)) (node (lf 10911423350197270) (lf 14039999610910) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 113363) (lf 15349981412364) (lf 113363) (lf 113363)) (node (lf 206101) (lf 12941312149524) (lf 206101) (lf 206101)))) (node (node (node (lf 9804456457) (lf 216393) (lf 12941584780324) (lf 9804456457)) (node (lf 5299825684776764422) (lf 14038120550416) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 104131) (lf 25009615916) (lf 104131) (lf 104131)) (node (lf 64346853) (lf 15972895346736) (lf 64346853) (lf 64346853))) (node (node (lf 10615537167) (lf 221567) (lf 6697286402335792) (lf 10615537167)) (node (lf 31856089741) (lf 7472851201331224) (lf 31856089741) (lf 31856089741)) (node (lf 27567950477) (lf 8951423231895604) (lf 27567950477) (lf 27567950477)) (node (lf 130735) (lf 8596275067897864) (lf 130735) (lf 130735))) (node (node (lf 7121154581) (lf 21918941214) (lf 7121154581) (lf 7121154581)) (node (lf 46488209) (lf 53516316) (lf 46488209) (lf 46488209)) (node (lf 6165082517612825622) (lf 30117249096) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 66975475) (lf 8174887770284044) (lf 66975475) (lf 66975475))) (node (node (lf 19528687039508) (lf 99904) (lf 19528687039508) (lf 19528687039508)) (node (lf 11056284949046314) (lf 8951420279105566) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 25475661) (lf 14522665423892) (lf 25475661) (lf 25475661)) (node (lf 217375) (lf 6908251439390740) (lf 217375) (lf 217375)))))) (node (node (node (node (node (lf 5637) (lf 202021) (lf 13494289205268) (lf 5637)) (node (lf 10069194215795726) (lf 52512328) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 25685227163) (lf 45111336) (lf 25685227163) (lf 25685227163)) (node (lf 59095765) (lf 29969391636) (lf 59095765) (lf 59095765))) (node (node (lf 4758337233296296964) (lf 216397) (lf 6204153822991396) (lf 4758337233296296964)) (node (lf 15828877395078) (lf 37769232) (lf 15828877395078) (lf 15828877395078)) (node (lf 5840189336935760900) (lf 7473128763594796) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 60132005) (lf 16246163167282) (lf 60132005) (lf 60132005))) (node (node (lf 27821153931) (lf 21915258896) (lf 13081979681840) (lf 27821153931)) (node (lf 6626779844921484) (lf 27688737816) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 31867640461) (lf 14593515615286) (lf 31867640461) (lf 31867640461)) (node (lf 66965167) (lf 8174200038640648) (lf 66965167) (lf 66965167))) (node (node (lf 11422415381) (lf 15419376713758) (lf 11422415381) (lf 11422415381)) (node (lf 7933290003) (lf 55617564) (lf 7933290003) (lf 7933290003)) (node (lf 111255) (lf 28507678796) (lf 111255) (lf 111255)) (node (lf 17488499299514) (lf 13494287108108) (lf 17488499299514) (lf 17488499299514)))) (node (node (node (lf 99979) (lf 207147) (lf 16789606033444) (lf 99979)) (node (lf 21650813585) (lf 17483252431956) (lf 21650813585) (lf 21650813585)) (node (lf 25416264365) (lf 16804904) (lf 25416264365) (lf 25416264365)) (node (lf 15491736383648) (lf 58540112) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 3938827) (lf 221525) (lf 25275965476) (lf 3938827)) (node (lf 6320051723) (lf 17061789068304) (lf 6320051723) (lf 6320051723)) (node (lf 54366919) (lf 45640750) (lf 54366919) (lf 54366919)) (node (lf 12674634408839240) (lf 16797532743742) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 74257) (lf 13423423281176) (lf 16792831977522) (lf 74257)) (node (lf 8468057615) (lf 17475986537500) (lf 8468057615) (lf 8468057615)) (node (lf 13040393805) (lf 15420836846646) (lf 13040393805) (lf 13040393805)) (node (lf 125557) (lf 16792820967432) (lf 125557) (lf 125557))) (node (node (lf 77335) (lf 14041878660652) (lf 77335) (lf 77335)) (node (lf 7126927893) (lf 11978409532446) (lf 7126927893) (lf 7126927893)) (node (lf 25473609) (lf 33344778336) (lf 25473609) (lf 25473609)) (node (lf 205711) (lf 16789064443918) (lf 205711) (lf 205711)))) (node (node (node (lf 39129733) (lf 214325) (lf 12255731147824) (lf 39129733)) (node (lf 87715) (lf 20438855696) (lf 87715) (lf 87715)) (node (lf 17062723103) (lf 52465704) (lf 17062723103) (lf 17062723103)) (node (lf 120549) (lf 15971281588260) (lf 120549) (lf 120549))) (node (node (lf 6047408653) (lf 197987) (lf 8597241167111206) (lf 6047408653)) (node (lf 8245948290253962) (lf 8741136799678480) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 31325523593) (lf 7895478939196462) (lf 31325523593) (lf 31325523593)) (node (lf 65919723) (lf 5780425768183816) (lf 65919723) (lf 65919723))) (node (node (lf 19499129481) (lf 42807320) (lf 16793889448004) (lf 19499129481)) (node (lf 45962919) (lf 14042147085340) (lf 45962919) (lf 45962919)) (node (lf 108227) (lf 28502960186) (lf 108227) (lf 108227)) (node (lf 17075377121460) (lf 10189294020620) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 19253271211016) (lf 17068649934900) (lf 19253271211016) (lf 19253271211016)) (node (lf 64322229) (lf 21223205918) (lf 64322229) (lf 64322229)) (node (lf 47691) (lf 28369293320) (lf 47691) (lf 47691)) (node (lf 197903) (lf 11428946791444) (lf 197903) (lf 197903)))) (node (node (node (lf 43848327) (lf 222127) (lf 32798490740) (lf 43848327)) (node (lf 15691169481860) (lf 6344063994313744) (lf 15691169481860) (lf 15691169481860)) (node (lf 34141467822) (lf 7893279647489068) (lf 34141467822) (lf 34141467822)) (node (lf 27576869) (lf 14523744937002) (lf 27576869) (lf 27576869))) (node (node (lf 11839114384516) (lf 203659) (lf 8175029235770410) (lf 11839114384516)) (node (lf 25412589221) (lf 12389923711000) (lf 25412589221) (lf 25412589221)) (node (lf 8247326714725514) (lf 14180391878708) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62245581) (lf 21510529032) (lf 62245581) (lf 62245581))) (node (node (lf 13380115) (lf 27431573532) (lf 13380115) (lf 13380115)) (node (lf 8737020433) (lf 27669331996) (lf 8737020433) (lf 8737020433)) (node (lf 8600134121530516) (lf 17070110579776) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 31779433) (lf 8314800625960972) (lf 31779433) (lf 31779433))) (node (node (lf 15481371) (lf 13770116599866) (lf 15481371) (lf 15481371)) (node (lf 92312) (lf 41451550) (lf 92312) (lf 92312)) (node (lf 128735) (lf 14523737596942) (lf 128735) (lf 128735)) (node (lf 218393) (lf 6274245542300692) (lf 218393) (lf 218393))))) (node (node (node (node (lf 4650039322884967428) (lf 197927) (lf 16792824113172) (lf 4650039322884967428)) (node (lf 5155429569463331854) (lf 14595952257100) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 33738290867) (lf 15416541862952) (lf 33738290867) (lf 33738290867)) (node (lf 49759) (lf 28363538470) (lf 49759) (lf 49759))) (node (node (lf 27015844487) (lf 216399) (lf 8315216164049956) (lf 27015844487)) (node (lf 6587436553) (lf 11976533105680) (lf 6587436553) (lf 6587436553)) (node (lf 28641168005) (lf 8951422158153772) (lf 28641168005) (lf 28641168005)) (node (lf 27577927) (lf 28371417156) (lf 27577927) (lf 27577927))) (node (node (lf 27824824975) (lf 13770105589776) (lf 16243075635248) (lf 27824824975)) (node (lf 8316454338906252) (lf 33325903896) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 16247378252940) (lf 17479744648246) (lf 16247378252940) (lf 16247378252940)) (node (lf 121521) (lf 11700585649160) (lf 121521) (lf 121521))) (node (node (lf 24333593235) (lf 26221245480) (lf 24333593235) (lf 24333593235)) (node (lf 5516420680164066322) (lf 66649116) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 114375) (lf 34144844876) (lf 114375) (lf 114375)) (node (lf 66975423) (lf 16792822016012) (lf 66975423) (lf 66975423)))) (node (node (node (lf 68101) (lf 219439) (lf 25276530726) (lf 68101)) (node (lf 21650550928) (lf 58803808) (lf 21650550928) (lf 21650550928)) (node (lf 25416001708) (lf 15418152481832) (lf 25416001708) (lf 25416001708)) (node (lf 54885) (lf 32807665780) (lf 54885) (lf 54885))) (node (node (lf 40704651) (lf 221527) (lf 8175853064191012) (lf 40704651)) (node (lf 5372023466279846922) (lf 13763241607184) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8106588688450694) (lf 25010140206) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 12674634408300584) (lf 6202088480577544) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 6581132809) (lf 13425302336536) (lf 15968469307454) (lf 6581132809)) (node (lf 23802500775) (lf 27400359964) (lf 23802500775) (lf 23802500775)) (node (lf 13040393745) (lf 17483234322486) (lf 13040393745) (lf 13040393745)) (node (lf 6705586425683814452) (lf 13487292057608) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 14433815) (lf 51206188) (lf 14433815) (lf 14433815)) (node (lf 21181182010388) (lf 7893277768440862) (lf 21181182010388) (lf 21181182010388)) (node (lf 23368217) (lf 28362980900) (lf 23368217) (lf 23368217)) (node (lf 209815) (lf 12942115886094) (lf 209815) (lf 209815)))) (node (node (node (lf 43326085) (lf 214327) (lf 23664304176) (lf 43326085)) (node (lf 13569905189) (lf 19341522960) (lf 13569905189) (lf 13569905189)) (node (lf 8471207455) (lf 53516328) (lf 8471207455) (lf 8471207455)) (node (lf 120551) (lf 14522670142502) (lf 120551) (lf 120551))) (node (node (lf 4829408839209325572) (lf 207209) (lf 15968195104806) (lf 4829408839209325572)) (node (lf 14642600491) (lf 20411594776) (lf 14642600491) (lf 14642600491)) (node (lf 15971962424516) (lf 8951422426589230) (lf 15971962424516) (lf 15971962424516)) (node (lf 120523) (lf 12939161511944) (lf 120523) (lf 120523))) (node (node (lf 23794622089) (lf 26213891100) (lf 23794622089) (lf 23794622089)) (node (lf 50159271) (lf 17478134029340) (lf 50159271) (lf 50159271)) (node (lf 15725791765) (lf 34140126266) (lf 15725791765) (lf 15725791765)) (node (lf 33354359) (lf 12116139466764) (lf 33354359) (lf 33354359))) (node (node (lf 42283671) (lf 51150902) (lf 42283671) (lf 42283671)) (node (lf 25414683285) (lf 41446430) (lf 25414683285) (lf 25414683285)) (node (lf 42571) (lf 29966245896) (lf 42571) (lf 42571)) (node (lf 215313) (lf 25274951700) (lf 215313) (lf 215313)))) (node (node (node (lf 52240007) (lf 204101) (lf 31717382224) (lf 52240007)) (node (lf 7394316839) (lf 8736601314180112) (lf 7394316839) (lf 7394316839)) (node (lf 17480431525022) (lf 7893691964352556) (lf 17480431525022) (lf 17480431525022)) (node (lf 30722629) (lf 28364546090) (lf 30722629) (lf 30722629))) (node (node (lf 14041895736452) (lf 201607) (lf 15968196153386) (lf 14041895736452)) (node (lf 31859235499) (lf 25004373016) (lf 31859235499) (lf 31859235499)) (node (lf 10891856397) (lf 7473129837336628) (lf 10891856397) (lf 10891856397)) (node (lf 130795) (lf 6203737748031496) (lf 130795) (lf 130795))) (node (node (lf 47000211) (lf 99868) (lf 47000211) (lf 47000211)) (node (lf 10699422554935312) (lf 32796) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 45639) (lf 58769472) (lf 45639) (lf 45639)) (node (lf 65399529) (lf 12942115361804) (lf 65399529) (lf 65399529))) (node (node (lf 49102491) (lf 51213370) (lf 49102491) (lf 49102491)) (node (lf 127128) (lf 8739764289181726) (lf 127128) (lf 127128)) (node (lf 108187) (lf 28357206030) (lf 108187) (lf 108187)) (node (lf 215325) (lf 8174201649253396) (lf 215325) (lf 215325))))) (node (node (node (node (lf 83589) (lf 207143) (lf 11704364717092) (lf 83589)) (node (lf 25677872791) (lf 17482178690124) (lf 25677872791) (lf 25677872791)) (node (lf 25684694683) (lf 24175994920) (lf 25684694683) (lf 25684694683)) (node (lf 115423) (lf 29976772656) (lf 115423) (lf 115423))) (node (node (lf 27017945737) (lf 203089) (lf 12116660609060) (lf 27017945737)) (node (lf 14105727525) (lf 12388847347728) (lf 14105727525) (lf 14105727525)) (node (lf 8036632798268098) (lf 34136456236) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 61198023) (lf 31730792556) (lf 61198023) (lf 61198023))) (node (node (lf 27824823943) (lf 42803216) (lf 8598067143015472) (lf 27824823943)) (node (lf 8468586027) (lf 21220572188) (lf 8468586027) (lf 8468586027)) (node (lf 6020121941324106766) (lf 28476211254) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 124531) (lf 8174887233413128) (lf 124531) (lf 124531))) (node (node (lf 28635902613) (lf 30115938344) (lf 28635902613) (lf 28635902613)) (node (lf 32662447763) (lf 14039999598622) (lf 32662447763) (lf 32662447763)) (node (lf 102039) (lf 30118821966) (lf 102039) (lf 102039)) (node (lf 33354305) (lf 12939163084814) (lf 33354305) (lf 33354305)))) (node (node (node (lf 18092549) (lf 203057) (lf 16789874468902) (lf 18092549)) (node (lf 15414813339792) (lf 17484863044704) (lf 15414813339792) (lf 15414813339792)) (node (lf 8740697647) (lf 27669332008) (lf 8740697647) (lf 8740697647)) (node (lf 54887) (lf 15348108648484) (lf 54887) (lf 54887))) (node (node (lf 44899979) (lf 207763) (lf 8600951750447140) (lf 44899979)) (node (lf 31587130027) (lf 17061789073424) (lf 31587130027) (lf 31587130027)) (node (lf 14112033289) (lf 15416541872174) (lf 14112033289) (lf 14112033289)) (node (lf 65393381) (lf 5850382196022280) (lf 65393381) (lf 65393381))) (node (node (lf 10876099081) (lf 13765812719640) (lf 15969274613828) (lf 10876099081)) (node (lf 25682075303) (lf 20508) (lf 25682075303) (lf 25682075303)) (node (lf 13040390673) (lf 65073206) (lf 13040390673) (lf 13040390673)) (node (lf 33484564149) (lf 5217064030575628) (lf 33484564149) (lf 33484564149))) (node (node (lf 40185479) (lf 23396646958) (lf 40185479) (lf 40185479)) (node (lf 47539861) (lf 12390726395934) (lf 47539861) (lf 47539861)) (node (lf 65385173) (lf 14519709476872) (lf 65385173) (lf 65385173)) (node (lf 201993) (lf 13081970768910) (lf 201993) (lf 201993)))) (node (node (node (lf 51726981) (lf 219451) (lf 13080633310258) (lf 51726981)) (node (lf 5263726380768838660) (lf 14038120544272) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 17062194735) (lf 17483234322472) (lf 17062194735) (lf 17062194735)) (node (lf 120515) (lf 14525354507302) (lf 120515) (lf 120515))) (node (node (lf 4830535840238408708) (lf 207213) (lf 8175853332626470) (lf 4830535840238408708)) (node (lf 6588484109) (lf 10878095211544) (lf 6588484109) (lf 6588484109)) (node (lf 15971962424456) (lf 33331671086) (lf 15971962424456) (lf 15971962424456)) (node (lf 121453) (lf 8313700577454088) (lf 121453) (lf 121453))) (node (node (lf 23798817421) (lf 42757148) (lf 23798817421) (lf 23798817421)) (node (lf 90673) (lf 30089964572) (lf 90673) (lf 90673)) (node (lf 6128983214008076308) (lf 15420031537216) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 65400563) (lf 15964430192652) (lf 65400563) (lf 65400563))) (node (node (lf 40184457) (lf 28496930870) (lf 40184457) (lf 40184457)) (node (lf 8597930391455892) (lf 25005945886) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 63003) (lf 14522663326732) (lf 63003) (lf 63003)) (node (lf 210195) (lf 16789066016788) (lf 210195) (lf 210195)))) (node (node (node (lf 70153) (lf 211273) (lf 5992772710976548) (lf 70153)) (node (lf 5299825684777029154) (lf 12388846817296) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 36419) (lf 15416273431596) (lf 36419) (lf 36419)) (node (lf 64344805) (lf 28369313840) (lf 64344805) (lf 64344805))) (node (node (lf 6316368399) (lf 215423) (lf 8176266186360874) (lf 6316368399)) (node (lf 31856089765) (lf 14588952215576) (lf 31856089765) (lf 31856089765)) (node (lf 5984022775292528652) (lf 8739904680926260) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 118479) (lf 6907425195051016) (lf 118479) (lf 118479))) (node (node (lf 76309) (lf 21918936094) (lf 76309) (lf 76309)) (node (lf 23802501777) (lf 14183613110300) (lf 23802501777) (lf 23802501777)) (node (lf 61011) (lf 7473132521691208) (lf 61011) (lf 61011)) (node (lf 128635) (lf 12942920671244) (lf 128635) (lf 128635))) (node (node (lf 12489861645) (lf 32803) (lf 12489861645) (lf 12489861645)) (node (lf 7932237339) (lf 8739901728136222) (lf 7932237339) (lf 7932237339)) (node (lf 8811378329097370) (lf 29972572180) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 210207) (lf 6274932737073172) (lf 210207) (lf 210207))))) (node (node (node (node (lf 83591) (lf 197931) (lf 13078754262052) (lf 83591)) (node (lf 7824008820896918) (lf 17070935568468) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8809175004832922) (lf 14592710305832) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 115297) (lf 28369829950) (lf 115297) (lf 115297))) (node (node (lf 13764332424324) (lf 212309) (lf 12943195399204) (lf 13764332424324)) (node (lf 10421727417093156) (lf 24196966416) (lf 10421727417093156) (lf 10421727417093156)) (node (lf 8036632797480068) (lf 12805191789614) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64868007) (lf 15972899016766) (lf 64868007) (lf 64868007))) (node (node (lf 7259957204161670) (lf 11222520970264) (lf 15966568226864) (lf 7259957204161670)) (node (lf 8468585999) (lf 14177439071260) (lf 8468585999) (lf 8468585999)) (node (lf 54367887) (lf 52465718) (lf 54367887) (lf 54367887)) (node (lf 65924851) (lf 13494286059528) (lf 65924851) (lf 65924851))) (node (node (lf 14592728181394) (lf 23128206380) (lf 14592728181394) (lf 14592728181394)) (node (lf 16654319568018) (lf 41439262) (lf 16654319568018) (lf 16654319568018)) (node (lf 25473621) (lf 30120394836) (lf 25473621) (lf 25473621)) (node (lf 199555) (lf 12253578945550) (lf 199555) (lf 199555)))) (node (node (node (lf 9710085) (lf 202035) (lf 13491876431914) (lf 9710085)) (node (lf 22051) (lf 66684542) (lf 22051) (lf 22051)) (node (lf 8740695583) (lf 14045636759592) (lf 8740695583) (lf 8740695583)) (node (lf 54851) (lf 14525353983012) (lf 54851) (lf 54851))) (node (node (lf 7118946179815563) (lf 217441) (lf 12116929044518) (lf 7118946179815563)) (node (lf 6556273527833738) (lf 26881331216) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 5912387943877872648) (lf 7895066622332974) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 17073763371208) (lf 6694807132445704) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 9575649051678728) (lf 14178129583128) (lf 16248984361064) (lf 9575649051678728)) (node (lf 50160303) (lf 23368064028) (lf 50160303) (lf 50160303)) (node (lf 43603) (lf 17479744651322) (lf 43603) (lf 43603)) (node (lf 33484548789) (lf 9776977157132) (lf 33484548789) (lf 33484548789))) (node (node (lf 78361) (lf 15416559452206) (lf 78361) (lf 78361)) (node (lf 32930883237) (lf 7893690085304350) (lf 32930883237) (lf 32930883237)) (node (lf 59093657) (lf 15346490689544) (lf 59093657) (lf 59093657)) (node (lf 199949) (lf 16243066722318) (lf 199949) (lf 199949)))) (node (node (node (lf 10228231) (lf 215361) (lf 26356039748) (lf 10228231)) (node (lf 30781295237) (lf 37763088) (lf 30781295237) (lf 30781295237)) (node (lf 34275686063) (lf 65073192) (lf 34275686063) (lf 34275686063)) (node (lf 117349) (lf 15972892725286) (lf 117349) (lf 117349))) (node (node (lf 23257750149) (lf 199029) (lf 12942928535594) (lf 23257750149)) (node (lf 23801976485) (lf 14588952203288) (lf 23801976485) (lf 23801976485)) (node (lf 54368971) (lf 15417347173428) (lf 54368971) (lf 54368971)) (node (lf 25028547090476) (lf 11703821554696) (lf 25028547090476) (lf 25028547090476))) (node (node (lf 12116140825740) (lf 42762268) (lf 12116140825740) (lf 12116140825740)) (node (lf 8737021481) (lf 48788508) (lf 8737021481) (lf 8737021481)) (node (lf 32941386389) (lf 15420568410176) (lf 32941386389) (lf 32941386389)) (node (lf 66973415) (lf 12941310052364) (lf 66973415) (lf 66973415))) (node (node (lf 56963721) (lf 83510) (lf 56963721) (lf 56963721)) (node (lf 10915272581735462) (lf 14177439088670) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 113355) (lf 14519711049742) (lf 113355) (lf 113355)) (node (lf 211225) (lf 6907426805663764) (lf 211225) (lf 211225)))) (node (node (node (lf 9808650761) (lf 221513) (lf 6696460157996068) (lf 9808650761)) (node (lf 23397745798) (lf 14175560028176) (lf 23397745798) (lf 23397745798)) (node (lf 100933) (lf 45121580) (lf 100933) (lf 100933)) (node (lf 62245573) (lf 28369314866) (lf 62245573) (lf 62245573))) (node (node (lf 4865508142411944966) (lf 13420736819216) (lf 6908392636441648) (lf 4865508142411944966)) (node (lf 25412586125) (lf 7895063669542936) (lf 25412586125) (lf 25412586125)) (node (lf 31863445133) (lf 30112006196) (lf 31863445133) (lf 31863445133)) (node (lf 106159) (lf 6203875186985992) (lf 106159) (lf 106159))) (node (node (lf 11416121877) (lf 13770109259806) (lf 11416121877) (lf 11416121877)) (node (lf 23802239120) (lf 17482160576540) (lf 23802239120) (lf 23802239120)) (node (lf 111315) (lf 8952250549977160) (lf 111315) (lf 111315)) (node (lf 66975467) (lf 8315625259687948) (lf 66975467) (lf 66975467))) (node (node (lf 19528687039500) (lf 14045667956808) (lf 19528687039500) (lf 19528687039500)) (node (lf 11056284949046298) (lf 8741138678726686) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 25475613) (lf 14523739169812) (lf 25475613) (lf 25475613)) (node (lf 218399) (lf 12114513125396) (lf 218399) (lf 218399)))))) (node (node (node (node (node (lf 5639) (lf 204069) (lf 25271771156) (lf 5639)) (node (lf 10069198377858070) (lf 52528712) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 33738816187) (lf 12392873352232) (lf 33738816187) (lf 33738816187)) (node (lf 59095757) (lf 16795911120916) (lf 59095757) (lf 59095757))) (node (node (lf 4758337233298133510) (lf 210255) (lf 12942121653284) (lf 4758337233298133510)) (node (lf 6587436581) (lf 11839091529744) (lf 6587436581) (lf 6587436581)) (node (lf 28642218693) (lf 27425544236) (lf 28642218693) (lf 28642218693)) (node (lf 8601235784829092) (lf 16795918985266) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 21378702983) (lf 26210233360) (lf 13494296545328) (lf 21378702983)) (node (lf 8316454742348964) (lf 28494047256) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 16247378252996) (lf 15418152481846) (lf 16247378252996) (lf 16247378252996)) (node (lf 66952879) (lf 6204150064894984) (lf 66952879) (lf 66952879))) (node (node (lf 4974931403244577796) (lf 42810398) (lf 4974931403244577796) (lf 4974931403244577796)) (node (lf 15449482771) (lf 17483234322460) (lf 15449482771) (lf 15449482771)) (node (lf 108231) (lf 8741144852742220) (lf 108231) (lf 108231)) (node (lf 130687) (lf 25269673996) (lf 130687) (lf 130687)))) (node (node (node (lf 83603) (lf 210223) (lf 11704633152550) (lf 83603)) (node (lf 30241275545) (lf 17072537792608) (lf 30241275545) (lf 30241275545)) (node (lf 25416001708) (lf 26862447656) (lf 25416001708) (lf 25416001708)) (node (lf 30257297568) (lf 31197053032) (lf 30257297568) (lf 30257297568))) (node (node (lf 11278859) (lf 210263) (lf 15968194580516) (lf 11278859)) (node (lf 14376787499) (lf 37776400) (lf 14376787499) (lf 14376787499)) (node (lf 60658375) (lf 17478134033454) (lf 60658375) (lf 60658375)) (node (lf 12674634408839208) (lf 32807643216) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 2285640201) (lf 11979106311192) (lf 15966836662322) (lf 2285640201)) (node (lf 10629947433178150) (lf 23365963804) (lf 10629947433178150) (lf 10629947433178150)) (node (lf 10892384785) (lf 17070110579766) (lf 10892384785) (lf 10892384785)) (node (lf 16271067733) (lf 6909211901459464) (lf 16271067733) (lf 16271067733))) (node (node (lf 8139287) (lf 15416291016748) (lf 8139287) (lf 8139287)) (node (lf 15717393957) (lf 6556271619103774) (lf 15717393957) (lf 15717393957)) (node (lf 31769177) (lf 8953903038656608) (lf 31769177) (lf 31769177)) (node (lf 206083) (lf 12941310576654) (lf 206083) (lf 206083)))) (node (node (node (lf 43324037) (lf 219445) (lf 25279152176) (lf 43324037)) (node (lf 91811) (lf 10877012555792) (lf 91811) (lf 91811)) (node (lf 8471211567) (lf 17481623703592) (lf 8471211567) (lf 8471211567)) (node (lf 124645) (lf 15972892200996) (lf 124645) (lf 124645))) (node (node (lf 10342375949) (lf 207203) (lf 13081977060390) (lf 10342375949)) (node (lf 88621) (lf 30102568976) (lf 88621) (lf 88621)) (node (lf 31329718981) (lf 8739903875619886) (lf 31329718981) (lf 31329718981)) (node (lf 62248651) (lf 5991532002289672) (lf 62248651) (lf 62248651))) (node (node (lf 21647138445) (lf 51195928) (lf 21647138445) (lf 21647138445)) (node (lf 25681548943) (lf 14179586563100) (lf 25681548943) (lf 25681548943)) (node (lf 124627) (lf 8951424037201978) (lf 124627) (lf 124627)) (node (lf 16868812368052) (lf 11291505739788) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 19253271209992) (lf 51210292) (lf 19253271209992) (lf 19253271209992)) (node (lf 47532693) (lf 14589757516830) (lf 47532693) (lf 47532693)) (node (lf 63069) (lf 14525346642952) (lf 63069) (lf 63069)) (node (lf 206095) (lf 11703824700436) (lf 206095) (lf 206095)))) (node (node (node (lf 52236935) (lf 198981) (lf 16793095694398) (lf 52236935)) (node (lf 15692243223684) (lf 10877021469712) (lf 15692243223684) (lf 15692243223684)) (node (lf 34141467806) (lf 23398997036) (lf 34141467806) (lf 34141467806)) (node (lf 30726757) (lf 28369310762) (lf 30726757) (lf 30726757))) (node (node (lf 14038137640068) (lf 214393) (lf 13081978108970) (lf 14038137640068)) (node (lf 23264578189) (lf 24199063576) (lf 23264578189) (lf 23264578189)) (node (lf 105037) (lf 47218740) (lf 105037) (lf 105037)) (node (lf 62245549) (lf 15964429144072) (lf 62245549) (lf 62245549))) (node (node (lf 4938833749578622995) (lf 28496930844) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 8737018385) (lf 28476211228) (lf 8737018385) (lf 8737018385)) (node (lf 8599858840176788) (lf 54041664) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 13237654830239832) (lf 12941578488844) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 15482395) (lf 14044994508858) (lf 15482395) (lf 15482395)) (node (lf 127156) (lf 17475986554910) (lf 127156) (lf 127156)) (node (lf 114331) (lf 28369296398) (lf 114331) (lf 114331)) (node (lf 220441) (lf 12941580586004) (lf 220441) (lf 220441))))) (node (node (node (node (lf 69253) (lf 200999) (lf 13488902670356) (lf 69253)) (node (lf 21650814607) (lf 14595960645708) (lf 21650814607) (lf 21650814607)) (node (lf 25416259227) (lf 17065815596072) (lf 25416259227) (lf 25416259227)) (node (lf 48719) (lf 29974151206) (lf 48719) (lf 48719))) (node (node (lf 27017941639) (lf 218447) (lf 6274934884556836) (lf 27017941639)) (node (lf 14105727527) (lf 7893275889392656) (lf 14105727527) (lf 14105727527)) (node (lf 30791801541) (lf 30109909036) (lf 30791801541) (lf 30791801541)) (node (lf 27577895) (lf 55408720) (lf 27577895) (lf 27577895))) (node (node (lf 23529856651) (lf 14044983498768) (lf 16792831453232) (lf 23529856651)) (node (lf 8316454742345868) (lf 34131213336) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 8318657665534092) (lf 26862452790) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 119473) (lf 12942919622664) (lf 119473) (lf 119473))) (node (node (lf 28628560531) (lf 51150888) (lf 28628560531) (lf 28628560531)) (node (lf 5516420955041973266) (lf 12390725865502) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 126687) (lf 28508203086) (lf 126687) (lf 126687)) (node (lf 66973375) (lf 13075512065036) (lf 66973375) (lf 66973375)))) (node (node (node (lf 3412485) (lf 220463) (lf 13079022697510) (lf 3412485)) (node (lf 15414813339792) (lf 58769475) (lf 15414813339792) (lf 15414813339792)) (node (lf 49637548) (lf 48788520) (lf 49637548) (lf 49637548)) (node (lf 58981) (lf 14522132745252) (lf 58981) (lf 58981))) (node (node (lf 44898955) (lf 210267) (lf 8316590553594916) (lf 44898955)) (node (lf 5372024290913567754) (lf 14038120562704) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 102985) (lf 8949635720180782) (lf 102985) (lf 102985)) (node (lf 65393383) (lf 12938087766024) (lf 65393383) (lf 65393383))) (node (node (lf 10876100105) (lf 20417889816) (lf 16243347216446) (lf 10876100105)) (node (lf 25682075307) (lf 27669319708) (lf 25682075307) (lf 25682075307)) (node (lf 13040392777) (lf 17072526508086) (lf 13040392777) (lf 13040392777)) (node (lf 13096641922902068) (lf 15961199517704) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 14429703) (lf 23396641838) (lf 14429703) (lf 14429703)) (node (lf 21181182003220) (lf 8737702704864286) (lf 21181182003220) (lf 21181182003220)) (node (lf 31765017) (lf 28364553770) (lf 31765017) (lf 31765017)) (node (lf 220075) (lf 12942921195534) (lf 220075) (lf 220075)))) (node (node (node (lf 51714693) (lf 219447) (lf 15966582919216) (lf 51714693)) (node (lf 5262036981152760836) (lf 12801165244432) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 17062196783) (lf 15420836846632) (lf 17062196783) (lf 17062196783)) (node (lf 124647) (lf 15348109172774) (lf 124647) (lf 124647))) (node (node (lf 4830534739116168196) (lf 209257) (lf 16243073013798) (lf 4830534739116168196)) (node (lf 6051088909) (lf 20417886232) (lf 6051088909) (lf 6051088909)) (node (lf 14870436743304) (lf 8741140826210350) (lf 14870436743304) (lf 14870436743304)) (node (lf 120491) (lf 6695219449309192) (lf 120491) (lf 120491))) (node (node (lf 23798817423) (lf 23128201244) (lf 23798817423) (lf 23798817423)) (node (lf 45960847) (lf 47212572) (lf 45960847) (lf 45960847)) (node (lf 6128983214411523140) (lf 14045636759616) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 31780407) (lf 25274947596) (lf 31780407) (lf 31780407))) (node (node (lf 40185481) (lf 26894700598) (lf 40185481) (lf 40185481)) (node (lf 32932981413) (lf 17475986549790) (lf 32932981413) (lf 32932981413)) (node (lf 42523) (lf 15972884860936) (lf 42523) (lf 42523)) (node (lf 216337) (lf 13078214245396) (lf 216337) (lf 216337)))) (node (node (node (lf 43855495) (lf 206149) (lf 32791128144) (lf 43855495)) (node (lf 7394315783) (lf 21244165136) (lf 7394315783) (lf 7394315783)) (node (lf 17071665) (lf 24204306476) (lf 17071665) (lf 17071665)) (node (lf 30722597) (lf 15971283161130) (lf 30722597) (lf 30722597))) (node (node (lf 14041896524420) (lf 213919) (lf 16243074062378) (lf 14041896524420)) (node (lf 31855040141) (lf 13764315349016) (lf 31855040141) (lf 31855040141)) (node (lf 14651005453) (lf 8739767241971764) (lf 14651005453) (lf 14651005453)) (node (lf 120527) (lf 6274106492733448) (lf 120527) (lf 120527))) (node (node (lf 47001235) (lf 34142485532) (lf 47001235) (lf 47001235)) (node (lf 10700453750265872) (lf 34124365852) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 61017) (lf 17484844941376) (lf 61017) (lf 61017)) (node (lf 65399513) (lf 6696731814679564) (lf 65399513) (lf 65399513))) (node (node (lf 49100435) (lf 17480968371258) (lf 49100435) (lf 49100435)) (node (lf 65104024) (lf 27421874206) (lf 65104024) (lf 65104024)) (node (lf 128715) (lf 15971275821070) (lf 128715) (lf 128715)) (node (lf 217373) (lf 8596414117465108) (lf 217373) (lf 217373))))) (node (node (node (node (lf 99973) (lf 208167) (lf 12116681580580) (lf 99973)) (node (lf 25677872783) (lf 54085198) (lf 25677872783) (lf 25677872783)) (node (lf 33738815147) (lf 13768073439272) (lf 33738815147) (lf 33738815147)) (node (lf 114383) (lf 29977296946) (lf 114383) (lf 114383))) (node (node (lf 10464723799172) (lf 206161) (lf 8174890991509540) (lf 10464723799172)) (node (lf 14103628297) (lf 12388849969168) (lf 14103628297) (lf 14103628297)) (node (lf 7473132551373956) (lf 7893692232788014) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61197991) (lf 32804534388) (lf 61197991) (lf 61197991))) (node (node (lf 27829026447) (lf 51191824) (lf 13492660766768) (lf 27829026447)) (node (lf 6589011471) (lf 21223193628) (lf 6589011471) (lf 6589011471)) (node (lf 11758050666648590) (lf 30089969718) (lf 11758050666648590) (lf 11758050666648590)) (node (lf 30729779) (lf 12250341467144) (lf 30729779) (lf 30729779))) (node (node (lf 28635900549) (lf 83496) (lf 28635900549) (lf 28635900549)) (node (lf 32664020627) (lf 14177439076382) (lf 32664020627) (lf 32664020627)) (node (lf 126615) (lf 33340059726) (lf 126615) (lf 126615)) (node (lf 33342017) (lf 11291506264078) (lf 33342017) (lf 33342017)))) (node (node (node (lf 5511685) (lf 207153) (lf 12117486886954) (lf 5511685)) (node (lf 30107054224) (lf 65095288) (lf 30107054224) (lf 30107054224)) (node (lf 8740697631) (lf 28476211240) (lf 8740697631) (lf 8740697631)) (node (lf 58983) (lf 14523743364132) (lf 58983) (lf 58983))) (node (node (lf 53288587) (lf 211297) (lf 12942122177574) (lf 53288587)) (node (lf 25144153739) (lf 37781520) (lf 25144153739) (lf 25144153739)) (node (lf 14114132489) (lf 17065815605294) (lf 14114132489) (lf 14114132489)) (node (lf 61197001) (lf 5991119685426184) (lf 61197001) (lf 61197001))) (node (node (lf 10884489741) (lf 13770107686936) (lf 16244152522820) (lf 10884489741)) (node (lf 23802498703) (lf 34124353564) (lf 23802498703) (lf 23802498703)) (node (lf 11828556983734288) (lf 66649142) (lf 11828556983734288) (lf 11828556983734288)) (node (lf 32947153589) (lf 11014211902476) (lf 32947153589) (lf 32947153589))) (node (node (lf 41758355) (lf 26218102830) (lf 41758355) (lf 41758355)) (node (lf 64318131) (lf 12390729017374) (lf 64318131) (lf 64318131)) (node (lf 56994457) (lf 28361953288) (lf 56994457) (lf 56994457)) (node (lf 206089) (lf 13494287632398) (lf 206089) (lf 206089)))) (node (node (node (lf 6907426824589445) (lf 209815) (lf 15966851354674) (lf 6907426824589445)) (node (lf 5263726381305709572) (lf 14175560022032) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 17062194719) (lf 17072526508072) (lf 17062194719) (lf 17062194719)) (node (lf 124611) (lf 15349988228134) (lf 124611) (lf 124611))) (node (node (lf 4830535840239196676) (lf 209261) (lf 8176265649489958) (lf 4830535840239196676)) (node (lf 14642600485) (lf 7892177451498520) (lf 14642600485) (lf 14642600485)) (node (lf 15971962423432) (lf 34136980526) (lf 15971962423432) (lf 15971962423432)) (node (lf 25028547102796) (lf 8595175556261896) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 23798817417) (lf 51145756) (lf 23798817417) (lf 23798817417)) (node (lf 6589012521) (lf 27676) (lf 6589012521) (lf 6589012521)) (node (lf 32940337813) (lf 17069305270336) (lf 32940337813) (lf 32940337813)) (node (lf 66974455) (lf 16789063919628) (lf 66974455) (lf 66974455))) (node (node (lf 56963733) (lf 28505319478) (lf 56963733) (lf 56963733)) (node (lf 8470160935) (lf 8949633572697118) (lf 8470160935) (lf 8470160935)) (node (lf 6237280849675981850) (lf 28369295372) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 198933) (lf 5851895635134484) (lf 198933) (lf 198933)))) (node (node (node (lf 9808646663) (lf 213321) (lf 6203878945082404) (lf 9808646663)) (node (lf 5299825134215644166) (lf 19341529104) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 101059) (lf 45116460) (lf 101059) (lf 101059)) (node (lf 61196997) (lf 29979926576) (lf 61196997) (lf 61196997))) (node (node (lf 10611335695) (lf 217471) (lf 15965762920490) (lf 10611335695)) (node (lf 25413638797) (lf 17062862815256) (lf 25413638797) (lf 25413638797)) (node (lf 5984586550283113484) (lf 27696077876) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 118447) (lf 11288268785672) (lf 118447) (lf 118447))) (node (node (lf 11415071251) (lf 26213903390) (lf 11415071251) (lf 11415071251)) (node (lf 46489261) (lf 14595931543580) (lf 46489261) (lf 46489261)) (node (lf 36375) (lf 27432884296) (lf 36375) (lf 36375)) (node (lf 33355371) (lf 6697144131543052) (lf 33355371) (lf 33355371))) (node (node (lf 19520230533132) (lf 83520) (lf 19520230533132) (lf 19520230533132)) (node (lf 16524273195) (lf 27690310686) (lf 16524273195) (lf 16524273195)) (node (lf 113245) (lf 14521860114452) (lf 113245) (lf 113245)) (node (lf 213279) (lf 12942922768404) (lf 213279) (lf 213279))))) (node (node (node (node (lf 99975) (lf 199979) (lf 13491071125540) (lf 99975)) (node (lf 7824008820896910) (lf 55658068) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 8809175004828826) (lf 15417347172392) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 12391577405141072) (lf 29980442686) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 13764334260870) (lf 214357) (lf 8175028430464036) (lf 13764334260870)) (node (lf 10421727417093128) (lf 19344157712) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 101959) (lf 23370689582) (lf 101959) (lf 101959)) (node (lf 60657319) (lf 16246166313022) (lf 60657319) (lf 60657319))) (node (node (lf 7259959083474570) (lf 13421544225816) (lf 8600953361059888) (lf 7259959083474570)) (node (lf 8468059687) (lf 14589757504540) (lf 8468059687) (lf 8468059687)) (node (lf 54365839) (lf 17069842143286) (lf 54365839) (lf 54365839)) (node (lf 64874163) (lf 25268625416) (lf 64874163) (lf 64874163))) (node (node (lf 7471476828873860) (lf 26217573420) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8527424074368146) (lf 7470927861274654) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 23374409) (lf 8952252160589908) (lf 23374409) (lf 23374409)) (node (lf 199939) (lf 25274948622) (lf 199939) (lf 199939)))) (node (node (node (lf 18098693) (lf 205107) (lf 22858997802) (lf 18098693)) (node (lf 26147) (lf 10464695169040) (lf 26147) (lf 26147)) (node (lf 17062723127) (lf 14183076237352) (lf 17062723127) (lf 17062723127)) (node (lf 58947) (lf 15349987703844) (lf 58947) (lf 58947))) (node (node (lf 72205) (lf 218465) (lf 8174891259944998) (lf 72205)) (node (lf 8245948290520738) (lf 27418204176) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 5912387943877871624) (lf 26889195566) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 120427) (lf 9776440286216) (lf 120427) (lf 120427))) (node (node (lf 9575653213215756) (lf 14594741413912) (lf 16799277049964) (lf 9575653213215756)) (node (lf 46489231) (lf 12805191785500) (lf 46489231) (lf 46489231)) (node (lf 58963) (lf 26892341306) (lf 58963) (lf 58963)) (node (lf 32943483573) (lf 11015017211916) (lf 32943483573) (lf 32943483573))) (node (node (lf 19244814706696) (lf 45696558) (lf 19244814706696) (lf 19244814706696)) (node (lf 32930883221) (lf 8738115021727774) (lf 32930883221) (lf 32930883221)) (node (lf 65385161) (lf 15346759126024) (lf 65385161) (lf 65385161)) (node (lf 203021) (lf 13075780500494) (lf 203021) (lf 203021)))) (node (node (node (lf 10231303) (lf 217409) (lf 49365072) (lf 10231303)) (node (lf 30783392389) (lf 17474107488272) (lf 30783392389) (lf 30783392389)) (node (lf 34275686047) (lf 66649128) (lf 34275686047) (lf 34275686047)) (node (lf 28627557) (lf 16246160021542) (lf 28627557) (lf 28627557))) (node (node (lf 27552717445) (lf 202101) (lf 8174891796815914) (lf 27552717445)) (node (lf 25413638827) (lf 39866392) (lf 25413638827) (lf 25413638827)) (node (lf 61709003) (lf 47213620) (lf 61709003) (lf 61709003)) (node (lf 25028545517612) (lf 12116138418184) (lf 25028545517612) (lf 25028545517612))) (node (node (lf 12116140825736) (lf 51150876) (lf 12116140825736) (lf 12116140825736)) (node (lf 6589010449) (lf 17479744648220) (lf 6589010449) (lf 6589010449)) (node (lf 32939281045) (lf 53516352) (lf 32939281045) (lf 32939281045)) (node (lf 17488097961190) (lf 6696319497816076) (lf 17488097961190) (lf 17488097961190))) (node (node (lf 7610840062175368) (lf 99894) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 10915272581735446) (lf 14589757521950) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 128733) (lf 14521858541582) (lf 128733) (lf 128733)) (node (lf 213273) (lf 11289879398420) (lf 213273) (lf 213273)))) (node (node (node (lf 9808654857) (lf 211277) (lf 11429465836580) (lf 9808654857)) (node (lf 30915776162) (lf 14587878461456) (lf 30915776162) (lf 30915776162)) (node (lf 11428729413) (lf 7191378906877996) (lf 11428729413) (lf 11428729413)) (node (lf 62245541) (lf 15349991373874) (lf 62245541) (lf 62245541))) (node (node (lf 4866635141830415366) (lf 21915252752) (lf 12255710176304) (lf 4866635141830415366)) (node (lf 31859235493) (lf 26883428376) (lf 31859235493) (lf 31859235493)) (node (lf 31867640517) (lf 33333243956) (lf 31867640517) (lf 31867640517)) (node (lf 66967247) (lf 12941577440264) (lf 66967247) (lf 66967247))) (node (node (lf 11415071237) (lf 14044987168798) (lf 11415071237) (lf 11415071237)) (node (lf 91699) (lf 54041628) (lf 91699) (lf 91699)) (node (lf 114393) (lf 33338486856) (lf 114393) (lf 114393)) (node (lf 66975419) (lf 12943189107724) (lf 66975419) (lf 66975419))) (node (node (lf 9998687764228108) (lf 14183106911304) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 11056284949042202) (lf 30106239006) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 24422989) (lf 28369299476) (lf 24422989) (lf 24422989)) (node (lf 220447) (lf 8597101312237588) (lf 220447) (lf 220447)))))) (node (node (node (node (node (lf 9735) (lf 207141) (lf 15968190386196) (lf 9735)) (node (lf 10069198377858062) (lf 17481641819208) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 25416263339) (lf 23370685480) (lf 25416263339) (lf 25416263339)) (node (lf 58043085) (lf 28363014180) (lf 58043085) (lf 58043085))) (node (node (lf 4758337233298133508) (lf 213327) (lf 6696735035905060) (lf 4758337233298133508)) (node (lf 5513169417) (lf 7189451003418640) (lf 5513169417) (lf 5513169417)) (node (lf 30789702341) (lf 27693980716) (lf 30789702341) (lf 30789702341)) (node (lf 118375) (lf 28369844286) (lf 118375) (lf 118375))) (node (node (lf 27821153927) (lf 13425300239376) (lf 25279111216) (lf 27821153927)) (node (lf 8315629705185420) (lf 8951419473799192) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 15145852569740) (lf 17067426214966) (lf 15145852569740) (lf 15145852569740)) (node (lf 17486214438062) (lf 12942114313224) (lf 17486214438062) (lf 17486214438062))) (node (node (lf 4974933052512019460) (lf 51199006) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 5514450355327091730) (lf 58769436) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 126675) (lf 30118297676) (lf 126675) (lf 126675)) (node (lf 13449173917023294) (lf 15968188289036) (lf 13449173917023294) (lf 13449173917023294)))) (node (node (node (lf 99987) (lf 215343) (lf 12116950016038) (lf 99987)) (node (lf 30241275537) (lf 17072546181216) (lf 30241275537) (lf 30241275537)) (node (lf 49640628) (lf 30089964584) (lf 49640628) (lf 49640628)) (node (lf 30257295520) (lf 31733923948) (lf 30257295520) (lf 30257295520))) (node (node (lf 11279883) (lf 214359) (lf 16243072489508) (lf 11279883)) (node (lf 5370334616419582986) (lf 12801166832656) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 52792967) (lf 12805193364526) (lf 52792967) (lf 52792967)) (node (lf 12673603213496360) (lf 5005819820644360) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 6581132813) (lf 21917363224) (lf 13494568126526) (lf 6581132813)) (node (lf 10629947433178126) (lf 16797724) (lf 10629947433178126) (lf 10629947433178126)) (node (lf 13040393801) (lf 54041654) (lf 13040393801) (lf 13040393801)) (node (lf 16271059509) (lf 13074975194120) (lf 16271059509) (lf 16271059509))) (node (node (lf 6565383) (lf 15419380383788) (lf 6565383) (lf 6565383)) (node (lf 15717393941) (lf 11978412153886) (lf 15717393941) (lf 15717393941)) (node (lf 25473561) (lf 34150087776) (lf 25473561) (lf 25473561)) (node (lf 207763) (lf 12941579013134) (lf 207763) (lf 207763)))) (node (node (node (lf 51712645) (lf 210231) (lf 13080364874800) (lf 51712645)) (node (lf 84517) (lf 19337852944) (lf 84517) (lf 84517)) (node (lf 8471211551) (lf 14595931543592) (lf 8471211551) (lf 8471211551)) (node (lf 117443) (lf 16246159497252) (lf 117443) (lf 117443))) (node (node (lf 10346570253) (lf 199017) (lf 13494293923878) (lf 10346570253)) (node (lf 6588487205) (lf 33323806736) (lf 6588487205) (lf 6588487205)) (node (lf 29178038921) (lf 27694505006) (lf 29178038921) (lf 29178038921)) (node (lf 62248619) (lf 6202638236395528) (lf 62248619) (lf 62248619))) (node (node (lf 23794622093) (lf 17480959458328) (lf 23794622093) (lf 23794622093)) (node (lf 50159275) (lf 17065815596060) (lf 50159275) (lf 50159275)) (node (lf 108179) (lf 30113579066) (lf 108179) (lf 108179)) (node (lf 17075373451444) (lf 11428944694284) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 21649239701) (lf 17480966798388) (lf 21649239701) (lf 21649239701)) (node (lf 64318117) (lf 15414394383390) (lf 64318117) (lf 64318117)) (node (lf 47643) (lf 15349980363784) (lf 47643) (lf 47643)) (node (lf 211217) (lf 12116141563924) (lf 211217) (lf 211217)))) (node (node (node (lf 39657095) (lf 200005) (lf 26348658756) (lf 39657095)) (node (lf 8034429470852228) (lf 7047751441333264) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 17480431525022) (lf 12392608065580) (lf 17480431525022) (lf 17480431525022)) (node (lf 28625477) (lf 15349989276714) (lf 28625477) (lf 28625477))) (node (node (lf 7189451020506244) (lf 215971) (lf 13494294972458) (lf 7189451020506244)) (node (lf 31855040165) (lf 20417899544) (lf 31855040165) (lf 31855040165)) (node (lf 14649955909) (lf 7191379980619828) (lf 14649955909) (lf 14649955909)) (node (lf 62233261) (lf 16789062871048) (lf 62233261) (lf 62233261))) (node (node (lf 39660179) (lf 28505319452) (lf 39660179) (lf 39660179)) (node (lf 5478632320136138768) (lf 30089969692) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 8600133718083732) (lf 17070915889216) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 65400565) (lf 8174200575511564) (lf 65400565) (lf 65400565))) (node (node (lf 41760403) (lf 14594750326842) (lf 41760403) (lf 41760403)) (node (lf 65104024) (lf 7472852006637598) (lf 65104024) (lf 65104024)) (node (lf 108235) (lf 14525348215822) (lf 108235) (lf 108235)) (node (lf 211229) (lf 6907564244618260) (lf 211229) (lf 211229))))) (node (node (node (node (lf 71301) (lf 202023) (lf 15962810130452) (lf 71301)) (node (lf 25677872795) (lf 15420594372684) (lf 25677872795) (lf 25677872795)) (node (lf 33738290859) (lf 45636648) (lf 33738290859) (lf 33738290859)) (node (lf 65119) (lf 28364587050) (lf 65119) (lf 65119))) (node (node (lf 20573393541) (lf 221519) (lf 12942926962724) (lf 20573393541)) (node (lf 14103629321) (lf 8737700825816080) (lf 14103629321) (lf 14103629321)) (node (lf 28642216581) (lf 8952246791880748) (lf 28642216581) (lf 28642216581)) (node (lf 119527) (lf 31193921640) (lf 119527) (lf 119527))) (node (node (lf 27824823947) (lf 15415078076432) (lf 6909217270168624) (lf 27824823947)) (node (lf 89647) (lf 21216902172) (lf 89647) (lf 89647)) (node (lf 16247378249868) (lf 27400372278) (lf 16247378249868) (lf 16247378249868)) (node (lf 62247601) (lf 6697143594672136) (lf 62247601) (lf 62247601))) (node (node (lf 24333593221) (lf 28496930856) (lf 24333593221) (lf 24333593221)) (node (lf 25146254995) (lf 21223198750) (lf 25146254995) (lf 25146254995)) (node (lf 114327) (lf 8951426721556558) (lf 114327) (lf 114327)) (node (lf 17557085600958) (lf 8316587332369420) (lf 17557085600958) (lf 17557085600958)))) (node (node (node (lf 5509637) (lf 198961) (lf 22322126886) (lf 5509637)) (node (lf 30107057304) (lf 58820192) (lf 30107057304) (lf 30107057304)) (node (lf 97855) (lf 26862452776) (lf 97855) (lf 97855)) (node (lf 51779) (lf 15346766466084) (lf 51779) (lf 51779))) (node (node (lf 53287563) (lf 212315) (lf 13491050154020) (lf 53287563)) (node (lf 5372024291182003210) (lf 14175560040464) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 14114132549) (lf 14179586572334) (lf 14114132549) (lf 14114132549)) (node (lf 61198025) (lf 6905775927597064) (lf 61198025) (lf 61198025))) (node (node (lf 10884489743) (lf 21917368344) (lf 16793103034430) (lf 10884489743)) (node (lf 23802500751) (lf 28476198940) (lf 23802500751) (lf 23802500751)) (node (lf 10891858449) (lf 58769462) (lf 10891858449) (lf 10891858449)) (node (lf 13096848483985460) (lf 16236078473224) (lf 13096848483985460) (lf 13096848483985460))) (node (node (lf 40185491) (lf 26218097710) (lf 40185491) (lf 40185491)) (node (lf 49638067) (lf 23395327006) (lf 49638067) (lf 49638067)) (node (lf 59093717) (lf 9639002118152) (lf 59093717) (lf 59093717)) (node (lf 222127) (lf 12113707819022) (lf 222127) (lf 222127)))) (node (node (node (lf 43330181) (lf 210235) (lf 16791216646192) (lf 43330181)) (node (lf 5263726381306497570) (lf 19344144400) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 17062196767) (lf 54041640) (lf 17062196767) (lf 17062196767)) (node (lf 118467) (lf 28369308710) (lf 118467) (lf 118467))) (node (node (lf 4830535838627795972) (lf 199021) (lf 16792828831782) (lf 4830535838627795972)) (node (lf 14641550885) (lf 13764315330584) (lf 14641550885) (lf 14641550885)) (node (lf 15969948371080) (lf 30110433326) (lf 15969948371080) (lf 15969948371080)) (node (lf 65918635) (lf 6906325683415048) (lf 65918635) (lf 65918635))) (node (node (lf 21647137417) (lf 26217568284) (lf 21647137417) (lf 21647137417)) (node (lf 50159247) (lf 24979729436) (lf 50159247) (lf 50159247)) (node (lf 6128138514200037396) (lf 14183076237376) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 31254071) (lf 13490529011724) (lf 31254071) (lf 31254071))) (node (node (lf 21649238665) (lf 27431573558) (lf 21649238665) (lf 21649238665)) (node (lf 32932981397) (lf 12803045880862) (lf 32932981397) (lf 32932981397)) (node (lf 63051) (lf 21511579148) (lf 63051) (lf 63051)) (node (lf 218385) (lf 21513674772) (lf 218385) (lf 218385)))) (node (node (node (lf 52252295) (lf 209221) (lf 16248977021032) (lf 52252295)) (node (lf 13838868007) (lf 11839088906256) (lf 13838868007) (lf 13838868007)) (node (lf 42966744112) (lf 12804923354156) (lf 42966744112) (lf 42966744112)) (node (lf 26511909) (lf 16246161070122) (lf 26511909) (lf 26511909))) (node (node (lf 73231) (lf 210303) (lf 16792829880362) (lf 73231)) (node (lf 25413638821) (lf 14039194304536) (lf 25413638821) (lf 25413638821)) (node (lf 14649952781) (lf 27427641396) (lf 14649952781) (lf 14649952781)) (node (lf 120495) (lf 12941309003784) (lf 120495) (lf 120495))) (node (node (lf 47003283) (lf 26213896222) (lf 47003283) (lf 47003283)) (node (lf 10700453750263824) (lf 14595394670620) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 45591) (lf 65073216) (lf 45591) (lf 45591)) (node (lf 65393369) (lf 8174475453420556) (lf 65393369) (lf 65393369))) (node (node (lf 49100427) (lf 27431573568) (lf 49100427) (lf 49100427)) (node (lf 95803) (lf 7473264323501086) (lf 95803) (lf 95803)) (node (lf 104091) (lf 16246153730062) (lf 104091) (lf 104091)) (node (lf 218397) (lf 12942117458964) (lf 218397) (lf 218397))))) (node (node (node (node (lf 71303) (lf 214313) (lf 12254120535076) (lf 71303)) (node (lf 25677346447) (lf 54101582) (lf 25677346447) (lf 25677346447)) (node (lf 6697975103968410) (lf 14042952394792) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 130783) (lf 55408800) (lf 130783) (lf 130783))) (node (node (lf 7047339141565572) (lf 209233) (lf 8315628480913444) (lf 7047339141565572)) (node (lf 14105727497) (lf 7893688206256144) (lf 14105727497) (lf 14105727497)) (node (lf 8036082504795268) (lf 8738117169211438) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 118471) (lf 15350799829054) (lf 118471) (lf 118471))) (node (node (lf 6132957785691270) (lf 21917349912) (lf 8176266991667248) (lf 6132957785691270)) (node (lf 8468586023) (lf 13765120637980) (lf 8468586023) (lf 8468586023)) (node (lf 11758050666646542) (lf 32822) (lf 11758050666646542) (lf 11758050666646542)) (node (lf 64875251) (lf 8597237140579336) (lf 64875251) (lf 64875251))) (node (node (lf 12389946041476) (lf 99880) (lf 12389946041476) (lf 12389946041476)) (node (lf 12806028870802) (lf 14589757509662) (lf 12806028870802) (lf 12806028870802)) (node (lf 8670640303869078) (lf 34145369166) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 31769153) (lf 11428945218574) (lf 31769153) (lf 31769153)))) (node (node (node (lf 9705989) (lf 197939) (lf 12254925841450) (lf 9705989)) (node (lf 18979) (lf 65111672) (lf 18979) (lf 18979)) (node (lf 17062723131) (lf 30089969704) (lf 17062723131) (lf 17062723131)) (node (lf 52803) (lf 28369307684) (lf 52803) (lf 52803))) (node (node (lf 44906123) (lf 213345) (lf 12942927487014) (lf 44906123)) (node (lf 31590275755) (lf 17474107506704) (lf 31590275755) (lf 31590275755)) (node (lf 5912387943877872708) (lf 45645870) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 33481411273) (lf 6202225919532040) (lf 33481411273) (lf 33481411273))) (node (node (lf 10884489737) (lf 14040690628632) (lf 31187849296) (lf 10884489737)) (node (lf 46489255) (lf 23099627548) (lf 46489255) (lf 46489255)) (node (lf 11828556983210000) (lf 14593515618362) (lf 11828556983210000) (lf 11828556983210000)) (node (lf 33484557013) (lf 6202226456402956) (lf 33484557013) (lf 33484557013))) (node (node (lf 41758343) (lf 13770113454126) (lf 41758343) (lf 41758343)) (node (lf 25414690469) (lf 7190002638284830) (lf 25414690469) (lf 25414690469)) (node (lf 59093705) (lf 29972566024) (lf 59093705) (lf 59093705)) (node (lf 208137) (lf 25270198286) (lf 208137) (lf 208137)))) (node (node (node (lf 69127) (lf 211265) (lf 16791485081650) (lf 69127)) (node (lf 24338844293) (lf 15412515321872) (lf 24338844293) (lf 24338844293)) (node (lf 17062190623) (lf 58769448) (lf 17062190623) (lf 17062190623)) (node (lf 124579) (lf 28363497510) (lf 124579) (lf 124579))) (node (node (lf 23257750155) (lf 205711) (lf 15965226049574) (lf 23257750155)) (node (lf 14642600461) (lf 21246262296) (lf 14642600461) (lf 14642600461)) (node (lf 104011) (lf 14042952395828) (lf 104011) (lf 104011)) (node (lf 25028547102764) (lf 11291504691208) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 11014615144584) (lf 25007256604) (lf 11014615144584) (lf 11014615144584)) (node (lf 8737021485) (lf 34124360732) (lf 8737021485) (lf 8737021485)) (node (lf 32941386437) (lf 52465728) (lf 32941386437) (lf 32941386437)) (node (lf 65400551) (lf 5992632050796556) (lf 65400551) (lf 65400551))) (node (node (lf 42283657) (lf 30107549750) (lf 42283657) (lf 42283657)) (node (lf 7395364375) (lf 13765120655390) (lf 7395364375) (lf 7395364375)) (node (lf 114397) (lf 14525347691532) (lf 114397) (lf 114397)) (node (lf 205077) (lf 6203739358644244) (lf 205077) (lf 205077)))) (node (node (node (lf 5509489161) (lf 214345) (lf 6274247689784356) (lf 5509489161)) (node (lf 5299825683971458054) (lf 19344150544) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 102083) (lf 7894104281216044) (lf 102083) (lf 102083)) (node (lf 61196965) (lf 15349990849584) (lf 61196965) (lf 61196965))) (node (node (lf 10615529999) (lf 219519) (lf 8600952555753514) (lf 10615529999)) (node (lf 31859237549) (lf 39878680) (lf 31859237549) (lf 31859237549)) (node (lf 31863445189) (lf 28501387316) (lf 31863445189) (lf 31863445189)) (node (lf 130767) (lf 8174062599686152) (lf 130767) (lf 130767))) (node (node (lf 11416119827) (lf 13425303909406) (lf 11416119827) (lf 11416119827)) (node (lf 46489233) (lf 15420568410140) (lf 46489233) (lf 46489233)) (node (lf 60951) (lf 28506630216) (lf 60951) (lf 60951)) (node (lf 33355323) (lf 12113439383564) (lf 33355323) (lf 33355323))) (node (node (lf 9998687764228108) (lf 34368) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 11052161375425562) (lf 28495620126) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 25475669) (lf 14522128550932) (lf 25475669) (lf 25475669)) (node (lf 215327) (lf 6697145205284884) (lf 215327) (lf 215327))))) (node (node (node (node (lf 75403) (lf 203051) (lf 22053691428) (lf 75403)) (node (lf 7824008820894862) (lf 55674452) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 8809037429298330) (lf 47212584) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 30257297624) (lf 41985616) (lf 30257297624) (lf 30257297624))) (node (node (lf 13764334260868) (lf 217429) (lf 13081976536100) (lf 13764334260868)) (node (lf 87595) (lf 13763241602064) (lf 87595) (lf 87595)) (node (lf 20746823) (lf 15416541867054) (lf 20746823) (lf 20746823)) (node (lf 119401) (lf 16247776925758) (lf 119401) (lf 119401))) (node (node (lf 7259959083474566) (lf 21917356056) (lf 13081980206130) (lf 7259959083474566)) (node (lf 6319525391) (lf 15414394371100) (lf 6319525391) (lf 6319525391)) (node (lf 15283559959694) (lf 53516342) (lf 15283559959694) (lf 15283559959694)) (node (lf 65922739) (lf 15968187240456) (lf 65922739) (lf 65922739))) (node (node (lf 14592727393412) (lf 14041878648867) (lf 14592727393412) (lf 14592727393412)) (node (lf 16655124874386) (lf 23126890526) (lf 16655124874386) (lf 16655124874386)) (node (lf 31765077) (lf 33341632596) (lf 31765077) (lf 31765077)) (node (lf 201987) (lf 21512101902) (lf 201987) (lf 201987)))) (node (node (node (lf 18106885) (lf 207155) (lf 15965777612842) (lf 18106885)) (node (lf 84643) (lf 10464704606224) (lf 84643) (lf 84643)) (node (lf 8740691487) (lf 14595394670632) (lf 8740691487) (lf 8740691487)) (node (lf 6381115388755739682) (lf 14526159292452) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 3896777227) (lf 220075) (lf 12943195923494) (lf 3896777227)) (node (lf 8245123388097674) (lf 27686640656) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 31325523653) (lf 7895341500241966) (lf 31325523653) (lf 31325523653)) (node (lf 28628523) (lf 8172550771186696) (lf 28628523) (lf 28628523))) (node (node (lf 9575653213215752) (lf 15415080173592) (lf 13494539814974) (lf 9575653213215752)) (node (lf 25681548967) (lf 23370685468) (lf 25681548967) (lf 25681548967)) (node (lf 42515) (lf 27429214266) (lf 42515) (lf 42515)) (node (lf 17075377129684) (lf 12939162560524) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 9857674860046344) (lf 51207214) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 49638053) (lf 24200636446) (lf 49638053) (lf 49638053)) (node (lf 56988313) (lf 14522662278152) (lf 56988313) (lf 56988313)) (node (lf 206093) (lf 16236883779598) (lf 206093) (lf 206093)))) (node (node (node (lf 37556871) (lf 219457) (lf 31187877992) (lf 37556871)) (node (lf 12392634598532) (lf 10877015178256) (lf 12392634598532) (lf 12392634598532)) (node (lf 34275679903) (lf 6345167264046124) (lf 34275679903) (lf 34275679903)) (node (lf 30724709) (lf 16795915839526) (lf 30724709) (lf 30724709))) (node (node (lf 27560059533) (lf 205173) (lf 8315629286219818) (lf 27560059533)) (node (lf 23801976461) (lf 23125317656) (lf 23801976461) (lf 23801976461)) (node (lf 53843595) (lf 25011713076) (lf 53843595) (lf 53843595)) (node (lf 62248653) (lf 12253577372680) (lf 62248653) (lf 62248653))) (node (node (lf 12116140824712) (lf 26886311964) (lf 12116140824712) (lf 12116140824712)) (node (lf 8737021457) (lf 26862452764) (lf 8737021457) (lf 8737021457)) (node (lf 8600134121530564) (lf 14596199980096) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 127609) (lf 6907425731921932) (lf 127609) (lf 127609))) (node (node (lf 8141339) (lf 34142485558) (lf 8141339) (lf 8141339)) (node (lf 10915272581729302) (lf 15414394388510) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 113307) (lf 14522126978062) (lf 113307) (lf 113307)) (node (lf 214297) (lf 8174064210298900) (lf 214297) (lf 214297)))) (node (node (node (lf 4758336132710927364) (lf 212301) (lf 8174203796737060) (lf 4758336132710927364)) (node (lf 15828877395078) (lf 15412515328016) (lf 15828877395078) (lf 15828877395078)) (node (lf 5840188786643076100) (lf 7472853885685804) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64342725) (lf 14526162962482) (lf 64342725) (lf 64342725))) (node (node (lf 21378702987) (lf 26210220048) (lf 8175030041076784) (lf 21378702987)) (node (lf 31855037069) (lf 7473126079240216) (lf 31855037069) (lf 31855037069)) (node (lf 29715958413) (lf 34138553396) (lf 29715958413) (lf 29715958413)) (node (lf 66967215) (lf 6696456399899656) (lf 66967215) (lf 66967215))) (node (node (lf 11422413333) (lf 14594742986782) (lf 11422413333) (lf 11422413333)) (node (lf 7933291059) (lf 17482429013020) (lf 7933291059) (lf 7933291059)) (node (lf 111303) (lf 34143796296) (lf 111303) (lf 111303)) (node (lf 65922747) (lf 12250878338060) (lf 65922747) (lf 65922747))) (node (node (lf 19528687036428) (lf 14595423774792) (lf 19528687036428) (lf 19528687036428)) (node (lf 25685227187) (lf 33327476766) (lf 25685227187) (lf 25685227187)) (node (lf 24422941) (lf 14525349788692) (lf 24422941) (lf 24422941)) (node (lf 198949) (lf 12943191204884) (lf 198949) (lf 198949)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12d9dea11b85528da580b12d9dea40d90167809e2211b8c6613984ea00280ba75e980a1f7a36a608c46e163854d602c4b677a82d6768848a1cc8e32798875260298221a79e4e21898258eace1e79663a72d88b2d8e8ced63a0639f3708cb18e6c0de14063971208e323b3873600c82da1408d3a2cb6393028a2e58e3c3de0f680513ddd1d63dd4f333cc80158e2c3da20d63833ce801527bc09611f89ed8dfc8ea8d6ca0224d630b2388cd62a5890527bc77e133485727e89ee2f944b711f84b6162a30a12d88567888cfa79785ae7589e3a8d5c77e46a44b712d9e398d3d1d241b4fcb0e18f5f3d78fc98c3cbda28558d33ec91c1543d076471903d467c8ea24d4f430378b2d3cdc8e22418e5a35ed0d6171d1ae46f44b71df8f4279884b63df9e56335919e33e9e5e46a9d6228489de63485c67858d7a3cd51ab11f809617d84bd3cdcd7e11d814a2778f35467cf427988f7e7958cd6238847e13084ca17185f617e80560279e1635e9d627979da211d814a35f89de2a58556241903647490c93d0c47e3408f4278e879a17184c1434c0d213f4f7347590613d3cd0211f8f4d3d0cd0211f8f423d3c78e1304f43340885611fa34e3d08612025878e1324f43785a34e7978d7e35e84761e685f63df9d62795814a2778cce3cde3021554d7b7858856788a2f618a8d7a0349d7935ec85611f861e8bd8d3213f44b73dc858a12d9e628d38f4d12dc74211f84b6132809e76880228d5950e1f7874e8c344b73dca37e3dc858a33ea35a78588567978d027988d7a12d8cb632087423df9e56238a35611f807205289de36c919e4688f363d090364348556241861e8bd8a922a584fe76880320cf4f731d08856788847e13084be33e8096797a3823dc4f573d591a98e1d1d2405635711d9e161d0847e8d5a35a33e85ce130635711e9e2a11d9e1611f858a8d584bd8d6e35a3dc550f1d08856788847e543858a13084be33e8096797a38316b9d61543c74211f950e33ea34e130550f3d39e623dca35a7858d7a7978cca1d08f7e795950e8dfdd6217d9e39543c14a277a3021564f7f11f80a634184c93dcde5e1d08856788847e63084c212f9e563208cee00680967969d6228489de54385063dc4d7b79787422159e2211f8d7a35f9e168d698c212f9e56007809615f9d622848692277950d3d3de5e1d0847e34084c2132805602580a60279d627959da23d38d7e8df4f4f7978cce27788e236c91a24698f423d390d23df89060c181a6052a37f8d69e158deced638863773d0901d8dcc3a2771636f23b80d628e8d2e255636b4cf9e158d9cd7e1544d873618d8a2f963631b4a35f40591d2417635b1719e398d5c096758801e2159e2211f85ae78e9e5e8cdc80e8cd635341786d58d3c5fa78e6327052859215348578c988558d2c01a00784fe325857d8d1c14a1578d7e8d0ce167974f473d190798cfc8ea0298d0624b633b23a80a634189318cdcd8e16063332d98ac98cbc30e3eccf4e3ec632b474903541cd01a287d1d641c4a132878bb628463271779e398c8d1a68c7d1663df631b3dea31747190d18c4ce321ce485711f98c2795a312215a30b8c284c1215c09e7688096758805600788e211f8c8632d8cfa34084ba7979e622778a9624190ca3cd90368c59e1611d8d7e05285a215687de2159e398c5c66215f631311fa30a12f58c311f80a634184c54d1d1c64015343334807612a533f2039e393dcd8c2780851a8c298d2346861e4cf93424d180220158096029809e758950e7959da23308f721a49e153dcc14a3dc8f364059036139854e1bf87de8c3c72e78a4f733dc90ca0698306241630b1df9e39630de024d086a6630a2f618c9d7a059a307366857d8c0cdb240d91d2467550f75886a675e82b2093950d8bfcc062d78c41784c47602e863e13a5e0b3e39d774788fe508fcaf23fb91ce453423b08e802e08f5d6b02d8d1a13a46377828636784862a75d463718d862675a5e0b7879d6e1909e098bec166363858543cd1b243c62f77809e221889e1577bc51a1429ded8bccc262dc8c4577ce2f276a874677c62f31d3874a76162cb309a2c9839c47211b84768395bb305685be0715baf262897e2cb4ebb6eb9bb22cb4e372cb8be638d8cb23bd8eb98bbc83e8bacf023bf8cb126ac3d2014499f26a8afe26762e723a8aba33f8935364cd963648be5355d1da44d4d533558c5235462e32ff8a9e0fba2df44ea2db4738fd58b5cfd2476916d8b4c9b22794f5b3d691198b3cb6e309a2c62ed8c3d8b2c9b628f62c72518c2628f62c330197ed8afcc263028c3d8aec9b628262b736685858accfe64788fb547bcff645f91ed8abc3c61fd481b206816e160483325888fe29b90ce475912120bc8322f8882d8aacd7e36b62a70da83ce11045071a685058a8cc220efa2958a7c3d610d629b1bf87b91d5c6fe1d5629721da2930d584098a3c1560578be57afc2d61cd5de711b84a1757dde601b80627575de77af805a779628b02481c9) (ReplayFast.packedGroup 6 0x1b81461288c5e005501f121815a174858138dc48612d9dea169a3b20569d611c4c00a79380de78a87121f88662785471346f866278580de78a8e367988e2a12d9dea1d2800a793861e11b87aa1c4907a46b9022410901e19e9d79407c14e02e98261574e3712d9dea6338e363348cc68ea9e5d139cc5a314846e407907613984961c458cf31998ce8d04e3738d866e7808d1a3869e5938dce3679798cf0029e4e18780de78a84b677a846e198866e19e9e167809d7a63387aa02e903e8dd84f1633c46e1f8859e8d94e3738d91bf19b9e0138dc00a79380de78a8e1e79698ce78e85ee1989e161f8861e12d9dea11b87aa14484e6405901a47491d63ff903a129a346157874675881420539da275e80920b4c28e071400b19d800a12d9dea788850a0b4498b1d087c9215ced61e187c9002c00a0b4c696780400b18780de78a84b677a846e1a39e162159e5e3348d7e167a3da1d087461d29da279882d21bf897e471903e155800600284a28e884e125fc46e401901e128800213842d312d9dea1678cd211b9b926e5a36646f903e47491c63ff901e1288056000807e01b84ea7959d623438d1a23a8cfe2aea2e627f9e5a24c834227c833e3b5898a25f839201282d238d48571a39e1612d9dea215858e19d9e21215de3a8f5880a20187de1a39e1618780de78a84b677a846e8f691be1d1874a4749da27988ffe21598ce12863d78f5a3da8f7c74221363db1a39e1612d9dea8ef869e75e63d71628851127c4b677a846e126849e015807e01d806e3348cda7959da27589e5e7988a028b963d3363815a17685813dccf7240063cf33c8dd1215c4b677a9b926e58855076c16e2f941d3074801e07648573378cd27959e5e02888568b963cb38e8b2d8f1ccfe3a063bf02e863e11ba3c613a8c52319849e8efa3ad8f1c46e405901a47491d63ff903a1278c568eb63c308b80ce2cb63af053863e155637311a8c0a072636b10a88c18bdcc062b162ab059a3ad62fcc6636c582731984f12acc58a21640df2ac84b677aa2f679780de167a369037c4b677aa2aa8ed9e623368ab21f780de122a3c2758806e78e875e20387fe7859e4e60998be1d49da28dc87c58f0c0de8f085ea78e63c312d9dea8f080767689e3a1d988598f0e3c21d0885a78e63c312d9dea8aaa3b67988cda2ac846e12aa36a3ff91d240da2f679784b677a8ab21f7848a11ba3666099e4e1ff9e398efe32a3ff63bb006822d8edc48a1da8e321cd5827190863a6099d7a0349e018bdc0de78e875e8bd50db45990d98ebc65e15f63a38e18ffd8e5cc8a3288dd18aacab212d9dea6e49b9600f80220b7a2aa1629e3a2038816785859a1679d6279781d627dc9f62818be58aae2aa78e635b25289a58aac4b677a82d676880762ac871e00c87de037848a11b9b926e5a2aa20387fe7859e4e60998be1d49e628bd9e5e8d9903e471900612887ca3b58eda796a3968cdc51278062f717b885962fc4b677a846e12a8ffe47490368d9854e797814e17b9d7a19e98bd609c61e18e84f67804ab3609884e78e494f0b580920cb493727f8be51cfc94e01441a705281a5037c48a12d9dea11b9b926e59e2224d850a1499e027968d2a140802e00c80de0368ab21cb873e1d087661da8c8a3288e3a7689e628ec8b2e01d8cda12a8ede4038d76459895a6eb90da795933f2388a962404ab378884b677a89361429e0212285267968d2a14080da03780326e49b968cd8c8a38e87222cb8ede1f48b7e35d4937788848a24d8ab24cf9e168bd8d3214062f71f79b926e5801a00c80de03680d28d69d7a38e8e321c88b2e8bd9e614cfd33e2ac635b12280328cdd8261cd62f712d9dea336846e18a858e053854e40f91c6401849e1d49da20ea832d2acc48a8cda2f600c8ab18cdc48a32698261cc62f724d848a1404ab3609872d24dde221229e0224d861e18ca2f618b9d7a793816636688221614937788848a12d9dea11b9b926e589364748ffe78e875e8cda2aa128805601f807601b9e567689d6223a82d60cb833e0ea83922ac9ebe3228e3e38ea28e2cb8052253892e27c8be6204872d7afc48a7af62ab1d784b677a8cda7988e328aa633712284b677a858a169858e16a9d627859e5e056a3358aac4b677a8cb6331a3a279658cf33c84b677a805601f807601b9e567689d6223a8aba8d6493724d98271d79e39602c146093819524dde02788848a12d9dea24d872e8eb84b677a87de11ba36a46fd03640585521538c6600284e924dd0367809e2212284b677a846e00f802201382d6768807660298261cc8c8a3288e2638c9e623368752129900640291c646b91a246fa3b2633858278e85d67978e5a12d9dea3368a922a59e5624d89ca36c58cf12d9dea11b875240d90167858552155800a052814e1389d6275e98ce78e84b677a807611b875233684a640191c646886028aa9e5d633d8be1a79e4e21898cd8ecc4b677a858a1638582785582712d9dea609a3af163a369609c7de)) (q (ReplayFast.packedGroup 6 0x3d2c0164598f49921c34a0e0648303b83858a4cc2222aa29191fcc22228a291914cb260ee54df300a451450d17e4504fa34318fa13e5e3d23e5510b47891090e2c486537437b0e28ade0de647b229a43d311cc261128c4591dcee28e68fc591cd08e42b646f2e98b8a0fc646b8f490b5919ca562fd8c1626ca45e3e38f9a47891b244291762898ad630e4adb2b78ada1ef646329d8b3e0c18e4e2ff8aa12afca822af645f0628a4a09e470f2a0870d916c6b6915c872237645306283fd913ceae3568ee1912cb2e3b88d72255644730b8eaa3c76443787a172143a1218fec21211a511b2d0a3f9416d0c64165097307909a425917e473911a4798a2a2e78f0d90fc4d61ef643b46c905190dc2f60fc62db79883813efcc020628fbe8b683ed8fbc3c68fb643306283ed90bc9b62f9642b3f383f5909c3062ff8e4e40164232ee8bbe20d641f3098c45906c11e0448051905c3ca1ee87f71fd909342490a347690a1904ca7623e8a99423d1e24234c472dd8c4537fcdfe902640f24f914b478914a2bc640b3ac8eb632c64073098b6e30f50c343190c1900d1ea445d1b244563ff03c83858fec2f60e0629b3a6a2998abc6fe8ab63f730c88ba8a763f32a28be58fbc2f20fc63eb03c837d8f9ccee13063e32d18a6630e62f72a0a2f53fed0c63fe63df3028c418f6d1ce42563d745ca3d34738fbd8f3cee28ecceae3a98cb16d7c18a2d580f224f9b5e0e18af23ed91e245251bb47191b9609d8263f963ab3bd8ef232c639b2a28ef239063332a0a3318ddc21628f4ac72a08c0e2b163472a08ac52afc90a2af4f3b42f8f3a10363432a08abd45ed17e45e63070b5872d8bfc3c60fc62e70fc9e6334e8fb925fc3be0d2897e10250eb8ac838104fc34a43a413b04e801a04f4fc73598fc5797cfe678ad1e2785d0ae2374e0737f8e0632c5e033998e7232c5d7b0bd900729d90056ebcce63a24ff71bf8ff68ab917e4295b971bfa23d6e4cdd6633cde232c5827478916907fc3d207f8431407cb4229d901d608d17a45f90bd537cd8e15f51df47891dd46fcd72388513b25189a543acc2221a83ca102507b44d906f47690e940ed1ce44e50371e18859407caa20e0901744d91da3ee50072a88fd344e91ce3f583f13f1cd5a3758cb13ced17e3fd4d3b4768fd134dcfe647890ad317c3be8a8897f0fc88573f991e23f3481f0d8a29d206cc268bf47132d38c39128c07e128470f303890a2b04703270a2c5154c15a1a1a305138cd3a34d8b2d127ccbe3b18d49004e3b638c804e32c400f1208d3a8e6400b0379e2a12d9dea11b9b926e587127888702002858a16385aa1699e167979d6278e8486363a3d2056881a20789f60039da201d87460b1801212784a63ff91d241b871a38aa3ce798449f6e59b921c49e2212d9dea00285aa797858e7859e3a1628486363881a1699d628f4881e27d8cb637440131c49e2212d9dea00285aa7978526796858a6e59b921639e1678e8486363881a1699d628f4881e27d8ce2374400f02481d5002c7021c49e2218780de78a84b677a846e138800e780800a79685261278ffe474903641b85521c680126088f39154c4e21c49e2212d9dea0029e5a149849e3ff91d240d800e7808702187846e31c85523ce400b0029e39174c56632c44e745f8fc5002c4e21c080de78a84b677a846e2159e623368e2a002878276880760b1897d002c4e21c49e220029e4e23699c9138c0de78a84b677a87421d29e621388ed61f244e312d9dea78e84e209187021c49e220029e4e187846e796852633184e6419905e47191d240190361288056001806e6089d6278585d21b4c15a07144e723686d1138c712788800a79388da139400f1c49e2212d9dea14280de78a800a79387aa1c0861e11b849e3ff91d2405906e138800e1c3497f12a871a1a6e34e3ff44e71c08712788800a793861e0379e2a12d9dea3179d7a139869a78046cf40e91d641886d9139c7aa14286ce41991c6139897d317c712788800a793861e0379e2a12d9dea11b8c5e78087aa14280ba1b3a35e1384f3b1a19e15317c7021c49e2218784b677a8686785814e608903a47590621c49e2218786d91c0c00a79380de78a87e278587021a087123179e2212d9dea75885a675e824e3ce85267968d2a4079e5e334806e78e87de187846e41e86da41991c6401a3de12a507b0029e4e1c488da788502333a9bae35d501f79380de78a87e2785848678e87de36385d6160802e1404f3b1c49e220029e4e0379e2a1f89e161c0868275e8c5e758824e12d9dea01b85a60ac9e3a11b8f3a1288cd279785d65374f3b1c49e220029e4e0379e2a1f89e161c0868275e8c5e758824e12d9dea169861e38dd00247590621b54c5f0029e4e0379e2a1f89e1678e87de17488511c0c00a79380de78a87e278587021a49d791c0c71278884b677a9e0214280de78a800a79387aa78e87e278587de187846e02e84e2366901640691d24758ffe3ce8e3612787024079d62) (ReplayFast.packedGroup 6 0x983c93233d8a15982c442981c21a0888051141c0d214166030a28a3d97fd82630e65fb341919d97dca6230e65f3834a05e144a03d45dd11645d65eb97a8aa197be4aa97acd5645b8c39979caea28965e322383ca95065df2e88405976cb6e93e65d734e83ed967c18a96765d323d89e5973c89e93965cb026892d962c34a07a837e8f4a589971c15207365c32ca843596fc8f60b98ac1961e58625c65bb2d88e6e244a34196dc0be04b65b322ea5af3be8f1d96acf1e217841228aa5a74458ff1407c2fe40765a30238082284659f3008d3a43fa59b0fb8ba2279659702481c58aacdda32c4f033c0a2a9964cdbe282658f0f58441962cfee44491c9961caea0e14a373648a3627165832518a3d95fc9be283657b0d4838595dc93e2896573023892995bc9ba2f9656b2dc8c3d959cafe30f65630da8051957c4320f588c53a3c1760144e873a38c8a3a1655b2dca4f93dcdde63dc86e1955cba228965533319de5953c36a0b8507b41e8971952d14a44c636730082f68d96547301a5232d78c3d3eacf323ea647b0298d061334a2326c8a218f8cbf694f63af028892d75edd7a0676383405a4a98d9c8fa92a91463d791198d2cb728af63270d491198b8e3d24465def33a892575ecf3e3de5d6b35c93432518995473cb6647351e3021808e2b051db0328b2d475c91a8d051d333c8cf63b88b2226551cf3018c3d278c9e2288910a43e51cb306a52120cc8e220c50072ff900525fcc2225f51c72ff9d793cdccd63cd51b329da2e125ecb3a25e51af3a8a479004c48a0044c17305a3e1128ccde128519b11ca3ad462c51677b51871479d6945fc4768c9516711da365458c4868d2515f11b9341103cc22103450712085051c5c47a1c5471b11e871913ac47213a44f311c84f1155c476155454f11d854d156c476156455f11d855d23fc8e223f49032388901241c8e224144ab11b84a9289cc1a2894aa329d8aa12a6ca762a64aa729d8aa5105cc2210544073088405104cc221044f0f3078f0d28ccc1a28c4a2f3068a2d288cc1a2884a2b3068a29129c46e129449b11b84993e7d17e3e74fdf45f8fdd3cfd1c63cf4f674718f65456d1d68e050cf47590cd400d1d6400510746c91053e6d1b23e6503346c90313d4d1ce3d4502f473902d455d1ce47250874739085438d1da43850ff47690fd420d1da420514f478914d0b2d1e20b2509f478909d412d1e241250ab42a919944bd0aa44b50df42a90dd250d166250512b45991293e2d1663e24f6b4598f693ebd1ae3eb4c7f4748c7d3ccd1d23cc4f874748f8531fd18631f51534628c7d2ead1622ea514f4568ba9438d15e2ea4af34548af13e9d1562bc4f534538af1250d0e225042cb3e982c9005cf520054f3f3cf801513bc47213b65430d5840b308840994fcb4e30ecc1630e4ca3208857a32885761cec03e1ce653b1da8e320b687352afcb623038abd94dc36210d6297308a295932cb7e9326307122a305207cc32207630b01ea3098aac4868aa50d312090d1154c48615462fb121a2f98c4c48a8c462b7121a2b5133c47e13344cb11f84c9249c8ea249493323a8931390ca8a39042e32a382e1130c47e13044c711f84c512fc47e12f4503120850115dc48615d4c4b3098c49310cc2631044ff12084fd13ec48213e44f712084f52b3ca822b34ac32a08ac12b2ca822b249c723c89c524ac8ea24a6533055a28924bc8ea24b4a3f30a8a3d255c8ee2554587121858515ec48615e4583121858115fc48615f5deb12d9de91cec48a1ce473712287351cbc48a1cb4733122873110fcc3210f443330c84318a7cc328a7443730c843510ecc3210e4f1f30b8f1d8e6ceb28e6652f2dba2bd8a9cc328a9652b0d783b925eca5e25e444330c8441949c94a2cb65231018ba2289433b00c8339947c3521c4cb4e30583868f58711946c9b628565172dea51335c8ee1943c08204a650b0d487bd941cc06901650330a89462cb64ff147a0f107fcc3207f49872618b2d90aca4a7c24fe73f991e290a63df309a3dd313cc262de8c4d44dd1364768fba0de64fb3098c4d41bc93e8b4897241b90fd93dc3628fd64f38b9837993bcc26112881d93ac7821f164e7308834a10264e32ff82f68bf63e711fa3e543bd1ce43b4a9f29d82f68bfa2de2a764df237a46a0e164db2d58385935cd3691650c792688dd3cec6b63068f393f8d0c63f864d303e8bfe0bda4cf0de9e628bf5e173f991e21b29e1578acfe61ad9e29932c36211181260ee64c714587bd3cec1f23ce50774719075930e3ee0bca4bf3f5a3d20de64bb3bb88928ab49ab111836230c86ee08482ba10c811204783ce26a64b7309844e312637730c89468dd64b3135a04d25ecd4203d88fa25e64af44290e506ec1ba01464ab29d8a9d929c18a0fd64a30d282f22ff8e4e4074c3f3098c3d927c2f6407649b34e90b13cecf3a237505346c905219464974428f8d90ccc0290c50070c19005924c3060fc648f1d383f1922cfee8f687bd))) (q (q (ReplayFast.packedGroup 6 0x7195b7b6de850a1459b756dedb7a1489c5da2cd95e07a95155d8cc2e30c976265688865d2576330b8c3221a886e5d8686730b8c3261e9762a199949a2bdc7273a850a72868ab03184fda29c4fa13d8d2a0319b99a28c0c613d689f34a84fd72de89ea289c5e1499cb5a28c51a1429c89a27dc6673c851272651ef47b8f0da25cc32a25a89b221887a21b9781a25cc2e30ca896685886a5e6689730b8c3221888765ea68933098c32118688f158883da22d6623ca9669a21c8aa224979da20c88e69d687f30b8c32220887e21997a913bc0b613b687b30b8c263c9a8773cb9b4da1cc96a3534abb2aea6e1a1bcc2e30c88d1a1ac8825e759732259971a19c88e65666ef22388625f2587b30b8c329bb5877620987a2919875a18cc2a30b8d9a3478e0da17c1668ad68573098c320eb845da14e852a15a85b30998ada15cf2a61c685330b98b99a3cb369a3684f61b986629198613d9cf66419684b13aa847353a84342a902953cca4653c683f3098c32117683b34c90d11edc06e12647b31ed8aee1ec68372de8b8204d683301c88fe8c68199a0bc06e779635f02ea35da0ac69215f635f34698bf18c86d68d784e9314cc5262f68274378f6da08c14a1888555505d41a5058051a07cb2a3c78d321a584fda06ce321cd681702082869e3491b30389b6371891a28268132648cea023893199aca4a99a601f1629ff6802a01e17e86027ee9e8601b8526954680f3388cf23b858272b58aea30e9826102680b3a68d423b2411f2da811e0c883b9a01dee684785b2885680315e858605686199ffc08e33a899224b67fb172809607560eb173a7a1775c66215f5dd37758526146852e7745dd7775852a1449df5775e0ea77567f7056a3bb8ee81c99fccd9a9a967ef8529f0e169a211818ddca818850e81060ab80ba052144a0a99fae1461669f099eee7ea9ee9ed61679eb59eec5a29ee67eb7c4a14e166a1d99f9c5a289c67e300680320cc441b144851a8474163106816208b67df896a1ca1689f019f6c39e04a67d7022a7d333e84c59f3c2461b865eb2cda5e99f2cfa246067c71a184f99b1cb369b167c306282819efcd0213067bb16ca1099edc09612f65978a3a5959eccfba34e83e99ebe2d60fd67ab36685797e8c59e7e860eb147a0e98fbc3522d3a3ed9e9c03e0cf67a333e84c19e7c0920cf679b30081920fe43ff34c85050fac3ea2e383fd3c0c3d620d882e3c084399e5ca2a2e1cb8630e4b972e58f519e4c09a9e3c152072678b05681c99e1d1963534acf0278acd9e0c09e0298ac19dfcb9628965d79758fe99dece3233c8e819ddc73238f8e3a3c767732ee8bbe20e676f00681c91c3cb621c34d8b36289c59dacd9a15f6767024809a2b067634458af19d7c15208d4dff37f8f1d962ca66962675b353a75742a90119d4cbda282674f0f584399d2c9520838a3d9d1d76e2919771380ce0223f654f0f3a54d005c182005508b393a4620c190899d0cd4e040a73f3da91958fbc2f22fda2db8b6a3ed9cec082072673726c8a299ccc18a23e9e81958c56220b629b0dba56143ac2f62d083be43a47f71bf888e1fda2999cbc3520d296259cac21210f62fb186a2fa181672743b896f3b1896d9c8cc0a312671f2db89a59c6d0f22bc649f2ff835292767170efa4e59c4cb5a03ca5798a6c3568a6670f2718be59aac1f29aa84159c2c1f27d6629b223a29943ac35643aa541349c93e3494f7b4d18f799c1cbba3c7508b42287559bee6fa9c2a70686d670b16385a67b567071669ee59bee11e9bea1099c0c58e16aa1d99bfc59e88566fb1649eb50cec01a0ce66f7027a6f334084cd9bbe6ee9bc88ae22697819bcd74622799359bbe6ea22488aa5d266eb228888a22997a99b9c34a43aa4e59b8c0a2467658b03c8711349c0f29624d233498d222cb66df2fb8aa157dcb362d08b3a57d48d730c8c2e23543830d483819b6c8fa92a66d739395359b4c14e18a854d176c5da0e266cf1588839450c56e32c508b4509089424c3521bf88923a8a4ba42487b99a6e69a26566cb0bc83819b0c34a9b0a5cd9b1d8269a3434303b83790cdc3420088335933c0fa93366c38b88fed9afcb7a9aecd7226566b78c9a2b29964017062817e23f90de00566b305980519abcd9a1a1857d9aae5a628b66a7056857d9a8d08e3ed669f031a50d9a6c08e4676697039899d9a4c0f609f668f2fb8c399a2c8fa8986687347a3a99a0c8a2079841199fccf299ecd8232c667703b8711454d15243688fd99ccefa20d666f8c688fd977c1ea9778a2999ac1ea09d666707a8405973c3ca973666303ba51d380d0de4044dfb3808dfa32c665f2dda2bd992cf1e217a64a28b665b0efa291995c3be10266532558b2d993c1ea95d664b4478ffa10366473f39d76442a5e79798405990d0e625b663f75d840d98ecc9a3a0663733f892598cc152071662f0ef83f198ac9b245366273a98e41988cb022ca83b9987c09a24a661b2f78a15985c93e28866130838051) (ReplayFast.packedGroup 6 0x89764532bfa4515e6c86a5e652eb269899a33a919d4b3c0be02081314b2ca762fe90e1043d2ca4b38051042d2aa4a98051000c10a000810d4b9d2e64ba8051a1ed30a4c38051a1bc36604683b9a19c8b29d3629f22ca29d310ceb21cd443b10f843a2c18bbe310686321b88625ab68233108afe2c18a3e2f784319b6cbfa9b6579b218886e5e6635f146a35d1fdc3ca1fd64a7300a4a59b2c3529b2416b2ed8169474cce247467db21ea8859bfc592a086683021a7d997acbee97a662f163a6fd95ec3569a04a7f2d6a579250cbf698b42cb29f82c9239c8e62505e2730b9e259f1cd329f1681f036a81d775cd9a77567fb056a7f9128c08a12f446f11b84a197bcb362fba5ed8dfcb5e8df66f71e8a6f5a16c7228e668573ac9b918e9ca828e94a372f9816b05a8a35278c9b227868530f5843183fd3f23cb946d789ca8623b8b823aa8b2d781cb5e301a341774c8ea32a8c8e2da8ac28d083263a04f073c18be550dcb3a2d49435462ddd2789918a83f852278167eb9faa1d1a0fc48e9ee668b2098be57a0e80218254130629e814fed4122918a5a4fe54135048a4e4fd617b23a88ee0498b7e266612b290a689789ddd2789a12a143a1799afc8ea23ba6bda0acbee9eba68d9f4c3c647166eb2d98ac19b1e6c6102669f0c18bfe3175f937e4874a7e06593509940e23e9445939c2062708a3d8dfcc062b05d13211856212c86051fcc8b696b47ef1fc8ba61fb51c72d091c573ac166366a829719c09a33da37d717ca5e6a95c3337a9ce96e0c01a007824163ed37a4df8cb162fc57615e801e74445db05685d961ec48a121883d461ce4232c4bcb02e98bd2bec472461467f717867e2be98fa16e8bca0a882a670c4bcb717867e2be987a63e85ba2f08bae1bd8bcaa2481d2706a87e704808214481c6712802e38781322648a092f2cbca2f1877e1d89b8170cdc1a6dba87e1479d2e7125c031a687196e0c836196883d19fdc5e63e8afa16e987a6e086f60a882a619f9c126db852a73b9c496e0cbca2f18666195883a1d788416dec2a29a75b7703181292bedc5ea2e87c2a2fa8ba1f08afa19fa83e7009c652c6db766e0467f61e98fa16e8bca2f1877e0258762131883620f8c86056867e15f4afb63e8afa02080966de9c5d2bed8fa16ea8ba717a4e674b9b7a3b587c263e85ba2f18b1a2eb8afa3598d72356813a0a79c321e0875e8d18e4224c8bc22eb813600b803600e81d69648cb1939cb1a2be8ee21e39cb5751e756352587b30c8c2e232987974fc0969f45d1332184c561edd1261e5d2f33b9d2302584c5744c5ba2145cfb03182ad61ed87a7445cf30a6867208e5cef34a84f972ace2a1c658fb63e8c2630c845e1f0a8b9722d91a3ca9925717cc2ea168f2a62e5c4f0f2a4e570eccee6e6c08a13158fb6e89b9a2c68afa70e9c321df878670485b271398faa2e5c3b70c874230b8c321df87821d787867049be670a9c5601b8cda12a82c638a8ffe8d387161c687de2189c5d6e6dba21d08c2e30c9c262369c3270e877e1e0875e1e19c126f99c2a715806e1698cda12a82c638a8ffe8d3871a1f788c963ece1e3b845c727798f916ec5c61ba85b96dddb766e685227225b771499b7571ccd321405c03704850a1499c1a2c79c4916edc0216e9c31717c8ca70e5c0371c9c0230b8c3271788ca73b5c5f71c9c02171a8522f18b1a30b8c3272a8482a0f83ae2329c5e6e38d2a148850271e803a12c87621e38e4273acdde32c5ccf0e8845d72adc727008c2e30c88caa149caa145a8566e35c676db85227045b837199b8214a9cf171ccbca2f185ba171856220f8762182a85273a8e12748852671c5ca334a8501700c5ba1718bca2f1885e9b3987916ec84661e85b968cd7ba23e97ad61ecc2e30ca89661ea886a2097c961ee89630b8c325e19a323aec89e68045bb16e884630c8c2e23245bb16e877e71e45bb171861ea14858a1d087821e19c02751807633684aa3ffa32a16e9cee149850a1489d3672a9b8e2c7cd2a2c5c0c614045bb1628b162c68b1e2be85ba17a85ee7338eba74f814a5d8cd7e15545c730c8c2e7288846233a85216287421df87821d787865d8a86671e9d467009cfa336807638a84aa40285c665ba87a394576330c8c2e2339d2e9ba987a5d89a3174bdc7a7519c0273e8cda01d8e2a0b184aa3ffa34e1c584d67269ca9728dc9a74ba8b6a148c2e30c88d27289caa146862274da8627335ca318b9ca174be8a6a2da852a2b8bca2f18bae2be87621e3878a8d1a86e20da86672a9d4670085161469b8e74da81274b8a9666468af30b8c3213e84f634a80c61d888d22f28bc620da86671768a7a2d86a6a14a8ae13e84f634a80c6a299c8a6ddc52e6dd68a71498522a2968c301b84a9a2de8b673a68bfa0f9c25a2ecc2e309a8baa1e9b523ca9b45a2ecc2e3099ae26b58f226b768b71bca89270c687f7069c121439b6d726cd3213e5c5f6e3852e74d5763a1f976169dc8ae69d5b7b6de9c9a6e0850e)) (q (ReplayFast.packedGroup 6 0x38c8731aa6c36207f84320ae83ce90669031e8a901a1cccba346a871aa5c3ae04a6a3791883064518fe20fa6807a01aa35aa4c0f6aa3ca5e12d5c47113a5d9710dc427118be5194c4d61946a8b00b84fd3a0ce8a9ba8e81aa1c78ea316a831df84bda9fc526a0b6a7b02e863213a6807a9ea8061699f11a9ec5b216a9ee5a8de14ea8da805a9dc4e29946a733a887bd367cd9e15e4fab0bc897d0c2cfaa0c26a6f26c8a4a07b8a2a925e4969176a672a0aa65a9ae5028e9aa672a28e89a08c44a0d8a55ea99643f3a6a43d900c216a08844e2ed8bbe28f8b2610c44172e684152bbc4121038aea2bb8ba22e98a329008f0da26d16aa266a670d8844a10f663b3b58ce698e8d75a98c05a32e89de0eac96623f433b208a2b5033c0ce0358b2e0ea833a2d987cda97c30679f4da3368857d35bc2f625f4d6335b8d628ea6a076b48f2a6d0689b104840e2b7aa05977d10a75da5dd9a4c6ca9a467973fca7964458ad628b51d739b8b66475579ba269799a08c44ea08680b2d4a80905acbde05a51d32de91d19b7cb369b76a132cdaa119b6cb3a9b652cf0a192cda1bcb7ea1b68fb368a8f9912e44e91263672d0a36541bca4241b483301988312e1cb4629981ea2e147771ddaa5b38c8e89662c1ea0799989a95c87621f9941a94c8762219a551a2c83620f868a23450534148ff12e1c93e2e16a4f295a5552e3c1f22e36a4b6ab8f2a6bf6a476b78f2a6d46a433718e21a8fc70e6be51cb29581ea2d18c1624f916a2e1910a4726a3b184a8ea1816a3716b9eb553ed4fa03c987da8cccf23a25f5f15886e61845e7779d82627d751b72a38a8a1cd4e5346d8e51a87c1f2a87457315c8175a8bcfb60e16a2b2d98ac5a89cd72267651f03ea51d955d10a75d81ea104840e2baa555a88c34a1046953079a951a86cd6aa8668d3025a8d1a87c87e1045a032259a01a86cd5e32c6a173738a15435cfae4356a132fb8a99a83c6c61b29805246ca8230a89b6379891990bcc2a90b491f2478ac1a82cc2a26d8de68ae8dc636fa3f1a53c1f255f65df07aa5de2ba8a2d2e1cff275d911645a8b862894d4330a8de68fc497735089752e3cf1e217a7961038b8e2e88c3a45d8a2997dcbf297d491b246a94d8fcccb28baa3f1a81cb8e30e65e726c81ea97967973fc9d76445916a9e56a0335a8995a7fe68e2958dee6b269fb0a98e21796de5a858850e86b69f722883be95069f38e69b91a7bc2f62a86857a158f1da7accf646769e7167a071a78c09e0cf593721d9935a77cafe28f43db02784bd0c5c3160f669972df8322a65689b221a899a76c3be0bca6e5a75cdcea74c6f2186695b05ea95925cc93e290897194ae52a01469cfa169b9190fc356228a43da72ccf633ca34191fc356228a47e135a489a71de6292169c32eea9bf3c78df223065d326ca5d1a6ec0be01469b70d2835657469b306288fa46c69af5c196e223e96f1a20d58255d88fa55e43db0f6a881983e60e28369ab021833146dcc7e46d69a730081920fd693b66381ea5486323a4e840d36cc19e8c88db1a68c6be09f6973211a97164dc87e64d4c5b1c68c5a12a632f0b1805e8cb907da67c1860fd567721f887659d699b034822d958c8469584ae323e8ae298567679d981c9a65c916478a7669e080a9985ca429856993242899da63cf7e183698b21f8876651663f98f90ada61e97a28b63c72b0a3c68d1693f23da93d991c1ea26ca6460fd6983158860da5fcfe2447697b3d690bda59cb3e393a965a5dc8f62676973158a771a59c3be4014ebb22a8eb92b8cae2a59696f23ea965a5acfa2451694726ca945a59cb3e2fe8a99a1fe87e014598737b8df266168d3172a8d1a58ccf6249695f135999da56c6f256d695736889c58b4ca4a8b469531af8279a53e2ea2f9694b89889de7c269472928a25993ca5e26ca64d8bdcb5e8bd69432db8946266473f23b873da4fc2e68df669b2518b6e9a6a8a5a4ede0a09e69378339dee83469334388fe9a4bc88621d9a61a4ad8161ab9805a49c6b662b692323488392b8d11644f4a2326c910a4538ae2288691f03e8385a46c096a31663b320a639a45cc8e32a8e81a44c4e21404f0732a8ca623c8f05073c01a073690f02f822d56dc1260af548356d80f6520690b03b9db997ec0a697e4f973e5827da41c78aa40c09e13268d7027a8d5a3fc4f613e80da13868fb05c8585a3dcd8e16068f311f848618168ef0b587661cd68eb33e84c9a39c0be04a68e334085e274868df33f809a46768db07ba735a35ccfa13368d305681cd984c20698468cf3df899da32ca4a96a68c734084c99e1dd7695e63a730a89468e948e7239a785a2fda3603c95499b8ccf69b868bb079840d1fec5421fe689b21d886a685579ba26979a5ea68b74baa8af006801e08b68a72db9139969e5a628968976728e4e6b46243896a1da1f8a241a21c8ee2a18b2d06bc1ae06d805194acb6a0c6a529a20c71ea1fc35e0b8625f882a21a2a59fe9893e0028938a96) (ReplayFast.packedGroup 6 0x1295f33020a06a0a8858a7cc81c5a12c0c20e681297ccc95a81a82a216286f60549f32386a0de187866e812851234680baa126c2f04b802e0716c27020ac2389181c5838e28e07147d31628da6a7985aa16787d2b089fa240da0e21d4aada3ffa34eb09875e81b9caab0ac7de2146c273698ab2a795cab0b19ca9b08c58a369ac22a7947d31f4ac231e088591f4c52a14387d281f42d305482d1b07c58a9ef6c03b009e99838e082167a0e17e8dfa27e260df81f859e83769e7a79a0c1b06cd1aad76c1732f8ec63516c132c88ee1b03cee2b02cea61cd56eb2a5ac0a5ba55ff2778a9657f6c0b0639581b01ec0655e819252d6c07061818e5bc6c0383085a281c6bff37c86f5afeebfa7a4858e7a26bfb16985928096bf716281d1afcd3428e98dda244a3b1afbc3268bd6beb91a88ddaddc86a0f2ab75af2ebca9b64acf0298acdaf9c46a11883629636be321d90e925fcbfe0bd886a25f6bdf03c8a5209d629b8a68b2daf6c86a797a5e1af5c93e2948a2d91dceaa91d67cb9f2a69193bc8b293b6bd31ab88ddaf3c2f692a6bcb44cabc7442a615af0ceaa96b6bbf0d2a365aeec3d62f969ef2ffa9ed92fe4be0fa666b062a9963e3a669aedce76a8a6bb322ca58daebc08204babab00b81c9ae9cbfe0bd83edae8ca5295d6b9f300818a8b46b9b3aaa5b1ae5dd769956b930f583621118435ae3c362111a851ae2c45239765e7292a5e5ae1c1e622b840dae0c3069b76b7f43183f5782e8ba782a951991c3be0628a4a9916b7ba658fcda2ec87ea2e6b770bfa6e5365cd962716867084a8653e7cf9e42f6b7333a8ee18b8e2e23f56b6f2de89a5a40cd02a4067073aaa7068bc43ab33083a9adac3d63be88ba20e519b8e1a32a7848c664666b67875a19618f9f71ad8eb6283e851e7966b63123852a7966b5f13aa842352649726ca4962895d5f0199d5d2e5cff24458fee308893e07c8b9628c6b5b46d9ebe38f8be5ad5c6ba1946b539be860663d6b4f0bd80fa44d6b4b2178df296b91d9055c1560726b4700d804208d5783122848621057470d88431476d93647697822199745476c86221c974903fd0de3db80fd0d9c366476593721a9935ad0eb4280a6107168a105ad0e06a1669e959b5d58e9b59581a25e8966b7593b653974e2239939acfc3622306b3b214a089acdcbea30f6b3334f8ee1acbc8da82c6afb9858b462fcaaf99c0c2a60a3843198beb2e9c0a62e86d6b2f847a14e165a109acacb420ef83069b968cf35ca8ce462411304481260e6a651924cbfe9246b2728e8239ac8c44693d6b1f2e08eaa0d88c32112a41e2ec8bbe2cba36e10c6b1b1128e5dac5cbf63175cf310a9cf1ac4c3b20e58b2dac2c3a6ac26b0f17784a1ac2c0860a5a8e5ac1ccd216ca82d3e9c362112a8513d7c93e2d68fa63d7a3fdac0c0860cf6aff135a1899aac93e9aa6afb45d8c39105cc22444911e3d48ffa105479718487961834d3721c88de34d8411abdd08e1ec62db0bca2d98fecb723aa8ee1700de5e95055f33718cb155cc4368fe8441454c8e245454fb3158c7270084a935eccd635e548352094fa03e80ee55c548352095f1a1bccea24c609f274896223f60931d7a055397cb7693e4d7b2a5933e35e8e5d821ca964cf8d7a3955f8f2c18cb5708c7461d3a045316d03e4d1907631647d338687d1408c5de1df84c11f4eaf681387d24088d2a33b8d76140a86e1f550d73738a11408cd2a7099c2240847d38138d2a7099c22abd87d2408cede32dc00e14080da2cb47d37e3a02a01da04e34a9c26708aaf614087d21f580da1d08376a1b902235d8cb633990d68219c5f1d7a089435c6fa71747d37e3807634a9c2670885021f480320368376a1b902235da0923228cb63398736827a0861d490d5abdcb022ca8ed2abd8b1e0ee87d5457c7524574dab25889d223f90da4698da9abdce1a8136af307b84d67cb6ad783f945d264c992ab56aef669999e3cb996d957e55e2346aeb33390d5717e092827a0864359f8d558dc5e5586ae7071815610c624700b801e04c6137822850a8155fff7ff9fb2854874e84d5fff8919ffe1d2a015891c7521d1a245ab8c02e0078129241c07a2416143850807601fa005850dfb201ea14138bce2e38e87a50c3c2c60c36adf38a8715ab6ccda1d4807612967939e4a816266441307c83561046ad733a8d75ab4c45290763ff2d5a3fdab3cb7e1cf80520468999ab2c216aa66ac702fa75d44dd1369b669974429d760efa5e5969c1f221f840e609a5a595fc366111820a10c58d30498b7e303890a1c3a996266831a1cf81b295f50d70b18a9638a830e6348e59241c30e43589051dec77a7af6ac300c803e08d6a3b007aa398c1c72e8c182da0ee6abf26ca931a8ec166a8e6abb3009b0d2c6e8fe13e8d2a2c6692b0598585631e92a1ad86c26316ab722e83d696b8b2a73a8441a09ccc22598002a0988fdaace8ea18484bd4e1de264e16aaf022aaab33b84c9aa9c16615d6aa32a38a820cf6a9f)))) (q (q (q (ReplayFast.packedGroup 6 0x433c3ae0e68366313a651212cb2e8db8441104cd461048b8256f98061048d460a08b662de88493e5c8fa41b484b64698ea64099122fba51e2938dee643441372698ca0a098063e5885e21288ba63d86b637b98ea5cf990e13581f24148411212cf9635182823aa8c2e60198f623086b64d298ea63c84d637b8de24d487c621290ce636535337b990e3788dd64d493563aa9e023b88d723869902293a1754d2d80663d86b623098e6135934e4d28eaa3758dee3789512780a4763b8875e386a16d544d8ee6398c2e1f1884a63590cf727a16e1bfabfe85f8446044a3053e5c28235198f63aa8f1e3bcabc24d593523f19b923b88e729dd884a43398d913ac69672640a302889290a0d8f60a08d463e58b72601992659c99028af990a54495bead384e9544d80663a887a79e95122979e2979ec4529565e2ba8380f69f09e133e788dd0a0d8f63e59e127118d462dca52e601990a59c9512976a40635c8c02a83818a1128c0656f99122d082f603b837a3ee8fc23558f9a92a828223d8a4a4d0990d784cf9635199265cf88869018c0659c991235b95be1f098da9a798e976dcd7244e51530d4a481246cc0e2464d473519151429e3da1ec4fdf92e83c64298fde9245d533268d75351cd4639787d5351d67263d8d461f583b263d8452112a2be5cf83be63a9512642a2a273ecc020628fe5722ca629985b9798f88dd673de2a10359232fda4c135bcbfe35b5837300a645608c8626e5533f2d0ab75470cea20d588763bb86fe905518f8c99e62938515335198f5433d8ea63c88726e54f9772298f53e3c3be9b94f5f3068f5d395c0f23e5a3fd389c8de608a68d36ae4923f38d3a423909e42c87b21fb86222374d476468f2e6484c7f1af81ee24fa49531ace6e3989b912e4e97a2374af31af81ee9254acf3ed8fba4778d3a91b8f0d29ee3d60e048ff2fc8c391f4c3be9aa470b1afaa6d157c2f2ac544f3256a96284a44eb9519911133c7fe1d7873110fc63e02e9e1207d8f8a40943ab28f8e0d0c3ccea97242cb19b84f5041c10613385a216584ea16282ca80c98c282d42cb0b2a3566309e9d0b2c30e80a9e8a80ea03e1f4809a7049c0e0ea9daea1282ca80880c66de83b6a4442cb1bd82ca026a84a32e8d7e10f918e13c895ab0844f33468d463af87ca1e1ac16811443f7ca80ba346814e187a3868ca84f215787de37c867680d843e9f6a6ed0eac7d20268cba0ea87091f4ccba0a8828e80f9dae7ca83ab25a88fe346851e353a842784430f2b383a9041c4ce16884ea162830e04187d229e8acf1dfa3e646a9ea529ec0663338d7e36aa03d03fc0b20198cce258a09e09680fd273c47605380b23cc47d3041830e13385a216584ea16287d20eae02a386a041041c30e13385a216584ea1628106256896625783aa1f4c77e46a84be0229d510eae02a7a29dae0eaac25151cb6a8d043ab0a89dc5041c30e13385a216584ea041a02a8d59e95041c30e0eaa356133830e0ea81061878cce168858a1dfac1e12fab0e7aa809e7549e7a26290ca8e18afa19b9e8d041c5a216281068d5877e12fab0e130801a7548c8213f9e8e14787d1041c5461688d7e1658476162a3561bd89ce7a38d1a18f9e6a0a59d52019851e04149cfa0e8d3273e84fd23fe022239c66e72643ab13a83aa808866e13a83aa726a02113bc58a1bd43ab13385a235f859611d84ea34684ee2399dae14783aa1f49e121518105239c4ee34684ea13385a27a28d3e0c38cce35f858a0a880820b29f2a07481c6272aae223983a67e048e702e814e13488e211d915223f8e26432a3863cc9e120b082c682a875e1cd470b98c9f2913bc4ea13385a27a2858a015806601e9dae7e082a207183a6ab843ab333a8450b2c0820a8a631041ccce23880b62b3918e46491968e18c7e3cc90ce3da84ee29ea09e0ea890204181020d4870a3a789ce2d082ea09e8f8e3e6910a0b28a2a2e488e62bc4acf3338d4d1f4cd1a2598ccea118af90c3cda613aa032b00809613385968228cce16284be74ba8e21d0a0be83187d27e5807a1d8a0a238a830e2568ec6821430f3b18e2a01e8a963338ace39589664709dc23ec82a20c3837604e4acf01e8cce262a0864368c6a4658d451f4c58a0258acd133e072133a0761f484ea809858a1dfac1e820877e12f91aa130801a008809e0229e923208c8a33b9f8a76d89de81f8a96673933e1478502812533f60b8abe60d498b01e933d133c4ea80980a61628d067e884cd1f4c4ea8098da6162898a81fa3e674b87d1262c4ea809858a26299d30278acf1e284bd262c98a76d84ea809858a630a0762598da67e29f32b009e92277aa82008877e9ef84c28208c8a2a58ace673c74e1cda06d2b3d9d26738c0e2b35fa31dfa0717ccc096aa0a071262c4ea809a072162808aaa047d31dfac0113acda616285aa334859e16ca06a7a487d276d80820a886f61879f3204c813a02b80c60e9a04a7e88076386a0de1448d1a13aab5e4068ebe400898a) (ReplayFast.packedGroup 6 0x4e3d3864ec938e30d8a8623b8c2e3aaab1211753b3011938e00e824250ba06e4c39f3e07c937d4e3eb9a4e1d3f23ca947548ec2f248e938d4d3ca9680444072fd83be29581ea9e5a5de10153271cd88414a0cbf690d52237e2828125fc1ee4b8413f4e1897e4fc813e50b8f2e4b588ea0f1943650c8bfe5d193b24a0886285e932648886ca23790b234ea4a60fd941e05e81862848dce4d3574750d94322ff802a013804600e974685e9306ac6922a508a646a1e574750d928950cd4325d1a50649e5747809943d50cc3c64ec928250c886285e932648886ca23790b234ea4a6774941d50dd43650fa50651754374d283524ee4fdb11183623f6538704f946d3f6c8be9ca497f4fc813e50b9b9e50292d625f8fd92a7c2125d1497f951ab8a2a7928a50f897e50893864c34a9f9519436ae2928a951943e30088fa2a74fdb820a5460f1922a9298fda441943e23eab9d820d306508607f3c99475812c8661fe5e9f06f90d5774cc0e7745b9f04faad54e2c6f20a05387302a4b54dcc44e206532f8dfa6f6781530723a802a23c8046302a2be94b8b5e9838a0a37381c52e3cb8e4dc52cb4a280f2502523b23a82e60bda04a511520345a88fd453e7ba0a0508797fa6551d5c02a013804600ea8790f8d45e2fd92d50e3c44a453413f4fc93ba50b813e0f8838e421928a1d5a34a50847570f287de8a592023b987563aaa9bd480de7a9af89b20f28c1a3fa8ff24b2940a44592d69938c0256088ea8df8c060b9aad231791fd421d32e51743e34cb813e50b83e251792d64b1844a1d590864d49229421c3c600a80464219422453cc0a90750870918c1a27289b2300a4a606281ca3f39b9e4534f070629e9d1d5ceee51d43e34a093528d2a6be4a6923247d927249a927a0f1a4a623e8fda441ab9d0e3d42e4cb930604f923a013802a00e804630992e63af87de23a8a868d2a6be79e92fa4bd92020f89296300818a0f183f63f58fda4219106ae788fa4bfa37e781881a30182e60c98e460e38f061d593854cbd32e4c3932e4e2886a0f28f2a81ba08281f9475820e6c60d1835678993bd81fde260d18eaa21a87de23aa9be50f8bba9ba92d60b984094e2c13e4a2532f3ca947604f928a4b1c362789413f50b813e4b1945e04f932e4b583463ca938a9388d3a45ba68e81bd42e29394179af94094e2cc3251d8eaaa218b6650f532f4b5a06e50b813e4b1945e0dd8b4e3ca8bf651da2da50f8eaa37c88ea327803a2d9938a4df8e764ee84fe8d08aca3b8932e303a4ea35c84d64fea1914b1c3764a693528d2a6be43c92c64ff918e4e652c750583524b154174ea920a78a939d4b1c3c600a804e011803a4d29582505a4a6798a3fd43cc02a013804600e810a04391fe4b192c20d48b428ff80f223e8fc243c89714a7c8ea00a804e2d98c0e4a7a341486e34a486413f0dd930e04f929a4b5897e50f413f04f9d7645a886a0d2942e5178b4e23f94224b5897e2fd840a50f8faa0b9abb64e248ff29188fd81dc37681d929a4b598e250f60773ca945d81bd34a4b5529b23a802a013a37e4a69e0581ac3be8b9a485812cb6639d8ac9811c6be237603b2da8ac9809cc067745fa33098b72a215f8ba79a0312f1cbd22f18b2d7e0df82a919b497e0e8766b8479b1778799434cdca8e7466b19a90d17ccccbe25989891ddcd021dd5eab35fa6fd7a9ea863b85e97054a76e9d741cf05481ce9d75e9324f88fa26c897292b8a257a3d1062795e8b24fa71a25c5e2b0f18b5623e818a46cc2f646c496f25ba96d649ddde145a0f1394e9eeaf38cd6394591b0c9abb5644c362111a29d643ce768bd590b292a669640d0fa27a58f30d8a29d41ecbfe2d5907aaf358ef0bfa48563ac3beadea431639cb568fa58e32218d6d637c87e35b58db4529132a5b58d78aca3fd3f9cc0206283be3f9a295632c42a08e573f3a9a2a95cee81e3d0aa7559ce96a9f0566f0c1a5e9102c3be2508856102477b38c87792e1c1ea2e1aa4ea26479b1e6a7bd56fc35246b5513054a289542e726444534b8b8a4e14cec18a8c8533735aaa414a7cac24a6ce760cb524700e804e0dca885490ebea8ff4407101916a2b78c39351ceaa9a18f1d328c0fa9364413a708c3d0a0c28237c8d4632887c2104828260198ca63d86b63aa929a4a7ab4a951924254293364ce9349490d2464909349542c35223790ae42d9d768f4a2a244697394a7ceaa96c88523aaa5b260198ca63d86b62dc9c9a8af951285b84d663798e221983c6ace88de11390b25428d3a929529b60198ca63d86b67268eaa4a6966e4a784d64d2a5b2214a16e544c6f64d4c44e956534b2dc8eaa30f8bbaa6f8de23759e023b88d66a734ca3351828210487c6216980663298f61ad8eaa79e86f6328a706112ab4a8814ca395a87c679e86f6216980663298f61ad8b727268eaa30b8bb22ee8bbe3788dee4d293523b58d72ac7a55a230823a0e5987a789a476328935785b9f5a18fa1b54d4cee29ef91894d2cb72)) (q (ReplayFast.packedGroup 6 0x3c89ad54dfc0be4a2536f2cea4114cec2e69b652f74da9add30ac29a10a84564ce9cf230a92f63c68a3aac4536b7e08f2a3c99b454d8c16608b535f2979e554cec42a19c88d14c5daae23e9ad14c3de12a6852ff5c48f265c552fb00c803e08b52f72ec829a10a845611892ef2dd8c3d4b9c82a9a243330b583314b8ebfaad052df0f5a6714b6e93a079a94d4b2c92698dab714b1c9662404d7b01e8d794b0cb2a7e352b347699394aac066a0952a3054aa39380c07e380529b2d683810f8cb560f84bf32fc9c894a3cb42af34ccf333a09d4a2c2aaaa5527b169aa7d329c59632952731d39ca949ac0e675752572d0a9ed262ccd6262433b1a38339494cbf6aae416b2f3816948ec08aaa152331789d2d486c5fe74f417305ca955368c17236851d730391d5485cdee00a46b31af86b263d520f00aa449005c8e2005520b2d6a6e5288cc1a2884f4306fa9d53aec8863ae40db23584fe0368f41421cbf642152039f28c1547fc2e647dc35610251cb020a63143ce80641bc61a0a04e033378e0211b4d2703182c9329c62a0539761327cb8e3deab052e3c06e276825206747731dc88120b7a311247cc0e2474b87169828125fc5aa0a043ef0fb897e849851a858497f144850a88d43ef86ba176149a0f90c0c692a174183111aa99042cbfe06083020fb402b0428ebe83f8029011c1f221f840d00ac10a01192d60ef897e517928a0d2802a50f8a7b2ff82f68b9911900acebe23a802925fd45e50b810a01192d62dd83beae293f281f922a37ca2be07aa98a4df942222dc6be29293391e8cb3e29d8c1a24f98d90f8ca52349412f2dd8455011c3e204b8046517402b2d7a37e781879200a4047042930e01187a22c1a4f91f4cb2a96c47a32ca84264fca5ae81f40474c383d6011803a1e888ba3bea3f6963844e08d88b61a4ab6a210875e21647a34fca07e04247573a68352452404f8d087a22b0402b23a802a013832ea458ac90d1ebe69d34277039827504bc10a3afa0fd042c10a1d593f251b897e042942e04ba34a9af939e4e68a4229e93be3aaab4a37c9fa24d783461f492a929ee34a4e7a6be4e68b8629e92092e1de7a81d925129ec88607aa64e4478ffa4aa813f0ef840d04bc97e51b942e4b5a2a23fc911604b922a79e929a4a2abe250f412f9afa34a508a64e502410f22a8ea247ba659042c10a5178a7a51b813e50b802a013810e112929a0cc8c9e04b8b8604f942e00a804600ea34a9af81ca43c8ca6ae68df24f38b8e08d93620bd81ee7994ca723a9426964923a5044b874a3ab9a495412f1128c9e4a6812e48c927a8d2a6be2ff927249a818a23e8b3a4b2906d04bd29a04ba34a2e1412f327802a013929a0cc88ea011812e4eaa34a9af82f6072939e9cc939904bcc9e0d48ea24a68c1a00a804600ea34a9af81ca04b8ca65069b5e4ff4ca70d48ea23068a762d0911a3ed914a24f9409327d29a482958247d91fe48683529afa366485410f29e810e51b4b8f4ac818a4f2410f04f93d650b810e4ee928a8d2a6be8bc835220694225028b8e8d9943d2e3cc0a30192322e1e6be43c4a7b51b935225fc10a5174233302844e8bc410b51b942e3298c9e042823225f8b862fc8a462e383e29afab9a5038b4638399124a393be4b6a53e48e8a792e3cf0a4e14b8704f93ca2e3ab9a509497f51b810a9af93fa04f942e2e1897e4beaafa4bd497f9af91ca4fd8b464fe813e50b897e2e3cf2a4f7497f509897e3aa8efa2e351cb9af93fa50baafa5054b874f293c6116cb46985910a480423348a845a50b82324c3497f4f293b2509445b51b9386ae683e304f93d5043c362011803a116410b51b938e48a946e4e38c360439432118810908cc4064b5410b042941e483410b00e938e011943208c942e483802a0138c9e25f84fe7cb91ca2ca8b8604292e613592dd042d42e4838b8625f8c9e2958ca64a88e0e30d802a013804600e8efa4e583e2042887e4b052a3295a79695e4b8725f8a5630d92e24d78b864e08efa4da83e24a888764b0c3be609a6492e1ca5622a8b869af936d472cc9e3299e26383497f07a897d116d8f208da851043d28a51b91ca50b929e483845a4ee8b4e2958c360f88c3a45ca3d245a8c1a00a804e011803a0d492c604392c229d893eae6914a3a892d94b1cb4e0e082f650f51cb9af946d116d38e30d942e0f8929e9af8b4e2958c3a45a9d7600a804e0cc8c36116803a04b92c60d2a66647283be4b052c74bd92964bf80f24bb520f4e3813e9af93c64ac920e30d802a013803a25693c24b192564a7812e11a80f20cc93ce4bbc2f676052c72fd8c1646090c245a9d764e493168a886ca4bb88de4b1887a4f6538f4e3813e50d925650b802a01392b24a783324f382f623aa6be7a793c62148a4e80254374e38c3604f942e85e93c62d18a4e4ac83e24f08c3a45a9d764e4a2a24bb94334b193854c9cc0e9ba48b715888b63be8c2e23c8caa2a1804e2f9a9724c9538f4e3941f4e193b33aa87f1) (ReplayFast.packedGroup 6 0xa0407701d9c6201f808a7328bce2a28a822a38bb205d9cd217c9ba648e9ce24e0877e6fca8ea2a59cde28689de675874e1cd9cc505dc0767189cca341817617d89ed05dca8201d9c6297e9cca2f38bb228585fa1dfa47901fdcca0c49cc201d9c622f38a822ec9b7e01f837624c9cda171852e17c85fa6e99cde098817627792a924cc0767189cca1df9b7e0c49cc22f38a822ec8cee25faaaa73891aa8f98f7ea41801a6e985fa7348a1a6fc9cde2778a9662385167289c9501fc0767189cca1df9b7e0c49cc22f38a822ec807e33b897eaaa9ce246aa3e63dfa9060159ba616285fa7348a1a6fc826273789de2a595fe8c299d643782f23e081a901fc0767189cca6df83127309cda14b85f26e985c616285fa7378cba01f9cd2259aa6227790da46991963148d4d01fc0767188bce2a08bb201f45c773685f201d9c62732877e6df8b0a2bda47a73489a225985c64e3a8d673889326fc45c77349ba60c49cc22f38bb27378a1a16b85c524cdb7e01d9c62732877e91e9cd22598312730852e2a08a9661f45f301d9c628d59cc916ac292a39434f256a3390c4c076718831201d9c623d39ce20d380766749c610d3c076718834e7368cee4089cc90d3dbf201d9c626309cd22a5834e6df805e2c28af634f896626885aa0dd85f26e9809648684be73787421d8aaea73145f32a098fe2f38bb205e85f22839ae517cc1925b745ab2c28af60d38d3e2689b7e73489662f38a822ec948270782a66e99cd628389d66b9434f01d9c620d384a21df9cc90d3c07671883131779cc905ddcd201fca1697e407701d85f26fc4077707807601f9cda331834e0eb83120aa813a25681767258512346a75a4fd41770d382aa0eb813a01f8b0a2bd8176129c08e26543130d383ae24c9bc20c49ce201d807e73684a61239cc216a8526020829e4fd8ffe8e1898a6dd9c95262cd1aa9e49330c49ce201d807e736834e129848e262893270783ae3449cc214993f640490aa16a80824eaa5b6120895a3339c95344c34e0eb848e129898a02f807e2bdaae204e867a4d0823524cc34e02f8076023903601f9cda73085264fd89320ff9c95262c2960a185ab181938e18343130d3831216a829270746e3023a9e916ac312129858a01d807e7368cc61d484aa40390da16a86e2734898a2579cd51b8c34e1298bd62f38a862a3808e24c9c9612080c606b8e8d16ac3121b8834d0c4c4a6162807601f9cda331875212a901242a831273485aa3449c9524cc07e7368d1a144834e023901242a8ffe8e184a61238a82730aa7a6f08d1624c895a3334d173248cf64ea860d344c07e7368d1a144849d16ac34e02380c616a8129333ccc61448d110c4c4a6162807601f9cda331875212a900e436900a3eb834e2a5a30a262895a2728a820c4958101fc34e129858a2a0a812734807e3378cce17c9bf2732897e7388a96560875212a900e4368fb28c2898a272895a0c4c13a89183760c4818a9ce9ba525fc78625f45f317c834d333c34e3338a82a049cd2707848e129834e3459bf26e9824601f858a0aa8292735860e1819bc2275938e0519ce2067a31a8c24d172a08a8e0e9a9a9333d3ba0d346e30aa9c1d17cd382732434f17c834e3869cc117cdb7e73693ce7369cd63339b7e018852a4fd901242a8cc60d39cc212982660969ba66f085f2737a8721b84ccf6df806214a93f640490aa4038f6a331834e7309cd625a810202c80b66f086e3725866a3438d4d0d3db7e735826e01885224fd9002418901242a900e44a8f6a129858a6d68a723339cda25a834e3548f2e1b84ccf6df9cd609b806214893f64038f6a2a08d1e33393da120802672580b6040895a258a86e7344ccf6df9cd601885224fd900e3da90da1a993be129848e2a08b0a2bd9cde1838cce7348cea02693c224c92ea0dd81be11a9c1d344cd1a353434f09b85220188cc625a93ca3538d5229a81020008a6e3458d122d689b20d38f524448a314fdc4a61629de61268cda3318742738897e73653df34793d94f5ca96277990505dca862a3848203180522f58bce6de812a0a581754e0ca822a38782ac050374a29c1d129d03612993be4f58e462bd8b0e4bd8e1a3b852f74e092f54f5c4a640d8bd22c38f1e3918af63869cda3b884ea3b198b61449c954efcbb22bd8c3d4e3c7864e350377389036732497f2a28a826eb45ab0eb9c1d129dcc273284a673887864e3897e73744a7730828216985aa6e99cde129852614285227369c962c79b7d129c4a61d087524ef9bf1129d3d63369cca1298ffe8d3885a1d787827319bf2b0a92714f6ca8a2a18ce299e53d72a0807e01b9cd27199ba54f3c96a73553cb02c825604053c718382814f0ca82026a86e2569cd609b80014efc092aa853bb0a79c1d4eac0822a18a8e054a9b94e7c4460ad50274098f8a07e539b8859ee6168a1b54e5d39616985ae164a1154e5d3967b1858e7b8539716585aa7ab539316985ae723538f33caa654e0cebe7e0936a))) (q (q (ReplayFast.packedGroup 6 0x2b045f73be85f22138bd230b9a121f183b237c9956616a8fe21caafd17ccbe23c584360d887c5175cefa2138ef25ad87325aa88621bf8f1688f455742790ad153de1a147a211152c52a83c449f22ca609126c3ae04e434f175828107ee7d617c4177173828101fc07e01d834e07e9bea05d850a1489bee6d98d3211ec686a2a417701f80760d3817607e9bea169847a6ed84861a9817a1d08a8a2a1849a40090621529bee34c843e1278846434861911ec1fa01f807673a83022119bf907ec34e05d807e01d84861a9817a1d081fa0599cea0c08692162884618693de0ff9c9e71b9d1e155849a40390023da906217d88da743847a3209c2e2a28a8610a88d237e854e09082460a480ae6e19d1a25a810117dc4861a99cea05e8302211861a4f79c9e1559c2e73a8302211869217d9d0e18b980d17ddcea162a7ce153455714285f511ec07e01d84861a99cea0d3817a0c088461868a8a2a190d111cc51a26241fb0d3817601f80762a081fa162847a11c85566ee9c6e1d79c6a051824e02e85d60b19c8e1a385161469b72721a81271f88e22779d791a3c63209381468d480ba11ca3863cc8c6ea9e45571628742142849a40490023d590621529bca1759bde3348dba2769bd5152c24e18c86d511ec1fa162834e01f807611e85d621187861279c5a72f9bbe72e8146457900e8c78b8e72b449f34c8686aa2a2b511ee7c672741fb0d3807e01d81fa10f8b86716443f34c8686aa2a6ad07ec34e05d807e01d848605e8bce2a08bb207e850a145851a71b9c866dc87864f7a812724939210f9c8d07ecd9a12181fa11e8b8671b447b05e8bce2a28a862a08bb21e18b867249c8634793de32c93927238cea10fca1a4f59c7d07ec742346843e1d7878607e9bba6f19be2169849a0b18ffe8d398f649caade1f788629ea868e6f341fb07e8d1aa9e901a4008a1e49e9c6a72482c649c849e1f79c761a3a7a910fdc6e6f285a6126a3a2a9e434f01f8076366848610f87621e3877e152868e13a9cf674a9bfa7479c9e11e82c601a851a346834e6f2814618c80baa9e901a4c491590d3c06a1218d9a10f9d1e2a18a822a3816673a830212b87de014927202b80be41f85f24368f6a0989f32040834e745454b1df878e1d8807e01d8486366843e1d08bd62f488360c0855673d9d2a6fe9d1e7439bca1529c9d155cd9a1218a8a2a18d321a18cb212ca7a9152c2c6127c7aa146898a41caadd10fca8a2a18d1e0f9ccee32c417701b806a6fa407f01f875e05d41fb3318cbe724417701f859205e828214f86a61d8860501fc07e6fd9cf6164806a0528176403a31e2a08b0a2bd81fa740826a06789ca2769d06a7aa962009808e4f789a507ec5921df9c6a01a874273f8cde12a900e43681fa1e19d0907ee30a2759d0105dc7421df878671a9d0a33684a901fc5921d081761f881fa01f9bfe13a9bee14286228ef9bb61a7981d01fc1fa05d843e1f887de1528556123853e1a9817a0f9860601f43e71e183e67509c5224c9be10f9c06e164814a1d087b640490aa3ffa32a0b184760f986227aaa6fe31d8c663cc80b61eb9bce70d9d3a6e283ae1279d324f7802616a47af607869e6f79b621eb849e6f647af2a0a8124f79bd22a5931d155c50a0f9dca66ef869e0f9454b01b85921d0854a149850a72c9c9e25f9cbe33684aa3ffa32a3298e1272e454b093862a16487421eb443f07e806e05d87e2164814a1d0848213a9d0e1e19d4233684aa3ff90028ca906210f862a329855674e93de1529d311ebce361ed454b149824e164854a1b547172a28a8699f454f10a8bb22bd8c3e118443f0ff9bcd0f9e36a70541fb07e83e605d87e21df84ea74343e707e859205e848214f86a62a28a8634c8282434860d07ec17610f9c5a71b9bea1e19c9238a82c601a86221f89c766d587e61fa87de164814a1d08a7227b903e41190768c78f8a1c587ae703854e230869e6ee824e02e81fa602819e07d83e6aafa655153c40210a854e6ee49ef188859205297629bf9c8e31d8c6627b91923168e127214c5b146849d27bc06a052847645680ba7039bba24cc69e8da45f71469c8510fc1761f887de1df9c9e743847e14f86a605e8a8a2a1807e12c861236093de32c9d1e343851a6e4814a23188ca1a784026f2824e10f455b12c8281153c24e02e81f505dc59205285f605d855a1df878e6fe9c9e74a862249c950e153455b7169c6e6fa86221e1854e724903e41d927105dc5920528742123806e15682c605d45f717d8592052874205d806a0b1855a24c9c6e40f878641d92727244933153a6d2187a83a6ee455b53e8c5a1564177164814a1d09bfa6fa878601b9c0a33684aa05d8ffd17dc5f61df9bf917dc592052847601a82c617d907e3d19042156854e31d861e3d280ae13d45f70b1806a164814a11d87421c68c7a31c855a40f8f3e02b9c7117cc77e6e145c712b82810c4c5fa0a041778caa34e156854e9b48c72188871a0b19bb60ff9bed01fc592) (ReplayFast.packedGroup 6 0x6589abe95081f2101a7965608a4e1bc91be6a852a37a78f7e3d050530efaa06af08eaa726885e37b92a20a09052694941e6645053689996261a9abe95084d61aa81f241452a3217aa060ef92a250bda5266498a2509c6b670052a330b8402689996261a9abe13581f28159c9e7d3ab1230a92a20358241508cea291f541f1ab9c0106ec2120ac81b206e455f30d855e117aa066a1ab9a505541baadab69157c55ea8187d26a1502306183e9157c55e5829a8640894176cf8f2e6b4502350faa06af0885e3758de25fb943a5c1884a4089e02504ca4e3bd9aed157d60a6b497ee694970615799ed503c4927ad47d31f4a3f5502e27685285b27c353ff05c92e5013e33e01353fb2dd844a0d883b94cccc0a90b4ac311f848a1e98ac24cc4e3f30c87361cb91b638fabb94fdc7367ff53df9be860660153db93f9ddd4f5c096aaa4ac3122847e7ff45d72b085d656653cf61c98ba3ca98ad4f0cf2a67f53bf457a79d4eec50e786539b2ef883d169e15288685a67c552ef4bba1450edc3b604453971d4a2014e4cc8a754538325993114c7c01a00b81d54c4c0b6346a74123bc8f223b52ef874858e88352e380ca072163a089165c5960a052df1c7a389437c15a437458305685814accafeb0452ab73a8df63688a3d4a0c6e2265520b2fe936d472cd1e38848ef23b8a3e00a51ab37d802a70c51a70ef834a8b8aba5421ca5a42151978869f16164a1dd464c51a1459d7d461c3020ac45974e6859646185927c45187876859716b85967b5515f00f8022075512b18ca16943ad2e20a0433f009804a0cf50df02081d5436c082472aae53e2d3963e2508b15daaa641fc16e10c4f8b3e2907e16ca10541fdeb21679ed1348cd2235d439f007a7a50cbc39e021832d1cecc86322873a16050771a9826e0959e7541cc5620a0506366984d6699504381885121479dad40dd5c2651975e66490ea5a450230d28b4e421501b2ef8c45402ceaa0ec8f1d400c7223904ff73038b668d04fbf73ea6593eccefaa154faf0bd8fbe4464f8b4e5a12e86f859a7bd4f830628c02adf4f53431a99d1f8c7e260e4f4715f8da215e83de2f94c9f16c8c9d3ccd1da4ac8f3222288a25e74f3368097853c4cf123cca10e1689eb93ccc5b21679ed93c4df1e856859a8784ef72de8eaa9444ef3781a3ae8bd4ee70c1a4923a3e2de9b64e832d590ee8f4a58537ec8ba4b74d630598235345e09677182627a84d132de87c61e18ee1334ce1a2694c7b17998c131dccc614a9de531cc4860ce918531bcb662cb4c673bc8e05316cef23bd98cd2f8e632006a75d2e3cfce2b7ab95287e902287454b1529df925fe05625fa0bd2e1e2e24a04ac30c182f257949ef2d989ee39b8ee12a1eab2ad44a73293a51d175c2fe5b243b30ec85d65b549ef33a8ce68d0488f9299b0d212cdee6c645d72a18a723c48f1627b83b23bc8efa2f88bd22ee8c2e69c9ad657b83c62fd888e5f1836294d844211181de55a8ac26b78b4a9099ad22da85d62128b2e0b99aca24e83f2295a97e28b4ac34fc93ea3c48ef23bd8bd22ee8c2e2e08b2e34ba36e28e8cb2358a5ba6b28ee26b48a56391966d223c9ee0ec8efa2138f163bc888d2a1ca723c589ee0ec8ef23be8bba21395ee31197c6223da721cc9a2e1bf888e88f484b2f88bd28e9884929cc9ee29c82f20dd83b23be8bba6b5a56a95183363a1884ea25a01529cc3b227b8efa69ca3ee68b49ef0ec99c91fdc02204c47eb2fd8c151f9d2ee11543b337c83b23be99be21399322198f1660f9c9aabf99b9138c4e203647e361386fe615454b152a1951ede41a0ee45d72daa3c50f9c36211284350ecc7c63be83e60ec885e1fa87f50f9cef23be87310ecc5d60ec8efa3b983e661497361f998590f9c7e22e08eaa3be884e3bc8ef62f48bba30b89ee0e883960ebab12a21800e0f987b68659dfa14a8ee2287a0f11edc5d61f88efa2138bba29c851e14685127869d9677787b60c18f7e0ef9c029ba9a5129cceaa3bc8bba78f850e3b8a14a287cf7e3408e810f9ced63489ffe11f83e527bcf1682c498b027aaa925fcd3e14785123b89dc248ea0311fdc3b23be97a62138ef21cc98225e547e30ec8efa1f887f65e988625e547f73be87eb21a887668447e30ec85d63be884e3b9897e1f89a9269987e73fda2a11f8c5d63be884e0ec897e0ef8bba3cba9661f887ea1f996111facf2e3be8ee61fa9a8e1fd9a5d1fae9663be8ee61fa9a861fd9a511fac98a2dd8ef22ee87e9262cbba907497f5ff8f2e5fe897e56b8b763bc8efa2ee97fe5e987325e586fe422a0a21fa97ed25fc3761f3493395197ed1fac3a28f147e794896091f8c2f248247b717583b23be97a61a98ee623790ae427a2ae5e547af18187ab9be82811a7c6ca6074693182868f98b828118be8060a045f7951833517ccb721f643b33c58efa17c85d621385f61f18efa3bc873260883b20e8862e2198df2651462f3be8ef21cc98222eea23e80083061d19a5284f8f7e)) (q (ReplayFast.packedGroup 6 0x28190da96583b927dc3ae107918a27d93dd49dc02a11183b6aa682be10b89f549bd26e48f9e828ad801ea31526f15ea7be1a4526700a8b823aa8c2e35c8ed63f1a4762a2924a1cb523710487c2402885e2e08eaa1a38ee23918dee48d926637c8b8e64c99ea57d99b9499cb8e60f523710487c237b8b823aa868e3b8a5b240284ea3788df230b973648d8e16499a7be17786f2118897d499c6a65cd8b823b88e46217926e11886f697c88de42b90b24128d5649988f625f85ea28492765f8978e5d594d2530c1eead55277ae0a74549bc6a61bc885a49b904270b83b5410d042815526f216885e2a4a9fa23790b20a08d569ee940a49988f62848c124ff9c9e1449c6d499cbfea848aa60c1977548dc4121f08eaa96c8dee2e0868e3b8973640284ea3788df230b9236499a91aa31923a6e0926e17e82b21189275499c4121f08eaa96c8dee2e0868e3b8973640284ea3788df230b918a0eb926e1c583b6499a09a80a851281352375cd885a9ef923646287160eb83b649dd266822526f10487c22e0868e38852671ad86ca5305237216a7be48d86911a3d00a37b802a3598ed63848e1a91d87fe208924e130868d493c60a4f58611492c0320d7a65148fc60aa46861148dc2829fca8053e2c1ca3e293c5476ceaa96c8dd6485930a32c441347684121f147939279795104cdee00a8b723aa87921008c3e2ec8bba2ef8dd63789b9e10447938d28b723aa879248d84124d48df2726926639c8e661e192764d28042009923e49b924e49281ca06284d67b2534b37b802a6e452772dc8eaa104935252152671e48b723aa92361048df2726935237b8ef604e94864a1923e49d9266493ab4649284d607b80f675952878fe8e122dc8dee00aa476386875e1d88dd6401523737b802a2dc8eaa96c8dd63788c3e48d9e022ec93491e4dba637c9c9a0bd928639187861e38ed61e4a49e4719fca7eca00e0f18512610528737c8b424a15ba737b802a2dc8efa3758de230f8bb22ef9b9f4d2987b1e1987a780534b3aaa5b237b802a2dc8c2e8fea85a3f18036012837248352873bd9349476c7c64a184026e98df24768d6e37b9b9d6e9ceaa4eca5ae37b885e35b9b9f56e95c2574960657dc6b634d55ab1b088dd4a1d5aa4858df257d8e4639c8e666e292866e45b8b92791c60f19a1157dcef657d85364d295d657095ba57e88661ad8e262938dee581534b4d29852684a4d268d534b0bd83820d4a3d24d290b6655a45a616453714d961156aceaa96c95aa37c9b8956acb362d095a96e2d5ae5d797965cd82f66dfc38291aa4595e9d7a656b4b8f0ef8b8d401e8021a44b8f9248b8e4014e0b54da69e55245ef17b8281381ce0a00a8e056ddc7c26dd50c721990c56dec64e90e90b96ddc8be40247ef1ec86221fb5b732f584316d9cbbe10c5b638bfa49a9165b5f0bd8b420d483824d2a3d265590b69155b5b554918e5525b57431a49169eda8269eabca69f464b135864914dda8e4639a5d12ac4aa14d5ae73048a35680c96a4c44a7b0d283be29e59d726c81f29928aea96a5907431a2fd5e9d7a64639795636c8be3118bbe0f9588f6cf988e63699925fb9a520ef8e9a633e47e628588f6cf99066b498da62398ce3be88ba37b8f1e1f48b02113a2be5609b0666486bea9b9b19641d9066cf593b5059b31641d60a6b4990662398ce64e95826a186be37b83c621988de42c90ba34e8f9a9299b0694b9b1a6bb81ee03c8a5209f593b37b8b5a113a7227119b066c69a526bb8c1a0d48e9a24f8a429859c3e9d859076369991640cc1a2d6a712294893e3ed910a9df8755636cdf26369b3d63fc35221ea4dd459cd7e8c09165636dad2633cf266d0588f5059b3561fc1eeaf558570f3a79d038c20a03858270d8abb1608c3c60fd580b22e834543dc44ea194fcb3f290f5601e78a182494b2528e0d5e7cdca35a8e215d8c01aaea57470628c0226ca996640566f2978009288ca4a28855ff37b98366c655f35fc9a56a7d9995543d60a694a3ee67b54fb2918849520d1529a895bd50cc3c6a694c5b07a893e294a6491fecc5aa15455715587f950bd0ae1bf84d6abd44071bc81be11182be0e9942d080c20252084051e5cdce1bc81be11194321e5942f37386f27a78446932942d520da52a81941637c9ad221898a266487c291684d667b90ae1bfaaf550dc6c63d4542f50b94330c082b550be33a183541f3739e9ea048e21504d09e8ab44071018df2a8150533bb9b41101c2026c19416694aa06582999210195822228b4e2fd9ad21af88de42f8dee45e9b1a15cca5630e44078fb99ee664943e1f7840621482821f7840615087de50e8de2375a7aa2129e02504a1d1101cdce7a781be1bc91be388a33aa0483df461860d080d7061019a8506cc1b226f83de0808571101c4064144dbf36f95f1414d416a81ab9a5fb455f37392a21bc9e9e06f8802a6344076c1855e10194164ecaa05101d4161f090522168dce0efaa06af0885e37b942e0ef9a26) (ReplayFast.packedGroup 6 0x58682f6927a3263918fba3b88d3a35995922a8a562122872270c4e5322c868e30c82121bb88ee2c48e463948eb63bacf2a6974eb79278e8b3ca9611394cc321a388b208486ee23b8b12391961a9279a692c4cb2a2c48b069138ee24b08d661a8848670ca2ea4004ac364786c262c4217085ab8d137c8823a8a32692783523ed8fba42391de355aa721ee84de2b04dfb21e88dd36ac2f68c99e622a84be3431a4e12b0ce2a2d08bfe3948eea3c34aa3408828127dc3d622ca6cd22dc22a60948033f4a6d908fcea2307a65a0d5823d1d6db165869afe0d4a3651a3c3d622c957103fc9f603f868e5ffa69e03f9a651a3c8b603f89f61d6884e200868e6a48aa20ed9a6627899a52a8c44a22fa0b26a4886269949f703f875a67e48b722d89f61a388022c38b7603f8dee37ca2be2a8a69e2b04aa353597925f9975a5f588721af81ee2378f9e91748b727d868e2008b0e2dd875a03f977a54c83be37b8df28af99e6662992ea9588b667649f71a3ab8a20049e31bf83c636a47ef8bf8fce423909e1fb48032008be203f8df2abb86be2788ade27d8e25200c75a03f88025ff99fa9a79a65200c68e3f680feabbab226a4875a21383621118a922ff854210199fa6d19b120c1a2fe8b58801150c2821508aa1327c9b2291a5a52f8c0fe563475b03f9a661a3875a2dd80fe2f88c9e56397fe8af8fe66c44c9fac6868d2f8cbe21d64c5b8a888767974be3ae2868d2e3cb3aa6c4b0f112a4f52b0da4a551983668e48032cd88fe2b0479737c87951d6c0fe69980fe1d697fe8a89d7642b8df22a9aaed1e5c802666476f298818aa0a475b03f8df21a3876e278875a0ed9a66669879656386be3898adf2958ac337b9b291e5c0fe51b946a2cd868e2a484461e586f26c4aaca6ca88fe46090c22a9e45a62d475b0d8ab2222ea58e060884637e81de14f86fa69999a627d875a19398b6413906242949e303f9b451dbcdf21a380fe2a482826d1876e0a0868e0d880fe6a4885266985422a8844637b89e12a8d08a81c476f0d88c2e3beab2222e83d6963a5aeaad978251b89f62c38eb23ad8dee6b9ab6a1db814127dda6621c99a5278d58e6ca9a920618a560f1a829200e45a62a477766686b662a43b70ed9a0e21c99511dbcbe21db8dbe3c4475b1d686be1b298191d6d51e1ad95011c5cc0a946468f03f87d5192da664639a91183cbfe44685fb405928d15ec57e00784c5104c0be35843b72198862650433f7e5a0b62a5a0c5060c846ada415f96c88ba2caa58d050c8ba0f5884103fca921048142ae287c203f8c9232b815e3a2a3f9057e34a0098042121847e384815d03fc412050ab1a1f083b23788dd637c900a2178dee8d2ab8a3aa8c2e2ff83b68fea9be7268e4603f8da633c8e161c58dd2004a55a95a83ae0e8ab122ef893a15e85fa46281820cf899e2e388f652f972a5c98a4a278457b369883e83a85da462833e0c18b8e8029e7e7fa826a52f433f5c694e660b9832292974503fc4120508a92ac687c20ec8df20ed9c9a3aaa9be8fe8dee378a34aae28c2e15e86a695686f60eb83a295a8bb22efab1203f877617785b620f40ff391900a2178bfe03f8802237a0e642b90b275d8d3a4208d560cf83062e3a4921d683ea2a88aa60f08cde2cea97625580ae00594cd0cfc33e0efa2a20fd99ae06295250cfd7425319772a9b976d03fce46402885e2a480fe26788f6a37861614f8bfe23790ae42c9d764128d562a68aa62b78306995833e5c640ff391900a21783b22e083763aa8c2e2a492ca492a81a20f853e08e818223790ae75d904a0cf8306801a00a8049f2603f9d950cfc60e8a8833d183d766192974115ec4120ed8e210f4c08289181c9060c3b206083062e3972a5c9abca5c843b71f08de237b92662e087c21a3433f66b99b260d9525060d71a539983260a83be316415f3868f89050c4122e08eaa2a487c20508c9232b833e0608e8a1218ee23848e1a213924e05741832a487c20cf8cae3248b822ff8e8a3aa8ee23868e1232b848611f8c923788df237b900a21791da0ef815e183817a0fd8fce75da2a204f93a207c9359057c48611f885a98b8ac1050c4121f083b240284ea37b8de23758df22178b823aa8c2e2a49236a6fab3e4998ee2391884e05786a638581821bc88de0f488f6050a8c6340923a006aa66267a651050c85e0ed817a2138142185842f8ad830241f4143213885e2a4841e10a88de0ed817a185a8fa8ad81420f488f62848c122f99d1e7279c6e7499d1a6f2851232743d342c8d5642b904a2ffaa122a9830654b99e266d992a53098390edc8de42c8d3a2ff83ea608830666f41831bd857a9ef844606082966dc83b5060c4460ee82829ee98569c0415f2138df2acf84ea37b802a3788dd60ec8c2e49b87162cb89f63738c1210b8182057a8c63df923a006899e255415f0578be60f4841e1618606055a532020a451057e8fa271815e181442f10b9ae527dccf2213ab3e15ea7be374927627d90ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1f081b25829992628a45a42f917a53ea3e106cc0026cd40ff00089ca08c84de03f823206c853a213858e4e193c26a5947215c961a0d8844626a92a215099a915cd92203981baa9280fa62e453baed8e7664682e62af961a6d38bf6a929a9693398b906ccb662a0823230c81b214e858e4f099aa0da8766111ab92a3f98ba15784d615c476766a836a58682f22d39b7e4f3458f08c9b4d15cc85a815453b0f58e76646836a2af929e5869b4e2fdaa4a51c98ba246853a94744df08c8df2ae684de475857221387c60d884464a884c210ba07280c8282163a9e6385a08915ccb66485abb639d82e61d9a4765158bf64f4937a4ca9b624ed44df08c89ca043436f231857282c41bb35ca99106ccc0e08481b222c86ee23ba58e8a9836e137805247881b9137c48212186a1043c2026cd40ff0809b39000c10e03f8b768af8002ae28fde1378a9256397fe6699b120ef86be079870a062a8ba6ca9e0a3fc8a5e3e69afa09ca2ce25180e6a2d48032ff88013f7c10eac680fd192cdce0a044df0008fde043864a2dda2beae284dd3f7c10eac6864b3f7800219296153b9c8f63b94fdf04380fe2dda2beae2a4ee00084df5ff958e6c4983637d9b2903fc0fe00096161379a6503fc00203f9b513f6cb3a2909e913f4cc0aa85431f08284520d881fe900802a0c74f8b4ce93f93c4cc1a98a4ee726b8a090c7e41a014831e4fe4e0b0ef83c65e8410f03f936a000c0020438f123e28fd28d29e7a3f683be2218fde9248fce75d813e07783be9248fce4429d769a78e0a68fa5e63b99a4e8b39a353f7cfda66e9e7a8d28bfe0efa2a23fa8d3a0fd99de06295353f6d77e5e5830679ea34a21e97da536818a0fa8d3a42c88de1b297353f4cf120008f8a2788f2a67da69e6974f9f049ab6d3c4c10e00080fe3c44f8b1f0810d3c4c7c26009a6a9a799fd3adceae3a990d1043c00203f8f8a3ad8f1256b95d63bb810e5744eb73ad96193e2c00203f8f1258695ae3a28b728d28c3e2ee8bbe58088860ef8a92574a9b69a78ea28a895ca3fa8fee34ea3da56ea9a646b87ba0a090361be8846a234f1300080fe3ad98e200084de5e54eb72d082f62ffa06a60049e33ca97f915cc5726858866652457321c8862656427f21e886e682408716c9e99000c086ac6808603f80023ad827e3c489e23ca8b362ff99fe6a583068bf8d3a37d916e15c9b2d3c4c27e3c489e33ca99fe6a599aa21989e269a4f1309f8f2a564947251d89a909fdb4e6a399f63f79a5d000c00202180fe3ad827e3ca958a697887a3a899f662b86ca37e9b5642b8ba6389d1de3c3427f2e08bfe6d38b365649a6a67f830662e86ca09f99aa21ca45a38990b22998a563559afe6cba4aa35c88f64d0427f1b299fe0c18b362ff982622d81de6cb8a5630ea5ee480918223d9afe3e88d729a5827d3adc7c20214a371b286be605400302180fe0009912ae38216ae4885e3548a9230483d695f84f61118c323c4836a3ada056705880a28d4f136d398ba6cb99aa29186b63894d536c58f2a6c34003021ab920f5a57e64484f60858446091837603f87c2157885a815a0ba3c48f8a049a4ca35c9dc2674a0be4108d529cf80013e2dafe3ad9a353c4c53a3ad9a4e2939a5d3adcf2aa5798ad1d6da6262c84d6668453b6d38a4e6cb408702193528d280fe2ff875a14e961a521960257495ba575818a21e86ca0f1ab7d2a8ca5e03da7c114edb8a391853a03f8eb60bda34a3c084de2a84f0369f918e68f4eb78d28eb6391853a17e4eb792791c60f19a151d6c75a02180fe3ad87c53a3c3063a383e93adc3d64d4a34a2dc8a923ad8c4e9018d722ed8bba58094862b38e721da87869a6883658188b21c295c12b3cd729138acd3add3528d28bfe5808eb6391948657e95ba297936e1b280f659c4eb78d29352580813a52195fa56e818a23e8a5e1b280f69f08f92967aa92037800a7589e220b987a617a86f5394e26e85185128644acf3b88b2a2c8ab6e265808e1b8919e16a8e22321a58e9608676383475b0bd80864d4a34a1d68e4692792564518fe255294de68f475b021a34a03f853a17ea34a4d4853a1d64aa368da8be44d475b0bd84de68f875a06283ea3f5a3d240ea6da0d098491d6d53ead394e917ec75a69a453b0bd8b722ff8d723b88b22adb899603988f617e837914dc0e644e44df0bda3263a8887a2b3408703f808614d9a6a13785373ca8535137da964639619021c7c603f836a03f80861d08aa21378bfe564961a0d4a3261838fc28f488f640c917262e99aa6d386ca135a67603b8c16295853aa929b2e34f8b7a4d04aa303f80861d08aa2137cf2a66784de5844aa3586a49e0d4a3261838e463eda3d223d908e42d99aa62e8872af484d60a087be7a78e929458759137d45a51484dd021c0860daceea69a408722c8e520d1822a00a846a1a3836a0db8b2a2c18aa221e8f2a515961298182f69279f9a39187821d9878a0218ee2728ab2e9588f0291098ad2a8c02a2ca8b06) (ReplayFast.packedGroup 6 0x3f38fd634e910a8f490b29b298e60de88de2b59aee0398256a518d72a299b19137c27a21e8ea2582a34a6c19582ae68b721379aee313a40635c8bb62b3878639c876a9a6a4226c688b21c29991137c3525608a5e03ca3fe3ed8fc24238f9a1eea7c21be86c61af828266488b2958436f112a55909ee546ae69b4106ccf826c1411306c8f2a09e800203681b20448eea0db958a6a399f692e90a242c842e37e436f1f08eea21e958a0db8e765849a8e0f198ae03b86ca63f88de2d590b26bc8d3a2af888d0dbc36e584427b06c80020368f2a044827a6978b660f5887a1f0958a515945e67d84de66786be37e90ae42c90b642e904a4238d3a40b8f9a62b84d61ec94c26c9891a6c3818a2a883ea6bc874635c853614c44df517945656288b66099b2607787e210b8dfa42e8f9a9179b0e1c39af2294a69262b442f1b298ad0f3c3d622c9782127427b3c2836a04487c6584958a2d98e7662b80ee1b2961221e98fe2378b5642b9af24238d7256f8ee26678b2a1a3423321888de64190ae2e2941106cc23206c827a0da83ce2fd823206c827a03695926a583c621898ba1b288de641ab7e42f82e645e8c16a92818a1c39b150f3c23206c9b4e09ecb662a080da30c8eaa09e83ce0d88b2e1f0893a10b9b764028dee217954a6519a4e1af8a5607ba986237442f3aa83ce0d887c22138b662a08c322cb893a2fd842e4029c9a37b885e14e89120f1897e1bf8a1e1af88de641ab7e42b90be0b9818a423917a1ec8c1613784d61c39885287ceaa1f08de23758dee2d9937a4998ee23988e6e63e497f64c983e67a84d607ba05610a9f4d244d85a6a099569168a5607ba98514ed552548950654d942e916442f6dd83cf3aa8b6611a83ce37c954a65195d21af87c639d8ef63b8813aa2f85390f3cdf20f387c611a8bf63aa8b6639d8ef63b8813a10b95ba57e86ca03d853b3869db910bc352962997a62186be386a9090f3c46a48587c63aa8b6639d8ee24899522541a47638686b6717427b697827a0368df20f387c228d900a2178dee23790ae412999e62b94c26c943cf3aa8b6611a87c639d8ee262b8a36726999e386a4b109ec0da56241b308c80026d08002036958206c9a52080818a2fd8df26a183c621899921afab7d08cc232ae6836908cc002036ab9a08c842e0f3853a0628a6224481de25f99aa1af827a3e690ba91698b925fc1de22d9b2e91989171b298b9244eb9a14e8a620f38c020d1982621799aa62e84d691690ae42f908e45e8ada30e471307ba4650f3eb9a14e961a2fc98b908ceb9a08c8b662a083d630c842e2fd853a4e194726c5891a4758c0e6cb83ce295871258683626468b2e62e800e24481de0359202483aa4a3988a1e35c870e0e8a5f1244ca5660999aa07b84d67d447130d4871296280e606eaa491f8c31a0c8a60514eeb9a564442fae69b4d0f3ceae8eca2ea95b427f2458ac908ceb9a08c40db4d480da000827e044842e3c2853a3a2836a111884e3c2887a82c88c62a78bbe2f783ce38fa0a23ca9a8e1bf99f514ec7c23a2442f3ca83d62d98a823c28c3258483621118216207811e644a57ea3f81fe00a836a51598ae6678052135831a95387fe815427f00080da10b8f2a09f836f3c2836a6a3909267d427f0448f0a0da945e62b827e0db999d09fce763c298ae6a38eee0da83523a8945609f8b663778f0e47991f28f4a3da430aa7223785160e1837a2d582e66bc8aca35c89128f3442f0368f2a10b83761f1442f000842e036445b2b1878a3d0442f0448e760dd8f0a517836a10b999e62b836f56fa47291641133c280ffa819b35036d35203680fe000925208c81126d39b166a5845a11187c2213836e4f0445b586845a4f0a3ee0da445b58694724e18b6639d836a62e858e14eaa4a66a8d721bb84590dbc36a0db86fe2a7a0a20f3872d116ce223b891d23a99c31044cb662a08c3211687e21119912a3f98ba66a81120da47e31f1845b2d9836a39d87c2586845a4e19b1662e842e14e99a91d9cd723888eb63b8458f296a51d14ecb4e0d4a45a6df90b642f82e68f4917a8d1838623f8bb603e9b2e8ddaa49116c35251998b210b99a21d6887291690ae42d908e8f48ada1ef83863a480fa3b88d726bd442f30c821222c86ee2c4868d08cea066ce411313586b6815a04e1bc8859036ceaa03fa5b237c82322a08b66116884e4028dee37880da04487c60d88446047a05610ba072137853a188a08a1bc8e160a084be7e2453b6638a4682e44df6609a3e1359895044ca823aa8df296c8b664028de20368dee2138c321f18446044a30682894561f8926625f445b2d9921637c8eaa96c925239d87c23bd8ee237b8dd63848e1a14e858e11684de91d445b501845a50a458f6c0960268f989629c9ae915cd98e660845a65e453b7268ef6137a47600d80264eb93764c8927e500813613586b603e9df5137c75e1d8900508cc0023aaa5b26c182322139b366a1884a5438a46111a0b908cc0026948df2)) (q (ReplayFast.packedGroup 5 0x5e84d23b88e6246a44d31bb8b663b58acaa8aa7fe0af41bb1bb857203681b214d81ba2d9862e22187323a48ece0e883ae3b48aca3df8f2a62b9a5e46283568a884d2922473315c862e03681b214d81ba0e883ae3ca88860ef8b6662b99f6517945669783568a88ea2700869e3fba3daa9c87ba14587321d6ce6270c47332b28f7e77c462f03681b214d81ba0128b661d687663a98ece0e88ed22b28f7e18b884e1cc9ffe4f0462f3df86ee1da8cf6a7ea982216862d1d9c0da06c853606e804a1a78766398876b51c91a91d9c3a22d98a828d18acaa8a8baeac48df63b88d5a35c892e00689551d6c04a6d3469f2d98e6e3598ee115cc0da06c804a5fe8f2a036980109ecb663b841bb012827a06e8f2a06e961a2d393c20bca9c625041bb6d39612221a7163fba3d267d82f23eaa9da0de92522d580e606e9af109ec04a09e97f914eca4295d45371f081b2036804a2d9853614e8f2a0da98ba58688760d5a2a22d38fee75d8f8e8f4916a0b98386aed80e603e9b16a9288fe35c913a6cb453b012827914dc0da11781b219f804a2d98a825fe83bea4b8536234836aa3fa05a1d68ea2667a47e62b453703681b201297fa0daa2a275d90ae3fba3da8f48e760d586eea4b8b662379b4e584945e51598aea9c86c214582820e18b561d99af1012c04a0ec8eaaa6f853614e876a0ef8df2726900a2178dee15c9a4e6518f3a61445732fd83be217a2a27009d761a990ae22395aa1ad8282157869e15c488f607989e32786ae625855e0a0484b67a99323ce983d1dac3be37c9c9a402885e37b876a613993e3ce9a451dac3be402885e37b8df28a89c023fc9d761a998c644590ae157876a916989a62481f298589b228c988224e8d723e7476b37c9986605997e98599761a7c126a33453b14d804a402885e37b8df2485853a2fd930a5e5975e5cd97ea91684d642b90be423917a2b688fe30e97da29398d25f4453b37c8b665e397324c0975691684d642b908e1ec86fa31aa47514dc7c6012d2163aa8c2e2d98a8239d8ee291387c2359803714c8036012837237b920d14ce3aaa73a9bd137c322247427b3ca980106cc0da0009b362fd8202a8197ee37c999221283be32741131af869d036c0da9518111036c002036811209e95826a183c613799921af88668d281b1137da860f1a34a37c9b0637d9052300a4a66c68a223f3427b47382790dbeac28a9427b0db9a5209e960a560a34a6c1818a21e835213799ee0bc83ea) (ReplayFast.packedGroup 4 0x7cb8fea75d87fe34e90ae7cd894292387467d19f2a237923a0448ed6464950506ec1b20ef81baa4b836a562842e70041bb4028df221781ba28d9c026e581e664f41bb550951a50994fd06cc4625fe8f2a60094da5e5900a13a973637c8dee5d797ea08eaaf100dc0da01280021f0803606c8f2a2218f0a562836a8a89e1662b41b3278803706c81ba0808bf600d9a6a5648c5e3f982e6aed9b1500dce762d98a8219f8eaa491869e9138035080db4e39d8b6619f8eaa3bd92461a7a44e14c921e49f93ae500834a635a2a106ed5826cd82023f99a5106cd7ee6008e762d9867e3aa92461a7a44e4c28531012c1ba15c804a3ca83be62b9a5e508999d012c1ba15c83be03681b2012836a21d98ba50999a906ec57203681b214d86ee06e84d21be8ed23ca88860ef98ae5179a5e5159c021b0862e0a046fb03681b214d81ba15c84d23a486ee0128b663b38ed21be836a2fd88760d5a2a23178fee4f082e68f68aca1ee8f7e70846fb0efa92e69894665189c022b0862f3ad8e21134c4d23ca888667d945e697945647083568a88ea21a79a8e3fba3da1ee86fa1d6869e2d9a44e8ba8e4246a44d30129b4e2fd83be2d9836a1a7a2a2ac594723fa82e634e83f6))) (q (ReplayFast.packedGroup 1 0x564403701280da00d81ba06c83be11882023ca836a56488762459c01080cbf60ef8eaa0ec900a13aa9be37c8dee217823a21292da04f9f3a) (ReplayFast.packedGroup 0 0x6cc85e21a8876af09a05012cf2a))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,16128442909),(2,23523794952),(3,102055),(4,16867739158707),(5,472901975265379155712518),(10,105667),(13,17141245968925),(17,10068167992557082),(18,17474099905040),(19,3970782161138707109),(29,55399466),(31,14524141822477),(33,6625675888056869),(40,14595962014357),(51,4439367419224727175),(54,17132521816605),(55,24060665864),(56,3572702457211719815),(63,34150131796),(65,22859012653),(66,9998206727889413),(67,15421639006237),(68,23370949137),(71,7505286945907333),(75,15491049798800),(78,26883465353),(79,19662099986958),(80,8989219897300127),(85,14039614823044),(87,34274623118),(88,6133165420781190),(90,29849917071),(92,27702433451),(93,31854512684),(96,8984889763648671),(105,4830535842255608324),(107,3500891359399975558),(108,4602447108388453919),(115,3718155685171633805),(116,27425579149),(118,4511425704497862283),(126,8353220333226504),(127,11016496292491),(133,14250072158865),(140,1173015567766927892),(142,14179607584911),(143,2290930479854796317),(157,9579574518357004),(158,17144231350485),(159,8599858837792901),(160,88108),(178,46485126),(180,12186470390404),(184,12252775786643),(192,48846479),(194,203411527983025379720301572),(195,16039071025805),(196,31859231276),(197,25146241683),(199,2078525025237789647503),(203,12391154001033),(204,14592593963652),(205,28501422229),(206,25682597514),(207,8598481082067029),(208,19246962976785),(209,7894381188948110),(211,31859234348),(217,4439367835569164935),(219,7261060746520208),(222,37587527688),(224,19253279076884),(226,16309915047562),(227,30252809881),(231,28501420683),(234,4583906197120834702),(236,66975412),(237,8738529486078527),(243,2309344394049402512516),(244,14045654620809),(246,24204364437),(247,2180072683180497639560),(248,2784586084132881),(249,15487425393817),(250,38125447180),(251,8174891275690025),(255,85647),(257,3826278085372490385),(258,3417148868537364),(259,19662099985422),(260,7259960828305033),(261,3091958432413905595406),(262,6626778619859495),(268,11016497343630),(269,13078217176214),(270,15487425658510),(271,45176487),(272,13078081645710),(278,2254401395454641527441),(283,20075359784997),(284,20217631886863),(286,30914989705),(294,26885824649),(295,917867026478157557998724),(296,24204364425),(297,8177644761322117),(298,717063977258822983473187844),(301,22181617672),(303,24204364420),(304,30648916133),(305,30646815364),(306,30648912516),(307,32530856627),(311,14872049169029),(312,1163753641890061099814550),(313,219929),(314,97959),(315,23802224685),(316,2189765415761189050953),(317,45698694),(318,60382375),(319,30915776134),(320,60378758),(321,60378767),(332,1206476806274161824842910),(334,11757019470533134),(336,889523586546417433867823),(337,16797136160921),(338,4185966545633038886),(339,4185967229046641191),(340,23130361485),(341,5786918683477301786),(342,30783392300),(343,7225946844256913),(349,12805221734026),(350,8248834508543653),(351,16103756617354),(352,16105367230093),(353,16105367754378),(355,1750638918863966745),(357,8316454742086796),(361,4402140014942677037),(362,11084274406020),(366,58550957),(369,24336730668),(372,2236207379967984883362),(373,14588946967061),(374,31855302285),(379,31859237420),(380,30255966360),(381,30246252693),(382,4582848597644061213),(387,5850289943062),(395,4494291737770023586),(397,3428939867694849544),(402,62233132),(404,5442533566959079950),(410,30916562575),(415,58550849),(418,2347246724524910654607),(419,7894173419909270),(420,16243075667108),(422,157477),(423,33484819157),(428,23098318353),(435,10524531889821712),(436,11842739051140),(440,16315023723145),(448,15489718099083),(450,2784865531214353),(451,28642218644),(452,1750181518669265425),(453,16248049867404),(454,10774259677816338),(459,25011775122),(461,32527967890),(462,8070027237218475),(463,7085755747341444),(469,3811435706829984263705),(475,3418735590519825),(476,32932980379),(477,4475464103019708977),(478,64317077),(484,5567113665722905),(485,2956081464547018310199),(486,32932979365),(488,1118157802722487996950),(490,6626779710703756),(491,12942928595084),(492,21311373730854),(493,523173590245163783388996234),(500,34274623647),(504,1968079205579958332047),(505,15491452451984),(506,24202294082065),(507,435030630278387442924052),(508,34290103983),(509,13763663172230),(510,17554119163042),(512,2995972832769044),(518,59091616),(519,13081841319577),(523,13081982624938),(524,1804823127164985353),(533,147229),(557,14250076356249),(565,29980718254),(569,90791),(571,99982),(575,24202298039885),(576,11406619797654020),(577,923853091921182337554),(582,3844364161122124954),(585,15696548434117),(586,14595962014340),(587,15695473642116),(588,30240450590),(589,2309849608515594040461),(592,19529358653972),(594,8952938569764526),(595,12393570708109),(597,15833181032070),(603,823619611160608790232206404),(604,5911824375046506504),(605,3027448872040132006408),(606,5912985871642284561),(609,2273154701721233337481),(610,31320001173),(612,17073763355273),(615,31191304328),(618,6837815878693521),(625,16108059989642),(627,7009926146103710212),(635,17144227412181),(637,8809037428513439),(644,31729223820),(649,11757088458443790),(650,22963063395342),(651,22963063393294),(655,27836124302),(668,1750639056302920217),(670,11416648217),(671,19257708261896),(673,3393052224240289856),(678,11970670340647492),(680,4902630614204955153),(681,11276057621851695),(684,49637421),(686,16866927020693),(687,32805067465),(689,16796599294612),(690,16796599290004),(694,21314999447078),(695,8989073444479505),(696,4265291911305801),(699,10071468410420750),(700,739295614446381840913),(702,20217631100425),(707,17553714658969),(709,60378761),(710,1996037588076756799529),(711,61165193),(737,3418729147281942),(739,1533938090377750545),(740,44980010032),(741,2649236575264832241174),(746,7786519121491432474),(753,17281662946454),(754,1839195711235432463),(760,1533514918395656729),(773,24202299085329),(778,25682068111),(782,24202299093072),(783,59095256),(784,17556665624210),(785,30256742041),(786,59095200),(787,33479299744),(788,25028546304044),(790,4474160561693),(793,8989294123900578),(794,8989158971638946),(795,4494255868762229910),(796,605626866688354863569262218),(797,10281058110280196),(798,31861334693),(799,739295614652540271121),(808,19251262140950),(809,20493046666767),(813,8671190866568359),(819,24753123380773),(820,14870436733576),(836,8777844832696984),(837,6203463430086673),(840,2291601657314299973782),(841,46485129),(845,2784039555587615),(846,213789),(848,1107140656280644398957722),(849,4602448570858699938),(852,17484865378369),(853,213845),(856,7259960828305030),(859,5849485163033),(862,4230174511228949),(865,8354875116201114),(866,16314218419850),(868,16178931147930),(869,27702433418),(871,17273598859435),(872,27291900075),(874,6057560544391697),(876,515717428185586969351172),(879,8530935485400226),(895,4602483407068946082),(896,2678969353654309),(897,17556007116450),(898,8738527338576411),(905,28398221585470),(907,8707264019253396),(909,10312394461958160),(912,17212950832818),(916,8175715909410857),(917,1443723641817145870),(919,59064473),(928,14818128023269896),(929,33350330548),(931,2995972839062028),(941,8777914221419170),(942,24997821983),(953,16247378187845),(956,8600685085300936),(957,34290919625),(960,7190405157239321),(961,3536461238472030737),(963,26267917806654),(964,7444245411029359130),(967,34291182782),(972,25010191423),(973,2111701426682226692),(975,7154040715702963204),(976,14112771098769),(977,2310066204542032763051),(978,7298155903778819076),(979,64313509),(980,849723348029407507473),(981,208749),(982,219983),(983,1118156606040701152273),(985,156425),(986,207625),(988,923491852253352173572),(989,201485),(990,150285),(991,51734693),(993,199439),(994,3140005337042775218761),(997,850138490570293909512),(998,217873),(1000,221969),(1001,15487022740110),(1002,3241229961411097),(1003,1533935066317859857),(1004,8987709011490466),(1007,2290541591094637585),(1009,8989158574228642),(1010,22620525571080),(1012,15489449941644),(1014,2996110820121608),(1016,221981),(1017,2713670806944273),(1021,17143954774724),(1022,221983),(1024,8813030826407605),(1025,4259644135578885284),(1026,34290891956),(1030,30240749209),(1031,4087720776577558),(1033,5316995104567464966),(1035,215849),(1038,215893),(1044,17483233536059),(1046,221999),(1051,8316454739974188),(1052,25144677932),(1053,9776969032201),(1054,785430348292074779144),(1057,896255068865249950230),(1059,211767),(1061,5606954471360592910),(1064,213819),(1066,208745),(1075,603208885759505205208625801),(1076,8530935482505890),(1077,27566103180),(1079,14041903602313),(1080,7516303143849202714),(1083,215881),(1084,16243075664012),(1085,15487026937489),(1087,213837),(1089,217933),(1090,211791),(1093,217935),(1094,19252869607958),(1098,3392699677059863567),(1099,208721),(1102,15971963998856),(1104,2236207379969595496098),(1106,7444104811786046486),(1107,8316454204688524),(1108,9857678891561489),(1109,215929),(1110,7081983121665035268),(1111,27425580685),(1112,11980319313541),(1113,1967093105219360811),(1117,181071),(1118,220001),(1119,10488935200871949),(1121,6556410825742472),(1122,8174891275718697),(1123,5849088801305),(1125,4402140015747983405),(1126,13689750181400079),(1127,15696548432516),(1129,5845323887116),(1130,32540548770),(1132,1588262417285526028),(1133,55404723),(1134,203637),(1135,33482183344),(1138,61984432),(1140,33482459849),(1143,211839),(1147,19739567516734),(1149,3417152090290708),(1151,5249145566412317),(1154,23380213668425),(1157,130755),(1158,62212749),(1160,8316454204688544),(1164,31319214733),(1166,64309897),(1167,4421844090103093930),(1168,1317342342434532369),(1171,4259608950401489578),(1172,30118296093),(1178,13491065852421),(1180,21043878585877),(1182,10281065629633037),(1184,2190126127609115151497),(1185,2356454055100512820386),(1186,12184992418948),(1187,11969020128410137),(1190,19257708261908),(1192,14112772938385),(1194,27835062443),(1196,33484296391),(1201,5840366359381545476),(1202,4494255456309579973),(1203,26881104521),(1206,14179603856911),(1207,8809175004834451),(1208,6626779440693293),(1209,4006951489216804523),(1210,3898583210733932676),(1211,6626779440652333),(1213,66711776),(1214,11978433962127),(1215,34156347932),(1217,30252828304),(1219,739042883587415481352),(1220,970258039749507813892),(1221,14595392834112),(1223,27425577607),(1225,17139791923348),(1227,15490522110117),(1228,8811583144565402),(1229,30789702320),(1231,2995146326294041),(1232,15971963998916),(1233,203557),(1234,34289076386),(1235,4258022896404834885),(1236,33479278225),(1237,3392911073898684463),(1239,3535612483677987336),(1240,6133853018201734),(1242,34156429377),(1244,30254907025),(1247,12184993993348),(1248,970257934196391547396),(1249,66684513),(1250,46473772),(1251,32945579709),(1252,33349817032),(1253,2253715536025596480021),(1254,8811305308611754),(1255,6203396457831564),(1258,14521590422153),(1260,34290890415),(1262,3392908721572302373),(1263,7473129860442765),(1265,8315629300946988),(1266,4758337853920645636),(1267,66699304),(1269,31320001165),(1270,3392558813824700964),(1277,2254868888485369029685),(1278,15483263068296),(1279,2051559162755627710123),(1282,4259573763872444461),(1283,3392486784657281548),(1285,33341620820),(1286,17548748609695),(1287,7473198043308681),(1292,19526681647645),(1293,1659615913713087505),(1312,2290928621338243601),(1340,3680010522196725776),(1346,3092013497195602152516),(1348,14038809517709),(1368,4042272049052555840),(1386,21998972983849),(1389,7084174932779660),(1391,10915890115400217),(1404,2642467530827185563677),(1407,4601136489579690513),(1435,6166621318291976),(1437,11965929635356),(1466,1003025860458587750410765),(1486,1206513735508808806535335),(1487,4494291604902610082),(1496,27418237575),(1504,17205419656858),(1510,17479753040447),(1511,30788640941),(1513,6555171309239325),(1537,1116363450764034433948292),(1538,8987433185910926),(1544,19528694905356),(1545,12874072011406),(1549,5439181568529),(1565,4042487292412334120),(1566,1182892662131197601475226),(1567,22962927590929),(1571,17070924277789),(1583,12805221734053),(1584,51730597),(1586,7261129466519695),(1587,3823210019747020314),(1590,17553711513241),(1591,2995144709913113),(1594,1443936741721647121),(1595,9857682921242137),(1596,12874072276633),(1599,2290929309608587784),(1600,2182526808952676878),(1602,2784860963086856),(1603,17141404625556),(1604,12874072011409),(1609,3392558813810020900),(1613,12805193629215),(1614,17072550637652),(1628,4581787969412429343),(1651,1173120569512309774),(1652,45173397),(1653,1206513730503195508882970),(1664,970258356408856613380),(1676,3826100226458157086),(1693,4582205921134403103),(1694,3718157473741566996),(1721,2309886060007189984399),(1750,6554200229294608),(1751,1718684699341426276889),(1753,15208520952974),(1756,14521326185614),(1758,11298450502865934),(1760,14179607584389),(1765,2291251243922446),(1766,30646815369),(1772,12186336434820),(1800,8596278272615957),(1804,16660765957794),(1806,31317904009),(1808,8811238461092944),(1809,30251761297),(1811,19662107328025),(1817,31865277069),(1820,85638),(1830,89255),(1832,61165190),(1837,8178122433841193),(1843,30107057301),(1850,45176463),(1851,61168807),(1860,4131889198145559180),(1864,30646815373),(1867,31317904013),(1873,10317281478887464),(1882,17140195103428),(1885,211743),(1901,17140195103368),(1909,23801714314),(1913,10280714513697284),(1914,18274600968),(1915,16040145817797),(1916,4401293662086260232),(1920,4494221511301360290),(1921,32808217284),(1922,1443442098927313420),(1924,36658510896),(1930,1533938094405071377),(1942,4185192348241666089),(1949,3175539949974068233),(1950,33479275153),(1952,2180937797416389270180),(1954,285751209015147019488996360),(1955,7659361836674353164),(1957,7262022815260301),(1959,27566103185),(1961,8777844836616836),(1967,32527967893),(2007,4258025584266125964),(2018,8316453934678061),(2020,3212344186721561108),(2047,8597929985124405),(2055,2697502222100552785940),(2062,16796192158356),(2065,21998972984849),(2066,5660818100069358106),(2084,12462293860390),(2104,2309849960698871880324),(2122,6909067620293193),(2125,6626778902712869),(2128,13494293440517),(2142,27028959889),(2192,4258096022131628091),(2193,26881365641),(2195,4402422455215368766),(2199,4402422316165802544),(2210,14038809516682),(2211,8811378329066123),(2212,19670830431770),(2213,19662508932634),(2214,595841864647958121852769412),(2216,19662508932637),(2217,25543124622),(2221,25010198154),(2222,16247378778820),(2223,59093197),(2224,15491585845278),(2225,15489718391438),(2226,15489719176334),(2227,30253355662),(2228,5984022706571452940),(2231,174877),(2233,19322528609300),(2234,8847113526539938),(2235,1088250721305268557792410),(2237,32808217236),(2238,1737350825481400819340),(2243,17280321821324),(2245,203589),(2247,207629),(2249,19252876425753),(2250,199467),(2251,5533379409930627593),(2252,17143954770068),(2253,2995182453471332872),(2254,28506688165),(2255,27432946341),(2256,16797136956100),(2257,16797136956052),(2258,65389261),(2259,199475),(2261,49629837),(2262,15973979624072),(2263,3697732239499279),(2264,10383794401466408),(2265,2995972832768534),(2267,52530831),(2268,3986857219226670212),(2270,33484560560),(2271,30254925972),(2272,9893142582298644),(2273,199463),(2275,6838640511356036),(2276,32936921749),(2277,32677140652),(2278,34289608370),(2282,8989294401258658),(2283,15695473642133),(2284,8777913827689634),(2285,64317074),(2286,3681070253720017546),(2288,595841864647956746922434186),(2290,4385324640052536982),(2292,215833),(2294,215863),(2295,30255717024),(2296,24202295917081),(2297,31320004773),(2300,566865534806481813436712090),(2302,17556950864097),(2304,30253334161),(2305,59095241),(2306,8989020060222626),(2307,3811381663634458186262),(2310,3500503712831706249),(2312,15212555105970),(2314,6624293302837772),(2318,217903),(2319,10915477798539807),(2321,34291184318),(2323,33484295896),(2324,13696690890888),(2327,4902701257823887886),(2328,23380884744733),(2329,1750181518664540686),(2333,4602449325162325154),(2334,26488166565),(2335,4155541796699674),(2340,19527753808410),(2343,7982882241049),(2344,4263157299952153),(2345,19526673773585),(2346,11969020535539732),(2349,30256742033),(2351,1996225517576),(2353,2861373215666327530505),(2354,13833995626641),(2357,19731228417577),(2360,19527755381273),(2361,27835048587),(2362,49623189),(2364,3238958593222664),(2366,59093152),(2368,8670227180917398),(2369,59091657),(2370,10915272581729305),(2371,10464724849286),(2374,16247378778764),(2377,4439684908055106198),(2378,1007656318998974965025924),(2379,59087561),(2381,13078217176217),(2382,64317079),(2385,115413),(2386,6147068119103343638),(2387,23932512403),(2388,10281058111080964),(2389,14536653850295825),(2390,65389216),(2391,8949979326524558),(2393,59095239),(2394,65389276),(2396,14595962014345),(2398,19661164658193),(2399,10947106513543),(2400,27836125838),(2403,13081841052814),(2406,1570446770115902140852236),(2408,31729193605),(2411,34290105531),(2412,34290103967),(2415,15147331783189),(2416,16999254146714),(2417,7189451021032068),(2418,15695473642125),(2419,19670831480345),(2420,5987717959399545356),(2421,10104240880494604),(2422,59085472),(2423,28391902035473),(2424,38401764895),(2426,7984500744212),(2427,6677218756628),(2428,8174203811438633),(2429,24202298038801),(2430,28507736741),(2432,7297072974078605),(2434,917894696594268122326148),(2436,3735817411837107844),(2437,44849470025),(2438,16247378228876),(2439,14595962014349),(2440,16995225774216),(2441,17213353486002),(2443,8316454741559341),(2444,11839114910340),(2445,16864779538629),(2446,32944525492),(2448,7425597418674359364),(2452,1163827537165161588665478),(2454,19670830431773),(2455,59087513),(2459,9471478259026436),(2464,11083872014982),(2467,47270111824),(2470,4187377981426866377),(2472,159513),(2473,16103756617357),(2476,3500820990655270020),(2477,4474263800920601),(2478,17140193529028),(2479,65376963),(2480,4474264337791513),(2485,8740317004098064),(2486,23376050819604),(2487,23380216818196),(2488,16315023723157),(2492,16860476164740),(2495,10492233734966797),(2498,3392909138051751455),(2499,1182753896725525078029450),(2501,19662099986969),(2503,15973170384008),(2504,59087520),(2507,21213753879),(2509,22963063396878),(2510,14038137640073),(2514,27836097159),(2516,17280321821380),(2517,185125),(2519,7259957204163206),(2521,3970782161124006538),(2522,23399061130),(2524,15212555105962),(2526,17075375794355),(2528,15147331832453),(2529,28388538203665),(2531,14038138165892),(2532,3898301529181986445),(2534,9997659120350228),(2535,14592727393421),(2536,31856875685),(2538,25010198699),(2539,24270330934284),(2540,37722793996),(2541,24204364429),(2545,87719),(2548,7982883289625),(2550,12803062398519),(2551,4258096021049998381),(2552,28494080647),(2553,8316441823827469),(2554,6626366312194093),(2555,4185967232828887085),(2556,23399061133),(2557,3681071148952526477),(2558,27425327757),(2559,31326309001),(2561,8316454739974189),(2562,13237654550507049),(2563,17144229513944),(2564,31328406153),(2565,27417975433),(2566,32930621074),(2568,8952315788472974),(2570,3418735993173004),(2571,10280714513697293),(2572,923708835992394799626),(2573,17140310936708),(2574,45698703),(2575,8316453928327717),(2578,20304695940),(2579,7895482961788968),(2580,12872058743950),(2582,17556279490229),(2584,17463487788572),(2586,3356245989398175262),(2587,16040144767620),(2591,917783781660757139721348),(2592,7473132537416208),(2594,17484828921884),(2596,58540688),(2597,17070931634752),(2599,31318429318),(2600,45698697),(2601,15973171958408),(2602,30915776137),(2603,11978433175173),(2604,3717098077903404559),(2605,523258980963656271145279112),(2606,10067203499766801),(2608,10280715588487693),(2609,32930613892),(2610,617735029999551124986143246),(2611,4492669680822587433),(2612,14041767813261),(2614,11757088459218449),(2615,16864779537037),(2616,32929827469),(2617,10464725373572),(2618,31856872068),(2619,63530645),(2620,12942929381004),(2621,16311525660298),(2622,27295046827),(2623,15284770004135),(2625,59853461),(2627,6132957785691273),(2630,32930613901),(2631,9857681307480598),(2632,2347246724524376931482),(2633,15406064755247),(2634,16105367754383),(2635,8952236575325727),(2636,5174431337616544794),(2637,3826243861313790020),(2639,30254860821),(2640,15489718126728),(2642,6909075010134093),(2644,4902735617428562444),(2646,7083968774349325),(2648,16315023724741),(2649,8326479101469),(2656,4257989643979802764),(2658,23370956319),(2661,7442766773364734481),(2662,6133578140294794),(2665,19526677969434),(2667,14595961948700),(2669,39861783),(2671,17557085582494),(2672,17556542157982),(2674,16317309628629),(2676,8316454337323660),(2679,29179614350),(2680,14592731589266),(2682,16315023723140),(2684,8988813087564962),(2686,16248977302157),(2687,12402435483271185),(2688,15765803994308),(2689,34146927188),(2690,2032878054890896442522),(2694,8530729728574626),(2695,10068167992557078),(2696,19662099984910),(2697,33473005704),(2698,17143954774676),(2699,28324242140168),(2700,16868814727348),(2701,8326479100428),(2703,8740389080068168),(2705,34156376161),(2706,34143781448),(2708,8951410330992159),(2710,16866929109171),(2711,3391923839000918540),(2713,32943220404),(2714,2273371085609177016470),(2715,2784863249512977),(2716,10915891057019926),(2721,64309892),(2723,5814777597403656),(2724,5814777597415953),(2727,32932194483),(2730,31320001156),(2731,31320001161),(2733,17548610459295),(2736,14179604701327),(2737,7259957204163209),(2739,1857435438436982527108),(2741,65126595),(2742,20081801185813),(2744,20438914697),(2746,1081100529051480631812),(2747,33344805934),(2754,23795670665),(2756,8670639495398041),(2758,59063961),(2759,8989156283858585),(2760,17548607042193),(2761,13698571247759),(2762,2994939356789273),(2764,17144231342185),(2765,59093085),(2769,14179608895631),(2774,4006950936505037973),(2776,4185192348235354633),(2777,4185966820780986415),(2779,17142341012616),(2783,1659615914115740684),(2785,10071464107324433),(2786,59060881),(2787,12871922950798),(2788,13081841054353),(2790,34290890399),(2791,11686650724760081),(2792,11757019067589134),(2793,9998206727893516),(2795,7191376240384649),(2797,17139791915668),(2799,2995972833294873),(2800,34290891963),(2801,55452670537),(2802,5851778945556),(2804,21998972984877),(2805,22962927575566),(2806,4474699276319),(2807,4902700979855825932),(2810,37732252720),(2811,16797807241881),(2812,1178012975165693229614230),(2813,27418237485),(2816,8316453933619245),(2817,27418188301),(2818,17144348763794),(2819,4494186187607598738),(2822,2165429058339360262),(2823,32930613805),(2827,3608941878620525188)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32178,get4 s32178 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32178 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f99a6909cc3821d98a7a09c85561af95c237b8b76663a2be60d9981155e98a0ef824600d8dee4b6840e3fc8f9a1f58b768af8556627a45e6254557a6283be09192da1038ff23e68fee8f68002155a45e660a43e68f4557663a43e69342730e0876629e83be100824695199aa58686bea2e81e62dd8ff28af8f9a6c5818a9179e0a09c9b2e29780e66bf8946a2da2cd0e0c7660e08df22ff89ae5e5975e37b97ea07b86be2878b768af89aa5f68f920628a4a2bc89b243f855624e89e697688f60eb8999287c24600095ae115990297697d126bc112ac68a1e26b8a2128cc5ea0a04a236519a122f895d126bcdee2ff9b5e57095d658188660f181ee2378f52adf90ae0a0817a062910a26b4a1f2c389e300d87d526bd60294b8fd257e89aeae849ab37ba2be5fa97da07ba45d25fcdbe28243836008382ac696190e0c76669a80020bd8b3e0d4838236a860e3ee88f634e83ea05e818a4359b15245c2e603993f91d9e54600d988e1d9ab8a560476795180366238b76245a54600d897e623453b951853a1d9800200d988eae295823c9a54600d853a1d9988e2dd89178af9b4257f9b0514ec53a245491f6d98c45245c036951891e2458a1e1d08e86278844a26a884e8314a1f1d0ab8a9b549e3245891e26feb8a53649ab2c38933ae29591247c0023c9891e24580021d0a54600d8e8624c884e26a8306393a0160e8a0c526ae54625feb1a5fb49330008932a8d818a6c58b0e5f6493395197ee9518b0e6d0491f997891700d87421f3404701181f2181c6063fc4913974a37d223c6ae34d4877450883921aca4a63a436b0da89a9212c28a98c47ef33092c51edca4aa6541433be81411e7c06231d47973bf90011ddcbfe4a3476b33192791d9e96600044df2da84dd05acbc205a475b3cb800100dcebe00d44f327284f11d5ceae5cf47332d687551c2c0e6ad8460b3018b5e186860a056a7651bee28e9d9467f1c3879e2af46074458531155d7ea5f497da31f975d14ecf2600043b791e932d036c8be036423318686063708585057c78205741b31baa981057c7868bd400300d815e0009b3d057e54600d9b4600d8002505815e06c80366a441b300daa4637c803605783b606c853a08caaee1af83c62fd8036237ab7e42f818a45e855508cc03656341b300d8bf608c82e60c9aaee67e81b269945576c48c16a8f453b19f80361be823214e8446a9192160d88c322da8a8215583260eea8fe0d8844607faaee699946a62da41a135a092953453b14e80360578e0a1beaaee699a29675d90ae2a946fb00d869b37c92f519fc00200d941515cc9be1c3890a0c6aacd057c15e155c0361f2453b00d97fd14cc9b214e415f00d8532057823200d85560c985722fd97fe4bd8df26699a668a88ff275d8f9a45a867e5638ade305a9526be818a1c39b1119fc036057823215597fe4bd9a668a88fee8f68df2669887e0ef83262da8a8219f87421f78376000869a1bca8fe62d86b6135a47e8139fc21ec8e9e0eb82c61c6a32e77d469b00d815e5ff92f6699a2a275d90ae37c99a621f828256a98b515cc0360579b4a5fd9a5a8a89d7642b8795155c0360009939057c03605785333c292f5057c0366d485320f5823200d80023be88baac8a5b237c815e5e08b0237b81de00a9b2a505958eabb8fb20c986be39ea4662b19b1114dc36211181fe1ed453308c80360009b32513944a6d28b6a0c988baac8958637c8fb2666877637b8e7a6c88ac6a9b9b09134c3c6155abd110bcea23bb8e250dacc8e32a91a908cc0361f54203881a1721e1877e1d78782135a226848a1f27fb92721a6aad906cc6fe21987ee08c40db3198dfd00dc0020368036951820206c836a79e95820efa34a6c18fbe694436b080978a5cb887a06c9e7a560a34a6c186ca8b0a4065f39e122a8420306c9e7a560a34a6c182025fc836a37b97521c297dd0dacdf25fc42033f998366958dee69041b306c836a95197ee0ef9a526648ea263341b39519b4206c8b7230f8bbe2ee8eaa485a9be3758de261e87c506cc9320daa54608081b21f1420357c9996695a4d662941b32dca44e30f8bba951ab368d29b063aa81b24858f1e8fea9be10b8e1208093a510bceaa3b88d6614c87c50dacb7230f8df22efa546acd842e5fbaa520da943a582943e3ea84d267b436b2dca44ea9483be307a34a6c1943a694960a50fa9b68a88ea23ef8faa3fa8fee75d8ffa56099ee34ea3d28f690ae37da9a60fd87be2379b1a628828205e851626c836a0e19a862b490522ea442f2dc8c3e37c8bbe951ab368d29b065fc9446510960ea948faa67c8df66c789b210b84d339c8e6670c442f0ef9a568a88fea34e83f605ea34a6c1a9a6645aa525839d7642b88de3fba3da8f48faa67c8fe6560834a30894425118b7291398a60da9a8a41490e22b48ae693183850dac6ee74488461589f5e8bb872243442030efa2a23fa9d7634e90aea6983f6237828205e86a606ec846186861212c856a15b8c71) (ReplayFast.packedGroup 6 0x7da404b55a804a5624f0311f9e02a464eeb48e8ee13b9cc328a64ecb4e1945d3b0c5ca9fc4eb337b802a3788dd69028c721fe4c5b316aaed3a7c02e15f4c5f31795693a4cdee00a8de23758c2e4d2a40a8ea8a8a5ce4e8b08ea5b20c04e7b82f851a8154e4f3939f561889f4d393c62a44a4e4b09b82627c24e3f3478cee35d43ab0c08d9aa3e83a9389df4a7d887467c94e0b2c49e3a0979d71316ce0a1ad8c59382d56a1ae81a9354cd526ae4dff58881ea52441ab3169871068c0960298a19001c1a200181a91a0c1661a04dfb1f08139247c44a247407f01f9ba936ad6d6358d70e3ca971532ae01279f89de8014ca7867a18e2a59fc9327e54697e4c8f7569e422779e3531fdd5a09a84b5095c256756824e75c45971848595095c2560989e710d9c13204e8b820d94c7714b85168654c5b31698b5319dd2a7458a966fe4c5f5638f2e5624a9b34a8ede2a64c5b3cb98ad310de0e7908ca675c4bf32d690f12f8e5da95c4bc30a7a0312eacbaa777852e8524bab149852278f4b8b64985221429df92d6c29e82246831a0a9992c4c26e0959f6d2bcc0820a8a8492b9c5b61988d9a15e4ae31988d9a2b741a70698f7aa0b41a701b81a52b7c5be9a94adb315a6fd11ecd1e11e4ad30eb84692b3ccfa1799b992b0c1462b0407301c826a275a66e06a4ac30948ac102ec14611c80ba4094ac325789d6330a8312a9ccf69724a9f523959603c96512a6ced232d4a3768a9966135986d288cb4263b41bb3788dd63be9e02a1690d206e4a1fa4b9ada22a9a2926fc9bea1896ba21e969d26fd6b25b688925a848bf2ef8bba22f89bd278c9e221988825ae49e359e886e5a549bf9708f1d247c36224749af26ba8b207981f255749af53297b607b974d26ac1ea52a81f252441eb07981ea5a24587076858524cc18e5bd48bb103947d21dc3caa4c47bb0008c026ae47b368c97b11e4ca761dd8ee62ea476700094ca06297b1041c1068304087830808680c475b020ac2d1c1d8366af46ff0b5a79d1bec3066b4460f7ad874a7be4557000855517ec58a00081d27c585570618192556454322bab2914ec74e1ee44db2a086f9134d86260d986512ad8366b1440f10394ee03e9555103c0f203b985d011e2ea21d4003000837627840031d6800100de1d6895863a86540031038df2000804600d9a5e316a926abb400301180025fe449f786824a7d644030f5849d000c00237c840d000c75a00043df01eaae9060c11e94a400300083de10381820d88446ac880461628036214aaee1509a8d060c0021008182000840e162941a10ec75eaad8141060c40e000858a0608403011958a0118036abb9a5e6a388620f184d22e29435060c3b20f588ba216aab620e410f1d7a54d000c75a0f780020a084460118036abb86f2697887262b84d61ada08e13aa04d005cae2542a615000c1820f7804669784020118036abb9a8e56288720f186be23790ae42c90b64238d3a355915640ba4a662b80020119b0e21c8e9a0d686be0f1945a51487421358ada1ec870610e810e2ff810a608817e3d2900e0058ec639284a9005cbfe3a6801510ecb6a0c9870e2b19af2391a809005e80a2a68eca3308015100c04600daaee67d9a8e56288721bf86be23790ae42387b213598ad060c3de0608046ac88401060c2820119a5e0f5804610388ba3be980a96c97820778dee2c08b223ac836e4d2843a3108182667853e358958a6c9887202f86bea9b864e6c390563d6abd66bc8cd24cd443b050853e667958a21c86be6de88dd103c046100c0364da435b13683590f7c0460008f2e584435b0d687bd0c7cbfe3009b0509ce57202893f9011c0023c9827201183de37c8931011c3deae282720c79522554843a64d83de24c83be2dd8dee8af92da55f957a10380463fa957634e94320a09552489922a100954a230abda1fe86a65e7443b0f78272ae2ab1a53643df0f7876629e843a37c961910ec7660c783de64d8d6e1d983de1558dee0c799360ef95c258181f267395b90f7c31e1d997a614e85fa0f7844e22f821210e453b0c782721d99b5a52143df0f7831e1d997a6113a722711a4020c78766951800214e82f63c09a7a0f1918e2009a3514ed60657e96022b888fa2908ec6a4d43df0c782721d994865549522938886634e90b223786b6541431f09c83de24c8df20f7ab8a00082720c783be548954a3a6a47e541431f0c782721e4431f14e83de09c831e2c389bd0c7d592600947267f831ea0843df00087660f783be29e961a37c95d25708e9a91f95b9155d9aa63796190f7c2721d9a546000879217e83de3b0860e155975e56b979621c83528c98fb642387be1359735183cdee00a948648994da552835218388ba96c88f63ec8b022c8a2bea80a88117ec2721d99592600844e711a72217e479337c959243d98010f7c2721d983de155879256b455711387d10f7d48692795490e0cdce50781be0f7431f0c5831d09cc27237c83821d98a7a5868b768af9b16)) (q (ReplayFast.packedGroup 6 0x5586ea041861601681c6074863e1908f1a16784db48e833e28489d2136459f30b808a3d68365136cf9e107c0026ae433f485847e3418eb23df41d330b808aabb8e1a3aa8f5a7a98af60d941c7041815601686ea1859052190808a2b4a84a957405b1ba858a01690525a48e1a00099665458dee422995e295a26e147902d016ce1aad981c68669eca85a902e77ea19232e805a0528d7e2768db1071c51e19141571bd810619e82821bd8616630909237c81566e684a2340874207192f636a8d523af87c217e99d232a813a2568d79055c6f60a08df236a800255a81867569e720969f09041cae205585e20a0810605585e2025a8e207484be071c6f637c98c24bd8ff61f099d203f846a0cf415743681c638686f6162907e30b8dee4388ebe3aa8156070841eab1859e607863e40dab662bc83662de8b2e032898294383a62ab441f07186f641f8e1a3758dee37890e20558ebe30b858a152981e136846a11887c20e883b24028c2a107863e40dab662ab89f224d4aaf429a142779901242a8c523528d1a86644db152981e3aa8ebe48586f616284daad18aae3b88b8243aa0312abde024279009136cebe4159035055cde237b86f61628e1a5d8a75e13680820f4a50e07281563bd803e2bc8ad21f0a3b610c83b2402883e23044db5d8a75e3aa8ebe30b854a607863e19090363c590ea2e08ee2415ab12255899ea378aae13650eb11a9055438c72606a507f38687264f3494b2deab6e44e89491c9c54a167cad23d541c738686ea37c82821c9859e4f3907e02081c67e283aeab850db0a986f248850c73b9a3c1430de0e18e9e31422de3a756825275c45a389da1d61689f0d412d0c6899896a78d46431909089209c82641250b7430a2628999f068639e3641290b5430c99e20993ce37b90c289b84b68649f0a330805a4e050c34319875209c99e20990c26ba50d70aaac01430d0c6430a26d431c95e2589e3d430c4b6147a19140cd03242f82527dc85127d250bf7ad85127c350bb79c9f4e7dc904e7d250b70169a01429ccba331a14d167c59e89d4f830a881393d5e032815851282f4c533d590aa3528d1a3e08c51427c54a30aa03206a8ebe415463f01d9bca18f9c9d415e0be770a0563469055191dd7218f9e0d190c6427d3863a7d54643191864285a508b7d9a18a18fa1c940de10a83c863e7d241070a98105209d04a422882686649d3274a27240d9f11424e26a7c185a2873508b4128c8e147a2762779f0d420cb821f1504f3468cc6352a756a0b454b41385491c9c726866459f852859e875504f413907f144851e77750634b6975d415ccc614a9d461e7505365b999e3ca99a9413e14a78f850e8654c6f2a08c6d412e26678d851e863504323e80fd40dc9d689a4617185914d16ce27285185b27c250337b282527d349d3a5289da2749f0540be19277e825a7d3472783c859e85a456338885621c98df273ba16e3c0d6663c096911c9c72695185623e6a34a3598d722499027a6ba209408cc0a8ae500355a958e3c995913c0c4d65aa47274008daa1c98e2131cc45e82247273e78dd63b08dee00a8d663518c723c087261654f033788dee00a8d663758f023ac93d531ccec23788dee00a8d668ea8eaa375869231c90f1405ea4a6bc4ffb106ac19127c49e7b94fc30969f593e4e88a5934ec311f84861a44c730568ed631c46b71a48d9a40145631ad8df600a8dde37a8df23fe8f9236a96662dca55a30f8e222ee8d663b0847e46a8f524f5aaae8f9859615891853d4c47e8ec9e021d88e413b0c69243c86863f04e9300b801e04d48272779ec91adcffa3e488268d28b72ae2a54630f8e222ed8d6635c89263a4969259986b65af96c256696ca03e88fa84a9e365b1808a9d281353a4cf92209a34a3fea5463888d6635c89262dc8c3e2ed91ca956869243c8486366829e3b08dee3a48b8a594965a595a12a5974ec35998e0e2e2a74a13f48273fe8f9236a9692209820a3884eb31d8a9f1161cd021a78ee22bd8585082c47e4858dd635987fa08287273d48579082c47e4858de23598fc637585963c093d674ba9f2a16872672688c206b820a39345873b08a123048585209cffa36a92163758f921a490f2401815a9fc8f42388817337b8172af088263be84863788dd630b8d663f18eb28fc8e62304500337c8da9161c1724ff85853fecf923fea34a0448df637a8dde00a96664008e2211f8d663b58ed295a8cb22ee8e421d893d6aab8c7e52d50031a490f21a1815a9ce8b893fecdaa37c811131fce4a31f4f933e78ffa37c96d659986ca3f78f913fed6925b58fe71ad96653f7eb8a1f541133f7811252d4fdf59f964e1ae949d3f0c29e2e24fab9c8812e8af4f9f5b597123cb970d3e6d7125c58f265b54f9352c94ba3c9949d3e3cf8e142851a8524f8f83c85268654f8386489d28634f7b87486228644f5baa18ef53d4cdee00a847e3598de28ea8ed63aca9f200f856a1d8872d3d2e2667daa35e8634f3b7c1824e) (ReplayFast.packedGroup 6 0x2ec0fe405904213ca20a7c1a18e8998f3a02e49372d98e623b848272099e711c9c0363848e161c948e737c838922edf5a094a20d209dee60979f091f6c41a85ba11e413a2111c9c41a4f3424f09a824e7db47131c487268838e4a78e4727099826a78647137b98e4a75646fb0228cfa11f84c6a0d8eb67a9405b01686fa85b407f01f9ce51bec05a31d9df91b3de7e7c18a967c546b731f9e1a7b9826688346b36a98a426b0465f4b88281191e14a7c3859a875463f0a086b21ab94ed106cf8e85b841a88440870218b8a85b4563aaa801a728447b2eaa11e786852a884403718f8e2218f856200080360ff8646165847a0ac865d191c0361918df273b464700da7c600d9cee18f86924f59d2e16280360ff8562000861e1ad82464bd93ce35c90162c792f619180fa1f095ed1adc63e158800200d956a2c7854f382854e786465f0959569191de1a1b38c41190cc823218e9e13f463f239803516ec40e57b449f36d8c5636e4257095849d168cb46421458f2f992e605ba2b5161d2f637caaed153cfc288344db874a7e67c2445b89482667c041c718e8c2a896417325aa271041d516000949100ec6328d8847100dc0363888036071810600e81710d9ce4e4d5417335c8562000986e05c985e53b8a662b4a0b9082c08aa3141c700d8e22041803a00d81c605ccd72158800261b931a61793ce37b8df2619980e293a20e08290f21a486b69fc815a3d08171071cd6635c8ec2158800261b931a53b985e299a0ba4f3a20e78e8462351842a2c4410700e81a9036c29e83040c33b48edea1289860d9405b153851a1459e3d00ec03638880c200d803a86680da3b0845a33baaae1d0923a041a9061d8a19e1659eca7f2a17e01a8e2a47281c6366a7fe2648a1201688ea3d48cb1116d0f283c829e84d40c300d803a85ba19a03685620009dfa2e28c760419eca16b82820308d726ab80fa57b87c23df92a216841c7867a18e32989de3cd410733ba9060259d2e4f585ca06faa8616287421d8a16a867a17e35f8cca38a8dae46891ba3968a924678ca5030cceea4180361588002030a19e0418f7ea25a03a1f641074bdaad633b8ec23ac40c31e387c900ec0363888106071923a02280363b08cee70eaaaea4185ba1d8845a35c8ede3b487c204d803a03080ca91d8c6e2cba81231980fd116c1c6041aaae1d88cee48e80363b08443ab5a9f24bd41c700d80da04181c61428bc243c41c73889ce63b085620008bf2022aaae0718d723b78ed21f081364fc8c7200b80ca3b941c72d68441041c0da00d8086158800204184da14581c60009ad62fd851a1459e3e35c9aae33ba9067658ed63b7aaaa13187c257b9a2e0bd858e6b4845a6ae44db1588002786851e8848cee35c8ede3b5a9067fa9aae03e95ee1f08f7e6728aca1be41073b085620008106146851678f85864bdaad613681c7029809628481c5136ccee1364587aa1878e02980968f992a2071cc8e6ae410715880028859e1a147a21207192f6ab5858602980962848105161ccee3b084db3acaaa9071c002aa1878e02980968f992a2041e20a1369ee5036c1c60369dfa2b4a055036c036071a16e04185620008c7618f8cee00da16e3b092f6ab58c5a036846281541c704180360718586388aaae35c8df9161c56200085861908c7e55a46431588002786851e884863f35c85fb55a80f66ab45871588002161851a1459e3e4f587c211a9dc1161de1a147a2124f58d721f0840e57680f622e444315880024728e2226489d22849ab9071d2f637c81c5041c036041a16e83c8b8a2b4a135041c03602181060218ad280c41071428ad282240872e293ba847405b2eea30d00dc10600d805a02185b663084421bb8a1216185fa06a458716d86ee62f8efa6308c2e3aa8e1aaf08d9a2b98dee16145fb3e781c6000a19a7b285a386384db2779ab9110c6621bd4087021833f59981d30009871021c08638681d1071eaee1358f9e0009a2d021ce1a1c9405b00d810602185b66308059021d3ce04181c61bc80860a041d315282aa3d541c704193ce36a800255a81d23b28036121833e07186ea386854a394a5a240c8ad2a39816602fab0aa43a5360cea87d0cfcbbe98641d336a8d520629eca38690bd021ce1a15282aa02141c70a086f6196865e021846a11881570d8844100dc10600d86161bc98c22848282424824638685a233090d642d405b28489d2354403704186161a981561ba80364f3981e06a8dee599800253b986e6198712295986282e8a12071846900dc106185805a00d808a02f81320748f5a13641d301681061858036022a8e602f81322df92f635c9ea62c88996071c7c23df403701681561ba8106185847e17e8e1a3758de237b921607181d23df8036780833d00dc03631741c75a48002659951665781c629584b6147a26d17ec05a05586ea041905236a800255a8e1a00dc03607141d32848825071deca77e826686440370718c2a430851e00d41c782f851e770405b))) (q (q (ReplayFast.packedGroup 6 0x43e83eaa4fab9d31fdb06670a9665ec4c770ef8fbd2b9caf22b9822a5b59abaac697c60ef8c733ef9a2d2b9caf22b995ed317e54615e4ae72bc822a5b59aba062a5462b98579316c15e15e4ae72b980ee61c45f31ba979e46a422b997822a568800257b422b08a85f28af4c576239701314e2be310cb722bc47f315e988e4bf43835c480026b7422b08aa5468af8b722eaa7221138b8a37b822a9c8844e8af8b729518baa2e28bf22c0a52e1fc83812ffd6fa0009ac92fcd7c62f0c002590438321486f27a7a33a0e047f321187f296b82822178d6e5b596fa5aa888e5a44bab62397052e2cf9a00088252dfd61a3c996152d6c7868fe47db5e687d92c7daae6bf8f266be422b8d28229248c3522189241212c93e03c8a5241e422b08a8dee212822a94b8df26b795ee55a88676b29aae65b81ee6409a2d212c22a37b822a94ba7228af84562c0a5b21accdf217ac0025ad96e256894b65be969203c8a5221986be07b930d08acaf26b88b1e37993063098c0a8af8af631284562bfa2ca089822a0588d924cc8af21ac8efe4fa89b6a828d4236f8cea248a51a38885ea21246b32bca5461ac85792c7caf26b88af2400a54615e8a7694b95ee6b79aca6ab8e963d7835268b4af300092fd080c6ae0804ae757b96d60bda4bd1accc0a1ac95ed0dfcb420bd837d2b0d7ba00096392abd54e00094992a2d4ca0009489287d7ae000962d227d55600094a1226c89e226974d281dc2282b875280b49db098826e7c649d376ea09a14aa0291f6c7da6b849875f188aa68b47db3ae87d923bde861d19efd239c746892482757b8a7a5f1467f6ab867e6ae47ef0d487911f6e7da5e147930bda7b244647133a6a5091bec002221887a58946b35b58bfe0bd8c1e2149a723738eee0f183f23f58fe240e879119bcbfa3e5465f8889eea0999e1d18fc25e09a9d4d173c26679b459f0f19a71166c7824fe458f2219621161c002568457b62396c900ed6c65278a4a5b0403700d83fe00e454f00880924fd441b0128d51104d04a20941e3320841100dc03a726803a19b803a1068035012d042405403700d8df2153804900dc036385803a726803a37c803638481e248693ce11e841b0319c71104cc96374424336385ce33e8579078c03a00d8d3238588ee38482b2031a8aa37c86861eb86fa4bd41cf1669d5906ec00235840bb1ac8a5a2919a9d016c0661fb403b00d80ba37c8dee06e805a00e81e23728dc607341e302e8dee37c805a00e803638481baad18e16090841a17692161fe98ca276981d00ec0363848e16090841a02e8df201685da06e8dee0d994e26059812295a20e7dba26e85192ee86481e2331803a3cb8ff9090c0ba00d805a06e92163788c2e360847e33e809617f934a8ea8dd22a28a06838405b06e80ba37b8df200d8e1601682421eb841200d8e1609087ae384841a093858d090c05a06e80ba00d921637b8df23848e16360847e33e934a90287fa2a28242632859e16144cb2928a626b0424302e803633e805a02281ba37c8e160938242131405b06e80ba00d921637b8df23848e16360871201684ca1eb92061638e8a73a8dca902458f02e8df206e94e237b94f653f80363848e16163a7aa506863e9c294bd163c58a37394f22b944cb00d8e161c481ba02e921637b8df2360847e33ea40a1fe84ca3a298ca2768105132c03633e8e16384805a1c481ba02e8df236094e20d985ce15e4243173836654841bb02e8df200d8e1238581ba090921a1768286106858d090c1ba02e8dee37c803638584ca02f829219782421eb465f00d81ba02e921638484ca02f86fa3858292161c98606a44cb06e80ba00d92163788e123858d820ad84ca1eb841a1218586239802e00781aa3aaa8363b883ae78087c5161c03638584ca1eb8486384841a06e824602e92163788dee37c8d821628dca37390d22b9981e06aa40aa138a1e3af893600087da42e86e23d28aae2b09ec9132c1ba02e80364858de23858d8211f8cfa02284c613285ce0d985867808eb106ec0ba37b8df200d8e12385805a06e921a1768af20a2981e274865e373a84e2c4c0025994af302e8df200d81ba1768e16384805a163c36660741bb00d8e16384805a02e92163788dee37c8d820ac82be2bc87ae1219cea0c081663728dce4348fb2365a40a2a281aa24d81ba1634af311f8cfa902a3aa1fe842a6e084c613281aa06ea9bd090c30205987d20904ae78839f6e89ba35e8644aaf18c90b9287e21286586327dc458f30b83b2304858e40249db815a08a188a071274cf7a88348bb28797bd209e26e78e896689844a704ea8e62de84a5166de0e1669ddd093c82609388b91f6c7da7b9499302284c9261ce7a8224727032899513cc5927c240bb00d8e1202e92f63b284f202f86fa1c940bb00d8e123858d8223b872611f8cfa26185fe1738dce4bd8366354a3b241491aa24da5fa02e8b7a3ba899d02ed01602e90427da498700d872633e9b9a00d84f33848e1601693cd) (ReplayFast.packedGroup 6 0xdd870616646b3000a5466238a7a57b45eb17aab1a2fc45eb08d8002316823600095ee1668bf208d82f60578dee17a9c460008bfeaf29aad17ac23600085ea63d884608d800269c83c668b86b255a45eb17a8ab1080cdee0008202571ab8a54a45eb162885217a8236166815e1be877e2c387061c644ab00084aa559477f08d8002497802a57a46fb17a8236000837695186fa31593e200a46fb05785ea08d86fa29e871b08d80024bc802a5f046fbae6838117ac58a17a885119bc66e2b045eb17a86fa166466f000866d1bec15e08d80021be870737b80022ff95ee60dab8a55a46fb2fc8b0e57b46b30d48fad17ac3763af859a08d8002951857a06480021fb9a2d00ac15e37b802a1be459b08d800208a9ab908dc59a08d841d166c59a08d815e21385ea1ac94b24ec810652294965278dee52a86f70448d351acc59a5aa822a057823621385ea0ec8dee37c86b21c189aa0d5871a228a57a75d90ae81196d21bd96c51c6d68e5a286f73aa86f51c1c15e37b82362138df25aa85ea58a96365888a4a1af887207b8b929cd46f726ca8c91acd6c258c96e65a186be34d45ebae69711166c23621394b6057822a37b8df25bc859a59096d659d8bfe292a55642b88de1af9691166c15e3af82361f4844a1f344172288415005c8fa2ce893e005423708d859a0578dee17a96b65be96925b583ca22581f23f99b9517ac23621196fa5a496d65aa888e0a0459b37c815d08dc6f6590a5da0578dee2068ae608a87d221482361bc86c2a6b96fa5b88a428334237976823617a96d508dc15e37b98da247859a02fa24608d45eb05787d29768dee1ac88be17a46f71bd844e59046f71df87060578b5a4ae92b61bd4707057877e2d687061c6844a0578b5a37c8dee35c802a04486f648b91fa4af92a624892ad1e0c1ee2928a7e3ed910a9cd477f1c1815e52d96425c496b611296d656896aa2188df25a486be23790ae4238f021c446b305796d637ba4061ac471b4a592921bd4707211815e10e8bf11becb5a1bdcfc61e1875e8e646cbaf18c8d1b1d13e2e89e8d0f0cb1e2a780f6567429b1f08455080c00267198365da415f08080026b883c2080815e10782991b0ddeea588e21107eb8a1f1429b08a829a107466f1c195810a6c29a2fc43cf44f91464418fe296643c3ac687c6057c9e61f0815d0a6c3be0008c7255a415f08089e6057800208aa5460f0829a57b80020f38ac26a89a260d2a65a2d58fee61aa3d2a4743cf0bd83ce19b83529ada366287466f00097862009a19103c0022fc898635b43cf0009a1e9ad97b10f0e546000822a115a5da0f383c256995ce51f8c7657743cf0008ac25609b0631d9a25057c22a0808002279935205783ce103947e577818a57695de51f8a5e57988fa04e95b203d9d629879e55103c15e4d4822a00083c26c195826899aa261a8b560d48ea2307800245494823ed8fba6588d3a37da4a66af8b9a90343c308a87ba1e182f61d0800208a813a10387821d7877e7649d8676a8e2a336a4f20de83c20f18fba1c68d3a8d383ea3ff8556a3043cf279815e4d48b7208a8d720f3878634488529138b2226589a602386e2129919e388a2ce32186ea38342035c582025b5453b03e95be9a883850a6cb7279ea546956822a35c8d122c889969c786e20aa8e21080c53aae2866e08086fa1bd96aa5ad96423a891ee97842031f195a22798b7214e866e9cb8c3e2eda54621186fa1f7822a5bc97060a08b421b0a9ae5b882024b286c65be8df6379a74a23484fe3c0a1a1080cb725aaa72e30f8bb695686fa2c88eae1b196fa37da74a28f88d25a484fe0a682011b1c6c603e96651b0d6aa35c8d125998b221b0a71e03998fd19bc9e64d4853917ccb3a19b453b5c594b617c8ae627996d6568ab1a5908b8a5be88c65b8a5465c1a55a22187c25a696aa3a8835629783ae0e886ca59990ae42c80f64238d56768853a4824b8b2218a4a97790ae1b2c8de1b29665231e55a2dc8d720eb91391b1cb563f289710bfcb560bf45f352d8ae6279822a1b1884e214815e2e296ca5b68a762d08c1e17c96be29780f223e96a226f8ea20d49e8a5b18c9637d88c5325de4e95ca27d17cc15e5b28b424ad837635c96a25938d125208ea617c967d2e2cb8a5c28b425ab89be59a86caafa91512e2d70621ecb425aa96661b280ee63f46c75b597160dd89e62e2837627987c60dd88460f382825aa96e21b1835221e92412e2c4569564b1f0dd80ee2a746f73bb96b50f3c8462dc822a9afa40635c8bba30187821d78d129538b2a2c8ab6e26586e20238e220f386f52b9c22a5bc48030ef8801279cf9a0009ae23e680022b99002ae2a54615e822a1ee9aba57b82f62e28b1e4c5a6da44c89e663d8c9669c88461f34c9729d80020f18eee9b08f1232997c5279c2f69b6913e44180020648c962e883be27997c62908ca79009ac92e2dc462e24c9723e82f61dda2de9e642ff2fe82fe23ea38263b4ae72bc8ae66b84c8f0628fce)) (q (ReplayFast.packedGroup 6 0x28285da283421716ba20d07fc61a18484b2174418300c87f5048cdee5fa411f22b8d6d046c10a4b740e3038853a1f240e330d8652ae680024fa8c364bd80026b8938630d86ca194866e2e0836230c8002038956a046982622d81de6b28a560478a821f8812235c868e0fc8d5226c818243e90fe442916e2898ad697d418312aab9e23d8aca39b91a9048c002038956a0468c36194866e22d9aca60981de40587ea45a910aaf5411f0008c36194866e22d9aca295982607799ca2e0aa060c1a68e97b916a23d910aaf58a2e405893a9ae411b00080e255a938630d866e2e083624149a2e048811a03f81820479015060cc3619493860f5891a35487ea4608fa21aa93cd046c0021b299ca4e1866e2e0836230d8306060901635c8dda04693422a388f6940a5ee8ec8a622438d51060cc364148b82299a5ea391a44e4f384fa135a05e0e89fd1048c00219b80e230d9a2e414956a4e18b820d88c326b2812203f8a82060868e0fc8d52a9b86ba4f3418330d8002405836a45d87e9038c0021b299ca4e18c36194866e2e0836211181feae3ab92085991203893ce1a6859a68b81de6b29052a8184d60c181822918a4e7e18d5240583a6157a8ce63d842e6749dd63859f89060ea060c18b363a884d619b84462fd8c36425aa722ba8a2e443911e4458d3a355905a47aa4aa15c85ea23d82822e99e9e0fea95a106411f35cabf1038c3d695f836207fa85220780e204781824b380520e9829695387fe2088a85048ca5607ba68e45a910a4778a2a2e785e9046cb8235c913a048811a014821e270a5811b2c7c219b46b31bc91bd0fccc0e2428abe0fc8e6225f46ab1ae8aa10dadaae6b2987e65b40e3932831a049a17a0d884460478b6a07f836a1a680e11a7d80618640e3014873e038469b30ca83a6dca8fd1a3ceae949467f25184a519bc53a1f14653105803518bc9626a645eb3a888a63c3459f1bba805166d96e2299a2d15cc6aa194453b042853730d8035139c10a32184b23729e81005ca4200544e3144904d0fcc8f20fc43df1d383dd137c00227844ab3a98935127c10a38b443b04287a510bc10a2164417042884d103ca022a9440b23584e1101c10aa4843f313785710f2c51e4c441fb07ea7a10e1ca5a555410b00a810a12a415f3bba5ce0f28fea428a049042c10a05782376b880025c5415f0578f220e0415f1f08f2a042802a4bd95ee68b83525b58b4e0e1815e26197c610383be8a4840a6b49d760b9916aaed9aba23f8df62ff415f0e1823669c802a1a396d637d8bfe2ca95ee68b8bf661c8a720579aad08dd5ee2d383861f788521ba95ee4fa93f208d9a2e224835261c80fa10baa2d0e1d96e57b8b4e042802a4bd95ee68b835261c95be14e909a6ab84e635c815e0e18b22039ab6d08dc2366ab43eb00a92f50d6da2a00096a50c9c02a36a427f59180025f2423735c862e057417f21b8899043d7be000963d042c10e00a8236042410f05f87c20428002568817e3aa96aa37b8bfe04397062fb815e5998a725b8417f080810b05f87c2042417f00a9ad657b87d63aa9a2e5b583520439ad22098b8696c859d057cd72344410f3aa8e762d9869e3bda4ea1d7abb62b288ea24b802691d410b6b78ebe08084163cb8ebe0578282211843a0428bf268b9a7265b827e978410b68b85363af815e0a0884669c843a65b810e55a83266b4a9fe0a0956a5b583c61db9aba373888a3a68bf64f993ea4fb93f22d2916a45b91724238d3a43b83f20fd810a0bb817a05f9872135835a1ef8f3e2ba91a212783ea6ab85fa29989750facdee2848bfe24381ee29587fa7df842a83543275b58bf62d28326305a5f619f43270c996d62119a720f1916e34ea4a60fa9ab9043c5363af96d605782822119a720f193ea4fc8b4a111810e6b48dee10186f22ff9aba23f8a4645b9172a0a8d5643b817a56d9aae4c5893e25b453737b8bfe68b8ebe57b96d605782822119a720f18bf610e996e2d2888a0d48b862ea859a0b998721358712426917a14d459b8b9929914de3e223f8a4e6ae870e6ab410f2da8326043853512ac2366b5443b3af802a1a6441700a9ad50facb6a1e18ac508dc0025c3415f05782030008201057c15e08d427f3fba3da90f987108dd6d65f183be37c996e68b8e9a91f987108aca662989a99080c02a3e7415f162843a214413f2d8827d00ac236057802a37b85eaae286b208a859a04fa54619b413f0dd8202ae28dee00083ea12a900a37c885e26b83be924885604f43ebae28dee00097b62a28df25d3971e1aeaa6d08ac02a17a86b2057ab8a08d8dee08a83ea1be866e94186ca37b800237c89ae1c1955e555953a5458b5224f85320d58e9a10547070ef800260da4a6688995e9e18fcd1b2e50637b80025ed8a8a1b28a1d1bee5461be43eb00a85ea1ac815eae2837608d822a2a486fa080830691891463f8a9661d983e91bec00231f46b30578b0e21345eb1f1802b08d800217a93ea00a45eb057823617a86b2) (ReplayFast.packedGroup 6 0xa58804a806a15e1d4a28504fc0aa21b810a1c291aa38c8df2384802a0b592f6b0384aa04f44031d49f9d0f5dc827018752752434746293cd088c02a4f3419714a93cd02ac0aa29385ee08881960d1a39210587de02a8a4e187834e0c48602042802a73383d60e98ab20cda07a7a8a0ce2a4917e01b8cde40f93468c5876a240a0d2256a6390f5c0aa293831218085ee00282be49aa03e8338d161488cde2a282023dc434700a9cce8254197293831217b8ab6065840284941970c48a4e10587de02a861e0d3860200a83467b0a1127ee814a45f806a411a32a8c7905e80f83d606580021b643472938ab61f7861e0d3860223b84661d1a1c245f903e4d18e120d144671f78a4e187834e17b9fe245f903e4d18e12229440387e87467fd43d7091826211983ae002434717b8ab61da88e62294223088886e1c28dea1fb84161c2802a1dfa6264bd422321b870a8e68e05086e1e62aea1ed084cb6604fcb820cd40ab18085ee29880aa084939d02aca620d8813e088a9620c486021c2802a1ca8416304834663c88b608683a20f584021f880a90f5c3d630c8a8e9538d86205a70d1f8c02a29884162b498f11cac8b210542231058a8204f8c320d3870a22c83d629898260d888b62da82222c78c9a3bf89568f2884104fcb1a10583d622c834e042870a29898260d887e22718bba2108b1e1ca813d2c7c86e46a413f1c28402a06813d2c6c41600a8c122718a6304287c5271cdf621b88760f58c321c2982608689c61ef8c9a46a43875588a620e14a4f37d8df21928d821c28dea21b8e121fb870a00a92f606e8d5220084aa02e80fe2de8ee23918a4d2c3c2025b34aeb00a9732080986d2b9df221d19f352b5dc126f9874670a4ac38409faa1d3a0ed0c9ddf2776420308080025aa420308080020c94203080800210593b237b96922ff8fe634d4abf21387d12adc10a672800204296992acc45e80f4aa741d9e760929eed2a8c8023b84a9f2008c6d2a1ccfa131864929fc78a1d8a54d259ccc225983c929ccdf62244a4f00a81ba0428daa6b599ca03883065f1a6de8b78941162c58a3d3458316285811d7c58a1d74a47162a3951b4c58a1b4461b162a7b50a0c61a0a045d316285d1011c0460a041b706d828128be2fa0a0469f1a782811acc6b20a041e316281e128ac58a97144e713982811d6c58a1d641b306c828110fc58a10f46431628641289c58a4374a1f1629d210f6c58a0f643b716283b5280e9820a0460b1828281211c8460a049f727d82810e2c58a0e249e73f48281278d24e0a049d348f8281270d79e0a044a316284a1263c58a4ef4983162915d25fc58a4c7497716292a91cec58a1ce496f162932d24dc58a3d141fb16281f924bc58aa3d492316299d11fbc7ee0a042d316282d1246c58a6e6490f162a479242c58a36748ff1628da123cc58a9bc41af06b828123ac58a70e48df1629d2d235c58a9fc48bf162a7a9229e01e0a0489b1629ce9225c58a9e84893162a769154c58a154488f16298c1222c58a45845ff17f8281179c5e60a045df1778281180c6020a045cb1728281178c5e20a041c3070828116dc5b60a045c3170828116fc5be0a04567159828115bc56e0a044c316284c1131c58a13144bf16284bd15dc58a15d487737082811bac6ea0a046e71b9828121cc58a37441d716281d515fc58a15f486f372828110bc58a10b456b15a8281014ceee01441bf06f828107fc1fe0a04863465a25e1b385927f78a9687345af89786ce16ba01289a8a9689e46bb3668765186c6ba18640471ae804507fc6ba07f485b1ae90c5215c6ba3d448531ae8ee5213c6ba31a47e31ae87e1211c6ba3ad481f1aea9f1200c6ba8ec47fb1aea609100c6ba10047f71ae87f91fbc6ba43447571ae87551fac6ba98447d31aea4751f3c6baa8647bf1aea3f106bc6ba06b47ab1aea38d1e9c6ba78047871ae8fc51dfc6ba8ba476f1aea2ed1d9c6ba32c459f185a9d20a0859e15f475f0a08616775a80505fc17e65c97c91cfe2a6a06471b33caa591c4c5e2630470f2ad8c111c2d3ea00092d11c1c1ca1854703121847ea3c87a91becbba9d446f31ae84869ac46d39e884be02585951aec6ba4fc46cb0d585a11aec0024b546ab2579e511a6e11a84c874e7eb468f1a3974a6568886653468f1a3887e69d468fa1a97a919bc9822638b2d048c12237b9061048c66e53681ee048466f37b92d9194dab600096ed186c48645046135c7800258745eb603800259245db1c29e5a8cd9de9174e8061b4a62d12bc3be975a7150dfc37e9c541eb37f81ea07b96350becb6a3dfa782a3185450bac2fa0ba8f3d014cc2221d9c4d011e2ea8e3805220d872a011437f0d28fee8f4837d08cc7029ce41b7042801e12b81b608c459b58984d6588436b274836a76b852e810457346d86a234c9c7232d8032b02455f2db92e914ec4fa73ba8fe3208eaea998ee112cce3aa3b43fb13e84f632680321cd43f3a288b190dac9d21498522772421f)))) (q (q (q (ReplayFast.packedGroup 6 0x5bc421f05b816629c420f951816e226938a0838176388420f4e2811237d831205b802a1218a2e15b820e4e2802a41b8a2e37b8af295a88462ee8bbe3b88de61e9871a1a2420f37b8c41011c16e0838112059831237d8486376857ea4a80460a4a5d9011d38a37b802aa29a94233a8d5e01180a6384906d011c8d2011411337d816e0c4824e30289b6087809a0b69bb21f9816e0c48df626d83023028dee09f8002309a3de2bd92e6044a08d0b6c89a06f424f05b8df60c481668ee828a37ba55a2bc416f37d82da23f889200788d63668a3e2548b222bfa2c6379800237b802a12196e205b8e16386a5468afa4fa24a8af23b887a623c928a41285b105bc2da0008df65a486ae23f83122358dee09f889205b88be28f8b0a8b1802a309824e88194b620a92e60ac9332301a57240942db0c48df637b827e0b68af10d3c39a75b427f000827e16396950b6c34e25182da951a34a1b0831237d8dee0d580023f996910d5c002a6b88d288742db0d38df617085be1c5938a251831237ba54623482d90d3ca3e2ed832f95a82f109fc87e220827d0c4c2f295a8bb6951a55a112a34a2dca4020008df637b971652d969256896f222083128b18a3e5b8a9ae2c880f229792ca04e9e550c4e34a5bca55a11295a290094b6951842a0c496e2a6b80f22978c950c4cd7225184a6a2942f337b8af10b7c0f659b42db0008bf25c596f2599a9ae5b894b62218a5e03d8c95049c38604942cf6178a5e61842bf00aa806174abf602690210adcd8e338887109ec45639aabed038c0e2593422b08a907612d422b41d863d088cd1e1ae421b2138ef5084c89a0ad420b22891f5074c02a4bd8ab69968fea34e81d23a8835600083be92482e610582f2001810a00a95ee6b59ad22e08bf60fd817a069a47e65b82121ba8a023df820a4c99aba168aa266ab42130008006042aa2a2b29aba3df8c7628086e655a41d3000802a2509ad506ae0a680d87467e641230018e2102ac77e0a08841001c00606a810aa0682da048870a21ba77a38c87ee1c68e1221d80aa0c485ee0fe81a672d83e9048c02a12a812221b870a00a87f636a41ab384810a1c2886e04887f600a92f62118141069c1d20b7419f2da85468eba345050d0823b8412300187fe105404b560955623e9559001c1a601280060c48122384a041048c1220e88416048834e18085ee042802a0cd846a117814206a819e0b384220cb82b106ac70a00a88464bd419f0d3814230c802a4bd886e21d870a2a78d2e1fb8e621dc404b04287ca042812234f819e0848049067c10a17b831204882d64e3812221b864a02a810a1c2802a0888c2e1fd85ce230880a2018dee1c3884e2f9839e362404b1c28846acc400708681aa0018d3e048886e19285ee1c28ab600a881e4bd8d52211827a3b8a6e22de804a067421b001852606a886e1c2802a20793cd06ac3f200a81aa30b93cd06ac3f2105812204281aa08a938e21b870a00aa4ea0e983a2086864a02a860217b870a00a880620293ce2af8dee1739ae60af869906ac02a06a43f304281224e3800634f80aa0c485ee0b5822a0fc4007069800508aceda2aa8e85086c7f64f341a702a9c99001ce12001419f88c874a87d40071b88122192834e18085ee2ad802a001a1fe7bca1ba1d2806e052a23a8e4a22e33789d6086846e38081a6403895a000a31e194822a067421b17b831204282d5001c6e2048864a0c4860217b810a2ad821a8609ece1d2a1b28e4a1aa00182d746283a61f1421b1b8812221b864a0d38ab6142872a09a800608686221b5906641793468ca82d5086e1c61d28219001c26a01b8cde275846e3dc900e000a31e001472b142834e1809ede18887291b8ce1217ba2360d3a1ae14286e21cac0aa60746e3188a1e9173eb9a10540732578cc201c44ab00087290facd2e2a741230fa81220fbc7e210543eb048834e00a841605092f50e6c25e0949d550e1c25a2a9412779d826e173412329883ea4e3864a21d80aa0c485ee042870a2ad802a04984622b587ca2118ed63b6a8fe12a839a2cb8d2eac987ee39886e2204812237b93424f381ba35483860fb41230488e0d204cae67ca469b00a84620b7800226ba84e7cf44ab0daa452adb84a9049c3ea4e3886e192887602a831218085ee042870a1f288463b58eda72681260af82b2462839612aaa6aa89894a6e08abea7a4127726839a0eb81260ad84aa8db9cb62cb43eb1c2886e1a6881e0fa469b2048699229c46211948132e084161c2884691387711a6c4161a687e3ae687691dcc86e1fb877e390476b00a872f36a81ba1cac0e26b5469b0c48ab600a845e119468f1a684cf1339fe61d29ff9133c7464e5417f05f868d10de53a38c877213384351b2c3ae11944ab17a8aea0b780025c79846618985e22886c9119ca067e49fa50b7d61e080964d0b5cadaa0b40ab19280a904fc10a20482de1cb40ab29383121c2886e02a8e1237c91aa38c8e3a04f8ab600a92f635484aa3b88b7a) (ReplayFast.packedGroup 6 0x29807e341878ea9940a72a0807e97e81160298d06aaa876211f822a35c8441045c07e223807e0298a8297e81162a18e21045ca8297e8bce2ec8c7a1788a1501fc3c21e283c21e3811601f839a2c28af648c85e226882a2afd41170f081160429ce5045c07e0f0810a31983ea11f8a8e2c28af6266899623a81150fac3c2042847e2a08b0a2bd95822669d1a4ea825e6f2411704581ad01fcb0a2bd899a0f083ea2b3810a01f43f37498a820fc8c666c143eb0f0839a0428a820fa9b0674983f36ea89de74543eb0f0810a31943c30f08af62c289990f0cb0a2bdaaae265439b2f38b0a2ec8af62828a0e266899623a85fd0e3cd8221c438b87484f2883438710e9ffe0d2434f33e809e13141db23f890a07685750d2c2fe672432f08aabf50bfc0025a642b732b82fd07ac24607a424b02582490a6c0662594223121822109fcc8a215424b1d0854d06dc0520918f0a08a81b6901a5da2bca5462ed8d720928bfe231a8a619fa2c5092cf0a2bc8d720938002292824a0ebab6e2679666003a5fa176424b000970621e95a106de54600096e208a824e3c28af200097062dc80522978246000822a23e824a2ffa55a06da56a11595a22ed8df603c96922208c9610a8a3e2c892ca1269e55092c0020148b3a23e966603d8972af190e506dcb72014800208aa55a95aab1a2ed8bf222181b62c892ca59980f60eb9e5506dc2460008a3e37da8ae5a4892a1afa27e30aa229057d13e441913244288fa2fea2d20928531014c00252d802a08a82b62dc9352ae28c3e951815e37d86ee2fa80025bc92d25688bf25be970626c888629d80525ad81b637a8d7246f91d236091aa20088720bf8ee241c871a08b41b700097065bc86c284a8279057eb8a0ad8b724d4a546000822a09f95a22fc97065a4834a0a696b6973815e4cf8fee4e2969a8f484e606d96664678ca275a96e10a6d35209f80462dc8c3e3c2802a234a77109fcf0a4d4827eae2822a0cb834e00096f256896fa09e969207c82990d3c32e3c2935209fab8a2dc8c3e2ef8bba951800208a834e56896fa5c1969205781f22bb86ae5ad8fee3fca3d290e8a22193969a14f84050d3cd721ac88763838d2e4a089490cbd3522fc4313a58a5fa9878926321859d0adcf0a2bc429b181aa2107fc7ee1ba81fd08bcbba4e6422b08a822e0a6956908ac22a08b82b68d283125b59a2e0dda6b63174313302822e92d97c508ac22e0ad822a302a34a0c4832e92d97c90cbd6da0dd8a7a317431308b829a08a956d0bcc51277f42db951a3390afc24616e80020f0429b0a6a34a0e387d50ade65e08aa34a2df95ed0a6c2463ea427b5b880026ab422f314822b37c822a09e822e0008c0a9018dee5b88bfe5a48a5207b86be39583525aa422b08b800208a94b509ec22e8af8b76161422f8af8b768d2822e57a822e08aa34a559822e8d296d208b8c0a901a34a09e9aaa37b9ac6294a5466b3864a08aa2be2c0a72200a884a04b88f637c86fa65a8f1e07b842a7db427b08b822a8af8b76302a40637ba34a00a9aaa6b180f229496d20619f0a1d69e3908bc27a08b8c0a9018dee37c886509ec22a55a422f8af8b7657b422b08a96d6302a2be2dda4b6951822a8d2882615e422b8d28382302a4b68af8b762f080022cca40637b95a25b88bfe0d2800237c96925aaaa1e3a68b95087c2aa04e40cb2678996032a681079daba2979aad05dc0d605da55a11287c505dc0d6951804600aab1a0cd8e86a2599ca175a015035cfaa01180d69519ad1035c0d605d804637d8dee2fc9ade5b59ae26ae956a65b88c606281e622b9aae2348a5e7dea7f67c640d70878176035804637d8dee2fc96d66b89aba55a996e0efab863fb90ee08a9aae25e987108ac3aea29421f397817701184560358df605d812e93e820f2eda9dd05dc4562068166a2ba90ea29892a05b41132bfa4f9035ce1a37d802a035811205da8ae384869d05dc1760b68a3d05dc0d6044802a384869e007906e9ce8946026860a011816f6ab9aba4c5956a61c85fa4d741130ad82bd035c0d6044aaae049a2ce38f4113a3480460449569049c29a956411304984b608a834d035cdf6059822e0358ddaa4aa8aea438cee121aaaa044822233b8c9a3bf88564e441132db87ce4ba827a20640470bc817605b8df60c481660838046376857ea2ba90e0448dee09f802a386869e327a9420d588d208742f305d816e37d8312059820e011822e0358ddaa4a857ea2b92faa438dee00a8c26121a8a60cb8bb22ee8bbe3018de624a82f22dc8e2221685b63a987561a28d0a1e987350d5c00252d421f000865e1af89da5a0aa8e5a1417737d816e05983120838046376857e1a0a90e170817608742db2ed812f30f812e312421f0008e124629665083c11205b816637d8c0a26d89e60e2a519011c21e4e2820e011a546ae282f238482d90bfc7a61e542db95a8bba359848635681120c4800200a906e3668222215824e2fc96e256897060bf9699093c002)) (q (ReplayFast.packedGroup 6 0x1d29dcd074c8aa07442cf0e8894d0addfd6860874e86c4243715874a70a422f8599fbe1d3a139080c4b298841fb0c99df278b875276441cf2a2820255a414b5a884d659f412b0008202166412700a80020808f9eae6964101eca4a01e40cf033a651045d86e0009661041c00a13b40fb0628c022e3a6da23e86c503ac24207e407b300818a21a87b60b990fa244407738f8e2100ec09628a400b37c80fa041800a112901a08b400b1f5803a0028cee340810603e8b7295a8ee22ef86762ca82b5012c08a04e812a2db8725002c03a1bb804a002813a47487d5002c03a0128cf6387810608a86ea1bb80faafd807a267800a9fa864604587d695a80ea01d814a41281ce19989be116889d045c22a1bb821a0008115002c03a0128cf6387899e04186ee08a807a195854a08681260008009012c10608a86ea1bbabf601242b732487c629f84ba1fe422f0d8843219ca53503ec0fa041419b2619ae103ec67600e807a1bb86ea03e8cfa0cb866204ba77206640fb1ba86ee0cb8e16012c07a012403b19881061ba8e1601e80fa18584c21d8803aac68b7630f822e37c819b232819903ec0fa08a810500ec03a1f54243090a1a61439e51090c52a0bc403b041807a1bb86ea08a80262dc803a000804206d824e52e8df6063a42a5bf418700080260ad403b061802608a86ee1ba803a61194ee618818e1f095b20d4a54661a8792086403b01e8b7208a824212386ee1ba82ce38788720788d8e010a7ea191852a1448df600e85560738b167b242cf01e8b721ba82ce198a83d0b3c22a01086e9090c18601e86ee1ba810609087c22dc822a0b482ee9018d728518c06010a69a0b380390bbc5ba04e9ddd0b4c22a2238a1e24684c625b809ea8985ba7659e36756878e052822a5ba9e45090c106061807a1bb86ea00081b6009822aafd94ba5bd818e7ad888e24687c2a8982be756421b0b1964d07ec242855418701e86ea0d284c207e8df2061849200d807a1bb86ea08aabf608682ce52796c20639eb50b3c5567ad421b1ba86ee08aabf630d8df201e80020869eb606d8931061c07a00d81860b1c0020adc1b659a41871ba86ee08aabf601e94ee59381867c2424383d851e77841fb1ba84c207e87c60d2807a1bb86ea37d803608aa55a951abf60e8803a155aa5e7ad849261a41fb0d286ea130807a1bb81fa000803606d822a009abf65bd966a063940d07ec6ee07e821b0008df252e805252b41fb01e853507ac22a00d419b1f6a7dd052c00215585ba75641272c481170b394ed041c07a00d40fb1bbabf61ba40eb22ca771038c0e261b400b04e85ba00240cb2998a564059db66b2407f1328d5101ec42e1ba406b01a956e00094b901dd3da14a851277e404b1988615010e4fa0a9abf5009c04200980caac787c5009c04a01fa4062fa8ef6391804a01e80420d280262ab9582032ab1a01d901e9f4835252540cb012804237c88c2402404b01e8df2009822a37b8eaa2dc802aae680ea0418a8a08e80fa0128ef635c8c4e8e480c9012d5824b2889e7da804a23e8002529407b1c2821a01e410700a804237cab9a37b80ea08e80262a280fa7c981060d295820c1949e52a86f652540fb26b800226a40eb010841d029e00680289d679f40432dc802a010848a12180a608b8c3d029c042029807e04940a7009935247e8002484404337c80423998e724d240434a18eaa3788dd61e982b6010407f3aa9352a70a569010c7868fe402701080023aa80262dc822a01e92ca37b802a5b88bfe5bca12a5c14043009822a37b8eaa010807e37c83b22fc81e65b59aca6ae996e0ef99d501fc042009807a37b87c22fc9ad25b59aca09e95ee0bd83e1010c02601e822aae6ab1e57b9a726b496d609e9e2a6ae4027091822a37b8eaa2dc802a3bda4063138bb22eea44637c98ca3788dd60108456ae68426102807e1f187a600984864d98e160d9407f9018bba9118dee3bda50637c8de237580422fa800239192d256896aa5c187a60d4901e0bf40430918c4e6328d7200aab1a1f083a20eb834a2678f7e33f8012010800207a8e25010c24626b8e25009c78e1e9804200984861c1407b08a8eaa30189ee3bc870a213407751f800251e406b01a956a0008f2a52b406b0149569016c06a3dd819a00082ee498925a4564057015a356178809648682d2749805617880961318c868d5861a1d880a61608076248a8e248c8a8201fa33a3199d2a73d9bfa7479bca0b19d160f7805a0dd8f826e1405b238807a01689ce43240a72f58bd220f88361968add015c05610b85dd015c0562a08a8e03aa9e202940eb340aa65029c056029889617940572a0807e8ce8742042878a1d8878e02985e603a8076015800274a9d163199baa73d9bfa07e8cd661a81920b19aa203e890503accfa17984c60078bd62f4824224b865a20d405733e84c60158a8201fa33a11d9d163199baa73d9bfa07e88e25b7965e05282c603a80fa0c240a72ec8a8201fa33a2f38a1a0fc407f) (ReplayFast.packedGroup 6 0x1ac03e2a4803208a802a1eb86927198a46a8c80a900fc03208a870a00a803e29181e201a8cf61d98d8e1eb9c66941840d01ac22a00f8a4600c802a01a87ae02aa546a8c40ab02a822a781898e00a87360e140ab08a898101ac22a00f8a4600c834a2dc802600a8d8e21c8cf2a039e066c1806a16980aa12c80ba06496ca06d970902edeb61d49e7d02ac22a6c1834a00a9ffe01f9582063860d01fde7a0cd406b00a824a056822a075403f00c803e79e87c500fc02a0cb90f100cc02a0ed890e12883da225861ab0787c6ae281061b485ae2268256560400f3758871001c00e001842e01a40070038ed6003810a02aa81a00c9c7210b8006033802a00f846210b800e04280aaa068022a318ebe0bc800e04280aa00f802a1188ecea06835e46d8b821de83ba060a50210b8006aa787feaf081a60738022a31866e97c8a1206e807d00fc00e02a8b82042870a02eaa9ea0691b61ff873e00f802210b80063b38ed62148e220028a3aab040bb02a800e111843502ac00e03280fe10b800602a81b210540ab2ad83ee02a8aea03088c23cc836202e40c302a83ee10b802a03a82b60d6810e06e81d26b640ab0fb80aa2ad802a030846203a8daa41481ba2349a2e04888a247f81a9048c1ba5f140eb00a83ee02a842e11880fe0038ed63af812637b9c9a08e89ae79a9f2e7d084e27ca40c30fb8ab600a88c23cc83624f380bb03080ba0eb81a902ec00e3b58b8204280ea02e8539030c3a603040ff0038ed610b8006033ca3238840cb0428d02130879a001a37a00340c33cc88c20038ed62e0810a00a80ba14e839902ec02a74d9c7a0659b8d02ac42e003806b3b5800604f400f05580aa00382e60fb806a03084162e080ba359a44e1c2877e98991a902ec02a052812a28d8bf268b820a65b40ab055800e0fb806a0308122105842e2e0870a2ad802a91387d23598d7236a81ba1df901698980aa073846203d82420c283a66da8a9902ac70a1d98dda0a0802a40580064e293c605e81be354925202e837603f819e2ef91aa23480a9003c3ee01a80c2048842e2e0870a2ad8ed203284660e583ae07e815605080ce34a800e13e8bc69898d6646a41570308b821c2802a1f493cd050cab6145938a1a340cf2b080ce1d4874686140cf7f6874a7f140cb2ad802a229406b2e092b201a80ca0e989a5032c122030810a0508eae3aa80ca2ad802a229810a0508eaa1da406b04281423aa802a4f381220308eae032806a2ad901603d80ce1b281f9033c10a0508eaa04880c23ab80ca01a802a4f3901603d8ab60e883a60b440cb10b8006105802a4f3938a0328b1613e81b2a7e8369032cab604282d608b40c310b80061058b8204287feaf080c2050ac0e03280ce04fd38a38840cf00a8182080872e11840cb04280c20508eae2e0ac0e00c850212c84161ffabc204f81222ad802a03281ba033a53668b83b20bf40cf1188ad20d1913a002836d032c42e00186b1030c4161ffabc204f812210b8d72030938a00280ce05583ae032415701a8ab600aa5360bb82fe06e901629988b9032cd7210b80c24e2800a03384161ffabc20488b8200a872e105abc201a8ab600a84620bb82fe06e80ca22e40cf04283fa10587feaf0806a04f802a0e883a694d81a606e901668b905203d84d676c40c335c84161ffabc2203881604f812210b80062e0810a4f180c2026830ea1b89f22b181be27fab5a01aa8920e99c42709826e6db40c310b8416203812200193c635c8b8291387feaf0810a46d870a00a80c28cc8ff68d0831a0c89ebe2eb8ea62a682ce0e483a64f3901605595121fa80cd055c02a1a8905218d80f60ae8069030c42e105880e04880064f181a227281be07084161ffabc201a810a10b880e04880064f186fe35c91b604f87de2ad802a4f38daa40580fe03d83060be92ce05584626f980c10bedd867629d8e7699d9a125862645941a3042842e105880e04880064f186fe35c8b8291387feaf08ab600a81a214183fa37d85720f581ba02e8d51068cab600a93ce36a80fe10683067fc9fce1429fb5048c42e00184162e08ab6042802a8d58f7e17781a21ffabc24f38daa91382fa01a86b22848366048aaae2628aca03f841a0c19ff276785167f343672e0810a158850200cac0d0bec41606887feaf0802a10b85de8d593ce001810a3df8365068cb8210b800606881220428f7e8d5802a2628aca2848c11068c10a1c28b821f4802a06e8daa913842e00184162ad82fa03f83060488ceeaaa8d721df9016989876637681a2354abca6b241a326e81a1048c42e17781210ecdae222a97c50e6c0ea4f343772ad830623e83ce9b6414b04a81490bfc2fe80d4367042802a3888a1235caaae354aa924054363af0841600980350c9c326792896a8a0432725886a90c2e022814874a81942430909c110bfdf9a1d4a0c90adc02a2c3810d08bc68e0ad8ac2146822d0bcdc1a7129c121389ba10adc4ce149850a0ad42ef836840280f42d376f9dae))) (q (q (ReplayFast.packedGroup 6 0x2d1861230e83be9eb403701b80363e4806e08640375b5802a0278036093409f35c96e100dc02a5b58d7200d83d20b7805d00dc06e091820a01b81b900ac02a02a841e036886e1c288462dc8ee2a99800a37d8c2600f806e1f1a546a8c8c9a43381a6ac6803500fc0aa027800a00f809e00a800a02981020688e2100dc22a18482c600d4103027802a1c285662008d6603640a72dc809e00a800a0349072172918602940db0028e21034c19e0688ee1027c02a21b810a26480aa00a85fe002809e79e80a706a805d027e8ea02780aa00a864a97eaa2617f800a01b834a06a80da08285d603480a618b8101082c05208d40db02d814a03680c217589d6093406f00980a900bc06e00b40070018411080c00615241ff00184d907ec0060e240a700180a507dc0060e141f3001831107ac00607f41e30018861074c00627d41cf001875d071c00616c41c3001870106fc00617441b3001869d06ac0061ad41a70018479068c006278419f00189d1066c006502419700185a5063c006165418700190f1060c0069fb417f001900505cc0061eb4163001a421055c0061db414f0019f05052c00678d4147001a1cd050c006882412b0019fb1049c00618541230018691043c0066fe4103001a00503fc0067fa40eb001a001036c00676540d3001a009033c00620e40cb001a20d031c0067c240c30019d5902dc00678e40b30019fc902bc0067b940870019e1901cc006783406f00182167c2406b0a98069019c4de05f405f0d59569016c006021404b267827900dd4ee134964d00bc03600b805a0d5403700b805a55a402f00180aa00ba21689c826a7c4825e7dd826e790822aa05402f00180667908e1a89d800601c9f7602f80ae8668d1a012867a017802e7c4805a8308c2a058a25a02ca14e185806e331a5524d8901242a80060168d4e00d895a0f9813902cc00616da1da18e85e9012c00600b9f1202ba19a01680b28538e1a02ea27200d810a099a5fa790a0c20eb804901cc00600b80727c44067001802e7c4826689c402f386800600b9e42016806685380ea2b8a1da02ba19a89d80b602eabf502dc006147879e3ffa3864668afa0719f7500bc0ea0018036020805a4a283ae126802e8dca40502cc0061448e1a89d40af0018d267908d3289c825a19a9f7501cc25289c406704185e1018eb1a04e405f0168105004cce6004405b001805e01680620b2a215018c00601c9e42018a26a0168066238805e12082461a980ae7dd82b202c80b6a27861e1a58686896a1da1a488da11d814e23786da06b90660b08f3d02dc00679080b289aa272258806689d899e14b84f64f2861e1a5868637c8f62896a1da6228f8605380ca22181f502bc3fe017405b001805e0349f7602b801a01c9e42018a26a01980ba091a272258805a88582b20ae8036388810aae28c36113a7e225fa01202d852285384eaaa193d69fea25a89e87622368a9620ba24269b40b704086123db8f6a44b906a29a81f21b5405b001938a01c9e42018a26a89c896201780d27dd80ae23880ba0918036042ab8a30da7e225fa0127c489d60519b0629b8832449912231882ea01640630018072790805e02e824602d80c289d80c6002938a1c4828e8539f7689c806214a8cc602c896a0408f6e42a8d4e343897e13f40c738880c302e80b60268cea042919d02dc00601780b60ff9f7502dc00601c805e07782b24e2888e10f861501cc05e349800601780c613d86860368595017c006866805e79080da00180ba866805e790807289aa7fe02da276885851a346824643c888e2f280cd02dc00602ea19a0179e4201ca26a00182aa00d810a2f84073001a19a0179e4202d80c2001a2760179e4202ea21614680fe7dd82860a49f12165821289c8072275800261840ff001851a3308d1a11c902a42a8d4e257a27102dc006866805e79080ba09180b68538e1a885869243c850a0a19f76289863238d846d02dc006866805e79080ba02d80da7c440b7001aaae89c89d60429b06001923a1e2934e89e405f00182460178516143851e885a14e89d938a48c858a22380367c4a27289ea26a30d89d63358831017c00601780b625680fe89a810e05ca275043c0ba0429ded03fc006258a271017c0060198062017a26a853a012341a90502dc00602d82460408f6e42a80fe89d829a33383ca89aa14e32f8f7e1e3a279042c00604340ff04280fd043e54600d410b0018d7200d818661740ff0018fde00d40eb001a0c1033df760a4a0c1032c62a1b78f664f240c30aaa0c102ec00607a40ab001803501ac0067e2402b001802a00d403faab8e21001c10a1f180061f2402b00a810600a800a0d280264d4a54679e80332fc823606d9ad265b96d615095ed00ac0320d2822a2dc802a00f8a9201a80aa43c8a46363aa3221c85a6a0380ba01f84b2b01860d02ec03200a80aa43c822a01a8d8e21c803e2918a92a8c8cf600983861ce882208da24e1b381b6b01935206640ab08a87c6ae2abf5) (ReplayFast.packedGroup 6 0x376817e056801228e8b26015827a379a546011848608a8c3e2ee8bbe2fa806a0178176035a28a4fea58e0ce81f61e9804101ac0320088df600181862358dda05f817a2548b26011848690081aeae287c6046871e21782e20b98bf25b584ae57b4013001803201981860048c3e93e8bb6980401300c8006019818608a802237d8dee37983aa25d856a8a280d605d8dda3098c3e93e8e222ec8bb628f808e10a8b2e058849e00480920884067019802225d8056951804608a938a05b4067008897637d8dee37983aa15a80569518046001822a98d80a207c81f601780d6ac682be07980dd015e546001803208a89462dba9424ba8cd20268185010c57a00ed6d66ae803e57b4023951800600c812608a8022987809a251855d008e9420018032049812208a802205b806a4e2402337b80e1001c22a00e8c0697e805609e8066001805e0cfaa925bc800205b4007ae2803a2eda74a900806601580423798bba2ec847e00c8c26001818e38880760ac8cee0888dda28e8b721d5827e2cbaaaa0088371001c066015827a08a803a301a5fa3868005019c03a2ed807e28f8952019407f02f8067022805604dab8a04c4057010822a00e8c0697e8bb600c89462dba582a50899602f808a386aaae93e818e16a83020c586f1010c22a00e8c0697e8bb6010a582a05a941010cdf601580420a2828e956803201d4043015803a08aa7fa2ed8a3e2bf80660109389019c03a2edab8a28f8b262bf8dda90082463798c062ef8bba2ec803237b8c263888082233806601f834a17d820a17580e901fc47e33b807e1d9405708aa7fa025abf607285e2054805501fc27e348405700e8bb628f8b222c98afe3768de62ee8bb211f80323888cee1d9805609f80d1015ccee3098d2100ec22a01580f600e80969e3403b03d805600c812e089803a0638c4a901ab1a033403b08a805605a8de637680f600e8c260c0807e05d40f700e80fe00c813d01fc47e15685c61ea87bd00ec05608a803a081807e02581d501fc03a01580fe00c807e0a5888ea29800609e403b00c805608a803a041807f226818d015c0fe00c8e22043a56a015938a04b8fa61f540570418dee043800a03d822a901a33e09e805603f8c26900807e022800501fc47e13184be32189361018bde01f40f72f680f5043c0fe08a810e901827a8cf8116178832e0a88005045c22a043a4068cf827a015800a03f803237b8c2604581da07f8c4a041a4020aa88ce0198325045c22a043a4068cf80fe4e2827a30f8b7604e8005043c0fe00c8e2103fe40633ba56a3798d7503de56628f40cf087805e09e8dee08a833eaa49b1606d9ab900cce1200c405b016833d00cc22a00ca8a609ea546a588005023cb06108a4f900fca5e00f408323480cd00cc03203d808208a886e0cb829e93e81d62bfa4e500cc22a00c808e21ba5469a680fe04e408f023822a0e3408f33c8cfa023403300c8cfa33c886e023ce1605c818206589763b192b20e0403337b8032360808e038c0e22bc408f379a402ae28df611f876695180e637b808e95a8bba09f899100ce54608aa402ae28df60398dee04382aa37981c205c8d82011887202388462dc8ee21e980320d2410f900ab8a37da54637ba55a3858172011808f15e808e2fc823622b96d60df95ed03dc0f6040c2860a7a4fa0838c4903dc0f603fc3ae39740f7951822a9a6abad023d96e06d99a9018e54608a8e220238d0a9a6806204982a20f4406303d806203540f7002938aae28e92224408f951822a95c808e976937e8b340933208c86383a54608a8092342809a24a89462dba2cea0592e9024cc823218e0e951822a3868d6635a81220cf815a03d81f6024a28aae2a7e213f813601640f7056a54608a80fe03d87d6ae2a73903fc22a024a28aae2833103dc7d6ae293fa035404b0018049038c1b60098235036c45202a40a730d80a901be54637b96d601b827a03697c62ff805e08a831e0299b0664280f60cf40a7017822a0299ab9036cdee08a96d6009806e09eab8a6238a7603697c25ed87b25698c1a24f877644c87325e140dbae2822a0369abaae2abca0bd95ed036cdee08a9ab2aef95e1029c18a1ed88fa43ea2d101bc0a602a8dee08a806e009827a6b79aba2ff8b52306893e9519ad24c59a2e3a680da57b844a24798daae282727a58f0655a40db29d83529528775029d6d601bc0025aa800201b827a02a80a65688dee2ff822a5bc8e9a0d480da4dc94b603c878202740db09e893e30696f22908b525c1a9ae29d87a24528ec699040a737b8bfe08a96f2112891eae2881a07794b65c18fda039815e3e2409f37c969101bc00201b971101fe74a1ea403f0bd80f900dc0ca0218962050402b02e802a00f800a00d8e12061403700a803e002803602a8d72951807e309809e000834a02985d6ae297620f480b37288059029c12a03f810e1428a9a02c407f0e7807e8a2409f0008d7205e834a6179862027a5463a39869027cc0200081160388a5a)) (q (ReplayFast.packedGroup 5 0x580020299ad608a9aba0018bfe00cca4a06285f200e891603e401b00580020299ad608a9aba0018bfe0178c4690195ee09e803e0069ad1009c3420cf401b2d780f2292801a444a615007c0aa0058002007806d008c0162fc800257ba5464699ad1007c01e0178016000870a003822aae29c469419aba57b8bf26b491a635b819221789c21fd401f0058002008801e005800201b4023ac68021005d6d600d8032029970e009800608aa5da0e08bfe5bc827a20680165c14033010805e0368031010d6d60108236011824606d8461011c03211280a9010d6aa0278032029970e114844a009805e2fc838295e8fee8f6a43e0cf403302a804200c822a5bc80062ff80260e096aa0119692568844e017878203b833d011c0aa37c804303896d500dc23606d80a900cc45611782465b5805208d802300987d5006e3d23a0a5be0de400f02a938a3f7a55a0aa800e0068e1a012401b003810602aa546003801a02e802200c833e114888e049800a00d820277b8d721f5403722286424674033223812602e82ae206816697681f1008c09a0a9a5da2068929006c00e00280ba3878022042a962a7a801a02a8b6e8d684fd003c00e00c80360429c6500dc00e01288de00380aa012822a25f80b20cf4033003803204885520164033003888e2378049003c00e011818d003c0ba010804605c8cfa00c8a4602aa546ae28c9e00d827a35c8e7e0d3800e07887f100dc1fa00d805625880c21648071015c14e1648145010c04605c8cfa0e3804a011817227e80aa01082d9011c03222682b1010e40602a4033017803201080ca09980ad010c26e09880c500cc08602d826a03040230cf804a08080aa08a8c9d007e52e6ae96d65f198360018bfd004c1be06c400700c8006004801e01780224e281020614023007805e00c8006004802208a8a2606189760aa8111008c1220a88125007c01e09e8246004800600c822a0108126035ab1a00840432db89469e48231008c246004800600c822aab8a73a0618e1a00c800608a8012951801e09e8b6e25189969a68cfe018401f2568246004800600c822a00783d2049ab1a035401f256824604e4013015827a9518022011800600c822a0048afe2cc8b722dd806615e818605e8042017a4022fc96d66ae95ee4c583be46c4013015a5460088df6011800600c822a004895201a8ae2386801e4e2805e0cf84f607985d9007c27a073819a071801e25a895e24a814901ac02237d80320018186) (ReplayFast.packedGroup 4 0x7996e002802a0049ad2008827a9768d721128e2268b95ee92791d23778e462a84023005800200380aa00693520018bfe007996e002802a0049ad208a9aba00c805d004c22a2dc8c066438e76901832a3bc804ea728011007c00208a9aba4d4805e292818a07ba8da443911e43f8fa2ae788f6007827a4c58c06311abde57b401f09daa25006cbf202a8016000822a6ae80062ff801a60d805d006c0162fc800202a801e08dab8a95195ee6b4a6b668b400f007823600580021c283820299ad6001822a2ff9aba006800eae295ee9519ad20bd80262fca6c2928abca69c834a09e8022901817a0648bbe270802e37a907207a8722055402f006801600080a66b5801e0018bfe9519ad208dab8a57b82f60098bf2047996d009e5466b4822a6ae9c46af28279006c05e006801600080a66b5801e08a9aba06280062ff838208d8bf20ef87b6642807a3f390fa0399ad2ae9ab9e29d8b3e57b88f64c58b762669a2e24e823d006c01600080a66b5822a6ae80062ff805e292818a26c87ba0068bba3019ad200d827a976844a57b803a27a8da60098fd6444aba6a3683c665b9a7200281d2afd802d009c2f6009805d00ec0160009ad20bd9102009e3d20094037))))) (ReplayFast.packedGroup 1 0x38016000870a02a8b720018bfe0069352))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z689:=zu 13 0 [9,5,45] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3397:=zb 7 4 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3401:=zb 8 0 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  intro h16 h30 h62 h64 h78 h84 h91 h92 h96 h104 h119 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u55 := (R u119 (m.sepC 54 (by decide)) 119)
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32178 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 17 1 (by decide)),(R (zp false [9,29,30] [] 0 0 (by decide)) u30 30),bk1.1.1.1.1.2.1⟩,⟨Z724,(zp true [35,47] [16] 1 0 (by decide)),Z724,Z724⟩,⟨Z1494,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1494,Z1494⟩,⟨bk45.2.1.2.1.1,(zp false [9,30] [46] 0 1 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨Z164,(zb 37 2 (by decide)),(zp false [17,18,57] [] 0 0 (by decide)),Z164⟩,⟨(R (R Z986 u84 84) u91 91),(R (zp true [7,19,59] [] 0 0 (by decide)) u84 84),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1755,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1755,Z1755⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [24,39] [40] 1 0 (by decide)) u104 104),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z329,(zp true [7,14] [32] 0 1 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),Z329⟩,⟨Z1141,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1141,Z1141⟩,⟨Z1988,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u91 91) u96 96),Z1988,Z1988⟩,⟨(R u119 Z2830 119),(R (zp false [3,18,39] [] 0 0 (by decide)) u104 104),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z477,(zp true [14,47] [16] 1 0 (by decide)),Z477,Z477⟩,⟨Z1260,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1260,Z1260⟩,⟨bk107.2.1.1.1.1,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [5,29,30] [] 0 0 (by decide)) u30 30),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 20 3 (by decide)),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.1.1⟩,⟨Z776,(zp true [41,62] [16] 1 0 (by decide)),Z776,Z776⟩,⟨Z1518,(R (R (zp true [19,26,28] [] 0 0 (by decide)) u84 84) u91 91),Z1518,Z1518⟩,⟨(R Z2483 u104 104),(R (R (zp false [15,39] [40] 1 0 (by decide)) u16 16) u104 104),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨Z194,(zb 41 4 (by decide)),(R (zp false [17,29,33] [] 0 0 (by decide)) u30 30),Z194⟩,⟨Z1044,(R (zp true [7,26,47] [] 0 0 (by decide)) u91 91),Z1044,Z1044⟩,⟨Z1807,(R (zp true [22,26,59] [] 0 0 (by decide)) u91 91),Z1807,Z1807⟩,⟨Z2648,(zp false [30,57] [40] 1 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z352,(zp true [11,21] [16] 1 0 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u30 30),Z352⟩,⟨Z1162,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1162,Z1162⟩,⟨Z2050,(R (zp true [26,38,41] [] 0 0 (by decide)) u91 91),Z2050,Z2050⟩,⟨Z2942,(R (zp false [3,29,53] [] 0 0 (by decide)) u30 30),Z2942,Z2942⟩⟩,⟨⟨(R Z511 u78 78),(zp true [21,37] [16] 1 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1307,(zp true [14,22,25] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨bk43.2.1.2.1.1,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3322,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 25 1 (by decide)),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,11,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1581,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1581,Z1581⟩,⟨bk113.1.1.1.2.1,(R (zp false [17,39] [46] 0 1 (by decide)) u104 104),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z258,(zb 47 5 (by decide)),(zp false [18,24,51] [] 0 0 (by decide)),Z258⟩,⟨Z1093,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1093,Z1093⟩,⟨Z1867,(R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1867,Z1867⟩,⟨(R u119 bk113.2.2.1.2.1 119),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R u119 bk113.2.2.1.2.1 119),(R u119 bk113.2.2.1.2.1 119)⟩⟩,⟨⟨(R Z379 u16 16),(zp true [11,47] [32] 0 1 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),(R Z379 u16 16)⟩,⟨Z1186,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1186,Z1186⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R Z2994 u126 126),(zp false [5,9,33] [] 0 0 (by decide)),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(zp true [22,62] [32] 0 1 (by decide)),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1345 92),(R (zp true [14,26,28] [] 0 0 (by decide)) u91 91),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨bk107.2.2.1.1.1,(zp false [3,23] [46] 0 1 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3380,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 31 5 (by decide)),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30),bk65.2.1.1.2.2.2⟩,⟨(R Z931 u84 84),(zp true [7,14,22] [] 0 0 (by decide)),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1619 u91 91) u96 96),(zp true [21,22,37] [] 0 0 (by decide)),(R (R Z1619 u91 91) u96 96),(R (R Z1619 u91 91) u96 96)⟩,⟨bk49.1.2.1.2.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z292,(zb 57 4 (by decide)),(R (zp false [20,24,39] [] 0 0 (by decide)) u104 104),Z292⟩,⟨Z1125,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1125,Z1125⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [25,31,37] [] 0 0 (by decide)) u96 96),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 Z2764 120),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u30 30),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z406,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z406,Z406⟩,⟨Z1212,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),Z1212,Z1212⟩,⟨Z2203,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),Z2203,Z2203⟩,⟨(R u64 Z3053 64),(R (zp false [5,17,39] [] 0 0 (by decide)) u104 104),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R u92 Z1455 92),(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨bk109.2.1.1.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3436,(zp false [9,18,23] [] 0 0 (by decide)),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 17 5 (by decide)),(R (zp false [9,29,53] [] 0 0 (by decide)) u30 30),bk1.1.1.2.2.2.1⟩,⟨(R Z749 u16 16),(zp true [37,38] [32] 0 1 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1498,(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),Z1498,Z1498⟩,⟨(R (R Z2381 u78 78) u126 126),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z172,(zb 38 2 (by decide)),(R (zp false [17,20,39] [] 0 0 (by decide)) u104 104),Z172⟩,⟨Z993,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z993,Z993⟩,⟨Z1771,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1771,Z1771⟩,⟨bk49.2.1.2.1.2.2,(R (zp false [29,30] [46] 0 1 (by decide)) u30 30),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨Z334,(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),(R (zp false [23,29,51] [] 0 0 (by decide)) u30 30),Z334⟩,⟨Z1145,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1145,Z1145⟩,⟨(R Z1992 u104 104),(R (R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u120 (R u119 Z2867 119) 120),(zp false [3,20,30] [] 0 0 (by decide)),(R u120 (R u119 Z2867 119) 120),(R u120 (R u119 Z2867 119) 120)⟩⟩,⟨⟨Z485,(R (zp true [19,22] [32] 0 0 (by decide)) u84 84),Z485,Z485⟩,⟨Z1276,(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1276,Z1276⟩,⟨bk107.1.2.2.1.1,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u119 Z3248 119),(R (zp false [5,29,53] [] 0 0 (by decide)) u30 30),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 22 3 (by decide)),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),(R u65 Z34 65)⟩,⟨Z821,(R (R (zp true [47,61] [16] 0 0 (by decide)) u62 62) u126 126),Z821,Z821⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u84 84) u91 91) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 42 3 (by decide)),(R (zp false [17,29,57] [] 0 0 (by decide)) u30 30),bk65.2.2.1.2.1.2⟩,⟨Z1064,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1064,Z1064⟩,⟨bk107.1.1.2.2.2.1,(zp true [22,28,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R Z2653 u56 56),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z357,(R (zp true [11,26] [32] 0 1 (by decide)) u91 91),(R (R (zp false [29,30,39] [] 0 0 (by decide)) u30 30) u104 104),Z357⟩,⟨(R Z1173 u55 55),(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2056,(R (R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),Z2056,Z2056⟩,⟨(R Z2968 u62 62),(zp false [3,30,51] [] 0 0 (by decide)),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1327,(zp true [14,22,41] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3327,(R (zp false [6,18,39] [] 0 0 (by decide)) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 26 1 (by decide)),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.2.1⟩,⟨Z894,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z894,Z894⟩,⟨Z1585,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Z1585,Z1585⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,57] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z267,(zb 51 1 (by decide)),(R (R (zp false [18,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z267⟩,⟨Z1098,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1098,Z1098⟩,⟨Z1879,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1879,Z1879⟩,⟨(R u119 bk113.2.2.2.1.1 119),(zp false [3,9,24] [] 0 0 (by decide)),(R u119 bk113.2.2.2.1.1 119),(R u119 bk113.2.2.2.1.1 119)⟩⟩,⟨⟨Z384,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),Z384,Z384⟩,⟨(R u119 Z1190 119),(R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2155,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z2155,Z2155⟩,⟨Z2999,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u92 Z594 92),(R (zp true [26,28] [32] 0 1 (by decide)) u91 91),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1349 92),(R (zp true [14,26,59] [] 0 0 (by decide)) u91 91),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk45.2.1.1.1.2.1,(R (zp false [3,39] [40] 1 0 (by decide)) u104 104),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,⟨Z3393,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z3393,Z3393⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 33 2 (by decide)),(R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u104 104),bk65.2.1.1.2.1.2⟩,⟨Z936,(zp true [7,14,47] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R (R Z1623 u91 91) u96 96),(zp true [21,25,37] [] 0 0 (by decide)),(R (R Z1623 u91 91) u96 96),(R (R Z1623 u91 91) u96 96)⟩,⟨bk49.1.2.2.1.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R Z297 u78 78),(m.conC 0 (by decide)),(R (R (zp false [20,29,39] [] 0 0 (by decide)) u30 30) u104 104),(R Z297 u78 78)⟩,⟨Z1129,(R (R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),Z1129,Z1129⟩,⟨Z1955,(zp true [25,35,41] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R Z2785 u126 126),(zp false [3,17,18] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1223 u56 56),(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨bk43.1.2.2.2.2.1,(R (R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R u92 Z3087 92),(zp false [5,20,23] [] 0 0 (by decide)),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u92 (R (R Z1463 u84 84) u91 91) 92),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 (R (R Z1463 u84 84) u91 91) 92),(R u92 (R (R Z1463 u84 84) u91 91) 92)⟩,⟨bk109.1.2.2.1.1,(zp false [6,33] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3452,(R (zp false [9,18,39] [] 0 0 (by decide)) u104 104),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 18 3 (by decide)),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.2.1⟩,⟨Z755,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),Z755,Z755⟩,⟨Z1503,(R (zp true [19,25,28] [] 0 0 (by decide)) u84 84),Z1503,Z1503⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z182,(zb 39 1 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),Z182⟩,⟨Z1001,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1001,Z1001⟩,⟨Z1776,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1776,Z1776⟩,⟨bk113.2.1.2.2.1,(R (zp false [29,51] [46] 0 1 (by decide)) u30 30),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z343,(zp true [7,47] [32] 0 1 (by decide)),(R (zp false [23,30,39] [] 0 0 (by decide)) u104 104),Z343⟩,⟨Z1149,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨(R Z2017 u55 55),(R (R (zp true [26,31,38] [] 0 0 (by decide)) u91 91) u96 96),(R Z2017 u55 55),(R Z2017 u55 55)⟩,⟨(R (R u120 (R Z2892 u104 104) 120) u128 128),(R (zp false [3,23,39] [] 0 0 (by decide)) u104 104),(R (R u120 (R Z2892 u104 104) 120) u128 128),(R (R u120 (R Z2892 u104 104) 120) u128 128)⟩⟩,⟨⟨Z500,(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),Z500,Z500⟩,⟨Z1287,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1287,Z1287⟩,⟨bk107.1.2.1.2.2.2,(zp true [38,47,59] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 Z3270 64),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 23 1 (by decide)),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk1.1.2.1.1.2.2⟩,⟨(R (R Z827 u78 78) u96 96),(zp true [47,62] [16] 1 0 (by decide)),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1573,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u84 84) u96 96),Z1573,Z1573⟩,⟨bk49.1.1.1.1.1,(zp false [17,20] [40] 1 0 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 44 5 (by decide)),(R (zp false [17,39,51] [] 0 0 (by decide)) u104 104),bk65.2.2.1.2.2.1⟩,⟨Z1070,(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),Z1070,Z1070⟩,⟨Z1850,(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),Z1850,Z1850⟩,⟨Z2662,(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),Z2662,Z2662⟩⟩,⟨⟨Z365,(R (zp true [11,31] [32] 0 0 (by decide)) u96 96),(R (R (zp false [29,33,39] [] 0 0 (by decide)) u30 30) u104 104),Z365⟩,⟨(R u119 Z1178 119),(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2064,(R (zp true [26,47,62] [] 0 0 (by decide)) u91 91),Z2064,Z2064⟩,⟨Z2975,(R (zp false [3,39,57] [] 0 0 (by decide)) u104 104),Z2975,Z2975⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [22,28] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u92 Z1335 92),(zp true [14,22,62] [] 0 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,6] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3351,(R (zp false [6,24,29] [] 0 0 (by decide)) u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 28 1 (by decide)),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30),bk65.1.2.2.2.1.1⟩,⟨Z906,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z906,Z906⟩,⟨Z1589,(R (R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1589,Z1589⟩,⟨bk113.1.2.1.1.1,(R (zp false [18,29] [46] 0 1 (by decide)) u30 30),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z271,(zb 53 2 (by decide)),(zp false [18,30,33] [] 0 0 (by decide)),Z271⟩,⟨Z1105,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1105,Z1105⟩,⟨Z1887,(zp true [22,47,62] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [3,9,39] [] 0 0 (by decide)) u104 104),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z391,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),Z391,Z391⟩,⟨Z1195,(R (R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u91 91) u96 96),Z1195,Z1195⟩,⟨Z2178,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z2178,Z2178⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u92 Z603 92),(R (zp true [26,38] [16] 1 0 (by decide)) u91 91),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1353,(zp true [14,28,59] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk45.1.2.1.2.1,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3399,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,(zb 34 4 (by decide)),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),Z139⟩,⟨Z957,(R (zp true [7,19,22] [] 0 0 (by decide)) u84 84),Z957,Z957⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [21,26,37] [] 0 0 (by decide)) u91 91),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.1.1,(zp false [20,57] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z307,(m.conC 6 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),Z307⟩,⟨Z1133,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1133,Z1133⟩,⟨Z1964,(zp true [25,38,47] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R u120 (R u119 Z2818 119) 120),(zp false [3,17,30] [] 0 0 (by decide)),(R u120 (R u119 Z2818 119) 120),(R u120 (R u119 Z2818 119) 120)⟩⟩,⟨⟨Z455,(zp true [14,22] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R Z1227 u56 56),(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨bk43.1.2.2.1.2.1,(R (R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u96 96) u126 126),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R Z3099 u128 128),(zp false [5,20,53] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1477,(zp true [14,38,47] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk109.2.1.2.1.1,(zp false [6,57] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3458,(R (zp false [9,20,39] [] 0 0 (by decide)) u104 104),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 19 3 (by decide)),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30),bk65.1.1.2.1.2.2⟩,⟨Z772,(zp true [41,47] [32] 0 1 (by decide)),Z772,Z772⟩,⟨Z1514,(R (zp true [19,25,38] [] 0 0 (by decide)) u84 84),Z1514,Z1514⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u30 30),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨(R Z190 u84 84),(zb 41 0 (by decide)),(zp false [17,23,57] [] 0 0 (by decide)),(R Z190 u84 84)⟩,⟨(R Z1010 u28 28),(zp true [7,25,59] [] 0 0 (by decide)),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1781,(R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1781,Z1781⟩,⟨(R u119 bk113.2.1.1.1.2.2 119),(zp false [30,51] [40] 1 0 (by decide)),(R u119 bk113.2.1.1.1.2.2 119),(R u119 bk113.2.1.1.1.2.2 119)⟩⟩,⟨⟨Z348,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(zp false [23,33,57] [] 0 0 (by decide)),Z348⟩,⟨Z1154,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1154,Z1154⟩,⟨(R Z2022 u55 55),(R (R (zp true [26,31,62] [] 0 0 (by decide)) u91 91) u96 96),(R Z2022 u55 55),(R Z2022 u55 55)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u30 30),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z507 u78 78),(zp true [21,25] [16] 1 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1302 u91 91),(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2242,(zp true [41,47,59] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3317,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 24 1 (by decide)),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30),bk1.1.2.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1577,(R (R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u84 84) u96 96) u126 126),Z1577,Z1577⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [17,29] [46] 0 1 (by decide)) u30 30),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 47 2 (by decide)),(zp false [18,23,30] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1082,(zp true [7,35,41] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1859,(R (zp true [22,31,62] [] 0 0 (by decide)) u96 96),Z1859,Z1859⟩,⟨(R u120 Z2671 120),(R (zp false [3,6,29] [] 0 0 (by decide)) u30 30),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R Z374 u16 16),(zp true [11,37] [32] 0 1 (by decide)),(R (R (zp false [29,39,53] [] 0 0 (by decide)) u30 30) u104 104),(R Z374 u16 16)⟩,⟨Z1182,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1182,Z1182⟩,⟨Z2102,(R (R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z2102,Z2102⟩,⟨Z2987,(R (zp false [5,6,29] [] 0 0 (by decide)) u30 30),Z2987,Z2987⟩⟩,⟨⟨(R Z559 u91 91),(zp true [22,37] [32] 0 1 (by decide)),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1340,(zp true [14,25,38] [] 0 0 (by decide)),Z1340,Z1340⟩,⟨bk107.2.1.2.2.2.2,(zp false [3,17] [40] 1 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3372,(R (zp false [6,29,51] [] 0 0 (by decide)) u30 30),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 31 1 (by decide)),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u30 30),bk1.2.1.2.1.2.2⟩,⟨Z927,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z927,Z927⟩,⟨Z1612,(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),Z1612,Z1612⟩,⟨(R u113 Z2521 113),(zp false [18,51] [40] 1 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z277,(m.conC 9 (by decide)),(zp false [18,51,57] [] 0 0 (by decide)),Z277⟩,⟨Z1114,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u84 84) u96 96),Z1114,Z1114⟩,⟨bk45.1.1.2.2.1,(R (zp true [25,26,38] [] 0 0 (by decide)) u91 91),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2757 u56 56),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z402 u104 104),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1204,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),Z1204,Z1204⟩,⟨Z2199,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),Z2199,Z2199⟩,⟨bk107.2.2.2.1.1,(zp false [5,17,23] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u92 Z610 92),(R (zp true [26,47] [32] 0 1 (by decide)) u91 91),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R Z1381 u28 28),(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk109.1.2.2.2.2.1,(zp false [5,30] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3418,(R (zp false [9,17,29] [] 0 0 (by decide)) u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z159,(zb 35 3 (by decide)),(R (zp false [17,18,29] [] 0 0 (by decide)) u30 30),Z159⟩,⟨Z962,(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),Z962,Z962⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.2.2.1,(zp false [23,51] [46] 0 1 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z320,(zb 62 5 (by decide)),(zp false [23,24,30] [] 0 0 (by decide)),Z320⟩,⟨Z1137,(zp true [11,35,41] [] 0 0 (by decide)),Z1137,Z1137⟩,⟨Z1976,(zp true [25,41,62] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨(R u120 (R u119 Z2822 119) 120),(zp false [3,17,57] [] 0 0 (by decide)),(R u120 (R u119 Z2822 119) 120),(R u120 (R u119 Z2822 119) 120)⟩⟩,⟨⟨Z471,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),Z471,Z471⟩,⟨(R u120 Z1243 120),(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u43 Z2225 43),(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk109.2.2.2.2.2.2,(zp false [5,23,51] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u96 96) u126 126),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1488 u30 30),(zp true [14,41,62] [] 0 0 (by decide)),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨bk45.2.2.1.1.1,(zp false [9,20] [40] 1 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3464,(zp false [9,23,33] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 17 2 (by decide)),(R (zp false [9,29,33] [] 0 0 (by decide)) u30 30),bk1.1.1.1.2.1⟩,⟨(R Z746 u16 16),(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1495,(R (R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1495,Z1495⟩,⟨bk109.2.2.1.1.1,(R (zp false [9,39] [46] 0 1 (by decide)) u104 104),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z165,(zb 37 3 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),Z165⟩,⟨(R Z988 u91 91),(R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1756,(zp true [21,37,41] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.1.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z330,(R (zp true [7,19] [16] 1 0 (by decide)) u84 84),(R (zp false [23,29,30] [] 0 0 (by decide)) u30 30),Z330⟩,⟨Z1142,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1142,Z1142⟩,⟨Z1989,(R (zp true [26,28,41] [] 0 0 (by decide)) u91 91),Z1989,Z1989⟩,⟨(R u119 Z2831 119),(zp false [3,18,51] [] 0 0 (by decide)),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z478,(zp true [14,47] [32] 0 1 (by decide)),Z478,Z478⟩,⟨Z1266,(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1266,Z1266⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z3153 u126 126),(R (zp false [5,29,33] [] 0 0 (by decide)) u30 30),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 20 4 (by decide)),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.1.2⟩,⟨Z808,(zp true [41,62] [32] 0 1 (by decide)),Z808,Z808⟩,⟨Z1550,(R (R (R (zp true [19,26,31] [] 0 0 (by decide)) u84 84) u91 91) u96 96),Z1550,Z1550⟩,⟨(R Z2484 u128 128),(R (R (zp false [15,39] [46] 0 1 (by decide)) u16 16) u104 104),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 41 5 (by decide)),(R (R (zp false [17,29,39] [] 0 0 (by decide)) u30 30) u104 104),bk1.2.2.1.2.1.2⟩,⟨Z1045,(R (zp true [7,26,59] [] 0 0 (by decide)) u91 91),Z1045,Z1045⟩,⟨bk107.1.1.2.1.2.2,(R (R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2649 u56 56),(zp false [30,57] [46] 0 1 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z353,(zp true [11,21] [32] 0 1 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u30 30),Z353⟩,⟨Z1165,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1165,Z1165⟩,⟨Z2051,(R (zp true [26,38,47] [] 0 0 (by decide)) u91 91),Z2051,Z2051⟩,⟨Z2946,(R (zp false [3,29,57] [] 0 0 (by decide)) u30 30),Z2946,Z2946⟩⟩,⟨⟨Z512,(zp true [21,37] [32] 0 0 (by decide)),Z512,Z512⟩,⟨Z1315,(R (zp true [14,22,26] [] 0 0 (by decide)) u91 91),Z1315,Z1315⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3324,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 25 2 (by decide)),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1582,(R (R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1582,Z1582⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,51] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z261,(zb 48 0 (by decide)),(zp false [18,24,57] [] 0 0 (by decide)),Z261⟩,⟨Z1094,(zp true [7,47,59] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1873,(zp true [22,38,47] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,9,17] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z380,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),(R (zp false [33,39,57] [] 0 0 (by decide)) u104 104),Z380⟩,⟨(R u119 Z1187 119),(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R Z2995 u126 126),(R (zp false [5,9,39] [] 0 0 (by decide)) u104 104),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(zp true [25,59] [32] 0 1 (by decide)),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1346 92),(R (R (zp true [14,26,31] [] 0 0 (by decide)) u91 91) u96 96),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨bk45.1.2.2.2.1,(R (zp false [3,29] [40] 1 0 (by decide)) u30 30),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3382,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 11 (by decide)),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u30 30),bk65.2.1.2.1.1⟩,⟨(R Z932 u84 84),(zp true [7,14,25] [] 0 0 (by decide)),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1620 u91 91) u96 96),(zp true [21,22,47] [] 0 0 (by decide)),(R (R Z1620 u91 91) u96 96),(R (R Z1620 u91 91) u96 96)⟩,⟨bk49.1.2.1.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R Z294 u78 78),(m.conC 2 (by decide)),(zp false [20,24,51] [] 0 0 (by decide)),(R Z294 u78 78)⟩,⟨Z1126,(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),Z1126,Z1126⟩,⟨Z1939,(R (zp true [25,31,38] [] 0 0 (by decide)) u96 96),Z1939,Z1939⟩,⟨(R u120 Z2772 120),(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1215,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),Z1215,Z1215⟩,⟨Z2204,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z2204,Z2204⟩,⟨(R u64 Z3063 64),(zp false [5,17,53] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [28,35] [32] 0 1 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R (R u92 (R (R Z1460 u84 84) u91 91) 92) u96 96),(R (R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R (R u92 (R (R Z1460 u84 84) u91 91) 92) u96 96),(R (R u92 (R (R Z1460 u84 84) u91 91) 92) u96 96)⟩,⟨bk109.2.1.1.2.2.2,(zp false [6,24] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3437,(zp false [9,18,24] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 18 0 (by decide)),(R (zp false [9,29,57] [] 0 0 (by decide)) u30 30),(R u1 Z18 1)⟩,⟨Z750,(zp true [37,41] [16] 1 0 (by decide)),Z750,Z750⟩,⟨Z1499,(R (zp true [19,22,47] [] 0 0 (by decide)) u84 84),Z1499,Z1499⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z174,(zb 38 3 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),Z174⟩,⟨Z995,(R (zp true [7,22,31] [] 0 0 (by decide)) u96 96),Z995,Z995⟩,⟨Z1772,(zp true [21,41,62] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.2.1.2.1.1,(R (zp false [29,33] [40] 1 0 (by decide)) u30 30),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨Z335,(zp true [7,35] [32] 0 1 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u30 30),Z335⟩,⟨Z1146,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1146,Z1146⟩,⟨(R Z1993 u104 104),(R (zp true [26,28,62] [] 0 0 (by decide)) u91 91),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u120 (R u119 Z2870 119) 120),(R (zp false [3,20,39] [] 0 0 (by decide)) u104 104),(R u120 (R u119 Z2870 119) 120),(R u120 (R u119 Z2870 119) 120)⟩⟩,⟨⟨Z488,(R (zp true [19,28] [32] 0 1 (by decide)) u84 84),Z488,Z488⟩,⟨Z1278,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1278,Z1278⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u119 Z3252 119),(R (zp false [5,29,57] [] 0 0 (by decide)) u30 30),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨Z35,(zb 22 4 (by decide)),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30),Z35⟩,⟨(R (R Z824 u78 78) u96 96),(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R (R Z1570 u78 78) u126 126),(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨bk49.1.1.1.2.1,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 42 5 (by decide)),(zp false [17,30,51] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1065,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),Z1065,Z1065⟩,⟨Z1833,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1833,Z1833⟩,⟨(R Z2654 u56 56),(zp false [3,5,23] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z359,(zp true [11,28] [32] 0 1 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u30 30),Z359⟩,⟨Z1175,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),Z1175,Z1175⟩,⟨Z2058,(R (zp true [26,41,62] [] 0 0 (by decide)) u91 91),Z2058,Z2058⟩,⟨Z2970,(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),Z2970,Z2970⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R (R Z1330 u28 28) u30 30),(zp true [14,22,47] [] 0 0 (by decide)),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨bk43.2.1.1.2.2.1,(zp false [17] [40,46] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3328,(R (zp false [6,20,29] [] 0 0 (by decide)) u30 30),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 26 2 (by decide)),(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u104 104),bk65.1.2.1.2.2.2⟩,⟨Z898,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u78 78) u91 91),Z898,Z898⟩,⟨Z1586,(R (R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1586,Z1586⟩,⟨bk113.1.1.2.1.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z268,(zb 51 4 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u30 30),Z268⟩,⟨Z1099,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z1099,Z1099⟩,⟨(R Z1884 u104 104),(zp true [22,41,62] [] 0 0 (by decide)),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u119 bk113.2.2.1.2.2.2 119),(R (zp false [3,9,29] [] 0 0 (by decide)) u30 30),(R u119 bk113.2.2.1.2.2.2 119),(R u119 bk113.2.2.1.2.2.2 119)⟩⟩,⟨⟨Z385,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z385,Z385⟩,⟨(R u119 Z1192 119),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2175,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2175,Z2175⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u92 Z597 92),(R (R (zp true [26,31] [32] 0 1 (by decide)) u91 91) u96 96),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1350,(R (R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),Z1350,Z1350⟩,⟨bk45.1.2.2.1.1,(R (zp false [3,39] [46] 0 1 (by decide)) u104 104),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3394,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30),Z3394,Z3394⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 33 3 (by decide)),(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u104 104),bk65.2.1.1.2.2.1⟩,⟨Z941,(zp true [7,14,59] [] 0 0 (by decide)),Z941,Z941⟩,⟨(R Z1624 u91 91),(zp true [21,25,47] [] 0 0 (by decide)),(R Z1624 u91 91),(R Z1624 u91 91)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [20,39] [40] 1 0 (by decide)) u104 104),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R Z298 u78 78),(m.conC 1 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u30 30),(R Z298 u78 78)⟩,⟨Z1130,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1130,Z1130⟩,⟨Z1956,(zp true [25,37,41] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u120 (R u119 Z2815 119) 120),(zp false [3,17,23] [] 0 0 (by decide)),(R u120 (R u119 Z2815 119) 120),(R u120 (R u119 Z2815 119) 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1224 u56 56),(R (R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u96 96) u126 126),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨bk43.1.2.2.2.1.2,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u92 Z3093 92),(R (zp false [5,20,29] [] 0 0 (by decide)) u30 30),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R (R u92 (R (R Z1464 u84 84) u91 91) 92) u96 96),(zp true [14,37,59] [] 0 0 (by decide)),(R (R u92 (R (R Z1464 u84 84) u91 91) 92) u96 96),(R (R u92 (R (R Z1464 u84 84) u91 91) 92) u96 96)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [6,39] [40] 1 0 (by decide)) u104 104),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3454,(zp false [9,18,51] [] 0 0 (by decide)),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 18 4 (by decide)),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.1⟩,⟨Z756,(zp true [37,62] [32] 0 1 (by decide)),Z756,Z756⟩,⟨Z1506,(R (R (zp true [19,25,31] [] 0 0 (by decide)) u84 84) u96 96),Z1506,Z1506⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z185,(zb 39 2 (by decide)),(R (zp false [17,23,39] [] 0 0 (by decide)) u104 104),Z185⟩,⟨Z1002,(R (zp true [7,25,26] [] 0 0 (by decide)) u91 91),Z1002,Z1002⟩,⟨Z1778,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1778,Z1778⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [29,53] [40] 1 0 (by decide)) u30 30),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z344,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),(zp false [23,30,57] [] 0 0 (by decide)),Z344⟩,⟨Z1150,(R (R (zp true [13,14,26] [] 0 0 (by decide)) u78 78) u91 91),Z1150,Z1150⟩,⟨Z2018,(R (R (zp true [26,31,41] [] 0 0 (by decide)) u91 91) u96 96),Z2018,Z2018⟩,⟨Z2893,(zp false [3,23,51] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z501,(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),Z501,Z501⟩,⟨Z1290,(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),Z1290,Z1290⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 Z3271 64),(R (zp false [6,9,29] [] 0 0 (by decide)) u30 30),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 23 2 (by decide)),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.1.1⟩,⟨(R Z828 u96 96),(zp true [47,62] [32] 0 1 (by decide)),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1574,(R (R (zp true [19,31,38] [] 0 0 (by decide)) u84 84) u96 96),Z1574,Z1574⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,23] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 4 (by decide)),(zp false [17,51,57] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1072,(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),Z1072,Z1072⟩,⟨Z1853,(R (zp true [22,31,47] [] 0 0 (by decide)) u96 96),Z1853,Z1853⟩,⟨(R u120 Z2665 120),(zp false [3,6,18] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z366,(zp true [11,35] [16] 1 0 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u30 30),Z366⟩,⟨Z1179,(R (R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u84 84) u126 126),Z1179,Z1179⟩,⟨Z2067,(R (R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),Z2067,Z2067⟩,⟨Z2976,(zp false [5,6,9] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [22,31] [16] 1 0 (by decide)) u96 96),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u92 Z1336 92),(R (zp true [14,25,26] [] 0 0 (by decide)) u91 91),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,9] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3353,(R (zp false [6,29,30] [] 0 0 (by decide)) u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 28 4 (by decide)),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.2.1⟩,⟨Z907,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z907,Z907⟩,⟨Z1590,(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),Z1590,Z1590⟩,⟨bk113.1.1.2.2.2.2,(zp false [18,30] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z272,(zb 53 4 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),Z272⟩,⟨Z1107,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z1107,Z1107⟩,⟨(R Z1888 u104 104),(R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2734,(zp false [3,9,53] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z393,(R (R (zp true [13,26] [16] 1 0 (by decide)) u78 78) u91 91),Z393,Z393⟩,⟨Z1201,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u91 91),Z1201,Z1201⟩,⟨Z2180,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),Z2180,Z2180⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u92 Z605 92),(R (zp true [26,41] [16] 1 0 (by decide)) u91 91),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1358,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1358,Z1358⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,20] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3401,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z141,(zb 35 0 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),Z141⟩,⟨Z958,(R (zp true [7,19,25] [] 0 0 (by decide)) u84 84),Z958,Z958⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [21,26,47] [] 0 0 (by decide)) u91 91),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [23,29] [40] 1 0 (by decide)) u30 30),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z308,(zb 62 2 (by decide)),(zp false [20,33,51] [] 0 0 (by decide)),Z308⟩,⟨Z1134,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1134,Z1134⟩,⟨Z1965,(zp true [25,38,59] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R u120 (R u119 Z2819 119) 120),(zp false [3,17,33] [] 0 0 (by decide)),(R u120 (R u119 Z2819 119) 120),(R u120 (R u119 Z2819 119) 120)⟩⟩,⟨⟨Z459,(R (zp true [14,26] [16] 1 0 (by decide)) u91 91),Z459,Z459⟩,⟨Z1230,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1230,Z1230⟩,⟨bk43.1.2.2.1.2.2,(zp true [35,37,41] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z3105,(R (zp false [5,23,29] [] 0 0 (by decide)) u30 30),Z3105,Z3105⟩⟩,⟨⟨Z689,(R (R (R (zp true [31,61] [16] 0 0 (by decide)) u62 62) u96 96) u126 126),Z689,Z689⟩,⟨Z1483,(zp true [14,38,59] [] 0 0 (by decide)),Z1483,Z1483⟩,⟨(R u109 Z2328 109),(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3460,(zp false [9,23,24] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 20 0 (by decide)),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.2.2⟩,⟨Z773,(zp true [41,59] [32] 0 1 (by decide)),Z773,Z773⟩,⟨Z1515,(R (zp true [19,25,41] [] 0 0 (by decide)) u84 84),Z1515,Z1515⟩,⟨Z2435,(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),Z2435,Z2435⟩⟩,⟨⟨(R Z191 u84 84),(zb 41 1 (by decide)),(R (zp false [17,24,29] [] 0 0 (by decide)) u30 30),(R Z191 u84 84)⟩,⟨(R Z1011 u28 28),(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1782,(R (zp true [22,26,28] [] 0 0 (by decide)) u91 91),Z1782,Z1782⟩,⟨bk113.2.1.1.2.2.2,(zp false [30,51] [46] 0 1 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z349,(zp true [11,14] [16] 1 0 (by decide)),(R (zp false [23,39,51] [] 0 0 (by decide)) u104 104),Z349⟩,⟨Z1156,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1156,Z1156⟩,⟨(R u119 Z2038 119),(R (R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),(R u119 Z2038 119),(R u119 Z2038 119)⟩,⟨bk113.2.2.2.2.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u30 30),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [21,26] [16] 1 0 (by decide)) u91 91),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1304 u91 91),(R (R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3318,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 24 2 (by decide)),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk1.1.2.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1578,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1578,Z1578⟩,⟨bk49.1.1.2.2.2.1,(zp false [17,30] [40] 1 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z244,(zb 47 3 (by decide)),(R (zp false [18,23,39] [] 0 0 (by decide)) u104 104),Z244⟩,⟨Z1089,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1089,Z1089⟩,⟨Z1862,(zp true [22,35,47] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R Z2678 u84 84),(zp false [3,6,30] [] 0 0 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z375 u16 16),(zp true [11,38] [16] 1 0 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u30 30),(R Z375 u16 16)⟩,⟨(R u119 Z1183 119),(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u91 91),(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2988,(R (zp false [5,6,39] [] 0 0 (by decide)) u104 104),Z2988,Z2988⟩⟩,⟨⟨Z565,(zp true [22,47] [16] 1 0 (by decide)),Z565,Z565⟩,⟨Z1342,(zp true [14,25,47] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,17] [46] 0 1 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3373,(R (zp false [6,29,53] [] 0 0 (by decide)) u30 30),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 31 2 (by decide)),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u30 30),bk1.2.1.2.1.1⟩,⟨Z928,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z928,Z928⟩,⟨Z1613,(R (R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1613,Z1613⟩,⟨Z2522,(zp false [18,51] [46] 0 1 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z285,(zb 57 0 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u30 30),Z285⟩,⟨Z1122,(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),Z1122,Z1122⟩,⟨bk109.1.1.2.1.1,(R (zp true [25,26,47] [] 0 0 (by decide)) u91 91),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R (R Z2758 u56 56) u62 62),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨(R Z403 u104 104),(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1206,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1206,Z1206⟩,⟨Z2200,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),Z2200,Z2200⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [5,17,29] [] 0 0 (by decide)) u30 30),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u92 Z611 92),(R (R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u91 91) u126 126),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1382 u28 28),(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk109.1.2.2.2.1,(zp false [6,9] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3432,(zp false [9,17,33] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z160,(zb 35 5 (by decide)),(zp false [17,18,30] [] 0 0 (by decide)),Z160⟩,⟨(R (R Z983 u84 84) u91 91),(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1731,(R (R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1731,Z1731⟩,⟨bk113.1.2.2.2.1,(R (zp false [24,29] [40] 1 0 (by decide)) u30 30),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z321,(zp true [7,11] [32] 0 1 (by decide)),(zp false [23,24,33] [] 0 0 (by decide)),Z321⟩,⟨Z1138,(zp true [11,35,47] [] 0 0 (by decide)),Z1138,Z1138⟩,⟨Z1979,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1979,Z1979⟩,⟨(R u120 (R u119 Z2823 119) 120),(zp false [3,18,23] [] 0 0 (by decide)),(R u120 (R u119 Z2823 119) 120),(R u120 (R u119 Z2823 119) 120)⟩⟩,⟨⟨Z472,(zp true [14,35] [32] 0 1 (by decide)),Z472,Z472⟩,⟨(R (R Z1248 u84 84) u96 96),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨bk107.1.2.2.2.2.1,(zp true [35,47,62] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [5,23,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(zp true [35,37] [32] 0 1 (by decide)),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1489 u30 30),(zp true [14,47,59] [] 0 0 (by decide)),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk45.2.1.2.2.2.2,(zp false [9,24] [40] 1 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3465,(R (zp false [9,23,39] [] 0 0 (by decide)) u104 104),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 17 3 (by decide)),(R (R (zp false [9,29,39] [] 0 0 (by decide)) u30 30) u104 104),bk1.1.1.2.1.2.1⟩,⟨(R Z747 u16 16),(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1496,(R (zp true [19,22,25] [] 0 0 (by decide)) u84 84),Z1496,Z1496⟩,⟨bk109.2.1.2.2.2.2,(zp false [9,57] [40] 1 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z166,(zb 38 0 (by decide)),(R (zp false [17,20,29] [] 0 0 (by decide)) u30 30),Z166⟩,⟨Z990,(R (zp true [7,21,26] [] 0 0 (by decide)) u91 91),Z990,Z990⟩,⟨Z1768,(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1768,Z1768⟩,⟨Z2574,(zp false [24,57] [40] 1 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z331,(R (zp true [7,26] [32] 0 1 (by decide)) u91 91),(R (zp false [23,29,33] [] 0 0 (by decide)) u30 30),Z331⟩,⟨Z1143,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1143,Z1143⟩,⟨(R Z1990 u104 104),(R (zp true [26,28,47] [] 0 0 (by decide)) u91 91),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u119 Z2833 119),(zp false [3,20,23] [] 0 0 (by decide)),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z481,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),Z481,Z481⟩,⟨Z1270,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1270,Z1270⟩,⟨bk107.1.2.2.1.2.1,(zp true [37,47,59] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3211,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 22 0 (by decide)),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.2.2⟩,⟨Z810,(zp true [47,59] [16] 1 0 (by decide)),Z810,Z810⟩,⟨(R (R Z1567 u96 96) u126 126),(R (R (zp true [19,26,35] [] 0 0 (by decide)) u84 84) u91 91),(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R (R Z2485 u104 104) u128 128),(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 42 0 (by decide)),(R (zp false [17,29,51] [] 0 0 (by decide)) u30 30),bk1.2.2.1.1.2.2⟩,⟨Z1057,(R (R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),Z1057,Z1057⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [22,26,62] [] 0 0 (by decide)) u91 91),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R Z2650 u56 56),(R (zp false [39,57] [46] 0 1 (by decide)) u104 104),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z354,(zp true [11,22] [16] 1 0 (by decide)),(R (zp false [24,39,51] [] 0 0 (by decide)) u104 104),Z354⟩,⟨(R Z1170 u55 55),(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84),(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨Z2053,(R (zp true [26,38,59] [] 0 0 (by decide)) u91 91),Z2053,Z2053⟩,⟨Z2960,(zp false [3,30,33] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [21,47] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1316,(zp true [14,22,28] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨bk43.2.1.2.2.2.2,(zp true [47,59,62] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3325,(R (zp false [6,17,29] [] 0 0 (by decide)) u30 30),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 25 4 (by decide)),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u30 30),bk65.1.2.1.1.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1583,(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),Z1583,Z1583⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,51] [46] 0 1 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z262,(zb 48 4 (by decide)),(R (zp false [18,29,30] [] 0 0 (by decide)) u30 30),Z262⟩,⟨Z1095,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1095,Z1095⟩,⟨Z1877,(zp true [22,38,59] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,9,20] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z381,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),Z381,Z381⟩,⟨Z1188,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1188,Z1188⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [28,41,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z2997 u126 126),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1347 92),(R (zp true [14,26,41] [] 0 0 (by decide)) u91 91),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk45.2.1.1.1.1,(zp false [3,30] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3388,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 33 0 (by decide)),(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),bk65.2.1.2.1.2.1⟩,⟨(R Z933 u84 84),(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1621 u91 91) u96 96),(R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨bk49.1.2.2.2.1,(R (zp false [20,29] [40] 1 0 (by decide)) u30 30),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R Z295 u78 78),(zb 59 2 (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u30 30),(R Z295 u78 78)⟩,⟨Z1127,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1127,Z1127⟩,⟨Z1943,(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1943,Z1943⟩,⟨(R u120 Z2773 120),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z429,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z429,Z429⟩,⟨Z1218,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z1218,Z1218⟩,⟨Z2205,(R (R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z2205,Z2205⟩,⟨(R Z3076 u28 28),(R (zp false [5,18,29] [] 0 0 (by decide)) u30 30),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [28,37] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R u92 (R (R Z1461 u84 84) u91 91) 92) u96 96),(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),(R (R u92 (R (R Z1461 u84 84) u91 91) 92) u96 96),(R (R u92 (R (R Z1461 u84 84) u91 91) 92) u96 96)⟩,⟨bk109.2.1.1.1.2,(R (zp false [6,29] [40] 1 0 (by decide)) u30 30),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3439,(R (zp false [9,18,29] [] 0 0 (by decide)) u30 30),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 18 1 (by decide)),(R (zp false [9,33,39] [] 0 0 (by decide)) u104 104),bk65.1.1.1.1.2.1⟩,⟨Z752,(zp true [37,41] [32] 0 1 (by decide)),Z752,Z752⟩,⟨Z1500,(R (zp true [19,22,59] [] 0 0 (by decide)) u84 84),Z1500,Z1500⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z176,(zb 38 4 (by decide)),(zp false [17,23,24] [] 0 0 (by decide)),Z176⟩,⟨Z996,(zp true [7,22,47] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1774,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1774,Z1774⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [29,39] [40] 1 0 (by decide)) u30 30) u104 104),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z340,(zp true [7,37] [32] 0 1 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u30 30),Z340⟩,⟨Z1147,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1147,Z1147⟩,⟨Z1994,(R (R (zp true [26,31,35] [] 0 0 (by decide)) u91 91) u96 96),Z1994,Z1994⟩,⟨(R u120 (R u119 Z2873 119) 120),(R (zp false [3,23,29] [] 0 0 (by decide)) u30 30),(R u120 (R u119 Z2873 119) 120),(R u120 (R u119 Z2873 119) 120)⟩⟩,⟨⟨Z489,(R (R (zp true [19,31] [32] 0 1 (by decide)) u84 84) u96 96),Z489,Z489⟩,⟨Z1279,(R (zp true [14,19,25] [] 0 0 (by decide)) u84 84),Z1279,Z1279⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u119 Z3255 119),(R (zp false [5,30,39] [] 0 0 (by decide)) u104 104),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 22 5 (by decide)),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.1.2⟩,⟨(R Z825 u78 78),(R (R (zp true [47,61] [32] 0 0 (by decide)) u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨bk49.1.1.1.2.2.1,(zp false [17,18] [40] 1 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 44 0 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨Z1067,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),Z1067,Z1067⟩,⟨Z1837,(zp true [22,28,62] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R u120 Z2659 120),(R (zp false [3,5,29] [] 0 0 (by decide)) u30 30),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z360,(R (zp true [11,31] [16] 0 0 (by decide)) u96 96),(R (zp false [29,30,53] [] 0 0 (by decide)) u30 30),Z360⟩,⟨Z1176,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),Z1176,Z1176⟩,⟨Z2060,(R (zp true [26,47,59] [] 0 0 (by decide)) u91 91),Z2060,Z2060⟩,⟨(R Z2971 u62 62),(R (zp false [3,39,51] [] 0 0 (by decide)) u104 104),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [22,26] [16] 1 0 (by decide)) u91 91),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R (R Z1333 u28 28) u30 30),(zp true [14,22,59] [] 0 0 (by decide)),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨bk43.2.2.1.1.1,(zp false [20] [40,46] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3337,(R (zp false [6,23,29] [] 0 0 (by decide)) u30 30),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 26 4 (by decide)),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.1⟩,⟨Z904,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z904,Z904⟩,⟨Z1587,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),Z1587,Z1587⟩,⟨bk113.1.1.2.2.1,(zp false [18,23] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z269,(zb 51 5 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u30 30),Z269⟩,⟨Z1101,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z1101,Z1101⟩,⟨(R Z1885 u104 104),(zp true [22,47,59] [] 0 0 (by decide)),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u119 bk113.2.2.1.2.2.1 119),(zp false [3,9,30] [] 0 0 (by decide)),(R u119 bk113.2.2.1.2.2.1 119),(R u119 bk113.2.2.1.2.2.1 119)⟩⟩,⟨⟨Z387,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),Z387,Z387⟩,⟨(R u119 Z1193 119),(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2176,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z2176,Z2176⟩,⟨bk43.2.2.2.1.2.1,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u30 30),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u92 Z599 92),(R (zp true [26,35] [32] 0 1 (by decide)) u91 91),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1351,(R (zp true [14,26,62] [] 0 0 (by decide)) u91 91),Z1351,Z1351⟩,⟨bk45.1.2.1.2.2.2,(zp false [3,51] [46] 0 1 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3395,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z3395,Z3395⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 33 4 (by decide)),(R (R (zp false [15,39,57] [] 0 0 (by decide)) u16 16) u104 104),bk65.2.1.1.1.2.1⟩,⟨Z953,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z953,Z953⟩,⟨(R u64 Z1634 64),(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk49.1.2.2.2.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R Z299 u78 78),(m.conC 7 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u30 30),(R Z299 u78 78)⟩,⟨Z1131,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1131,Z1131⟩,⟨Z1959,(zp true [25,37,59] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R u120 (R u119 Z2816 119) 120),(zp false [3,17,24] [] 0 0 (by decide)),(R u120 (R u119 Z2816 119) 120),(R u120 (R u119 Z2816 119) 120)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1225 u56 56),(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨bk43.2.1.1.1.1,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u92 Z3094 92),(zp false [5,20,30] [] 0 0 (by decide)),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [28,62] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u96 96),(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u92 (R Z1465 u84 84) 92) u96 96),(R (R u92 (R Z1465 u84 84) 92) u96 96)⟩,⟨bk109.1.2.1.2.1,(zp false [6,51] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3455,(zp false [9,18,57] [] 0 0 (by decide)),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 18 5 (by decide)),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.2.2⟩,⟨Z758,(R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u126 126),Z758,Z758⟩,⟨Z1507,(R (zp true [19,25,35] [] 0 0 (by decide)) u84 84),Z1507,Z1507⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨(R Z188 u84 84),(zb 39 4 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),(R Z188 u84 84)⟩,⟨Z1005,(R (zp true [7,25,31] [] 0 0 (by decide)) u96 96),Z1005,Z1005⟩,⟨Z1779,(zp true [22,25,47] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.1.2.1.1,(R (zp false [29,57] [40] 1 0 (by decide)) u30 30),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z346,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (zp false [23,33,39] [] 0 0 (by decide)) u104 104),Z346⟩,⟨Z1151,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),Z1151,Z1151⟩,⟨(R Z2020 u55 55),(R (R (zp true [26,31,47] [] 0 0 (by decide)) u91 91) u96 96),(R Z2020 u55 55),(R Z2020 u55 55)⟩,⟨bk49.2.2.2.1.1,(R (zp false [3,24,39] [] 0 0 (by decide)) u104 104),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z505,(R (R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u84 84) u126 126),Z505,Z505⟩,⟨Z1299,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1299,Z1299⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u64 Z3274 64),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 23 4 (by decide)),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk1.1.2.2.1.2.1⟩,⟨(R (R Z829 u78 78) u96 96),(R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u126 126),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1575,(R (R (zp true [19,31,41] [] 0 0 (by decide)) u84 84) u96 96),Z1575,Z1575⟩,⟨bk49.1.1.2.1.2.2,(zp false [17,24] [40] 1 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 47 0 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u30 30),bk65.2.2.2.1.1⟩,⟨Z1076,(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1076,Z1076⟩,⟨Z1856,(R (zp true [22,31,59] [] 0 0 (by decide)) u96 96),Z1856,Z1856⟩,⟨(R u120 Z2666 120),(zp false [3,6,20] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z369,(zp true [11,35] [32] 0 1 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u30 30),Z369⟩,⟨Z1180,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),Z1180,Z1180⟩,⟨(R Z2074 u56 56),(R (R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u91 91) u126 126),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z2982,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z2982,Z2982⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u92 Z1337 92),(R (zp true [14,25,31] [] 0 0 (by decide)) u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk107.2.1.2.1.1,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3357,(R (zp false [6,29,33] [] 0 0 (by decide)) u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z87,(m.conC 5 (by decide)),(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z87⟩,⟨Z908,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z908,Z908⟩,⟨Z1591,(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),Z1591,Z1591⟩,⟨bk113.1.2.1.1.2.2,(zp false [18,30] [46] 0 1 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z273,(zb 53 5 (by decide)),(zp false [18,33,51] [] 0 0 (by decide)),Z273⟩,⟨Z1108,(zp true [11,14,47] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨(R Z1889 u104 104),(R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R (R Z2755 u56 56) u62 62),(zp false [3,9,57] [] 0 0 (by decide)),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z396,(R (R (zp true [13,26] [32] 0 1 (by decide)) u78 78) u91 91),Z396,Z396⟩,⟨Z1202,(R (R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u91 91) u126 126),Z1202,Z1202⟩,⟨Z2197,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z2197,Z2197⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R u92 Z607 92),(R (zp true [26,41] [32] 0 1 (by decide)) u91 91),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1371,(zp true [14,28,62] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R u45 Z2312 45),(R (zp false [5,29] [40] 1 0 (by decide)) u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3412,(zp false [9,17,18] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z151,(zb 35 1 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),Z151⟩,⟨Z959,(R (R (zp true [7,19,26] [] 0 0 (by decide)) u84 84) u91 91),Z959,Z959⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [23,29] [46] 0 1 (by decide)) u30 30),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z309,(zb 62 3 (by decide)),(R (zp false [20,39,51] [] 0 0 (by decide)) u104 104),Z309⟩,⟨Z1135,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z1135,Z1135⟩,⟨Z1967,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1967,Z1967⟩,⟨(R u120 (R u119 Z2820 119) 120),(R (zp false [3,17,39] [] 0 0 (by decide)) u104 104),(R u120 (R u119 Z2820 119) 120),(R u120 (R u119 Z2820 119) 120)⟩⟩,⟨⟨Z463,(R (zp true [14,26] [32] 0 1 (by decide)) u91 91),Z463,Z463⟩,⟨(R u120 Z1231 120),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk45.2.2.2.2.2.1,(zp false [5,23,30] [] 0 0 (by decide)),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u96 96) u126 126),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1484,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1484,Z1484⟩,⟨Z2329,(zp false [9,17] [40] 1 0 (by decide)),Z2329,Z2329⟩,⟨Z3462,(R (zp false [9,23,29] [] 0 0 (by decide)) u30 30),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 20 1 (by decide)),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.1⟩,⟨Z774,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),Z774,Z774⟩,⟨Z1516,(R (zp true [19,25,47] [] 0 0 (by decide)) u84 84),Z1516,Z1516⟩,⟨(R Z2457 u16 16),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z192 u84 84),(zb 41 2 (by decide)),(zp false [17,24,51] [] 0 0 (by decide)),(R Z192 u84 84)⟩,⟨(R Z1014 u28 28),(R (R (zp true [7,26,31] [] 0 0 (by decide)) u91 91) u96 96),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1784,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u91 91) u96 96),Z1784,Z1784⟩,⟨bk113.2.1.1.1.2.1,(zp false [30,53] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z350,(zp true [11,14] [32] 0 1 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),Z350⟩,⟨Z1159,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨(R u119 Z2041 119),(R (zp true [26,37,59] [] 0 0 (by decide)) u91 91),(R u119 Z2041 119),(R u119 Z2041 119)⟩,⟨bk113.2.2.2.2.1.2,(R (R (zp false [3,29,39] [] 0 0 (by decide)) u30 30) u104 104),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z509,(R (zp true [21,26] [32] 0 1 (by decide)) u91 91),Z509,Z509⟩,⟨Z1305,(zp true [14,21,41] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨bk43.2.1.2.1.2.1,(zp true [41,47,62] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3319,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u30 30),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 24 3 (by decide)),(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u104 104),bk1.1.2.2.2.1.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1579,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z1579,Z1579⟩,⟨bk49.1.2.1.1.2.1,(zp false [17,30] [46] 0 1 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z247,(zb 47 4 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),Z247⟩,⟨Z1090,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1090,Z1090⟩,⟨Z1863,(R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1863,Z1863⟩,⟨Z2681,(R (zp false [3,6,39] [] 0 0 (by decide)) u104 104),Z2681,Z2681⟩⟩,⟨⟨(R Z377 u16 16),(zp true [11,41] [32] 0 1 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u30 30),(R Z377 u16 16)⟩,⟨(R u119 Z1184 119),(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2992,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z2992,Z2992⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1343,(zp true [14,25,59] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,18] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3375,(R (zp false [6,30,39] [] 0 0 (by decide)) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 31 3 (by decide)),(R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u30 30) u104 104),bk1.2.1.1.2.1.2⟩,⟨Z929,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z929,Z929⟩,⟨Z1614,(R (R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1614,Z1614⟩,⟨bk49.1.2.1.2.2.2,(zp false [18,53] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z286,(zb 57 2 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),Z286⟩,⟨Z1123,(R (R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1123,Z1123⟩,⟨bk109.1.1.2.2.1,(R (R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R (R Z2760 u56 56) u62 62),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R Z404 u104 104),(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1207,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1207,Z1207⟩,⟨Z2201,(R (R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z2201,Z2201⟩,⟨(R Z3047 u91 91),(zp false [5,17,30] [] 0 0 (by decide)),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z613,(R (R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u91 91) u126 126),Z613,Z613⟩,⟨(R Z1383 u28 28),(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk109.2.1.1.1.1,(zp false [6,17] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3433,(R (zp false [9,17,39] [] 0 0 (by decide)) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z161,(zb 37 0 (by decide)),(R (zp false [17,18,39] [] 0 0 (by decide)) u104 104),Z161⟩,⟨(R (R Z984 u84 84) u91 91),(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1742,(zp true [21,35,37] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.2.2.1.2.2,(zp false [24,30] [46] 0 1 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z323,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),(R (zp false [23,24,39] [] 0 0 (by decide)) u104 104),Z323⟩,⟨Z1139,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1139,Z1139⟩,⟨Z1986,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1986,Z1986⟩,⟨(R u119 Z2827 119),(R (zp false [3,18,29] [] 0 0 (by decide)) u30 30),(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z474,(zp true [14,37] [32] 0 1 (by decide)),Z474,Z474⟩,⟨Z1254,(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1254,Z1254⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk109.2.2.2.2.1,(R (zp false [5,24,29] [] 0 0 (by decide)) u30 30),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R Z696 u30 30),(zp true [35,38] [32] 0 1 (by decide)),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1490 u30 30),(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk45.2.1.2.2.1,(R (zp false [9,29] [40] 1 0 (by decide)) u30 30),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3467,(zp false [9,23,57] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 17 4 (by decide)),(R (zp false [9,29,51] [] 0 0 (by decide)) u30 30),bk1.1.1.2.1.2.2⟩,⟨(R Z748 u16 16),(zp true [35,62] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1497,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u84 84) u96 96),Z1497,Z1497⟩,⟨bk109.2.1.2.2.1,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z167,(zb 38 1 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),Z167⟩,⟨Z992,(zp true [7,21,37] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1769,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1769,Z1769⟩,⟨Z2575,(R (zp false [29,30] [40] 1 0 (by decide)) u30 30),Z2575,Z2575⟩⟩,⟨⟨Z333,(zp true [7,28] [32] 0 1 (by decide)),(R (R (zp false [23,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z333⟩,⟨Z1144,(zp true [11,41,62] [] 0 0 (by decide)),Z1144,Z1144⟩,⟨(R Z1991 u104 104),(R (zp true [26,28,59] [] 0 0 (by decide)) u91 91),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u119 Z2839 119),(R (zp false [3,20,29] [] 0 0 (by decide)) u30 30),(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨Z483,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),Z483,Z483⟩,⟨Z1275,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1275,Z1275⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R Z3237 u55 55),(R (zp false [5,29,51] [] 0 0 (by decide)) u30 30),(R Z3237 u55 55),(R Z3237 u55 55)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 22 2 (by decide)),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.1⟩,⟨Z812,(zp true [47,59] [32] 0 1 (by decide)),Z812,Z812⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u91 91),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R (R Z2486 u104 104) u128 128),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 42 2 (by decide)),(R (zp false [17,29,53] [] 0 0 (by decide)) u30 30),bk1.2.2.1.2.2.2⟩,⟨Z1063,(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),Z1063,Z1063⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [22,28,31] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R Z2651 u56 56),(zp false [3,5,6] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z356,(R (zp true [11,26] [16] 1 0 (by decide)) u91 91),(R (zp false [29,30,33] [] 0 0 (by decide)) u30 30),Z356⟩,⟨(R Z1172 u55 55),(R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u84 84) u96 96),(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z2054,(R (R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),Z2054,Z2054⟩,⟨Z2962,(R (zp false [3,30,39] [] 0 0 (by decide)) u104 104),Z2962,Z2962⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zp true [21,47] [32] 0 1 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1317,(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),Z1317,Z1317⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3326,(R (zp false [6,18,29] [] 0 0 (by decide)) u30 30),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 26 0 (by decide)),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.1.1⟩,⟨Z883,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z883,Z883⟩,⟨Z1584,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1584,Z1584⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,53] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z263,(zb 51 0 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u30 30),Z263⟩,⟨Z1096,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1096,Z1096⟩,⟨Z1878,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1878,Z1878⟩,⟨bk113.2.2.1.1.1,(zp false [3,9,23] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z382,(zp true [11,62] [32] 0 1 (by decide)),Z382,Z382⟩,⟨(R u119 Z1189 119),(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z2998 u126 126),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z592,(zp true [25,62] [32] 0 1 (by decide)),Z592,Z592⟩,⟨(R u92 Z1348 92),(R (zp true [14,26,47] [] 0 0 (by decide)) u91 91),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,30] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3392,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z3392,Z3392⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 33 1 (by decide)),(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u104 104),bk65.2.1.1.2.1.1⟩,⟨Z934,(zp true [7,14,35] [] 0 0 (by decide)),Z934,Z934⟩,⟨(R Z1622 u96 96),(R (zp true [21,25,31] [] 0 0 (by decide)) u96 96),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨bk49.1.2.2.1.2.2,(zp false [20,30] [46] 0 1 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z296,(m.conC 8 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u30 30),Z296⟩,⟨Z1128,(R (R (zp true [11,26,31] [] 0 0 (by decide)) u91 91) u96 96),Z1128,Z1128⟩,⟨Z1949,(zp true [25,35,37] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨(R u120 Z2776 120),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1222,(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96),Z1222,Z1222⟩,⟨Z2206,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z2206,Z2206⟩,⟨(R u92 Z3082 92),(zp false [5,18,51] [] 0 0 (by decide)),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [28,41] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R (R u92 (R Z1462 u91 91) 92) u96 96),(zp true [14,35,41] [] 0 0 (by decide)),(R (R u92 (R Z1462 u91 91) 92) u96 96),(R (R u92 (R Z1462 u91 91) 92) u96 96)⟩,⟨bk109.1.2.1.2.2.2,(zp false [6,30] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3451,(zp false [9,18,33] [] 0 0 (by decide)),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 18 2 (by decide)),(R (zp false [9,39,51] [] 0 0 (by decide)) u104 104),bk65.1.1.1.2.1⟩,⟨Z753,(zp true [37,47] [32] 0 1 (by decide)),Z753,Z753⟩,⟨Z1501,(R (R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1501,Z1501⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z178,(zb 38 5 (by decide)),(R (zp false [17,23,29] [] 0 0 (by decide)) u30 30),Z178⟩,⟨Z999,(zp true [7,22,59] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1775,(zp true [21,47,62] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨(R u119 bk113.2.1.2.1.2.2 119),(R (zp false [29,51] [40] 1 0 (by decide)) u30 30),(R u119 bk113.2.1.2.1.2.2 119),(R u119 bk113.2.1.2.1.2.2 119)⟩⟩,⟨⟨Z341,(zp true [7,47] [16] 1 0 (by decide)),(zp false [23,30,33] [] 0 0 (by decide)),Z341⟩,⟨Z1148,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),Z1148,Z1148⟩,⟨(R Z1995 u104 104),(R (R (zp true [26,31,37] [] 0 0 (by decide)) u91 91) u96 96),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u120 Z2879 120),(zp false [3,23,30] [] 0 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z499,(R (zp true [19,41] [16] 1 0 (by decide)) u84 84),Z499,Z499⟩,⟨Z1286,(R (R (zp true [14,19,31] [] 0 0 (by decide)) u84 84) u96 96),Z1286,Z1286⟩,⟨bk107.2.1.1.1.2.1,(zp true [38,41,62] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R Z3260 u128 128),(zp false [5,30,53] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 23 0 (by decide)),(R (R (zp false [15,18,39] [] 0 0 (by decide)) u16 16) u104 104),bk1.1.2.1.2.2.1⟩,⟨(R (R Z826 u78 78) u96 96),(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1572,(R (R (zp true [19,31,35] [] 0 0 (by decide)) u84 84) u96 96),Z1572,Z1572⟩,⟨bk49.1.1.1.1.2.1,(zp false [17,18] [46] 0 1 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 44 1 (by decide)),(R (zp false [17,33,39] [] 0 0 (by decide)) u104 104),bk65.2.2.1.2.1.1⟩,⟨Z1068,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),Z1068,Z1068⟩,⟨Z1849,(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),Z1849,Z1849⟩,⟨(R u120 Z2660 120),(zp false [3,5,33] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z363,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),(R (zp false [29,30,57] [] 0 0 (by decide)) u30 30),Z363⟩,⟨Z1177,(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),Z1177,Z1177⟩,⟨Z2062,(R (R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),Z2062,Z2062⟩,⟨(R Z2972 u62 62),(R (zp false [3,39,53] [] 0 0 (by decide)) u104 104),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [22,26] [32] 0 1 (by decide)) u91 91),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u92 Z1334 92),(R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,5] [40] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3339,(R (zp false [6,23,39] [] 0 0 (by decide)) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 28 0 (by decide)),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.2.2⟩,⟨Z905,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z905,Z905⟩,⟨Z1588,(R (R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1588,Z1588⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [18,29] [40] 1 0 (by decide)) u30 30),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z270,(zb 53 0 (by decide)),(R (zp false [18,29,57] [] 0 0 (by decide)) u30 30),Z270⟩,⟨Z1102,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨(R Z1886 u104 104),(R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,9,33] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z390,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),Z390,Z390⟩,⟨(R u119 Z1194 119),(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u91 91),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2177,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z2177,Z2177⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z602,(R (zp true [26,37] [32] 0 1 (by decide)) u91 91),Z602,Z602⟩,⟨Z1352,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1352,Z1352⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3397,(R (R (zp false [9,15,39] [] 0 0 (by decide)) u16 16) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 33 5 (by decide)),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk65.2.1.1.1.2.2⟩,⟨Z954,(R (zp true [7,19,21] [] 0 0 (by decide)) u84 84),Z954,Z954⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (zp true [21,26,28] [] 0 0 (by decide)) u91 91),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨bk49.1.2.1.1.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z300,(zb 62 0 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u30 30),Z300⟩,⟨Z1132,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z1132,Z1132⟩,⟨Z1962,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1962,Z1962⟩,⟨(R u120 (R u119 Z2817 119) 120),(R (zp false [3,17,29] [] 0 0 (by decide)) u30 30),(R u120 (R u119 Z2817 119) 120),(R u120 (R u119 Z2817 119) 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [14,19] [32] 0 1 (by decide)) u84 84),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R Z1226 u56 56),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨bk43.1.2.2.2.1.1,(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u92 Z3098 92),(zp false [5,20,51] [] 0 0 (by decide)),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1466,(zp true [14,38,41] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk109.1.2.1.1.2,(zp false [6,53] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3456,(R (zp false [9,20,29] [] 0 0 (by decide)) u30 30),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 19 2 (by decide)),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.1⟩,⟨Z764,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z764,Z764⟩,⟨Z1513,(R (zp true [19,25,37] [] 0 0 (by decide)) u84 84),Z1513,Z1513⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u30 30),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z189,(zb 39 5 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),Z189⟩,⟨Z1008,(zp true [7,25,47] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1780,(zp true [22,25,59] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨(R u119 bk113.2.1.1.2.1 119),(zp false [30,33] [46] 0 1 (by decide)),(R u119 bk113.2.1.1.2.1 119),(R u119 bk113.2.1.1.2.1 119)⟩⟩,⟨⟨Z347,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),(zp false [23,33,51] [] 0 0 (by decide)),Z347⟩,⟨Z1153,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1153,Z1153⟩,⟨(R Z2021 u55 55),(R (R (R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u91 91) u96 96) u126 126),(R Z2021 u55 55),(R Z2021 u55 55)⟩,⟨bk113.2.2.2.1.2.2,(zp false [3,24,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u84 84) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1301 u91 91),(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u107 Z2241 107),(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3283 64),(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 24 0 (by decide)),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1576,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u84 84) u96 96),Z1576,Z1576⟩,⟨bk49.1.1.2.1.1,(R (zp false [17,29] [40] 1 0 (by decide)) u30 30),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 47 1 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u30 30),bk65.2.1.2.2.2.2⟩,⟨Z1077,(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),Z1077,Z1077⟩,⟨Z1858,(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1858,Z1858⟩,⟨Z2668,(zp false [3,6,23] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z372,(zp true [11,37] [16] 1 0 (by decide)),(R (R (zp false [29,39,51] [] 0 0 (by decide)) u30 30) u104 104),Z372⟩,⟨(R u119 Z1181 119),(R (R (zp true [13,21,26] [] 0 0 (by decide)) u78 78) u91 91),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2075 u56 56),(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2986,(zp false [5,6,23] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [22,35] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1338,(zp true [14,25,37] [] 0 0 (by decide)),Z1338,Z1338⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3359,(R (R (zp false [6,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,(zb 31 0 (by decide)),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),Z88⟩,⟨Z926,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z926,Z926⟩,⟨Z1592,(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1592,Z1592⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [18,39] [40] 1 0 (by decide)) u104 104),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z276,(m.conC 3 (by decide)),(R (zp false [18,39,51] [] 0 0 (by decide)) u104 104),Z276⟩,⟨Z1111,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z1111,Z1111⟩,⟨Z1890,(R (zp true [25,26,37] [] 0 0 (by decide)) u91 91),Z1890,Z1890⟩,⟨(R (R Z2756 u56 56) u62 62),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R Z401 u104 104),(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1203,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u78 78) u91 91),Z1203,Z1203⟩,⟨Z2198,(R (R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z2198,Z2198⟩,⟨bk107.2.2.2.1.2.2,(zp false [5,17,20] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R u92 Z608 92),(R (zp true [26,47] [16] 1 0 (by decide)) u91 91),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1374,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1374,Z1374⟩,⟨bk109.1.2.2.2.2.2,(zp false [5,30] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3417,(zp false [9,17,23] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z158,(zb 35 2 (by decide)),(zp false [17,18,24] [] 0 0 (by decide)),Z158⟩,⟨Z960,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u84 84) u96 96),Z960,Z960⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [21,28,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.1.2.2.1,(zp false [23,30] [46] 0 1 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z310,(zb 62 4 (by decide)),(zp false [20,51,57] [] 0 0 (by decide)),Z310⟩,⟨Z1136,(R (R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1136,Z1136⟩,⟨Z1975,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1975,Z1975⟩,⟨(R u120 (R u119 Z2821 119) 120),(zp false [3,17,51] [] 0 0 (by decide)),(R u120 (R u119 Z2821 119) 120),(R u120 (R u119 Z2821 119) 120)⟩⟩,⟨⟨Z466,(zp true [14,28] [32] 0 1 (by decide)),Z466,Z466⟩,⟨(R u120 Z1237 120),(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [5,23,39] [] 0 0 (by decide)) u104 104),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R (zp true [31,61] [32] 0 0 (by decide)) u62 62) u96 96) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1487 u30 30),(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,18] [40] 1 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3463,(zp false [9,23,30] [] 0 0 (by decide)),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 20 2 (by decide)),(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u104 104),bk65.1.1.2.2.2.1⟩,⟨Z775,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),Z775,Z775⟩,⟨Z1517,(R (R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1517,Z1517⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R (zp false [15,39] [40] 0 0 (by decide)) u16 16) u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨(R Z193 u84 84),(zb 41 3 (by decide)),(R (zp false [17,29,30] [] 0 0 (by decide)) u30 30),(R Z193 u84 84)⟩,⟨Z1042,(R (zp true [7,26,35] [] 0 0 (by decide)) u91 91),Z1042,Z1042⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [22,26,47] [] 0 0 (by decide)) u91 91),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2628,(zp false [30,53] [46] 0 1 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z351,(R (zp true [11,19] [16] 1 0 (by decide)) u84 84),(R (zp false [24,29,30] [] 0 0 (by decide)) u30 30),Z351⟩,⟨Z1160,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨(R Z2044 u104 104),(R (R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u30 30),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z510 u78 78),(zp true [21,37] [16] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1306 u91 91),(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3321,(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 24 4 (by decide)),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk1.1.2.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1580,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1580,Z1580⟩,⟨(R u49 Z2505 49),(zp false [17,33] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z249,(m.conC 10 (by decide)),(R (zp false [18,24,29] [] 0 0 (by decide)) u30 30),Z249⟩,⟨Z1091,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1091,Z1091⟩,⟨Z1866,(zp true [22,37,47] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,6,51] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z378 u16 16),(zp true [11,47] [16] 1 0 (by decide)),(R (zp false [30,33,39] [] 0 0 (by decide)) u104 104),(R Z378 u16 16)⟩,⟨Z1185,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u96 96),Z1185,Z1185⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R Z2993 u126 126),(R (zp false [5,9,29] [] 0 0 (by decide)) u30 30),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 Z1344 92),(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,20] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3378,(R (zp false [6,39,53] [] 0 0 (by decide)) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 31 4 (by decide)),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u30 30),bk65.2.1.2.1.2.2⟩,⟨(R Z930 u84 84),(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1618,(zp true [21,22,25] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk49.1.2.2.1.1,(zp false [18,57] [40] 1 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z289,(zb 57 3 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),Z289⟩,⟨Z1124,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1124,Z1124⟩,⟨bk109.1.1.2.1.2,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u120 Z2763 120),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z405 u104 104),(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1209,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),Z1209,Z1209⟩,⟨Z2202,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z2202,Z2202⟩,⟨Z3052,(zp false [5,17,33] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [26,62] [32] 0 1 (by decide)) u91 91),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R Z1385 u28 28),(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk109.1.2.2.1.2,(zp false [6,18] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3434,(zp false [9,17,51] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z163,(zb 37 1 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),Z163⟩,⟨(R Z985 u84 84),(R (zp true [7,19,47] [] 0 0 (by decide)) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1754,(zp true [21,35,41] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.2.1.1.1.1,(zp false [24,33] [40] 1 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z328,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(zp false [23,24,51] [] 0 0 (by decide)),Z328⟩,⟨Z1140,(zp true [11,37,41] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z1987,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1987,Z1987⟩,⟨(R u119 Z2828 119),(zp false [3,18,30] [] 0 0 (by decide)),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z475,(zp true [14,41] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1255,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1255,Z1255⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [5,24,39] [] 0 0 (by decide)) u104 104),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(zp true [35,41] [32] 0 1 (by decide)),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1493,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1493,Z1493⟩,⟨bk45.2.1.2.1.2.2,(zp false [9,30] [40] 1 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3488,(R (zp false [9,24,29] [] 0 0 (by decide)) u30 30),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
