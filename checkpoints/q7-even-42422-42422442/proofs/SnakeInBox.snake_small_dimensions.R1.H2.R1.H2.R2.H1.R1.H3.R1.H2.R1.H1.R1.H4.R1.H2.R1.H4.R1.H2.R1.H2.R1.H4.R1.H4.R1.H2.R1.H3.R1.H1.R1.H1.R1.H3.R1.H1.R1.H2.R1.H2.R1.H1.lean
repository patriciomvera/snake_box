import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s13822 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 1540152) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 35737953542185) (lf 139104127590605) (lf 1376296)) (node (lf 1712271) (lf 8560262138234951729288) (lf 13872496543862660726840) (lf 138552290541646)) (node (lf 8191075032088930599054) (lf 8120901705) (lf 3195173) (lf 855787292689154060)) (node (lf 7449403407) (lf 133056612319460) (lf 3408255) (lf 12617777208))) (node (node (lf 13221568645) (lf 4362592311) (lf 1144046262788374734) (lf 100067101294636)) (node (lf 99516071190675) (lf 100949364644900102929432590) (lf 1711436586065690716) (lf 138551887888456)) (node (lf 29140078370853) (lf 1810635) (lf 3178821) (lf 747685509006147604)) (node (lf 133602945179827) (lf 15369543845) (lf 9371765728147973521432) (lf 12751994942))) (node (node (lf 40134926082057) (lf 1144019871287656606) (lf 16846315699) (lf 1474612)) (node (lf 10671546515) (lf 14027448525) (lf 1148555360443678942) (lf 765699906710355976)) (node (lf 126456052375686) (lf 16980386013) (lf 3473761) (lf 765702107344224292)) (node (lf 103915996995733) (lf 108807751488355205487820872) (lf 138548666662936) (lf 855774093315080228))) (node (node (lf 13624500363) (lf 112713432342661) (lf 1135043461982748852) (lf 139650191573046)) (node (lf 1269787) (lf 974919) (lf 3178773) (lf 87970325921804)) (node (lf 15704875146) (lf 1585320401457315920) (lf 3309941) (lf 1098969579281874982)) (node (lf 105015642841255) (lf 8855486620552901755048) (lf 136350046027806) (lf 127554489745446)))) (node (node (node (node (lf 1204359) (lf 1044939579771912254) (lf 1204359) (lf 1204359)) (lf 66524279119897) (lf 1957999) (lf 138549740404776)) (node (lf 1712265) (lf 13893214411) (lf 1121531563521933528) (lf 2064508)) (node (lf 8191210140077751713934) (lf 16711950553) (lf 3326259) (lf 747685508603494414)) (node (lf 16174653609) (lf 7047258181) (lf 86871619387416) (lf 129753110380600))) (node (node (lf 13221666949) (lf 8523358271) (lf 1657386792662171728) (lf 131952938975276)) (node (lf 98966046916740) (lf 8781650092566125265038) (lf 1139548161054703804) (lf 131955220676686)) (node (lf 1026919682631073957) (lf 1728667) (lf 3342661) (lf 103364831641620)) (node (lf 133052988022930) (lf 15638257863) (lf 1245208) (lf 1098992669026058320))) (node (node (lf 10268778631) (lf 175926223028280) (lf 13724918087124272316468) (lf 139650057355316)) (node (lf 12282159239) (lf 16174948559) (lf 9408965512754617893054) (lf 936836692550746120)) (node (lf 57728185999399) (lf 778319) (lf 3162467) (lf 1044925284241702948)) (node (lf 134702859460773) (lf 108807751488355205487591464) (lf 92369580261406) (lf 1071960076413943844))) (node (node (lf 1171471) (lf 13893181639) (lf 8523800691) (lf 138550679928886)) (node (lf 156132396138508) (lf 1777863) (lf 3375385) (lf 936836692819181580)) (node (lf 59926403964941) (lf 1013431976714764448) (lf 3506553) (lf 103365502828586)) (node (lf 1107986125593821334) (lf 16040943819) (lf 9150359772062875484200) (lf 1062952877561839658)))) (node (node (node (node (lf 872488965) (lf 16376103028) (lf 872488965) (lf 872488965)) (lf 66524279021593) (lf 8523735147) (lf 109962437656616)) (node (lf 3422724115) (lf 59928820162629) (lf 8523849851) (lf 138553498501216)) (node (lf 12953329823) (lf 16711884953) (lf 3350935) (lf 846766899428884494)) (node (lf 16174817449) (lf 15906709733) (lf 9371720692151699734552) (lf 107764757299268))) (node (node (lf 2617319431) (lf 69823216672799) (lf 16175194349) (lf 131952938975276)) (node (lf 3691192343) (lf 53331750412361) (lf 2089087) (lf 139654083887216)) (node (lf 3691323431) (lf 9224371956932425629850) (lf 3457359) (lf 1098966279941685268)) (node (lf 31339638579221) (lf 16577781927) (lf 139648178307096) (lf 15570567272))) (node (node (lf 11342651529) (lf 21475369016) (lf 136905641320629) (lf 131953475846196)) (node (lf 10330573028832560988180) (lf 15101206733) (lf 3318163) (lf 855758700152291336)) (node (lf 11342766217) (lf 1827023) (lf 3342697) (lf 765703206855852070)) (node (lf 1098981675319574676) (lf 136904835915945) (lf 100066161770526) (lf 846770199574429734))) (node (node (lf 10671480971) (lf 44535120437257) (lf 16712130743) (lf 1638472)) (node (lf 156136825323532) (lf 2023623) (lf 3375389) (lf 1098966279404814348)) (node (lf 11611185293) (lf 942183) (lf 3375485) (lf 1098971778305130538)) (node (lf 31339772813337) (lf 1941613) (lf 7379517376979811090472) (lf 127554758180906)))) (node (node (node (lf 4630618117) (lf 139101174472877) (lf 140203907735759) (lf 123156577386536)) (node (lf 1220629) (lf 8707800064226900869260) (lf 17114816747) (lf 113263120072776)) (node (lf 15100813465) (lf 1007699) (lf 3473729) (lf 855787292823371790)) (node (lf 1466419) (lf 16443613413) (lf 100065759117336) (lf 130854501482606))) (node (node (lf 11208417415) (lf 140200686117023) (lf 16175177961) (lf 7379517383576880857140)) (node (lf 10268893331) (lf 62128917192781) (lf 14093884494345342271550) (lf 720654014831771656)) (node (lf 127005875314855) (lf 794717) (lf 3318163) (lf 855787293226024980)) (node (lf 64325255864357) (lf 66528037642313) (lf 113259898847256) (lf 6567806592340562624548))) (node (node (lf 2885804043) (lf 1613893) (lf 139104664461493) (lf 123157516910646)) (node (lf 972865490711134356) (lf 16175079633) (lf 3178761) (lf 738678309214519308)) (node (lf 128104447385737) (lf 12986944728738600517712) (lf 3506545) (lf 855775199403425830)) (node (lf 31339772796967) (lf 136905372803273) (lf 138549069316126) (lf 1071960076548161574))) (node (node (lf 1171597) (lf 99135754527527676485877768) (lf 2039929) (lf 123158993305676)) (node (lf 10551960982613777399822) (lf 1777753) (lf 3440927) (lf 846767998806310924)) (node (lf 7449436199) (lf 1990885) (lf 3506557) (lf 936846589766008882)) (node (lf 66524816023607) (lf 68726792233005) (lf 9150404808059149271080) (lf 104466221613112))))) (node (node (node (node (node (lf 1106053) (lf 12751192120) (lf 1106053) (lf 1106053)) (lf 35737953542169) (lf 8855504637150434525356) (lf 123156577386536)) (node (lf 1155209) (lf 8560262142083443769480) (lf 1121531563521933528) (lf 1835104)) (node (lf 8191210140627843104918) (lf 5973286937) (lf 3162407) (lf 1062952875548573708)) (node (lf 7449600015) (lf 1876069) (lf 3441023) (lf 104464342564920))) (node (node (lf 10000375941) (lf 35738356211743) (lf 1144046262788341966) (lf 112161729380396)) (node (lf 99516071190661) (lf 8781650092566125297862) (lf 14020088513050675347548) (lf 139651399532616)) (node (lf 10773348927599102173188) (lf 2056413) (lf 3195205) (lf 765699907515662356)) (node (lf 100067639189650) (lf 7047274535) (lf 109961363914776) (lf 1062957274937262148))) (node (node (lf 9740061028098481635332) (lf 139650863194270) (lf 2007157) (lf 123157382692916)) (node (lf 12282159251) (lf 14027448521) (lf 1148555360443547838) (lf 801728703729385480)) (node (lf 1384489) (lf 16980353229) (lf 3490145) (lf 90170691354660)) (node (lf 99517816152213) (lf 108807751488355205487820840) (lf 139648178307096) (lf 11006312484))) (node (node (lf 5167751181) (lf 125357748953220) (lf 2023543) (lf 8855337975369133785142)) (node (lf 253979) (lf 581655) (lf 3195157) (lf 103364831576076)) (node (lf 1417261) (lf 123709622460577) (lf 3342709) (lf 11141382182)) (node (lf 855784546461073558) (lf 9150666052579047833768) (lf 138549069316126) (lf 846774597889441834)))) (node (node (node (node (lf 1204363) (lf 1071961177536184382) (lf 1204363) (lf 1204363)) (lf 35737953443865) (lf 69826572574799) (lf 139649252048936)) (node (lf 1712289) (lf 13893197963) (lf 136905708339416) (lf 2080894)) (node (lf 10805829785) (lf 15101272217) (lf 3359031) (lf 87970460139534)) (node (lf 1581229) (lf 7852630117) (lf 86871619387416) (lf 134151156957240))) (node (node (lf 13221798021) (lf 69823350956063) (lf 1657386792662138960) (lf 136350985551916)) (node (lf 98966248267908) (lf 1712209) (lf 1139548161054572732) (lf 139651802185806)) (node (lf 1026915284316102788) (lf 2056395) (lf 3424585) (lf 936836693356052500)) (node (lf 133053122240658) (lf 15638257831) (lf 123155503644696) (lf 13959954512))) (node (node (lf 10268778629) (lf 175926223028280) (lf 13724936101522781798452) (lf 109963242962996)) (node (lf 1253401) (lf 123709085556937) (lf 3162371) (lf 1044923083607834632)) (node (lf 57727112241161) (lf 1040479) (lf 3178857) (lf 1062939682751217700)) (node (lf 134702859460757) (lf 108807751488355205353373736) (lf 92369580261406) (lf 1098981674178215972))) (node (node (lf 2080497675) (lf 1035941177416278150) (lf 8523800679) (lf 139650191573046)) (node (lf 1279072873453092876) (lf 2023641) (lf 3408153) (lf 1044923083876270092)) (node (lf 59926403915789) (lf 1013431976714698912) (lf 3539321) (lf 882798996190953514)) (node (lf 1107989974220062870) (lf 16040943787) (lf 98967321215016) (lf 1071960076816597034)))) (node (node (node (node (lf 1409359877) (lf 130855843250256) (lf 1409359877) (lf 1409359877)) (lf 94300641405253634983526424) (lf 8523735119) (lf 8855337967672552390696)) (node (lf 10403094675) (lf 59928820162573) (lf 17114833147) (lf 139653010145376)) (node (lf 15100813471) (lf 1117015867454455960) (lf 3375425) (lf 846767998940528654)) (node (lf 1974441) (lf 16443580645) (lf 98966247473176) (lf 114361827065936))) (node (node (lf 9597689991) (lf 8523341855) (lf 132507192074449) (lf 139649520484396)) (node (lf 2080563219) (lf 62127843434569) (lf 14093884496544902529118) (lf 14161510560)) (node (lf 3691307015) (lf 1810525) (lf 3490127) (lf 846766899831537684)) (node (lf 64325255864371) (lf 15503777959) (lf 7527172385566955733016) (lf 1099008062188847212))) (node (node (lf 13490135177) (lf 12953575613) (lf 139104933028069) (lf 139650057355316)) (node (lf 10330573028832560988168) (lf 16174948557) (lf 3326211) (lf 114358336749576)) (node (lf 15637749927) (lf 2089183) (lf 3285391) (lf 801732003874881574)) (node (lf 1098981675319459988) (lf 136905372803301) (lf 1294366) (lf 11140530214))) (node (node (lf 13892706443) (lf 57729259970569) (lf 17114783987) (lf 123158724870216)) (node (lf 1302559) (lf 1630359) (lf 3391773) (lf 10738565132)) (node (lf 103915460010125) (lf 1594336947366314084) (lf 3391869) (lf 11409817642)) (node (lf 66524279136309) (lf 68727060930637) (lf 100066832859176) (lf 855787295239290930)))) (node (node (node (lf 4630683653) (lf 138551351550132) (lf 140203773485263) (lf 138549740404776)) (node (lf 1677893637) (lf 8707854109071898083468) (lf 2072701) (lf 8265069196502723313736)) (node (lf 123708011454617) (lf 1007691) (lf 3506497) (lf 1071960074937548814)) (node (lf 1378131176279400466) (lf 15906676901) (lf 100065759117336) (lf 134153036365940))) (node (node (lf 13356032135) (lf 140200551833759) (lf 7852679219) (lf 100067638165556)) (node (lf 10671562903) (lf 62128917192777) (lf 115457101795695841518534718) (lf 720657313366704136)) (node (lf 100066833784966) (lf 761933) (lf 3375457) (lf 1098981673104474132)) (node (lf 64325255864341) (lf 66528037642281) (lf 123155503644696) (lf 846770199440212004))) (node (node (lf 10403045515) (lf 11953940561512800755716) (lf 1135043461982863540) (lf 131953610063926)) (node (lf 972861642219094152) (lf 729159) (lf 3211529) (lf 747685508469276684)) (node (lf 3020251147) (lf 12986944728738600517712) (lf 3178869) (lf 936839992696242214)) (node (lf 34638307680295) (lf 136905372803241) (lf 109961766567966) (lf 12617826342))) (node (node (lf 1171593) (lf 8560262142083443769540) (lf 66528306077753) (lf 136353133035596)) (node (lf 88521357615247) (lf 6510288969) (lf 3473695) (lf 6567806579146423091212)) (node (lf 4228210703) (lf 1925351) (lf 3539325) (lf 1044932980823097394)) (node (lf 31339772715033) (lf 139104396091627) (lf 109962437656616) (lf 127555966140472))))) (node (node (node (node (node (lf 1204357) (lf 1044949469739221048) (lf 1204357) (lf 1204357)) (lf 66524816023605) (lf 9298240007368015970476) (lf 131952670539816)) (node (lf 1319053) (lf 8560262142083443753096) (lf 136905708437736) (lf 1966192)) (node (lf 8191210140627843104910) (lf 8120901657) (lf 3326247) (lf 12617613324)) (node (lf 12953428137) (lf 7315726437) (lf 3473791) (lf 114359947362360))) (node (node (lf 11074117765) (lf 69823350956087) (lf 1974385) (lf 1409068)) (node (lf 810731505810817156) (lf 8191291231262545068174) (lf 1711436585663037532) (lf 9298167931624653324364)) (node (lf 125906229469349) (lf 1810587) (lf 3260741) (lf 801728704534691860)) (node (lf 133053122248883) (lf 16040927463) (lf 112160387203096) (lf 13154648132))) (node (node (lf 9740205152082650513412) (lf 1581121) (lf 68727597867061) (lf 131953475846196)) (node (lf 10671546503) (lf 132506252353743) (lf 1148555359906676926) (lf 87970057486344)) (node (lf 22542605918217) (lf 138553499295948) (lf 3514795) (lf 103365100175396)) (node (lf 134702322573477) (lf 108807456308923179341512744) (lf 9371954879332323426328) (lf 855787294299766820))) (node (node (lf 13758472325) (lf 125358017388676) (lf 8523817079) (lf 9371846809433940754486)) (node (lf 10671579283) (lf 974871) (lf 3277077) (lf 855771899526365196)) (node (lf 24741897609229) (lf 1013431976714764496) (lf 3424633) (lf 801734202898137130)) (node (lf 1107989974220161190) (lf 9150666052578913616040) (lf 139648580960286) (lf 8707664936990316838954)))) (node (node (node (node (lf 80273610948740) (lf 12752224318) (lf 80273610948740) (lf 80273610948740)) (lf 66524816023593) (lf 8523751535) (lf 7527172394363048755240)) (node (lf 936836692953890952) (lf 1053955576194228362) (lf 136905574121688) (lf 131956428636256)) (node (lf 106113677910169) (lf 16711885001) (lf 3424567) (lf 936836692953399310)) (node (lf 16174817453) (lf 7315693637) (lf 6641584554839210524696) (lf 1310776))) (node (node (lf 1105927) (lf 4228309023) (lf 1657386792527921232) (lf 8855337969871575646252)) (node (lf 1237015) (lf 44535523156041) (lf 1139548160517701820) (lf 136354475212896)) (node (lf 1026919682362613892) (lf 1663131) (lf 3359055) (lf 1044923084413141012)) (node (lf 1482805) (lf 16040911047) (lf 131951596797976) (lf 1062977066146562152))) (node (node (lf 92919001325701) (lf 21475369022) (lf 13724936103172250566708) (lf 113261777895476)) (node (lf 31337759301641) (lf 14027432137) (lf 3187075) (lf 1062937482117349384)) (node (lf 57728185999369) (lf 778271) (lf 3211625) (lf 1098968479770247204)) (node (lf 134702322458773) (lf 136905372803303) (lf 98966650126366) (lf 12617809956))) (node (node (lf 2080497671) (lf 1646665) (lf 8523800631) (lf 9298276005921082507318)) (node (lf 156136825372692) (lf 1777815) (lf 3424537) (lf 1062937482385784844)) (node (lf 11611234469) (lf 1013431976446263456) (lf 3187075) (lf 1044928582776586282)) (node (lf 35737953558581) (lf 16846250155) (lf 98967321215016) (lf 12617859114)))) (node (node (node (node (lf 4630585349) (lf 130857453863016) (lf 4630585349) (lf 4630585349)) (lf 106115557138605) (lf 140203907735787) (lf 9371846801737359360040)) (node (lf 12013707411) (lf 59928551661581) (lf 16980599027) (lf 7527172407557188288576)) (node (lf 123708011454623) (lf 1007709) (lf 3408193) (lf 846770197963816974)) (node (lf 1974465) (lf 15638241477) (lf 7379508360984463310872) (lf 127555966599272))) (node (node (lf 11208302727) (lf 106115691372703) (lf 16175194345) (lf 9150666019036560490540)) (node (lf 2080563207) (lf 62128917192783) (lf 14093884496544902398014) (lf 1728700)) (node (lf 10847144912192706764806) (lf 6510321741) (lf 3539279) (lf 103364025581588)) (node (lf 64324987412501) (lf 1908841) (lf 109961363914776) (lf 15839002732))) (node (node (lf 1006739467) (lf 12953559201) (lf 139104933028021) (lf 109963377180726)) (node (lf 720660063086346376) (lf 132506252353737) (lf 3350935) (lf 720654015100207116)) (node (lf 11342749833) (lf 1826975) (lf 3457393) (lf 91270202982438)) (node (lf 1499191) (lf 136904835899593) (lf 123155906297886) (lf 855787294433984550))) (node (node (lf 10671480967) (lf 57729796874249) (lf 17114783975) (lf 139651399532616)) (node (lf 10551960965571011592206) (lf 2023575) (lf 3359007) (lf 6567779557548658819084)) (node (lf 4228210727) (lf 1892581) (lf 3416479) (lf 97867272749106)) (node (lf 35737953558569) (lf 68727060930605) (lf 8264961092519480180776) (lf 1071960077353467954)))) (node (node (node (lf 10000343173) (lf 138551351550124) (lf 140203773452495) (lf 139649252048936)) (node (lf 3556974613) (lf 100949364644900102929465414) (lf 1711436586065756268) (lf 123158724870216)) (node (lf 15101075617) (lf 1007643) (lf 3522881) (lf 12617629710)) (node (lf 11289920813158069854226) (lf 16443547845) (lf 8264961083723387158552) (lf 1540256))) (node (node (lf 7305658333200028598407) (lf 105565935550622) (lf 16443662515) (lf 8264961099116549947444)) (node (lf 10268893319) (lf 114912858317001) (lf 140204578889967) (lf 738678308946083848)) (node (lf 126456052383911) (lf 1024093) (lf 3408225) (lf 12617678868)) (node (lf 64324987297813) (lf 62129453998121) (lf 131951596797976) (lf 8707664933691781955620))) (node (node (lf 11476787339) (lf 1459221259681832964) (lf 1117027414004498612) (lf 136351656640566)) (node (lf 972865490711134344) (lf 974937) (lf 3293449) (lf 765699906978791436)) (node (lf 11544125578) (lf 1585320401457348696) (lf 3195253) (lf 1044926383753330726)) (node (lf 93696104730989123407855638) (lf 9150666052579048063176) (lf 113260301500446) (lf 104464745218086))) (node (node (lf 14026924169) (lf 7969930299079227113608) (lf 13872496543863466164312) (lf 1687630)) (node (lf 105014166282395) (lf 8120967257) (lf 3490079) (lf 846770197829599244)) (node (lf 7449600043) (lf 1990887) (lf 3359103) (lf 1062947379332612146)) (node (lf 66524279136297) (lf 139104396091621) (lf 112161460944936) (lf 130854501072952))))) (node (node (node (node (node (lf 1138823) (lf 15570108472) (lf 1138823) (lf 1138823)) (lf 66524279119913) (lf 9298240007367613317292) (lf 136350717116456)) (node (lf 1712269) (lf 5302231115) (lf 136905708437720) (lf 2031736)) (node (lf 8191210140627843072142) (lf 15101272265) (lf 3162419) (lf 720657313769357326)) (node (lf 1417385) (lf 7852597349) (lf 3506559) (lf 127554087092280))) (node (node (lf 11074183301) (lf 4362592287) (lf 62129722695761) (lf 123156845821996)) (node (lf 98966248267922) (lf 8781650092566125297806) (lf 1139548161054703836) (lf 123159127523406)) (node (lf 810742502202318980) (lf 2056403) (lf 3293509) (lf 87970862792724)) (node (lf 1089971177462849682) (lf 16577798375) (lf 113259898847256) (lf 1044949473497514064))) (node (node (lf 79791760605869319544422404) (lf 175926223028280) (lf 112434676557187077582389300) (lf 136351522422836)) (node (lf 12282224791) (lf 15101206735) (lf 1148553160883421374) (lf 103364831543304)) (node (lf 57727112241189) (lf 794719) (lf 3539297) (lf 936838893184614436)) (node (lf 103915996881045) (lf 108807751456828358694338600) (lf 9298275989428408090648) (lf 1062952877159186468))) (node (node (lf 918828891447050372) (lf 5302198343) (lf 8121147447) (lf 8265069186607118663734)) (node (lf 10671579275) (lf 103367511432038938879508502) (lf 3293461) (lf 882793497290637324)) (node (lf 59926403964965) (lf 8302034753247350751392) (lf 3449251) (lf 93469226237994)) (node (lf 1107989974220161174) (lf 16040960235) (lf 94569274638376) (lf 855787294702420010)))) (node (node (node (node (lf 1089541) (lf 15570796648) (lf 1089541) (lf 1089541)) (lf 66524816023577) (lf 7584211023) (lf 7600959370658021179432)) (node (lf 1204243) (lf 1679437) (lf 2056315) (lf 136354475212896)) (node (lf 123705863954585) (lf 14564270233) (lf 3178809) (lf 1098966279539032078)) (node (lf 1581225) (lf 7852564549) (lf 7379454317788934766616) (lf 104466222415934))) (node (node (lf 1006706695) (lf 8523341879) (lf 132507192107241) (lf 9150485875051465343020)) (node (lf 2080579607) (lf 62127843434573) (lf 1139544861982818492) (lf 138554572243056)) (node (lf 1026919682631049348) (lf 2056347) (lf 3440975) (lf 1062937482922655764)) (node (lf 31339638579237) (lf 16040911015) (lf 138548666662936) (lf 1099005863165591656))) (node (node (lf 110511187370117) (lf 175926223028280) (lf 139104933028083) (lf 123157382692916)) (node (lf 31337759285257) (lf 132506252353741) (lf 3285391) (lf 1098966279136378888)) (node (lf 11342766245) (lf 1843423) (lf 3309929) (lf 11007164452)) (node (lf 1098981675319574692) (lf 136904835915977) (lf 100066161770526) (lf 104464611000356))) (node (node (lf 5301854223) (lf 57729796874309) (lf 17114800375) (lf 1572928)) (node (lf 156136825372684) (lf 1728711) (lf 3490073) (lf 1071944681640542220)) (node (lf 12684992677) (lf 843877) (lf 3219847) (lf 1062942981286101034)) (node (lf 31339772813353) (lf 15772246187) (lf 100066832859176) (lf 114360618450986)))) (node (node (node (lf 1409392645) (lf 139101174472885) (lf 140203907735783) (lf 8265069178910537269288)) (node (lf 12013723795) (lf 8117504253868195217548) (lf 17114816755) (lf 8855355999663247949896)) (node (lf 12953329817) (lf 761883) (lf 3440961) (lf 846774596010393614)) (node (lf 131954281644200) (lf 15638241445) (lf 98966247473176) (lf 129754989854828))) (node (node (lf 11208351879) (lf 140200686117047) (lf 16175194321) (lf 100067638165556)) (node (lf 3691241495) (lf 62127843418185) (lf 14093884496544365527102) (lf 720652915320127496)) (node (lf 100616656707719) (lf 8389402717) (lf 3424599) (lf 936830091722686484)) (node (lf 31339638464533) (lf 66528037642341) (lf 9371864807339775852568) (lf 846768000416923684))) (node (node (lf 2885787659) (lf 106115624304800) (lf 136905641205941) (lf 1490998)) (node (lf 7969714099905612644488) (lf 15101206729) (lf 3514795) (lf 720657313635139596)) (node (lf 15637749925) (lf 1843297) (lf 3482023) (lf 103365234393126)) (node (lf 34638441930803) (lf 136904835899561) (lf 136350046027806) (lf 1062952877293404198))) (node (node (lf 13892837519) (lf 99135754527527676485877828) (lf 17114783927) (lf 1671244)) (node (lf 10551960982613777399830) (lf 9076798002143725928598) (lf 3408159) (lf 846766899294666764)) (node (lf 2886000655) (lf 1925349) (lf 3441021) (lf 103366039699506)) (node (lf 35737953558553) (lf 62129722466349) (lf 8855256902879259574312) (lf 12617924658)))) (node (node (node (lf 11074084997) (lf 1564735) (lf 1080995317913796814) (lf 98967589650476)) (node (lf 10182836929063844724740) (lf 100949364644900102929465358) (lf 1711436586065756252) (lf 131954818023496)) (node (lf 1008911880453079192) (lf 1810643) (lf 3547567) (lf 738678309751390228)) (node (lf 1378164161628233746) (lf 16443547813) (lf 9150404799263056248856) (lf 1044939577892864062))) (node (node (lf 1122313) (lf 139650863194294) (lf 16577880243) (lf 9150404814656219037748)) (node (lf 12282175639) (lf 132505178595533) (lf 140204578824383) (lf 747685508200841224)) (node (lf 126455112851590) (lf 15101305037) (lf 3440993) (lf 747687708834709540)) (node (lf 103915996995749) (lf 66527500509225) (lf 136349643374616) (lf 103365099323428))) (node (node (lf 11476885643) (lf 1459221259950268420) (lf 1135041812513980596) (lf 138550679928886)) (node (lf 972865490711117960) (lf 729111) (lf 3326217) (lf 801728703997820940)) (node (lf 15704883371) (lf 1585320401457348688) (lf 3277173) (lf 1062940782262845478)) (node (lf 93696104730989123407757334) (lf 9150666052579048063144) (lf 131951999451166) (lf 114360350015526))) (node (node (lf 1319055) (lf 8560226109437932765320) (lf 13872496543863466033208) (lf 123159127523406)) (node (lf 105014166282383) (lf 6510288921) (lf 3522847) (lf 8707664920497642422284)) (node (lf 7449436175) (lf 1990891) (lf 3383707) (lf 11946688562)) (node (lf 66524279136281) (lf 139104396091597) (lf 113260972589096) (lf 134153036005432))))))
set_option maxRecDepth 524288 in
private def p13822 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa921b6c34f06d90a9e1a882a685470d4415144c986a61322260c353098113161a984c491ef02fc411410786aa041a080c3550201040e1aa8102820b0d5408244c386a6130a263c353098d210e249884291eb08dc45d42cb860e0b2a44bc3b509090f3624c8497082e0f34441848482130d54084481781620bfc1a380d3112e205a241c3d90905216e23a885a91e7124c41d43fb87f621aa3dfc22f03c906f60dd81bd0f7d039e1aa80e691e3038c43442cf869e0b3a2bfc1310fb511462378487091611441e64545868e1512038c07100ea003227ac57f09ea22aa1aec34706b923be07188aa91db0d3405780f691d70aec21548258606010441248e9877e1202295c5670a55217e1a7811910bd222e1a4806f111515f62bf834b0afa12d2473c34f10a107d60fa88ac91cb15a424048e387fe12a2470c47108aa121a46fc471091522961a78113114923761a984190982131423b823c91b707f4233848090770d5411d883a91b30d5420c807709820bc4154483d860620f246bc34f05b20d92461c34d049e144c28b857f0ace13d42b280f705ca1202286c4f30a2913e627c85670a1a230a316c3bb077e18b2445c88b048d235608c83e491a311bc24341d1839e23440e848d38672038c44ec34d113920661a6823110312346013812a91570d3445544e989d214b62bf852c919f0c7418a80ec85bb0b7c16e81de919b151c453c51d04a1155e1a388a910ee229a2aac5570aa9213e176884e91970d0c1ff84a691830d1c46048c98452093a463c0bb06aa042c08080dd01b201c4050804a918b083412748c38262077a460c879115122fe057822711270d3444948bd8ae61452275c33d013a225427580d090430d2c41048678696219a42cc44510b1229e102824a83cb0d1c19b8491114d078e0f182f503c9208641080f6917711dc457c353115d22e61a7830b06d122de424824c916b014c1e448b3869e2292025c04b0092003242cc34705fa0cdc42c450b8afe142a435c47308ea0e0228fc31d10d5147628f851c91631614298c5570a6122be24984c2915b08841254869869a08c443448ab845a2062454c2fd06720d72453c4b510e20d72452c2d906d5218e18083b909010d661a5823310c50bee17d82bb06b1228e03b82bc91430eac1f042a985920aa2167c33f059e0d9244ac09d01d922161cb812887670d5411a83b30066041a1d9c355046a21ec1d980e5001921a624888951031151619c88688a87144c28d857f0a8a13d42a1888501ed227e115834b081a0934289857f09ea15f407b82e50971227643480af0a8e03dc27fc51f09fd226e19f82d106cd226619c82ff10d2034444bc53f09db159c276489581be21aa449c84b01ed2246112886510d92126424857c911f0d4c11c8103065e130a43ec87d09e921d624c8497070113f627e887504992236289824c9117146c42a80f8911315142a1483d81a203b4275c4f309d50f4e07180af107a03da1e6c3d30799221e204842a910b0b7c1ae488388a2115c1c0445388de0d4c227845309261304440c415082e0e0243fc31101b121f62bf853a90f70d5411a80c70205215e188885690c30cf443040e781ce01c40804879849621de2a188758a8a146a439c30d07b2122a438c53b10df15fc2be486d869611b411284b490d70d2c236823109692186115886090d30bfc1ae4867896a21962be857f0a26092a431c40d096d15d61a7885e8ae715d42b9485d86222172430c34b092221042b9857509ee160407b82e50969217e184885090bb043405d80d890b70e942604859893e0d74299c5330ae50f362378353079a0e0424c84150981215e05f80d890ab151427e485388e2121a279c57509e521461a08368909f0bd424345698a8615142b4484d8446206c425c24b09ea21262bf8512908f02fc23b81e6908b088c0fc878290870d4c23784c29083124424f483f81c6206c41ec0ed09ea15fc27843b381ce040a1d8c3b307620bda41dc477098520e6011806689df1514277483787220f7a41ac3ab02a6140a1b1c2e905d60d8a419c29504bd149e29c85268ac70e8c1e344d587260f82246c4d50ac5121624282eb091915861a184aa8997132c000455d8aba15bc2a6455f871e097a283c027038e04ba257c56d0a0d0a6e14d8560895312a419184ae807700ec17b450f8a4a133e2a9855e899b024421d85210a4a1334267850709ca157c0ce844903fe027a0b9c02502e6049a281c037027d139e2b68502834f0e7c21e812f000a069a0cdc09103351346283856d0a1d098e01583a104c50a6e26884e685330a6c1908298906300ac1d0812a880f10f40d44405880a0ddc203462f8afe13d22f4c43d038a11721dec5e9077a18ba417c465090220b612785650ace145a1b1c34f06c6130419582a287cb0d3c18382d706cd0f8e1f2837507c520ae1a7830906d1209e1a88826850b039c006427f850a0ba413f43cb861e036a1e4c30f01b90dbe1e5836f079120a627985338aea14f226bc4d70a650af61a8826905120af4152482784d20aa2165c34f05960cfc1b24423888206a2210c3eb02c10dee211837b0841209606984f50afe13a2411c31101b9208625a80df89fa15142c340d581be0bb406a481f87260f72200c4010701206e1a680e31035207618281ff08fd206e1118819816e03da40bc2ff06b1) (q (ReplayFast.packedGroup 6 0x7640a485f70bf20ee42f841478bce05240a581470f9e04ac00f86d08bd7062c4578493098a0f9c2f5818f040e179c0a481470f8117ae24984c503160f9c31f8219115e081c3e74125824a11640e7421983ae1f9c0b28701010a1e3a103c39b10d504860ca818f02420864103845d031618a210cc1211086062c3154207908622bc23a81d704320d04199846311ea17ac30381f3040e17ba303c1ef0ff517ae31b86470c8a17ac32181fd0b3d175e38281650fd9164e08d88e689eb0e7c09441218242075c45784751086063c0ca81ef101e1a1422ec3bb0c0107be4ae83de82d705ac3dd4121908623d432e816303ae22bc23a884311ea07bc10c83430cf6018c0c78607027a048409887b70df20094093421983ae210c22e41ef9086191a0ebc255031e075c2eb81ef0432085c24984c511ea18fc31b84f502e624dc37987b502d21dca27ac5ef0242081c3e141d783de1dfc45782eb042e0bd447a861f03ae200c0ec859309ea1f720ebc1d70f19187e3bf88af08ea23d409e868f0fba076430f468f83b6075c3e9463f87d6057a30fc80303b61f4a2ebc1ef0432085c47a861f0c4207cc3c6459f85fa0eec472835c89eb054406e43fd82621d620f7c843042e23d424984c5115e0bd41fe86470cba041c07881ef031e181a0f7c1ef02621d521fec8f51086085c3bf88af05d6239c34785d709ea175c37d878307fa167c31f81b106720d321fec78307fa06c432346fb8bae08b432e44f585ea0bac06c809907fa1972278c155024d0ff619c80e307fa13d427846f58df61bd40b381650dfd1bd63de81690de91bee3f287b902d61bea2c9c593041207fc31b45938b2607cc2cc477f91ea085c1a4877e926f0e6c09440f1875e24da074c0e9062e03c2014c029001915a611c80708ab30cd415c835a88830f741bb841e887f110c2b4431b860a034214ec31b05390d260d28441087e130a118c23112aa2062142c41304ce0a1c2ac834880e3030403880c58182041c08280c50509108602e842092ef0bb417982808ad320742b4854481830394060810288030f9c2004975808a13742a7434781620d1a4b9c287053d1176457849308e612ac22e84ac8acb0adc14382670ac925ae19f896a92370b1c1b546ab881e1aaa1b4c91b06d20bac176888e92370c941918239123625c611c84c2860f0c1c16b836c92df0b1c20f496d81c623b24b5c2d106d50dfe1bf840292d30fe42504967804e25961cf812e87530bf41d44871862a0d72356c4b90b7721c41ad43a9860a16ea1d3c3a9074e0bda2dfc5bf05fe1ab24aec39312b9258e23f856906b52586162836a90530ce429b882907f9256605f83c8815702744ac40a781560014053495f832a18a21e6c46f09860f3426341f1813a07c41a3400189ca00024aec3910951256e07188ab0c5e14ec2a24439842e115421c84a892b307c40684957857e0a9a21cc43909090086010826481eb01bc07a495581be12e23dfc46d0f7d254e23888d1046e122c26184c708ae0e9443a49518986131c468848b0932125c1d283930701253e012812e88bb0e6422e441d883a106c1c049498982130c204821f12920a824a0c3b9060211941a5828704ce102c14e852f0a6225042c28319096520660718818929b038c07b494b84d60bda4a0c52b05ce09e40568940929314d427f80f8928f18bc07c494591120d724a1c1f308fd250601f80dc8117022c153493f817e03721fec0e301d90fee1fe83fa927b099c40b493b862224e61ed848a926f00dc0a0493588f61e221dfc3bf11b524ce237848a8787152c1e1493180d6132a497c05101a924b6249892b88de1302494c05101b9249e1eb838088c3099c230492581760372491c4090991248618382d506d9247e11d8102923b14c42c284b891630a7445884b292370bd4081491987b6121248bc4770476132248ac20901a2244e172847e92230d041b2490f863612ca28fc62f10de147c40c490d8922242e23284b2896b119425a40d3816207fc069490986120d92483c23311a5241619c835d01c614ec31780f48ab322c414e44d789ae1562481c093020124062328491096923fe14482a291fb099c15048dd86820daa230c40f0541116e230837908b522a6184836c913311dc2614895860e0d92270c4cb09c1210620c88338926130240bc287053915be27985488adb103411784b88acf0cfc1b2456588160a722a9c49106b1154610f884283f707ec40b4451862211421e9c8d911b90ece06383b2868f0d1c44c434d869a0f4a2a1c3470a8513360d984cc8a930cf444a42a986a20aa229cc33d108114de1a388a889770e3441940f9869a03e21b0c34706c10d7e1a3835e896b0d2c25a40f5869a03d225bc34b096d12ce1a584b286930d2c25d42a186920a8214ec34905390a7e1a4829e8a4715bc29144e38ade138a280c56f0a010b9e2b382e68a53159c2b245118a221542272c5110a51137629c84dc89a7154c27243738ada0dca265c56d09950dce2a4837285cf14dc173400189a6000247dc3a302690bee1a382fa81ef0d3407b435b868e0d6a47cc00b0351226e05d810289730d2c25c481d88ce207242dc35310b50d3e1a7889a91bf0c4446f485186a621422afc01b0abd17a61cf85e8834f07140d3436b869e0daa1b4c34f06d10d9e1a7836686cb0d3c1b242a586a2) (ReplayFast.packedGroup 6 0x19ea2d1c08d0f1a083433985fb125e026441443638486089c3d04317868222ca046c08d03ae0d041f283630b4502363228363062e03cc2d2808d0f79169629b853b0c5e038c11380f900d201bc2d382c3057a209c2d284190b5a0ae43d5467590de18bc2d8822b096a0c7407b43178ce6075c29b853b0c5e206c2d18655062e234c33a821f11751f7624988ca8f8302bc3e047d78646130a3e9c23301f11be6029895889f3111437c422d816e08b427c88aa8f070c8c3c141d783ae19ba34cc18702bd143628682bb05621aa2286c69f056a1a621dfc301077d03be126850d01dd156e43884b4809b013405180d48a13088c05b8892891b1424246844a86e70dcc2ad47c38676018c07747bd84861e820ebc1d70d11181e303865889c304c43b141d78f7a075c3414017802e138404f47bd85fa1f342a3851d0f8519163c6820f0b5513f618587bc83af075c303865683af191418581d7127d0d8e107878c858b13f407b42a386c61064162832106460a8c17884c08c8b1e3410785a8885f0ab449e431785fa08ac23280af0c8a10bc29d831710411f3e17e87cc85df0bbc19845438a86093218bc31706b91f3619b835c8f97251c28944d78856135c15046f5844e1bd22b5c8a70ad51bd622282050496145c29487cb0dea0c5c44947cb85be244a3e4c2450f8f086c3ce47c3844e09323e0c0e3044e03da3dec2d906d91ee610681f90be518461dc86108f6f0b8c07b4789816e19722fac20d03f217d23c1c23d0985099613482c304c91dfe037894888ff20b423f43ef87de0a321b1c419058a25841b183648eb311dc26043dd87220f723a4c467060a144c28b850b0a5213b40ee881d036a0342382c3b9056e10aa0d4c095035100e609d813d00720ec21bfc37906fd18461dd8610826f0bb4175813703d11c0e11b889887d71c0c3c44171873e05c41f547038e5e033c36640c383c607ac06181a88e0311dc2634137826e003237fc23704ad1bf610f80848df70bf41ae853f0a5213b448a407384d201ca37cc46712851bde2aa85188deb092c4498515063a15cc222849e88c7092445e84628de7103c34784d708511b462328401881a08a4200468f881e25ca33dc22b0cba0b7c41746458c5e21bc322465d88ca196e115824f1126144c18e857c8c8f11141f984628c8b08ac25a831d11d917de182820f09010e5605f85f701b90996141827d072a099231bc0bf125118d624789228c5b041c08282ed064a0d9a2dfc2c706ce0ba417682a5065a0402055c0b1015515b6236856c83df06ec0f743a9875216fa069c30501a518ae07188608953085c25444f1803e13c2314c05d02b9188e18488d08c43031c48f44bb803212ea2c9c30b0b250da608a8368839b07344b3461f86822422049c0bf0125181e0fc884c8bfb13f407c45f985f60aec2a085550859012e08580bb01ba039c02544a988aa12a22fbc2eb03d117c602883e08bd711bc0fe45e982aa04aa2ebc9770791141617280f68a070c4447044c582ae0fea256c0c703d512ae22a84a58622234218dc7f50ffa06bc3e4428b841e0c6a039c07305160a92251c4f30ae6233c251449d87a2249a239c30908de2542231c49d062a129222cc3f5085110c61858850885f0c5418e889c8807055c0954401849e212425c43fb872e0fae012812a811b08ac2d84035806a02320cfc43b033d0f9e1cb8159003e04aa1efc3af027900de01b813a877b00d409f4399806a04ea1bbc02f00890d260a88035075e04fa16dc031026903ae071833901d50a06148860c843314442824207875e140a0fec311091507be0db87ca83b7011427284de83af02241b641cf861604641a740938616046c06c405b8126016c006419985b60b8c1ad887d01ed052606382350222041a0a2c3d7091102160428146824b1b2c3ae81450e9104862f3862d077a18d2042c08506ee075c457847505e2124c262812107f60e642558321024a075c090839b0292175c3e6416b812a06aa0a4c49302c618fc262412182c60ddc09081d70926131447a84ad09520c8422c839f029218fc1a486f4829322bc23a82f1092613140ca81258292107a042c12103ae22bc24984c5108621ac1f383eb0952049412b8085028e06640b586fd02ce1bda0b5c16902d5066638187c702ca1fa20a3c18b0c4904962f487f6824306640eb8493098a22bc09283e7040e04840a381ce829301e404382a4828f124c26288af024a0f9c090845910d50496092849303ae04840c588af108623d425684a906660d041a18459088611d4231818f028e05243eb819507be1a141fb85fd0cf60eec3f04149831e18842f3862b0c46189c0fe895f05fa0ae44b1414788ea04f2092c49303ae04844578473098a210c47a8147024a12a422c8881029211d40ed818f07be17bc32e865b077605d43f84125915e11d424984c5108604940c781ee824b124c26283e703ae04840c58199115e11d42398219032204942008402843322bc0a381d7108623d440781db0bde19741fd83bb0cb507be2178836828f051c10c8493098a075c4578475108610c40f74219828e22bc24984c503ae0484254845908ea11cc421888103df063c0f7880882930fac4354147892613140c581d70bd618fc09084a908b222bc17882eb108623d40c78195028e08643e283b5106204ac00f87f90502))) (q (ReplayFast.packedGroup 6 0x1dbc3b6876b0ea2140413983a303ad198e3d682730f4519160b180270c8a198c32a839b0256055c3c0879508f61e6a331c507072e0e6c331464582c605a432287710a0e0e5c3b6847b0ecd198e3d989350f5919563cb864582d21da2318c1c912c91856028882280ab046402a461381621d22307c0e30672150a303c83509091816310832f122d17fe23b81ea8bf70cf44b445f98456234a2f7c52d085d178608e882a87d30454473436d8622129a166c11906d90a5e29b820d11990a3610688e884c30fa41464065865a0c94166826100ca0a5a141c30d05050e2623787d71055068e1c481a28b8b119425c419d836606721a7c4710622237c2438393069d0d66119835901be25322dfc8790a8916de2e685e1088a178a2d6c22b01c6124443382e51125169e18581190c6d156e2ad824c8b4b01dc0a444d181760374025807b120506f639a81bd0ffd12ce0ab888488d708dc23b88470846130a234c1fd07261292224c1ed1099084e087836c833b084c268819c870f004c1c3827304ba075e0eb83c682df05bc27842e18a5a21bc40b82e10965104623881e686e70fe41f9863083f70cf40fd405b80b6041a1aec509049907961148491066e0bfc263835d03ca14ec29e854708d611a443785730a3a12dc250849f049610441c5820306e611222d1c22709a51676248859c8b4307e4456459f841e1b42068c0b103fe03422cec1f71121131e232820f10cd115e115830111190e4622b83910909113623784c6871f0e3c226450f852209c412d436d86160db2226c25d0a1e11322c8c25d0a1e11222c2c6d7013e1b7a0cec43b03390b8e0ec82e28897044c18342d785ae2252190c1191171021611c808480fb02ec06e804b00fa0394080429b823622e212fc2c70641027e048843b013e0a6c2254243813e090c12f40f7855e03da05ec0bd116915f619d833d0d4914ce08983e485c7139c25782db06e2067206cc10d017611bc447405b862200ce06e80d90066007402d412d803e0e5c0964161870a0e8c13a84270789017602e816084f30b7c1718278862f124411580e3058a09341728316853f14b4437829e8a3708d412b4419883224b21d8c3b11295109604e834c854308fc282429f85420a7c170890e87db11dc0b083ed09810c8603b842502260c8419282a505e70bcc08045058176043c083450180220e1414a81a384e6096a004c1a3034a00241be814089c7088c05b84d381c60b12264c2d91151129e46380e50095128e237893a88fb045c31b4479821a02fc1e4804f0765116619c835c819303240f3444183da091a1eac4530fb90f3e1ea83cf10e910f6157868e884b044c2df43dd855e25021b1c30512290d4619e84a2850b0ab4142434f887a117a18cc2b508b10c5e2be8512860318bc43784b709720c7428242ef89221282158c069056107ee1fa84a0808301040fd414591060512161c35105120afc17788fe80e70b0c03942e788320902158c2c1050f0a2415342778a661282121c4d30a490906144895683af148c2a641998422167a091c477046e131a07cc3b90bf103de205891d102d03ce1dd88da80ab015433740b5856e1594205828704ce14bc458831905cd023643385fb04950156158805503ae09044978099105210c4341405580aa075c05a859d01ee038c44f405580aa16740fc820f0b4202340eb8241016a03dc1dc822701c603cc12685130a2a19d427980ad030e090c2c885a30f860bac1a785b681ef083c18b85ac816b01540718241011a0d8c3c68205041e089c05a889f0b8902d61dc87b101c6050c18083390a6e0aec29d853f033218bc294852b01ee09dc13c82e5016a005423e8043071e136c280812302ae1d3a02ac08d04da075c23c84930b0a10941dc805506821ec4075c85b07ba207c2534055888202342c283b901c609040a183010b3a0814107851b067214dc15d853b0a7a14fc31784f30a56089c0cc80f701f209e413b80b50166005402184d909b6132c2718055013e03aa220c08d0b0a0ee421281d7092609b423c847709920d041b587b109820b1c42d8440899316140eb8493048202342ce820f099216aa2d1c79f02a607aa264c20f08ee0ee4071814306020ce429b82bb0a7614fc2a0862f0a561554264819901ee03e413c8277016a02cc00a804312621362264c21f110e13222cec08d0b0a0ee40718301044e230a2c2c1d706c60c5c342451b83f2083c2ce43638a360d8c346451b86c6089c46985ac86c7064c12042b181e60d8a120c08d04820ac4136847907c61ec41dc860487a70ee447542b183ae0c5c12086030562090429b85470a3a182c115824c8563090429b853b0c5e206c2f781d7011a0904071849308ee0f4c2ff826705621dfa284c9450a35135e13382b309ad0906106878c811b075c04685a3061610c41a083e50a1218dc0798241108a1952284c5a303ae0d04046830b06ce0b1c15583e5062e10c40e780e30b0a08340e78431062e0d041f2830b06ce0aac16380e30b0a0d04185836707ca0c5c21885088b0b1854307860d0c261194115840b097216142c3853110aa1edc40b450986161424044893e8a1314242d287890cc5142607185090cc9156e17e85130a3621bc444855a8b4702342d185a70df2181a2fdc51509e6233a2d3c5a3011a1be429b853b0c5e206c32b45a58776) (q (ReplayFast.packedGroup 6 0x50c283800f0e5a1dec36587870eba033c009821900621364021400f82c620c40a783a1070600ac09781bf035a050c318850702d2109c0078027024e1c843b0875304ea0dbc2a584af033d003e213838502860e8c00886c50d761b3c361847b001e0f0a008c3a304ea00c40b0854b0a9e139c25784dd026a00440ec8727033e1e2a008c77500221c9200ac00107e2058c25d87910f020e844188383129e050c0ab814f0d8e1e543ab83a30062021c3c9827502c2152c2a784e709ba04d40ec877703861ca4008c0cf0026011a000c1670e9e0044000879d001605a40b180190dd6009431880150a0e071c1bc8173029e06a4053875d0f0e1dec0ec87af036600fc12c85d7072a18e413880870f4d00560b180250c621ebc3c38015007e1cb406a80cf0376006c3bd81bf0b2d006e1c6801a8033004400a879d071a002c0b48163072e141c00f86e10dae12cc06781ad039206fc37886df0b0a024400c401f82c6131200dc091013e00661fc824280230004005816902c6054400886b7098a1b2a008c16307ce020c375400f895e009c0ec819a800300041378273001605a400786b701121ba2007c083010e1b22000c01b0f3a002c0a8825902d20fc40b18019003e00940b98171025606b40e381bf06ea056c1da838d04b2020c03c808704fe03540178177004604fc016800f0d8a1e143938775002a143c0488000801f003c39886cf019e05342c7400f88f6004435d87250876003a011c7550e42008c3b0402f8e1e1c1c385802388f6004200fc02f05321b9412982d3032d00660b48163004600bc3728253032e007c36d83a302ee1b5403d86b7002a052c00c401f803e1b540bf86ef075e10dc01a813e803f0ed412c807b01021adc13f86e9003e1b82017c17502fa05ec36d86ef040e1b52011c163004a04ac1ba8173038e0ed412c808300f2021c06a827f00ce001c09f8023084e0a4434b860d0b66065434a820b0d8a052c3aa40238eb605dc386401f829a0a0200dc00b02d2059c00f801500361b6404186bc8037009c0b4815502ee006a00fc01f07460dc43ce800b02d2059c0b180270046053c3aa86db004a18c43b0800f035a06ec0d987210ea60254054402382ce002c0b4879d003e04a41d18027005e01641b88143071a1b6402b80230a1e021c3a340238a42139426584df011e011c06580cf0e3e008c05281ad0396003c3a641298e9e0e8c0b7401f8252007c005816902a205be0a786db00f21c220a8c1670e9d04a60a1879d001605a40b381770252153c26e8377004d04a60a1838d02c60f1c3a78127829e1d5436d847b004a18c43b04027804e1afc0a786bc804f05440aa873e803f050c005816902ce05dc00c801b02aa1d3a00dc6b700f21ae200cc03112ea00c41c683c507ee076c0d1401180360e340e6838f0b22149c1fa83710a9e0f02007c47b071a00540a6800f04b60fe41fb84470aba0dba007c5250a4e133c2a7844707ea0dba005c76700321dac1c6801104da059c3a083f102c6002c00787710ed207140938129004e007c1cb87230d82175c3b681bb029a033c2c6400f82c6003c1cf81c50256009425d400b8ed2050c00c876b071a004413681670e820fc40b181c5001e12cc0b7814f0ee21db4360875108f60e8c0eb83c7070e1b742a68723004a002a0e6c01b04b9071616d81c700361c8a00cc1670e82058c1d0801907061b0200cc76702ce1d040158163074204bc0d688310286004413680190ee207340e287230eca004c0678091029e1d44018839a8033059c3a08163106200640a7875080330e2c0b3874102c620c40a1801104da00c400c87230026033c02384df0a22055c3b6847b0ac5086604882e280330e2c0b3874102c620c40a1802b074204bc008826d03861d940ec81570eda11ec1d1821911f500460b387410022098c3b5401182ce1d0414a81570eda053c3a883a300320e140a183f100221da21cdc04705c61362008c6c104e6005412c876702c60b6c007877107d611ec0138011078e1b742a6800b8a46002a16dc1c70e460b6c12e429580321b040b3874107e2058c418876b071a00541cd876d072e12cc1fd812b09761b7401381c9052a1c8c3b882db0abd0e6e0b3874102c60e6c0138127038e1da21cdc0190d82059c3a0816310621dac1398015071a0fc4391839b09761b7428082db09ea1dc41f5c7230d821d9c06a80cf0376165216dc1c905b61dc21cdc8310ed60e340128171024e1dc412e876905b706fc3b284cd0ecd002e00a81a3051e02a400588388033059c3a0816307ce1db41c283f109e20e0c1cf83a10ee21dac04184bb0dba06fc0e38018834f054c450419f8122067a0b3c1670ee5015e3a181670ecd003e0b184f5039a0e7c4b2894f0286003c015801f09b60e6c259814f0bd21dbc39786630f5a0fac3af8057074600c402384d909ce132c16d809103aa069c3be45e982d21c8c3b5876d0ece1d441398501019e00c427284df008d136e0a181630dae1bb437386b70966053c1c686eb0db61b8413983a30062033c02384db09be148c288825b07ee0f1225dc6550dc5006639187650ece006426684ba87371b340b486c08707007c2f4401182c6073428381c707060e6c008421984320f1a008c163096600440138645024e050c0a781d702d21eb4331875f074600c44ba83c683af) (ReplayFast.packedGroup 6 0x7ac1868391034d01e6063823508e207ac208887b01ca041c03c84070c0d04fe09f824f062a14220a7c3af00bb081c441805c821f0f3406b4093821e0c2c49f83b3003a024a09fc86d03ee219209ec07705920a9c154832d05e504d63f7881302f21f7a018c3130061049604e85a880bf0574314805f020104861d583bd017e23dc1e483e28193078c1d780c8823f11dc06381eb020718141038106819304f409f8477019103c6004870281af11bc00484c280b7043405d805b113503562298094812f07e42b5848080030f8c00085e70242049204ac30d08de120a02ec49d0909000600086ed0ede05943a5402d861a09f2005c1a903d10026004866f001606543424015912e10aa005c641001219bc00a805d064600b414d800b003616a2005c00b005a087c239402d8d06005402e800b01c600b419e80270ce216a409a82fa802b0054004866e802b002c19785d3047211340888621002a1e8421080f10ee605d43b1400b801219bc320805d06460254005829b0d05002e04a833d091e1a1c222849f0af215dc27785290016025c04e8362812f16ac1b4858880171a1c00585a8812b123c42c86868117048c0b8846b108e0254033c34901a9017624986888027045c37c40098c82124c122821b0026068c004802d08de125c24c832706a601740d28423012e203411d811f0116019c18483a70701017624982450436002401680a700b901fe23783090c460e4c245406788de047c04583930c4501763fb880103621cf2016c49708de124c25281fd0726117a009c2450026124c3e340138026087c197802d018e06d2004c0090926091403f402d843e004c02e8245005a047c0338009092601fe10d845b00fe2042033c49909260c8c03383090c461c041b280d712dd036e1d6826a80bb089c02e40c384061cd202ec05d018600b405340c3848a124c10d873c80bb00b404e8589043e0cbc00980c7021211dc24b81b3018500b600980090926091410d802d00ba116c408405d843e004c249834f108d00b624b821f08ee017405f844300fe0c4424480db005a066a03fc4450d0d017605f81a903cd004e110821f044e173c24982450436004c2cc82031001004e19780bb0216040a004c013097e0022009c493035601fc122821b1002080c10281ed0026125c24c805d097a1e3c0af866d0b8e030c423814f03521f140db873882bf12f424b849901160f6c1eb83d1083a107a045c48b03fa0c2408f407f844e176202ec80b033e1f540a787c5036e06bc39c81a90fe500262498245043606ac40080130932022c02e807f0f321da40bc8757029e00243a281af0eed022e11e84930436057c38d808b0fd606e40a781e10635057e11e84930436125c24c817f03761c4c0bc871507da057c0b688f9030106ee0a781e103031c440d7871682ff08f40bf818101161f440a781e10f7606bc3f1408b89321a62009c1ab0926091410d85d901c6124c1958609044e080400987810ff201a403784bf01161a020dcc17702fe1f620d5c32f034606ac063823b036b01fc08441b3840e1c020d5c1a3092606ac08986908357124c0d181ab043e06cc0f6810b0b7e16ba0d9c4930cbd06ae24982450436197c110880c8347124c3e4419f830205e438c805d0fcd067607185fc833706f40f7873303721cea004c1e10011065e1b0833704ed05f619b82fd0b7624320bdc1110ad1034618280d082e70cf41774015847200520b8c0bf0bfd05be0da819e82d70ce42be406180c20fba05ac34b016905a60f9861282cf0abc37940d786ea0df422f404f861e013c06b416382260b443164161823213f20adc311021a249209dc0af06b1037e09d80df02a90566297858300f5055e088887a82ab104c11484b882a30474264414d867e044c415414b85fe02e443b85588287014c1e5413b80de1f4a09ac56f0a7903d605780e301e904be0fb82210b7d04b608e896a8257042c094c0bb1169049e2378782818b042c062411b86120b3a082c23b108500b60ac812c800b044403c800480170c14104800a800b085c22a84a9031606541c88485005a063c00281d08007044400184e081d7000c1fe40cf82621f82062c0bb0c2902f605881f0817307dc45640a58a6210ba04fc6f70851024624980ea811f044c2ba40838612238203dc2670566102c14e890a80f3085c28d406786120166238893880af08dc23b80270985011e15783f309220bbc20582e10ae1010e45b84b6807f044c264403b88da08bc142403785b2187a010c30905aa0f64439848505e2008201ac2c70599008613d8283073a0082018c03b076100be08d88a90bd60a6c191892b0866216c2378469060e063c1f0400582d606ac0e98005080500b624a856106fd00a602988b5017a035405c8028805708dc0f5402788de0c341e7848a804b0d4c1ef8039064e24aa011c1190991007e17f80aa80370cf42124019827a0f7c23a8832802b041c08282f5065e25c2001c0370276000c06240138f96091a008c11d1235003e08886208017038c05784ea8003059c3a780010f4a005400581670056058c1d0812f037e20c40a186310a0e05a41c18157029e003c00980870d6e1b8437586f10dae1b7c00886da80271e9c3c287790f521b4c395875b0023076423d80cf01220672007c1631062053c0ab83a1070600ac09781bf035a)))) (q (q (ReplayFast.packedGroup 6 0x62d48001003e05440024001804e010434480010ba621a432b4001832a0002020c005003e017c33b811d05b20c1c3d5868b054619c4156867c803f001402f811d0d12062c00f8676804f038c2e9400180021a2424885d302761a1200fc40506e61ed2000c0050d16047437f811d00be1a2c09180f10e0608dc1838215064612640c780c9080a18fc008836b083e06fc0448087075e000200dc5e511de19aa002c5a90d0601ec2a2853f09da006c01385d3000a029c320801f00f2195a002c027000a174a013c16d017a195a00dc68300f6017c344807d00361a2c33b84910b52151429e85730bf6051a00dc6890b52151429e857300be19dc19d846f003608e44b880a9089a0cbc24c8497004e1a140338671057205c432b80410c0101f634485a90d0615142a085550a7a13cc17f805f0cee174c46980e3015e24143e18625031a1a1415c83f300f902a611c83cc80f7065403d86890d0e1a0c2d480a90d16119402f8677066a0602054c08511ea174c0b6865680fb060c214407b8d060ea403d805f0cee01f418e85a90a8a0634312853d0ae617ea03ec05f0cee16a42a2853d09e61f0c0c6862480f7017c33b807b063a1a1415c83f3032d01ee2d486870d0a151415c83f30a7a150427985550f8618940c2845d085901ce034843c80cf031c0f5814f0211019647885c280bf04b4029c28f00061a0a00ec1c100cd002e005811703160c4405d885d02b6001409480c500be00741cc80a901ca01f4080807706f6143409a400b8622140c429844f0015009602985f0801711c446f80bf0622045c23e887f0242002a001c339000619dc03985d300f619bc012868501ea0d7c29d85470a5a1474082865700ae1a2c0858064820b0ce4075c35f0a8e1474019c2210499009603d866f00e6174c012868701d6195c019868b01f711dc11d810b11360cbc26140338a6e14ec43780bb0452119448081550b8a12d4344867d0812123c1a182bf048223fc16182e901f600ca075c22103f22302012c0730ba60094070c3110216134442b4025862201ec03985d30cae03841ea84a308a21804012821b0afd03863378657044208fc32b80c5021603ac300407b80e6174c19c810d032a1a1402d868705fa03d41ad853b0a7e14b44378529020a195c23c867100f60194345407b80f60382082c2fd021a15b4079868b0c02021434484f90c8201340bd40f585760ad433888a30cf9016e19c805b01b208d434586570ada161c44482fb025619c2039c33901c601cc33782270a85030e46281870c0101ce19c81950d0a00a432b80bf005a1a2c47a868900ba11dc01586870f9e14ec2968685022e004c33883b9057601cc33e82c10f4e054c090407380de118202ec2370622254c06b402d881a08cc180853b05f6004c3384029867223bc317853b005214dc34340298c5e14ec1af82fb05560ad4338867d00a6045c1348073005200b2007c20504a1000e2d4800f0cde000c343820f119a14da00ac66f018614da001c00f0b52000c33b805d01ea0bfc33780150d121f342a085550a8e14740f2868b04a2082c30080c708e208ec0f5813903ce06841e68685020a19f414482c100ee0a9414382e90836051420e4105881e0c640c3862480cb08ec06386210c0a041c038840900d201dc032867d0ce2143447e40f5800616a417f800f0cde005434487cd018714ec31787c10ba501762d4800f0cde000c00a80a70c82086c04e80c2802b19bc00a85d30a8a151c28e8057020a1a2a02bc229049900c6114868a802b19bc2fc868b0aa2234a007c5a900060d5c33b81110d120054063805700ba03d43458477005611dc063835502f616940078065065200c207ac68900ba151429d886f0d0e243420980e18b4a19f202ec235018e11c420881eb03420384345844d09860ebc197849900ba0422070c2ff0f9a14ec2d28149032a19f4034868508260ad414f4057802a000c08886890b52190417f87cd0a7a13cc2a480e102ad005600181110b5219dc2e980150d0e057434585450a82155429d862f015e0bfc482806911a603d40c1867d05ce0af434283d30ce100562e9833908e205d40ae868b046e254c1e6844d00ae0bb434284c3081219c40f5849905760bec1d785411106155400a417581c61a2417f86410a9213cc29e8458822316a4001867702ea05e447a868b046a04443438465042e0ce40bf81818d0a06640c7860082ff06443008211100105e62a2853d09e614ec43788f502ea1a2c19c80a70c82027403c86870df6110c0bc825501da038443d417991c61a1420688cf121501e604e807904aa1cf20bac8f50d16057648385d282231154427815c817b23d4483868a8173089c3074003817a16a405c85a90d12195c4ad85d30a8a14f42b982ff0f7e1a2c11c8003032a1a140b8868703fe04443c6417188de06142618625091e07ea001c2390cae000c300416591de178a05ec0bd02c904fe11281f7027d05962d480b98cae15142a3851d017219ba09fc2ff027d02f633b80bd0cae16a42a2853b10de05b42e980850d1605c410b8165087e238a0b8c56d0d0905b62a2853b0c5e206446986fd0d1502f632b85a9017a1902055c5d10156173200dc01b0472035a00dc0d7043e1a242e985a9003619020b2c3ff09521a1a0afc685032a19ba0aec47111c210e422a84a9090a) (q (ReplayFast.packedGroup 6 0x106449684091086087c32786a70882035428985ef0d390026421823b0cae124c2558455012a002409785a88013002434e4019908608ec33b86570d0600ac062810b0032019c3b1402b8b52052c3424009925623642048417082a1a9c441842f123214d402b8618800f014c1aa8245007200ac02d80090436035c3e4892b11b203fc07e84170e3a086c35a83450662098403080070fda05040bb87da80b700ac32b84510b5204bc341403980a605ac237867700ba1a0c01c80fb00bd00e6122821b06aa195c02d8311018a042c35980390eae019e098860080b716a402d81250c81017633b816b08de1a0c1b6805d00bf08ec2d485450a7a15042b985550d121a141f982b9094218d4214405d8cee0db40b58657025e16f42cd82b901d5014e0a6805280b707dc1a340578a3a07d2014c62f00510156110866080a314541244049849221240aa40338ada2124019404788da102c11840458a8e147402b4043890e13542454041881a08a42488042806b0c2c1a98119116a0c8401a80dd063e0c8c02482f701b61302017c0bf047600bc085801f020500f603782670566252201dc0091075005623b823b018e130c1978014805f11dc11d84ac805b11bc004892b086a07f2015c23b021d0096122846f0622122c03f811906420e24191885b004a23dc11e40298a2607d200ec0e30cb2088c05b82c4802b06d431040118b1202e42d5400f85a2159a005c4550c45001634385a9002a002c34385a9002a007410781130f19000e34286870022000400a8003000a01541858119001e00a412f82c7005a0d041b3402980aa003c01482a10102084a014c1cf0cee0464185802d0bba17941a083dd0055003e0e7867702320c2c428802904be17442f1846703f208841f9824908c6144c28b85b70a1614a400788630b96176c028804d04c900a6185811910a2073c33b802f00761ee432b8689005219f201dc11906160144492402f8ba2178c2ee81f9005308841f982af081e027c12440058022000c00a800100aa0c2c08c85a70052239c08c802d060e097c30883e306f6001440a4029839e19dc2d38119061600ec017825f0b960eec014402f8616169c017803b840a08342f684a70b9500be0e78677005e15c42bd852d0a3a092410f85d30cfa01cc282402f823210c418581cf0cee1a243238641094e174a016c5e5039e19dc19d85e3059a011c16385dc805723542ed4029817e24fc45a85db07c60adc04488048007005400186830a6e151c28e80278b42195a007c13105ba03ca001c003002a004434185370a8e147400785d30c02042c10688c9118a1a2c10f811e801f003c2e98641003f042c31b82e9125e014405f80e7009a02840388137001a078403a803c800700540718683000614dc29e854709e614743e18625044e030a008c6850b521a1c00f80150022126c233830503ee02c445682210a26145c0b4847f0a1614a427681dd0bee0a2c0b7843b076e123200fc5a90d0e0054008801f0cae23cc013401f802a007c0088657005219dc2cf868b041e0d0424988bb05ae1d6410f8409049e144c28c862f0aaa25b438285da8053005400f8011041e0d0416880290596244404882eb115e087c12785130c5e25b42ed83b9100d00a610785d30d1602bc32e401f8b52007c34340278b3e1a2a00fc015003b083c34188cd0a89004634385a90d0a0054008820f060a195c0588467115a0884289851708fe025c28584ed07760ee40ef81dd01a2034c099809b008a1364257816e802b000433740118d121a1c008868500060d5c1d484590a7a15cc15c83f302e6065c24780010d1616a441d801480231a1c00080110cde00742e0859f0d5d007600080110cde124400e85bd0452131a00ec59f0b51004e05785a28023000400885a90cde1a1c34286890d061a2c1f9800b018e08ec089825f020e19f40348166802319dc2d486870d0a1a0c345833f002208ec089825f0a66058c302867d0ce201a420483b909ad0046000866f0017083c01388bf0ba500060ca86850022017c33b833b003a00042c98683010a1a2c02f86770572043405d800b0d0e103417e84650ab21ab429d821f0a5a004c083401d80be19dc3448011000200741b4868b09220da434580010126043402f8677060e097c01d401d8d121a0c15c801d0d16103402d817d0d0d0076341810d0176036411c8687020e0bf42ac853b0a5a004e0348077087a19f2008c6850002004c2c9801100be19dc19d85d30d060ae41af853b0a3e00b432b40138d0a00442e986890922154c2c0857303f6051a008c0010022164c34285d30d161a0c47a80290cad004600081170d0a174c345868906a6004c341830b060e00bc14d818f0d0e0c7c008860107c6184401c80cf0cad004e02f867707e60cec00080290cae0174009868701f219c2008c0bf08ee08dc01588470e02022c00e8256800b0014209840d0d51001635586b080030014000834100be19dc122801106d204541f4857511ba0f9417c82ab0b521a2c343867108ca097c0af867d0772056405a85290a5609e406688628023065400085a90ba602bc002834100be19dc00f80110cf9007e3428341023a178418388e70d0e19c417c83b90f6202443458465016900063448001003e0104002805f0cee124408a892104be2294192887b0077195c338803b0cf9) (ReplayFast.packedGroup 5 0x8c012802f002900a61068602804b008c01d80148047002c32c8011001e07e4085878c804308140fc863c802b002c34940118022003c00a800b0452156c2d54015804200542d8401180160042010c00b001e16ac29b85470a3a16842cc400b800a001c0054005800e001200dc297001d00662ab800e802714dc007c0070d0d002e0b0800280130cec03180ee800f001c01580090046046c18480370032002c23880590042121c221800f0456004a007c58b0bc6172c29c820b117a2322005c019023619dc01b800b01c6003c221862b0cd217040b2846d03ee13dc11684f30c361f0c0c48624801f038c258800f0cd2170423681f7045a246430d40198612006400d8059004a170c30e82270f82082c42540258612235c191892b061210d4499401b8032038c08d86770052006c01284f709e61f0c0c4863280530914184812711ad009600d866b0052187200cc30911ae0c8c01b858b0bc61794237892b0986105420b821f11a2220c05385cd0406027400c8443023619dc279835101d20a4c16c8736803317341018050802718ac2e0861b0d4202bc4b6820b1049003e2d680430b36246410585f2801717442c5859d0bc50026015800700260024184861f08e2020c42f834100820b5c00782c70cee174c071800b0b7a194400c869e8017002c016822b004a10942da85b904ce159407b853505ca13fc4a640258b2e19342058024805b038c2e186530d460066057809d040620f2005c0e309260064113842500150026015801310be0022012c0e311da109427d864b014a193200cc5b5007a16e2005c64b007a1932004c0070056004c34280250612187c16380410012195c34580470cf9002600580390032002401f40258612003c33b861f058e0d0416b85d10bbe162c2ed85dd01620c0c01285e508da02d2012c5db060624b40058409015613a421740138d12004c00380250ba600ac01683170d1500b605f8471006900962e985a3015e16a2009c02b000e004c016802509c619a418b866a805b17442ef802500661792009c0130059006622480190b2d010e00c80650b81004e271801280830ccc19d836505a219da009c0130b3500fe41f834d0b3500e61118656805b001c2e9402b800e1a0c05c85d2803307dc42640098b36027431d4007800e0024047803f0d1201043424009800e002432b801901c216a200cc68305fe0ce41ae84b10061002600481d5048a12c411f85a90622042c060804a801304fc3414007800e1a2c089808f007e112c237882b0646130418482450f3a087424583a5030e010a003c68b00a6001c421823b0cae19dc00c8009005604bc01685a88057))) (q (ReplayFast.packedGroup 3 0x180a00bc33d033a134c077824d00d601b4059851509e6005c07640198026002c348800f00161bd4321401380161754006c019001a0114009400d8032004400682290216003c0058023040a0834321801f0c05003625880bb048a08a411f810b01ce0304083807500ee003c232800b001a0084012400d804e0134006402788ca17d412480490a2e185c3338529077e003434d80a3009d0096024800b0d4d008e232840110ca11942e281550d1a102409e867e8033008c00c801101f6004c2a3851d004e003a00cc023001e0044012802b0c9200c400c402b82161e34106801f0c150096122823f00aa042c3d040238022) (q (ReplayFast.packedGroup 2 0x102415840118016189c0c3800f001600a400880150026003c11584650016092c32d808d0a2e02b416f80990a52050c00f4015802e00640098015003a064c0038002803b001c00184771082002c11380e3001e1864353820d11150066009800b0039005e00c81ad0016004c348822701c6005a00fc673051a) (ReplayFast.packedGroup 1 0x4337800301960012001c00301720022001c0070006064c004800d00361722004c0150026004411580e3001e119400580df001219fc33c84570bfa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13822 : (runProg 6 (evenMask 217) (s13822,get4 s13822 0) p13822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h42 h64 h72 h78 h87 h88 h92 h93 h106 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4529 u29 29) u42 42) u93 93) u106 106)
  have u81 := (R (R (R (R Z4530 u29 29) u42 42) u93 93) u106 106)
  have u33 := (R (R (R (R Z4531 u29 29) u42 42) u93 93) u106 106)
  have u97 := (R (R (R (R Z4532 u29 29) u42 42) u93 93) u106 106)
  have u14 := (R (R (R (R (R Z5142 u29 29) u42 42) u78 78) u93 93) u106 106)
  have good : Claims4 f s13822 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1424,Z2777,(R (R (R (R Z5367 u29 29) u42 42) u93 93) u106 106)⟩,⟨(R u88 (R u72 Z389 72) 88),Z1887,(R Z3077 u64 64),(R (R Z5736 u29 29) u93 93)⟩,⟨Z772,(R u43 Z2250 43),Z3489,(R Z7001 u30 30)⟩,⟨(R u23 Z1167 23),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3882,(R (R (R Z7353 u16 16) u30 30) u92 92)⟩⟩,⟨⟨(R u65 Z65 65),(R u23 Z1577 23),(R Z2837 u87 87),(R (R Z5443 u29 29) u93 93)⟩,⟨Z488,Z2021,(R (R Z3182 u30 30) u64 64),(R (R Z5805 u42 42) u106 106)⟩,⟨Z894,(R u109 Z2315 109),Z3632,(R Z7174 u16 16)⟩,⟨Z1284,(R u113 Z2558 113),Z5001,(R (R (R Z7376 u16 16) u64 64) u128 128)⟩⟩,⟨⟨Z161,(R Z1621 u93 93),(R u113 Z2937 113),(R (R (R (R Z5602 u29 29) u42 42) u93 93) u106 106)⟩,⟨(R u107 Z551 107),(R u72 Z2079 72),(R Z3258 u128 128),(R Z6766 u16 16)⟩,⟨(R (R Z988 u81 81) u87 87),(R u109 Z2358 109),Z3761,(R Z7294 u16 16)⟩,⟨Z1339,Z2649,(R (R Z5045 u42 42) u106 106),(R Z7445 u92 92)⟩⟩,⟨⟨(R u65 Z239 65),Z1770,(R Z2998 u106 106),(R (R Z5662 u29 29) u93 93)⟩,⟨Z618,(R u43 Z2222 43),Z3412,(R (R Z6922 u16 16) u92 92)⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R Z2460 u16 16) u64 64),Z3848,(R Z7318 u16 16)⟩,⟨Z1397,Z2677,(R (R Z5300 u42 42) u106 106),(R (R Z7560 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7771 u30 30),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1429,Z2787,(R (R Z5371 u29 29) u93 93)⟩,⟨(R u88 (R u72 Z398 72) 88),(R u109 Z1918 109),(R Z3102 u92 92),(R (R (R (R Z5741 u29 29) u42 42) u93 93) u106 106)⟩,⟨Z776,(R u107 Z2274 107),Z3561,(R Z7054 u16 16)⟩,⟨(R u88 Z1240 88),(R u49 Z2525 49),(R (R Z4926 u29 29) u93 93),(R (R Z7358 u16 16) u92 92)⟩⟩,⟨⟨(R u65 Z70 65),(R u23 Z1581 23),(R (R Z2864 u24 24) u64 64),(R (R Z5460 u29 29) u93 93)⟩,⟨(R (R Z510 u78 78) u106 106),Z2047,(R Z3206 u128 128),(R (R Z5839 u42 42) u106 106)⟩,⟨(R Z931 u81 81),(R u109 Z2324 109),Z3641,(R (R Z7179 u16 16) u30 30)⟩,⟨(R (R Z1305 u81 81) u93 93),(R u113 Z2604 113),(R (R (R (R Z5006 u29 29) u42 42) u93 93) u106 106),(R Z7386 u16 16)⟩⟩,⟨⟨(R u72 Z172 72),(R (R (R Z1647 u24 24) u30 30) u64 64),(R Z2970 u42 42),(R (R Z5607 u29 29) u93 93)⟩,⟨(R u107 Z558 107),(R u72 Z2085 72),Z3263,(R Z6773 u16 16)⟩,⟨Z998,(R u45 (R u43 Z2393 43) 45),Z3765,(R Z7302 u16 16)⟩,⟨Z1351,Z2653,(R (R Z5197 u29 29) u93 93),(R Z7458 u30 30)⟩⟩,⟨⟨Z300,(R u107 Z1815 107),(R u43 Z3011 43),(R (R Z5696 u42 42) u106 106)⟩,⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R u107 Z2228 107),Z3432,(R Z6926 u16 16)⟩,⟨Z1105,(R Z2484 u128 128),Z3863,(R (R Z7323 u16 16) u30 30)⟩,⟨(R Z1410 u92 92),(R u113 Z2719 113),Z5324,(R Z7601 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1433,(R u23 Z2802 23),(R (R Z5384 u42 42) u106 106)⟩,⟨(R u1 Z414 1),Z1955,(R u45 Z3108 45),(R (R Z5745 u29 29) u93 93)⟩,⟨(R u72 Z811 72),(R u107 Z2278 107),Z3613,(R Z7073 u30 30)⟩,⟨(R u88 Z1245 88),(R u113 Z2549 113),Z4965,(R (R Z7363 u16 16) u30 30)⟩⟩,⟨⟨(R u1 Z91 1),Z1591,(R u88 Z2870 88),(R (R Z5495 u42 42) u106 106)⟩,⟨(R u43 Z522 43),Z2054,Z3211,(R (R Z5859 u42 42) u106 106)⟩,⟨(R u23 Z941 23),(R u109 Z2328 109),Z3684,(R Z7186 u16 16)⟩,⟨Z1310,(R u113 Z2616 113),(R (R Z5011 u29 29) u93 93),(R (R (R Z7391 u16 16) u64 64) u128 128)⟩⟩,⟨⟨(R u72 Z184 72),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z2976,(R (R Z5639 u42 42) u106 106)⟩,⟨(R Z588 u16 16),(R u72 Z2090 72),Z3326,(R Z6840 u92 92)⟩,⟨(R u88 Z1021 88),(R u109 (R u107 Z2419 107) 109),Z3800,(R Z7307 u16 16)⟩,⟨(R Z1356 u92 92),Z2663,(R (R Z5252 u42 42) u106 106),(R Z7492 u30 30)⟩⟩,⟨⟨(R u72 Z328 72),Z1850,(R u107 Z3035 107),(R (R (R (R Z5719 u29 29) u42 42) u93 93) u106 106)⟩,⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R u107 Z2238 107),Z3451,(R Z6930 u16 16)⟩,⟨(R u88 Z1133 88),(R u49 Z2496 49),Z3873,(R Z7330 u16 16)⟩,⟨Z1416,Z2734,Z5354,(R (R Z7626 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1560,Z2821,(R (R Z5403 u42 42) u106 106)⟩,⟨Z459,Z1992,(R u109 Z3145 109),(R (R Z5796 u42 42) u106 106)⟩,⟨(R u72 Z821 72),(R u45 Z2307 45),Z3617,(R Z7137 u30 30)⟩,⟨Z1254,(R u113 Z2553 113),(R (R Z4991 u29 29) u93 93),(R (R Z7367 u16 16) u30 30)⟩⟩,⟨⟨(R u65 Z128 65),Z1608,(R u88 Z2879 88),Z5589⟩,⟨(R u107 Z542 107),Z2063,(R Z3236 u64 64),(R Z6732 u16 16)⟩,⟨Z971,(R u45 (R u14 Z2333 14) 45),Z3756,(R Z7257 u30 30)⟩,⟨Z1322,Z2645,(R (R Z5036 u42 42) u106 106),Z7412⟩⟩,⟨⟨(R u1 Z206 1),Z1731,Z2990,(R (R Z5658 u29 29) u93 93)⟩,⟨(R Z614 u92 92),(R u72 Z2095 72),Z3351,(R Z6917 u16 16)⟩,⟨Z1031,(R Z2456 u64 64),Z3831,(R Z7312 u16 16)⟩,⟨Z1362,Z2671,(R (R Z5266 u29 29) u93 93),(R Z7536 u30 30)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z1862,Z3052,(R (R Z5727 u29 29) u93 93)⟩,⟨(R Z748 u16 16),Z2242,Z3463,(R Z6950 u30 30)⟩,⟨(R u23 Z1161 23),(R u113 Z2508 113),Z3878,(R Z7347 u16 16)⟩,⟨Z1420,Z2754,Z5360,(R (R Z7733 u30 30) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1425,Z2783,(R (R Z5368 u29 29) u93 93)⟩,⟨(R u88 (R u72 Z391 72) 88),Z1888,(R Z3099 u128 128),(R (R (R (R Z5738 u29 29) u42 42) u93 93) u106 106)⟩,⟨Z773,(R u43 Z2251 43),Z3498,(R Z7005 u30 30)⟩,⟨(R u23 Z1168 23),Z2522,Z3883,(R (R Z7354 u16 16) u92 92)⟩⟩,⟨⟨(R u65 Z66 65),Z1578,(R Z2838 u87 87),(R (R Z5456 u29 29) u93 93)⟩,⟨Z499,Z2043,(R Z3183 u30 30),(R (R Z5806 u42 42) u106 106)⟩,⟨(R Z907 u17 17),(R u109 Z2316 109),Z3633,(R Z7175 u16 16)⟩,⟨(R (R Z1301 u81 81) u93 93),(R u49 Z2579 49),(R (R Z5003 u29 29) u93 93),(R Z7379 u16 16)⟩⟩,⟨⟨(R Z162 u8 8),(R (R Z1622 u87 87) u93 93),Z2946,(R (R Z5603 u29 29) u93 93)⟩,⟨(R u107 Z554 107),(R u72 Z2082 72),(R Z3260 u128 128),(R Z6768 u16 16)⟩,⟨Z989,(R u109 Z2363 109),Z3762,(R (R Z7297 u16 16) u92 92)⟩,⟨Z1341,Z2650,(R (R Z5046 u42 42) u106 106),(R (R (R Z7452 u64 64) u92 92) u128 128)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z1781 u97 97) u106 106),Z2999,Z5676⟩,⟨(R u45 (R u14 Z622 14) 45),(R u43 Z2223 43),Z3413,(R (R Z6923 u16 16) u30 30)⟩,⟨Z1095,Z2479,Z3849,(R (R (R Z7319 u16 16) u64 64) u128 128)⟩,⟨(R Z1407 u92 92),Z2679,(R (R Z5301 u42 42) u106 106),(R Z7579 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7773 u30 30),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1430,Z2795,(R (R Z5372 u29 29) u93 93)⟩,⟨(R u88 (R u72 Z399 72) 88),(R u109 Z1931 109),(R (R Z3103 u92 92) u128 128),(R (R (R (R Z5742 u29 29) u42 42) u93 93) u106 106)⟩,⟨(R u72 Z808 72),(R u107 Z2275 107),Z3572,(R (R Z7058 u16 16) u92 92)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R u49 Z2527 49),(R (R Z4931 u42 42) u106 106),(R (R Z7360 u16 16) u92 92)⟩⟩,⟨⟨(R u65 Z71 65),Z1582,(R (R Z2865 u24 24) u64 64),(R (R Z5461 u29 29) u93 93)⟩,⟨(R (R Z511 u78 78) u106 106),Z2049,(R Z3207 u128 128),(R (R Z5842 u42 42) u106 106)⟩,⟨(R Z932 u81 81),(R u109 Z2325 109),Z3654,(R Z7182 u16 16)⟩,⟨(R (R Z1306 u81 81) u93 93),(R u113 Z2605 113),(R (R Z5007 u29 29) u93 93),(R (R (R Z7387 u16 16) u64 64) u128 128)⟩⟩,⟨⟨(R u72 Z178 72),(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z2971 u42 42),(R (R Z5619 u42 42) u106 106)⟩,⟨Z565,Z2086,Z3317,(R Z6774 u16 16)⟩,⟨Z999,(R u45 (R u43 Z2394 43) 45),Z3793,(R Z7303 u16 16)⟩,⟨Z1352,Z2654,(R (R Z5202 u42 42) u106 106),(R Z7459 u30 30)⟩⟩,⟨⟨(R u23 Z314 23),(R Z1833 u97 97),(R u43 Z3016 43),(R (R Z5697 u42 42) u106 106)⟩,⟨(R (R u14 Z693 14) u16 16),(R u107 Z2229 107),Z3433,(R Z6927 u16 16)⟩,⟨Z1114,(R Z2485 u128 128),Z3864,(R Z7325 u16 16)⟩,⟨(R Z1411 u92 92),(R u113 Z2720 113),(R (R Z5341 u29 29) u93 93),(R Z7602 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7841 u64 64) u128 128),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1437,(R u23 Z2807 23),Z5386⟩,⟨(R u65 Z437 65),Z1959,(R u109 Z3134 109),(R (R Z5746 u29 29) u93 93)⟩,⟨(R u72 Z812 72),(R Z2294 u106 106),Z3614,(R Z7086 u30 30)⟩,⟨(R u88 (R u72 Z1246 72) 88),(R u113 Z2550 113),(R (R Z4980 u29 29) u93 93),(R (R Z7364 u16 16) u30 30)⟩⟩,⟨⟨(R u65 Z115 65),(R u23 Z1592 23),Z2872,(R (R Z5498 u42 42) u106 106)⟩,⟨(R u43 Z525 43),Z2055,(R Z3232 u64 64),(R (R Z6258 u16 16) u30 30)⟩,⟨(R u23 Z953 23),Z2329,Z3686,(R Z7193 u30 30)⟩,⟨Z1311,(R u113 Z2617 113),Z5021,(R Z7393 u16 16)⟩⟩,⟨⟨(R u72 Z185 72),(R u88 Z1653 88),Z2983,(R (R Z5642 u42 42) u106 106)⟩,⟨(R Z590 u16 16),(R u72 Z2091 72),Z3327,(R (R Z6873 u64 64) u128 128)⟩,⟨(R u88 Z1022 88),(R u109 (R u107 Z2420 107) 109),Z3823,(R Z7309 u16 16)⟩,⟨(R Z1359 u92 92),Z2665,(R (R (R (R Z5262 u29 29) u42 42) u93 93) u106 106),(R (R (R Z7530 u64 64) u92 92) u128 128)⟩⟩,⟨⟨(R u72 Z330 72),Z1853,(R u107 Z3037 107),(R (R Z5720 u29 29) u93 93)⟩,⟨Z724,(R u107 Z2239 107),Z3452,(R (R (R Z6931 u16 16) u64 64) u128 128)⟩,⟨Z1138,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3874,(R (R (R Z7331 u16 16) u64 64) u128 128)⟩,⟨Z1417,Z2748,(R (R Z5357 u42 42) u106 106),(R Z7697 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1568 u78 78) u93 93),Z2827,(R (R Z5406 u42 42) u106 106)⟩,⟨(R u14 Z470 14),Z1995,Z3158,Z5797⟩,⟨Z822,(R u45 Z2309 45),Z3618,(R Z7142 u30 30)⟩,⟨(R (R Z1275 u17 17) u29 29),(R u113 Z2555 113),(R (R Z4996 u42 42) u106 106),(R (R Z7368 u16 16) u30 30)⟩⟩,⟨⟨(R u65 Z130 65),Z1617,(R u49 Z2902 49),(R (R Z5592 u42 42) u106 106)⟩,⟨(R u107 Z545 107),Z2066,Z3237,(R Z6748 u16 16)⟩,⟨(R (R Z983 u81 81) u87 87),(R u45 (R u14 Z2338 14) 45),Z3758,(R Z7263 u30 30)⟩,⟨Z1323,Z2646,(R (R Z5042 u42 42) u106 106),(R Z7414 u30 30)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1754 u33 33),(R Z2995 u106 106),(R (R Z5659 u29 29) u93 93)⟩,⟨(R Z615 u92 92),(R u43 Z2212 43),Z3352,(R Z6918 u16 16)⟩,⟨(R u23 Z1045 23),(R Z2457 u16 16),Z3842,(R Z7314 u16 16)⟩,⟨Z1371,Z2672,(R (R Z5279 u42 42) u106 106),(R (R (R Z7538 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z1884,Z3067,(R (R Z5729 u29 29) u93 93)⟩,⟨Z752,(R u43 Z2247 43),Z3464,Z6960⟩,⟨(R u23 Z1162 23),(R u113 Z2511 113),Z3879,(R Z7348 u16 16)⟩,⟨Z1421,Z2762,(R (R Z5364 u29 29) u93 93),(R (R Z7736 u30 30) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7754 u92 92),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1426,Z2784,(R (R Z5369 u29 29) u93 93)⟩,⟨(R u88 (R u72 Z393 72) 88),Z1889,(R (R Z3100 u92 92) u128 128),(R (R (R (R Z5739 u29 29) u42 42) u93 93) u106 106)⟩,⟨Z774,(R u43 Z2252 43),Z3506,(R (R (R Z7008 u30 30) u64 64) u128 128)⟩,⟨(R u88 Z1238 88),(R u49 Z2523 49),Z3884,(R (R Z7356 u16 16) u92 92)⟩⟩,⟨⟨(R u65 Z67 65),Z1579,Z2840,(R (R (R (R Z5458 u29 29) u42 42) u93 93) u106 106)⟩,⟨(R Z506 u78 78),Z2044,(R (R Z3184 u30 30) u64 64),Z5830⟩,⟨Z924,(R u109 Z2317 109),Z3637,(R Z7177 u16 16)⟩,⟨(R (R Z1302 u81 81) u93 93),(R u113 Z2602 113),(R (R Z5004 u29 29) u93 93),(R (R (R Z7382 u16 16) u64 64) u128 128)⟩⟩,⟨⟨(R Z164 u8 8),Z1625,Z2959,(R (R Z5604 u29 29) u93 93)⟩,⟨(R u107 Z556 107),Z2083,(R Z3261 u128 128),(R (R Z6769 u16 16) u92 92)⟩,⟨Z992,(R (R Z2381 u78 78) u106 106),Z3763,(R (R Z7298 u16 16) u30 30)⟩,⟨Z1342,Z2651,Z5050,(R Z7453 u30 30)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z1782 u97 97) u106 106),(R u43 Z3005 43),Z5679⟩,⟨(R u109 Z657 109),(R u43 Z2224 43),Z3417,(R Z6924 u16 16)⟩,⟨Z1101,(R Z2482 u128 128),Z3860,(R Z7321 u16 16)⟩,⟨(R Z1408 u92 92),Z2680,(R (R Z5302 u42 42) u106 106),Z7584⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R Z7775 u30 30) u64 64) u128 128),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1431,(R u23 Z2796 23),Z5382⟩,⟨(R u72 Z401 72),(R Z1939 u97 97),(R (R Z3104 u92 92) u128 128),(R (R Z5743 u29 29) u93 93)⟩,⟨Z809,(R u107 Z2276 107),Z3575,(R Z7062 u16 16)⟩,⟨(R u88 Z1242 88),(R u49 Z2528 49),Z4939,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128)⟩⟩,⟨⟨Z88,(R u23 Z1589 23),(R (R Z2866 u24 24) u64 64),Z5477⟩,⟨Z512,Z2050,(R Z3208 u128 128),(R (R Z5854 u42 42) u106 106)⟩,⟨(R Z933 u81 81),(R u109 Z2326 109),Z3680,(R Z7183 u16 16)⟩,⟨Z1307,(R u113 Z2613 113),(R (R Z5008 u29 29) u93 93),(R Z7388 u16 16)⟩⟩,⟨⟨Z181,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z2972 u42 42),(R (R Z5632 u42 42) u106 106)⟩,⟨Z573,(R u72 Z2088 72),Z3318,(R Z6775 u16 16)⟩,⟨Z1009,(R u45 (R u43 Z2395 43) 45),Z3794,(R Z7305 u16 16)⟩,⟨Z1353,Z2659,(R (R Z5241 u42 42) u106 106),(R (R (R Z7460 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u23 Z317 23),Z1837,(R u43 Z3018 43),Z5705⟩,⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R u107 Z2230 107),Z3434,(R Z6928 u16 16)⟩,⟨(R u88 Z1122 88),(R Z2486 u128 128),Z3866,(R Z7327 u16 16)⟩,⟨Z1414,(R u113 Z2725 113),(R (R Z5346 u42 42) u106 106),(R (R (R Z7604 u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7847 u64 64) u128 128),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1556,Z2815,Z5389⟩,⟨(R u65 Z440 65),Z1962,(R u109 Z3137 109),Z5753⟩,⟨Z813,(R u45 Z2300 45),Z3615,(R Z7098 u30 30)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R u113 Z2551 113),Z4982,(R (R Z7365 u16 16) u30 30)⟩⟩,⟨⟨(R u65 Z117 65),Z1604,(R u88 Z2873 88),Z5503⟩,⟨(R u43 Z530 43),Z2057,(R Z3234 u64 64),(R (R (R Z6598 u30 30) u64 64) u128 128)⟩,⟨(R Z960 u17 17),(R u45 Z2331 45),Z3688,(R (R Z7248 u30 30) u92 92)⟩,⟨Z1317,Z2628,(R (R Z5023 u42 42) u106 106),(R (R (R Z7394 u16 16) u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),(R u88 Z1665 88),Z2985,(R (R Z5654 u29 29) u93 93)⟩,⟨(R Z612 u92 92),Z2092,Z3328,(R Z6885 u16 16)⟩,⟨(R u88 Z1027 88),(R u109 (R u107 Z2421 107) 109),Z3829,(R (R Z7310 u16 16) u92 92)⟩,⟨Z1360,Z2668,(R (R Z5263 u29 29) u93 93),(R Z7531 u30 30)⟩⟩,⟨⟨(R u72 Z331 72),Z1856,(R u107 Z3042 107),(R (R Z5724 u29 29) u93 93)⟩,⟨(R Z746 u16 16),(R u107 Z2240 107),Z3460,Z6935⟩,⟨(R u23 Z1159 23),(R u113 Z2506 113),Z3875,(R (R Z7343 u16 16) u92 92)⟩,⟨Z1418,Z2749,Z5358,(R Z7702 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1569 u78 78) u93 93),Z2830,(R (R Z5407 u42 42) u106 106)⟩,⟨(R u14 Z471 14),Z2017,(R (R Z3180 u30 30) u64 64),(R (R Z5802 u42 42) u106 106)⟩,⟨(R u72 Z823 72),(R u45 Z2311 45),Z3619,(R (R (R Z7144 u30 30) u64 64) u128 128)⟩,⟨(R Z1278 u17 17),(R u113 Z2556 113),Z4997,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128)⟩⟩,⟨⟨Z139,(R (R Z1619 u87 87) u93 93),(R u113 Z2928 113),Z5593⟩,⟨(R u107 Z547 107),Z2076,Z3248,(R Z6764 u16 16)⟩,⟨(R (R Z984 u81 81) u87 87),(R u45 (R u14 Z2339 14) 45),Z3759,(R (R (R Z7264 u30 30) u64 64) u128 128)⟩,⟨Z1327,Z2647,(R (R Z5043 u42 42) u106 106),Z7440⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1755 u33 33) u42 42),(R Z2996 u106 106),(R (R Z5660 u29 29) u93 93)⟩,⟨(R Z616 u92 92),(R u43 Z2213 43),Z3357,(R Z6919 u16 16)⟩,⟨(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R Z2458 u16 16) u64 64),Z3843,(R Z7315 u16 16)⟩,⟨Z1383,Z2675,(R (R Z5292 u42 42) u106 106),(R (R Z7545 u64 64) u128 128)⟩⟩,⟨⟨(R u72 Z386 72),Z1885,(R Z3073 u64 64),(R (R (R (R Z5732 u29 29) u42 42) u93 93) u106 106)⟩,⟨Z753,(R u43 Z2248 43),Z3465,(R Z6962 u30 30)⟩,⟨(R u23 Z1163 23),(R u113 Z2512 113),Z3880,(R Z7349 u16 16)⟩,⟨Z1422,Z2771,(R (R Z5365 u29 29) u93 93),(R (R Z7738 u30 30) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1428,Z2786,(R (R Z5370 u29 29) u93 93)⟩,⟨(R u88 (R u72 Z395 72) 88),(R u45 Z1892 45),(R (R Z3101 u92 92) u128 128),(R (R (R (R Z5740 u29 29) u42 42) u93 93) u106 106)⟩,⟨Z775,(R u107 Z2273 107),Z3553,(R Z7037 u16 16)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R u49 Z2524 49),Z3885,(R (R Z7357 u16 16) u92 92)⟩⟩,⟨⟨(R u65 Z69 65),(R u23 Z1580 23),Z2852,(R (R Z5459 u29 29) u93 93)⟩,⟨(R (R Z508 u78 78) u106 106),Z2046,(R Z3205 u128 128),(R (R Z5838 u42 42) u106 106)⟩,⟨(R Z930 u81 81),(R u109 Z2323 109),Z3639,(R (R Z7178 u16 16) u92 92)⟩,⟨(R Z1304 u81 81),(R u113 Z2603 113),(R (R Z5005 u29 29) u93 93),(R Z7383 u16 16)⟩⟩,⟨⟨Z165,(R (R (R Z1646 u16 16) u24 24) u30 30),Z2968,(R (R Z5605 u29 29) u93 93)⟩,⟨(R u107 Z557 107),(R u72 Z2084 72),(R Z3262 u128 128),(R (R Z6770 u16 16) u30 30)⟩,⟨Z993,(R u45 (R u43 Z2383 43) 45),Z3764,(R Z7301 u16 16)⟩,⟨Z1350,Z2652,Z5054,(R Z7457 u30 30)⟩⟩,⟨⟨(R Z298 u78 78),(R u43 Z1789 43),(R u43 Z3009 43),Z5688⟩,⟨(R u109 Z659 109),(R u43 Z2225 43),Z3418,(R Z6925 u16 16)⟩,⟨Z1102,Z2483,Z3861,(R (R Z7322 u16 16) u92 92)⟩,⟨(R Z1409 u92 92),(R u113 Z2708 113),(R (R Z5316 u29 29) u93 93),(R Z7597 u30 30)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z7790 u30 30) u64 64) u128 128),Z35,Z35⟩,Z1432,(R u23 Z2797 23),Z5383⟩,⟨Z406,Z1943,Z3105,(R (R Z5744 u29 29) u93 93)⟩,⟨Z810,(R u107 Z2277 107),Z3581,(R Z7066 u16 16)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R u49 Z2530 49),Z4943,(R (R Z7362 u16 16) u30 30)⟩⟩,⟨⟨(R u1 Z89 1),(R u23 Z1590 23),Z2867,Z5478⟩,⟨(R u43 Z519 43),Z2052,(R Z3210 u128 128),(R (R Z5858 u42 42) u106 106)⟩,⟨(R Z934 u81 81),(R u109 Z2327 109),Z3683,(R Z7184 u16 16)⟩,⟨Z1309,(R u113 Z2614 113),(R (R Z5010 u29 29) u93 93),(R Z7390 u16 16)⟩⟩,⟨⟨Z182,(R (R (R Z1650 u16 16) u24 24) u64 64),Z2973,(R (R Z5638 u42 42) u106 106)⟩,⟨Z579,Z2089,Z3324,(R Z6777 u16 16)⟩,⟨(R u88 Z1016 88),(R u109 (R u107 Z2409 107) 109),Z3799,(R (R (R Z7306 u16 16) u64 64) u128 128)⟩,⟨(R Z1355 u92 92),Z2662,(R (R Z5247 u29 29) u93 93),(R (R Z7467 u64 64) u128 128)⟩⟩,⟨⟨(R u23 Z320 23),Z1849,(R u107 Z3031 107),(R (R (R (R Z5711 u29 29) u42 42) u93 93) u106 106)⟩,⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R u107 Z2232 107),Z3437,(R Z6929 u16 16)⟩,⟨(R u88 Z1132 88),(R u49 Z2490 49),Z3868,(R Z7328 u16 16)⟩,⟨Z1415,(R u113 Z2726 113),(R (R Z5352 u29 29) u93 93),(R (R Z7622 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1558,Z2818,Z5398⟩,⟨(R u65 Z446 65),Z1991,(R u109 Z3143 109),Z5792⟩,⟨(R u72 Z820 72),(R u45 Z2301 45),Z3616,(R Z7119 u30 30)⟩,⟨(R u88 (R Z1249 u87 87) 88),(R u113 Z2552 113),(R (R Z4985 u42 42) u106 106),(R (R Z7366 u16 16) u30 30)⟩⟩,⟨⟨(R u65 Z126 65),Z1605,(R u88 Z2876 88),(R (R Z5587 u29 29) u93 93)⟩,⟨(R u43 Z531 43),Z2061,(R Z3235 u64 64),(R Z6715 u16 16)⟩,⟨Z970,(R u45 Z2332 45),Z3719,(R Z7251 u92 92)⟩,⟨Z1321,Z2639,Z5035,(R Z7402 u30 30)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1674 u92 92) u128 128),Z2987,(R (R (R (R Z5657 u29 29) u42 42) u93 93) u106 106)⟩,⟨Z613,(R u72 Z2093 72),Z3337,(R Z6901 u16 16)⟩,⟨(R u88 Z1028 88),Z2435,Z3830,(R (R Z7311 u16 16) u30 30)⟩,⟨Z1361,Z2669,(R (R Z5265 u29 29) u93 93),(R Z7535 u30 30)⟩⟩,⟨⟨(R u72 Z335 72),Z1858,(R u107 Z3044 107),(R (R (R (R Z5726 u29 29) u42 42) u93 93) u106 106)⟩,⟨(R Z747 u16 16),(R u107 Z2241 107),Z3462,(R Z6937 u30 30)⟩,⟨(R u23 Z1160 23),(R u113 Z2507 113),Z3876,(R (R Z7344 u16 16) u30 30)⟩,⟨Z1419,Z2750,Z5359,(R (R (R Z7704 u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1572,(R Z2836 u87 87),(R (R Z5432 u29 29) u93 93)⟩,⟨(R Z483 u42 42),Z2020,(R (R Z3181 u30 30) u64 64),(R (R Z5803 u42 42) u106 106)⟩,⟨(R Z826 u78 78),(R u109 Z2314 109),Z3620,(R Z7173 u16 16)⟩,⟨(R (R Z1279 u17 17) u29 29),(R u113 Z2557 113),Z4999,(R Z7372 u16 16)⟩⟩,⟨⟨Z141,(R (R Z1620 u87 87) u93 93),(R u113 Z2934 113),Z5595⟩,⟨(R u107 Z548 107),Z2078,Z3252,(R Z6765 u16 16)⟩,⟨(R (R Z985 u81 81) u87 87),(R u109 Z2357 109),Z3760,(R Z7293 u16 16)⟩,⟨Z1338,Z2648,(R (R Z5044 u42 42) u106 106),(R (R Z7444 u30 30) u92 92)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1756 u33 33) u42 42),(R Z2997 u106 106),(R (R Z5661 u29 29) u93 93)⟩,⟨(R Z617 u92 92),(R u43 Z2214 43),Z3359,(R Z6921 u16 16)⟩,⟨(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R Z2459 u16 16) u64 64),Z3847,(R Z7316 u16 16)⟩,⟨Z1385,Z2676,(R (R Z5299 u42 42) u106 106),(R (R Z7556 u64 64) u128 128)⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z1886,(R Z3075 u64 64),(R (R Z5733 u29 29) u93 93)⟩,⟨Z758,(R u43 Z2249 43),Z3467,Z6988⟩,⟨(R u23 Z1164 23),(R u113 Z2515 113),Z3881,(R (R (R Z7352 u16 16) u64 64) u128 128)⟩,⟨Z1423,Z2774,(R (R Z5366 u29 29) u93 93),(R (R Z7739 u30 30) u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13822 ok13822)
