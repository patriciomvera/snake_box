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
private def s33156 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 134151156957294) (lf 57349)) (node (lf 10671579275) (lf 1144026468625399884) (lf 10671579275) (lf 10671579275)) (node (lf 11585104751532957909018) (lf 15033172008) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1728667) (lf 1044957721847988286) (lf 1728667) (lf 1728667))) (node (node (lf 22541666230281) (lf 3195205) (lf 801734197529428010) (lf 22541666230281)) (node (lf 88859811120685952419553314) (lf 918813493921579024) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 113261777895476) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 8560090965708674318344) (lf 6778560549) (lf 6778560549))) (node (node (lf 43432789811215) (lf 3482023) (lf 1099005860212752488) (lf 43432789811215)) (node (lf 130304007577765) (lf 86865042718748) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162629) (lf 14227767360) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438094895) (lf 765699907113009166) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7748434236364146507923) (lf 116561319460892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318524526737) (lf 9371729702649489375262) (lf 97318524526737) (lf 97318524526737)) (node (lf 729171) (lf 122608164175892) (lf 729171) (lf 729171)) (node (lf 8523833451) (lf 1044916484390387732) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1335431) (lf 3162407) (lf 792723699739787300) (lf 1335431)) (node (lf 86441664369572064459407374) (lf 16644333688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150620029098) (lf 109962706092076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 720657313366704136) (lf 794719) (lf 794719))) (node (node (lf 900799099506311300) (lf 3408207) (lf 801737496064311344) (lf 900799099506311300)) (node (lf 57727649128485) (lf 9371873810140984098832) (lf 57727649128485) (lf 57727649128485)) (node (lf 7822338331541218279556) (lf 123151745286198) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 1044909887723470856) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911367) (lf 3539327) (lf 96217938911367) (lf 96217938911367)) (node (lf 34637904994347) (lf 95661806960668) (lf 34637904994347) (lf 34637904994347)) (node (lf 1062962225558880396) (lf 116561923440716) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662515) (lf 855787292823371790) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190661) (lf 123158389325864) (lf 99516071190661) (lf 99516071190661)) (node (lf 837768498751226002) (lf 954849988058808350) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1728663) (lf 14161281104) (lf 1728663) (lf 1728663)) (node (lf 140204243140798) (lf 103365234393126) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 2483200005) (lf 3457327) (lf 9003056033251550101540) (lf 2483200005)) (node (lf 123156108083344) (lf 1008885487810871312) (lf 123156108083344) (lf 123156108083344)) (node (lf 35738356211759) (lf 837765192497971246) (lf 35738356211759) (lf 35738356211759)) (node (lf 843877) (lf 103364831543304) (lf 843877) (lf 843877))) (node (node (lf 1155085) (lf 3539287) (lf 1098975073886928944) (lf 1155085)) (node (lf 129205167038635) (lf 954846689523728408) (lf 129205167038635) (lf 129205167038635)) (node (lf 1646665) (lf 12482773050) (lf 1646665) (lf 1646665)) (node (lf 16712016101) (lf 882793497290637324) (lf 16712016101) (lf 16712016101))) (node (node (lf 44533509398543) (lf 13087408144) (lf 44533509398543) (lf 44533509398543)) (node (lf 61026049777679) (lf 123151745286172) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523156041) (lf 136354475212896) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905641205973) (lf 87970862989332) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10671562903) (lf 107214866432054) (lf 10671562903) (lf 10671562903)) (node (lf 12685058213) (lf 9372062969021915398174) (lf 12685058213) (lf 12685058213)) (node (lf 8120901705) (lf 116009483485220) (lf 8120901705) (lf 8120901705)) (node (lf 3350935) (lf 93469226680362) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 1062952877293404198) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 9150359758868735950864) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96114251527134608856825886) (lf 9371900848231422787630) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1990891) (lf 846767998537875464) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743115) (lf 3309923) (lf 107764756643908) (lf 95117487743115)) (node (lf 59926672416805) (lf 1116976278525181976) (lf 59926672416805) (lf 59926672416805)) (node (lf 972888033719779464) (lf 1008916274136809536) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1941613) (lf 8560081960708442816524) (lf 1941613) (lf 1941613))) (node (node (lf 88520417976457) (lf 13087473688) (lf 88520417976457) (lf 88520417976457)) (node (lf 855780697969082510) (lf 14227767324) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 1728707) (lf 1044951121154342920) (lf 1728707) (lf 1728707)) (node (lf 16712130791) (lf 9002758786880050085908) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520954912905) (lf 524323) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437512784544503578646) (lf 123151745286184) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1007699) (lf 1098994318964588586) (lf 1007699) (lf 1007699)) (node (lf 3440913) (lf 12617777262) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 90119) (lf 3359007) (lf 846768000416923684) (lf 90119)) (node (lf 837756402512576650) (lf 14227767331) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105016045559979) (lf 17046683688) (lf 105016045559979) (lf 105016045559979)) (node (lf 9224371956932425629850) (lf 1099005866588143720) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 79790579942186610048679940) (lf 3342661) (lf 882808892466692138) (lf 79790579942186610048679940)) (node (lf 127005338427527) (lf 9664200720) (lf 127005338427527) (lf 127005338427527)) (node (lf 46734412161093) (lf 136351522422836) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 103363220471816) (lf 15638241445) (lf 15638241445))) (node (node (lf 81605370723237347941498886) (lf 3309941) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915460010125) (lf 1116979577059786780) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947140) (lf 16643981376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503584176538181550126) (lf 882793497424855054) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 29139004497941) (lf 1597468) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318457409680) (lf 86865714003998) (lf 97318457409680) (lf 97318457409680)) (node (lf 680007) (lf 90170691674148) (lf 680007) (lf 680007)) (node (lf 17114816747) (lf 801730904363253796) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1597579) (lf 3309863) (lf 8560090981101837107236) (lf 1597579)) (node (lf 8191210140627843104918) (lf 684626310076760080) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9224227823600260169882) (lf 8265096202707324796972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 6567707497755597504520) (lf 1843423) (lf 1843423))) (node (node (lf 1138699) (lf 3211601) (lf 882808892869345328) (lf 1138699)) (node (lf 10920940892388331929636) (lf 9372062961325334003728) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1630279) (lf 13690830902) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 639588118269378572) (lf 15503777959) (lf 15503777959))) (node (node (lf 6420178585566483398790) (lf 89619861569552) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 12080021532) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 116562057658446) (lf 1695823) (lf 1695823)) (node (lf 9224480056519836713138) (lf 1062952875682791438) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810731505810817156) (lf 1008913530458210348) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1089973376418857106) (lf 1144001175226941470) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2023623) (lf 129757338665068) (lf 2023623) (lf 2023623)) (node (lf 8120967233) (lf 1044926383753330726) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 10000343173) (lf 3260721) (lf 7010555472807673069606) (lf 10000343173)) (node (lf 417827) (lf 6862900443329807499280) (lf 417827) (lf 417827)) (node (lf 69823350956079) (lf 927837185984954414) (lf 69823350956079) (lf 69823350956079)) (node (lf 942183) (lf 87970057928712) (lf 942183) (lf 942183))) (node (node (lf 42332338626565) (lf 3539291) (lf 1062952878098710578) (lf 42332338626565)) (node (lf 8633913991695816810658) (lf 94568200896536) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 57729259970569) (lf 112162668904506) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425608) (lf 6567779557548658819084) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 44533509398537) (lf 89620398653464) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015240155307) (lf 918844280247222300) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523123217) (lf 630578720192692232) (lf 44535523123217) (lf 44535523123217)) (node (lf 1117027414004498644) (lf 6125057704176870785044) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 711652314142883974) (lf 123156241842230) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16443154597) (lf 11677319208) (lf 16443154597) (lf 16443154597)) (node (lf 14564368585) (lf 1004407181648838694) (lf 14564368585) (lf 14564368585)) (node (lf 3293449) (lf 882802294725836848) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3440955) (lf 8560172046994641551398) (lf 10134560903)) (node (lf 125906229436549) (lf 783705504295010320) (lf 125906229436549) (lf 125906229436549)) (node (lf 140200551768223) (lf 136351119769646) (lf 140200551768223) (lf 140200551768223)) (node (lf 1990819) (lf 6494019600652427411464) (lf 1990819) (lf 1990819))) (node (node (lf 112711552868493) (lf 3309929) (lf 127555966140496) (lf 112711552868493)) (node (lf 97318390292645) (lf 109961363914776) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044953874296242312) (lf 927853678659469376) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1639370194860736556) (lf 8707664920497642422284) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 6493974569610265067656) (lf 10939072540) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 35737416622125) (lf 17046683676) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135043605) (lf 950349690724188172) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 846773496901402644) (lf 2039929) (lf 2039929))) (node (node (lf 14563877013) (lf 918844288233209928) (lf 14563877013) (lf 14563877013)) (node (lf 1474712) (lf 927851479636181032) (lf 1474712) (lf 1474712)) (node (lf 1007643) (lf 1044957720908464176) (lf 1007643) (lf 1007643)) (node (lf 3178773) (lf 1098982773421408318) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 9002758795676143108132) (lf 77978150488493595035746308)) (node (lf 1279072873654468620) (lf 1144030864524427348) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 103916399648923) (lf 98967589650476) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321693) (lf 846753704886501384) (lf 6510321693) (lf 6510321693))) (node (node (lf 79791760605869320014209028) (lf 3424585) (lf 103365502418986) (lf 79791760605869320014209028)) (node (lf 126455045701766) (lf 109960827043856) (lf 126455045701766) (lf 126455045701766)) (node (lf 97926681115943859833552900) (lf 1008908577555300406) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 1098981672299167752) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365063) (lf 3449251) (lf 87420906365063) (lf 87420906365063)) (node (lf 6936768500368374268044) (lf 109955994943516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 116561655005256) (lf 112713566560397) (lf 112713566560397)) (node (lf 15839592624) (lf 846766899428884494) (lf 15839592624) (lf 15839592624))) (node (node (lf 46731190509573) (lf 900827138461597726) (lf 46731190509573) (lf 46731190509573)) (node (lf 92484965266054652776169490) (lf 1144001175226859550) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 103367511432038938879508502) (lf 122606956314666) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1144052310303654074) (lf 90170691551268) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 1089541) (lf 3162411) (lf 103365099520036) (lf 1089541)) (node (lf 88521357598865) (lf 711647907975233552) (lf 88521357598865) (lf 88521357598865)) (node (lf 12685099180) (lf 9371954890327439704108) (lf 12685099180) (lf 12685099180)) (node (lf 1843297) (lf 666607517010395144) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 3424597) (lf 103365905072176) (lf 9597722763)) (node (lf 90067113590792198824411146) (lf 900803493189877784) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6912794631) (lf 14227767350) (lf 6912794631) (lf 6912794631)) (node (lf 13282196222757368004680) (lf 7231790286609372577804) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7600842271574581174406) (lf 89619861667856) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 61026184060943) (lf 139646432886812) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929465358) (lf 136353267253326) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528306045013) (lf 738678309751390228) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 954862087049461892) (lf 878304193596047406) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64324987412501) (lf 113260301500446) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 1004393987374891044) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 792727003643379754) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3227955) (lf 846774597621006374) (lf 11074117765)) (node (lf 1466531) (lf 774698303698042896) (lf 1466531) (lf 1466531)) (node (lf 69823216705591) (lf 11677466670) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892581) (lf 6567779555349635563528) (lf 1892581) (lf 1892581))) (node (node (lf 42333143932933) (lf 3440993) (lf 1044932977467654194) (lf 42333143932933)) (node (lf 1417261) (lf 83567179120664) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 9371900854828492554298) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449960523) (lf 8560027917512914272268) (lf 7449960523) (lf 7449960523))) (node (node (lf 10035389090457605750792) (lf 89620398735384) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105015240155279) (lf 13422362652) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750395921) (lf 1004392885984198664) (lf 53331750395921) (lf 53331750395921)) (node (lf 1117027413064843444) (lf 738671708118220820) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 1261056275853262868) (lf 139648916504630) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 134702322458773) (lf 4295409704) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711950553) (lf 116011094589482) (lf 16711950553) (lf 16711950553)) (node (lf 3293453) (lf 103366039699506) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 1098969576328790054) (lf 11208351879)) (node (lf 1026919682161262724) (lf 98965710602256) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1144019321196232862) (lf 918833285130879028) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7852597349) (lf 765686710825992200) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046280383705464964) (lf 3244397) (lf 1062977068025610344) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 116558433779736) (lf 103915460059301) (lf 103915460059301)) (node (lf 7181295691) (lf 1144026463994478656) (lf 7181295691) (lf 7181295691)) (node (lf 130307900154029) (lf 1044938477039058956) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 792721505079378056) (lf 107214866432028) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 35737416605737) (lf 10603528222) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704738771093) (lf 1004407179904008204) (lf 134704738771093) (lf 134704738771093)) (node (lf 13872496543863466164312) (lf 9002803822876323872788) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14563877001) (lf 13423108168) (lf 14563877001) (lf 14563877001)) (node (lf 2031768) (lf 1008918473160097832) (lf 2031768) (lf 2031768)) (node (lf 1810635) (lf 122608298721342) (lf 1810635) (lf 1810635)) (node (lf 3375385) (lf 1098986071956291652) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 8560054952304818077732) (lf 1335429)) (node (lf 10551960965571011592206) (lf 15033172035) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105015911276715) (lf 102266124582956) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305045) (lf 6493893499862860808200) (lf 15101305045) (lf 15101305045))) (node (node (lf 110511187370117) (lf 3391821) (lf 1044928579018293290) (lf 110511187370117)) (node (lf 26940786663433) (lf 112159850332176) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111478853765) (lf 109955995140150) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 1044909887320621064) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124972175) (lf 3416479) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709974640019669132) (lf 1008900880973791260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 136352864600136) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990771) (lf 747675610851360782) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840616371656237060) (lf 10940039198) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 92487031319406406267060242) (lf 9371783745845017919518) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 2023641) (lf 122607493185586) (lf 2023641) (lf 2023641)) (node (lf 140204578889919) (lf 1098968479770247204) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 4630585349) (lf 3309867) (lf 1098981674178215972) (lf 4630585349)) (node (lf 88521290481808) (lf 79169132396560) (lf 88521290481808) (lf 88521290481808)) (node (lf 35738356244535) (lf 837765192095285294) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013431976714764448) (lf 747685508200841224) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 11476787339) (lf 3359063) (lf 9002866888664269963312) (lf 11476787339)) (node (lf 90068884532267569981440010) (lf 711652308303462424) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490512007) (lf 1144037459110920246) (lf 13490512007) (lf 13490512007)) (node (lf 13282196222757233557544) (lf 765699906978791436) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 26939175854093) (lf 918841536031588368) (lf 26939175854093) (lf 26939175854093)) (node (lf 34637770743823) (lf 109955995140124) (lf 34637770743823) (lf 34637770743823)) (node (lf 999912930287337614) (lf 123159530176596) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724904574675183108148) (lf 801728704534691860) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3691192343) (lf 1116999922052169780) (lf 3691192343) (lf 3691192343)) (node (lf 12148170917) (lf 9150593953745941037086) (lf 12148170917) (lf 12148170917)) (node (lf 5973385241) (lf 122608164306980) (lf 5973385241) (lf 5973385241)) (node (lf 3285391) (lf 882798996190953514) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 855787294433984550) (lf 13221798021)) (node (lf 88253503491431971867082756) (lf 927820693310341136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 34638307647519) (lf 112161863598126) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876131) (lf 8560027915313891016712) (lf 1876131) (lf 1876131))) (node (node (lf 81000834017446539126980612) (lf 3539297) (lf 1044939579771912254) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 900803493190172696) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502109321) (lf 139650460008506) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726059) (lf 846770197829599244) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316511015053) (lf 954870333587488792) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015105872015) (lf 1144026463994478620) (lf 105015105872015) (lf 105015105872015)) (node (lf 696403) (lf 122608164077576) (lf 696403) (lf 696403)) (node (lf 7986896951) (lf 846767999343181844) (lf 7986896951) (lf 7986896951))) (node (node (lf 10268893333) (lf 12483584058) (lf 10268893333) (lf 10268893333)) (node (lf 30239992635415) (lf 109955995140136) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711884953) (lf 1044951123436044330) (lf 16711884953) (lf 16711884953)) (node (lf 3293455) (lf 107764757299268) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3506497) (lf 792726998274670634) (lf 1122313)) (node (lf 30239321546759) (lf 837748699823554576) (lf 30239321546759) (lf 30239321546759)) (node (lf 175926223028272) (lf 7822320306140008218676) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693637) (lf 8560081958509419560968) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3211631) (lf 882809985938522174) (lf 1171471)) (node (lf 130304812884139) (lf 9372062965723380514840) (lf 130304812884139) (lf 130304812884139)) (node (lf 15772278987) (lf 13825065024) (lf 15772278987) (lf 15772278987)) (node (lf 130307497500845) (lf 9003056020057410568204) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10403094675) (lf 109964249595932) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681343016) (lf 6862972508620426952734) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8117540287063797563540) (lf 122605076856846) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712114393) (lf 103364025778196) (lf 16712114393) (lf 16712114393))) (node (node (lf 1946378251) (lf 954875282128011340) (lf 1946378251) (lf 1946378251)) (node (lf 32439015923739) (lf 1008922871206674472) (lf 32439015923739) (lf 32439015923739)) (node (lf 2056415) (lf 129756533588076) (lf 2056415) (lf 2056415)) (node (lf 3490073) (lf 134151156957264) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 90117) (lf 3473693) (lf 6272640672762163413028) (lf 90117)) (node (lf 12550660251) (lf 13826023502) (lf 12550660251) (lf 12550660251)) (node (lf 11585104751532957843482) (lf 1144037459110920232) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056395) (lf 1062972120357503038) (lf 2056395) (lf 2056395))) (node (node (lf 40133852274697) (lf 3227973) (lf 8560090984400371990570) (lf 40133852274697)) (node (lf 88859811084653856798556166) (lf 927820693310537744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 116560312827956) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 9002812823478508863496) (lf 15906709733) (lf 15906709733))) (node (node (lf 43433863553039) (lf 3178869) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915728511117) (lf 86865713807388) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 1144030862041055296) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584176538450182190) (lf 801728704132038670) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1220629) (lf 286748) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 810734798640676894) (lf 11879702701) (lf 11879702701)) (node (lf 729159) (lf 1004407180440879124) (lf 729159) (lf 729159)) (node (lf 8523833403) (lf 747687708834709540) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1597575) (lf 3211559) (lf 8560081973902582349860) (lf 1597575)) (node (lf 105014166282391) (lf 16644595832) (lf 105014166282391) (lf 105014166282391)) (node (lf 9224227824150620029082) (lf 112161729380396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 6051198663690790535176) (lf 778319) (lf 778319))) (node (node (lf 900803497552822404) (lf 3440975) (lf 8560090987698906873904) (lf 900803497552822404)) (node (lf 57727112224777) (lf 116557896908816) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 524342) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 9003056017858387312648) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955783) (lf 3244417) (lf 113810124955783) (lf 113810124955783)) (node (lf 26941189349391) (lf 1116988373152940060) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062970472097464460) (lf 123158993305676) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16846348531) (lf 882808890587643918) (lf 16846348531) (lf 16846348531))) (node (node (lf 117108257235077) (lf 1335336) (lf 117108257235077) (lf 117108257235077)) (node (lf 1089973376486105250) (lf 1008893184392560670) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1827015) (lf 14966587472) (lf 1827015) (lf 1827015)) (node (lf 8523817057) (lf 855775199403425830) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 4630683653) (lf 3178801) (lf 846770199574429734) (lf 4630683653)) (node (lf 303139) (lf 1116971880478375952) (lf 303139) (lf 303139)) (node (lf 35738356211743) (lf 9150422825756193669166) (lf 35738356211743) (lf 35738356211743)) (node (lf 876645) (lf 87970057682952) (lf 876645) (lf 876645))) (node (node (lf 15944059559947) (lf 3359067) (lf 9003056039848619868208) (lf 15944059559947)) (node (lf 102816082649227) (lf 1008889885857480728) (lf 102816082649227) (lf 102816082649227)) (node (lf 48933703852101) (lf 1144016568389730362) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241481) (lf 87970326118412) (lf 15638241481) (lf 15638241481))) (node (node (lf 26939175837705) (lf 89620398440472) (lf 26939175837705) (lf 26939175837705)) (node (lf 91277957943850287122169870) (lf 136347495432220) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412365) (lf 9372063005305799114848) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905641205941) (lf 1062937482922655764) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10268893319) (lf 109964249595958) (lf 10268893319) (lf 10268893319)) (node (lf 12685058197) (lf 139648580960286) (lf 12685058197) (lf 12685058197)) (node (lf 5973286937) (lf 950352991003951142) (lf 5973286937) (lf 5973286937)) (node (lf 3547567) (lf 1098971778305130538) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3506487) (lf 103365233983526) (lf 2617368583)) (node (lf 99517413499013) (lf 94567664025616) (lf 99517413499013) (lf 99517413499013)) (node (lf 105015911243935) (lf 9150593962542034059310) (lf 105015911243935) (lf 105015911243935)) (node (lf 1925315) (lf 747672310303211528) (lf 1925315) (lf 1925315))) (node (node (lf 112709673787531) (lf 3342691) (lf 1044942878306795588) (lf 112709673787531)) (node (lf 59926672416781) (lf 10201071640) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044945627757707400) (lf 1117002666804314176) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1639370194860933196) (lf 846774595876175884) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 97316510998665) (lf 1144021517937393688) (lf 97316510998665) (lf 97316510998665)) (node (lf 855780697969049742) (lf 1144030862041055260) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1990867) (lf 1044957718224109576) (lf 1990867) (lf 1990867)) (node (lf 17114783987) (lf 846770198366470164) (lf 17114783987) (lf 17114783987))) (node (node (lf 10805780629) (lf 1335360) (lf 10805780629) (lf 10805780629)) (node (lf 11437512780695877238806) (lf 136347495432232) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 679963) (lf 122608164405296) (lf 679963) (lf 679963)) (node (lf 3457297) (lf 134153036365940) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 155655) (lf 3408159) (lf 747687703466000420) (lf 155655)) (node (lf 1279038238836817932) (lf 14228414548) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105016045559963) (lf 95669054717996) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810525) (lf 1099005867393450088) (lf 1810525) (lf 1810525))) (node (node (lf 79791760605864921497911300) (lf 3342663) (lf 103365502173226) (lf 79791760605864921497911300)) (node (lf 95668720124038) (lf 1143993478645547024) (lf 95668720124038) (lf 95668720124038)) (node (lf 46734412128261) (lf 139650057355316) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 1044938476770623496) (lf 16443613413) (lf 16443613413))) (node (node (lf 87420906365067) (lf 3342709) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304812884133) (lf 10603446300) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344237589254090412032012) (lf 17046683712) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906709681) (lf 1062937482520002574) (lf 15906709681) (lf 15906709681))) (node (node (lf 46731190542357) (lf 89620801306654) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 954849988058726430) (lf 1466419) (lf 1466419)) (node (lf 974931) (lf 122606553661476) (lf 974931) (lf 974931)) (node (lf 17114816699) (lf 103365100175396) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1335443) (lf 3326247) (lf 8707664933691781955620) (lf 1335443)) (node (lf 8191210140627843104910) (lf 684626312492679184) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103916399665325) (lf 116559775957036) (lf 103916399665325) (lf 103916399665325)) (node (lf 1827023) (lf 846758102933078024) (lf 1827023) (lf 1827023))) (node (node (lf 1006739467) (lf 3244369) (lf 103365904826416) (lf 1006739467)) (node (lf 10920940892388331929608) (lf 139647641436176) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5302198343) (lf 954876376337989686) (lf 5302198343) (lf 5302198343)) (node (lf 1108013067185733798) (lf 720657313635139596) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 7600770206283894702214) (lf 79169333723152) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61026184060967) (lf 102258474139676) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028331806735) (lf 9371900865823608832078) (lf 61028331806735) (lf 61028331806735)) (node (lf 2007157) (lf 103363623370766) (lf 2007157) (lf 2007157))) (node (node (lf 954846693886673028) (lf 11544059948) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1482805) (lf 7822320294045380313118) (lf 1482805) (lf 1482805)) (node (lf 1630359) (lf 14966587502) (lf 1630359) (lf 1630359)) (node (lf 211114689232960) (lf 1062940782262845478) (lf 211114689232960) (lf 211114689232960)))) (node (node (node (lf 11074084997) (lf 3309873) (lf 792724799251415078) (lf 11074084997)) (node (lf 1351843) (lf 711647910256951312) (lf 1351843) (lf 1351843)) (node (lf 69823350956063) (lf 954858784151830574) (lf 69823350956063) (lf 69823350956063)) (node (lf 942187) (lf 1098966279136378888) (lf 942187) (lf 942187))) (node (node (lf 24740957921293) (lf 3318163) (lf 103366039289906) (lf 24740957921293)) (node (lf 8633859947400709554314) (lf 95667712540696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 7822347331036307374138) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 846766899294666764) (lf 1925227) (lf 1925227))) (node (node (lf 10035244958226898321416) (lf 107212584697880) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 97318524510351) (lf 927851479636181020) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412305) (lf 116009215262728) (lf 53331750412305) (lf 53331750412305)) (node (lf 1117027414004498612) (lf 6493992585651732906004) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1253401) (lf 123158389325878) (lf 1253401) (lf 1253401)) (node (lf 16443154581) (lf 918833285130780712) (lf 16443154581) (lf 16443154581)) (node (lf 16711885013) (lf 1044957720237375526) (lf 16711885013) (lf 16711885013)) (node (lf 3326217) (lf 96767761317936) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 882796793812254758) (lf 11208302727)) (node (lf 810742502000967812) (lf 7600842263873569800208) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 105015844126878) (lf 139649654702126) (lf 105015844126878) (lf 105015844126878)) (node (lf 8929278100447367282850) (lf 846770197561163784) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552835717) (lf 3342697) (lf 129754989428816) (lf 112711552835717)) (node (lf 103915728511147) (lf 7822338305145354944536) (lf 103915728511147) (lf 103915728511147)) (node (lf 1663051) (lf 1008918473160097856) (lf 1663051) (lf 1663051)) (node (lf 1639370194458083372) (lf 855787292689154060) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 720655664502898824) (lf 10939187228) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737416622121) (lf 86865713889310) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400632900) (lf 950352989259120652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147509) (lf 7010555462912068419604) (lf 8121147509) (lf 8121147509))) (node (node (lf 10805780617) (lf 927851487487967304) (lf 10805780617) (lf 10805780617)) (node (lf 2031796) (lf 954873077803057192) (lf 2031796) (lf 2031796)) (node (lf 104576584825608356753915930) (lf 1004407182454145074) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3227925) (lf 107762877595716) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 6567806592340562624548) (lf 1106053)) (node (lf 10478164980977407000588) (lf 1144030866671910996) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138001394393267) (lf 1008900880973873196) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241820749) (lf 7231754255613330292744) (lf 6241820749) (lf 6241820749))) (node (node (lf 84122371432583) (lf 3457353) (lf 1098981674580869162) (lf 84122371432583)) (node (lf 26940786663461) (lf 9371846788543219826704) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747322053) (lf 1116994970222805046) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 855758701360300040) (lf 16443547813) (lf 16443547813))) (node (node (lf 96216999387271) (lf 3473785) (lf 96216999387271) (lf 96216999387271)) (node (lf 8707709976289488486564) (lf 123151745089564) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871693) (lf 9371900862525073948744) (lf 130305886871693) (lf 130305886871693)) (node (lf 1933488) (lf 846767998940528654) (lf 1933488) (lf 1933488))) (node (node (lf 46732801187861) (lf 918841536971112478) (lf 46732801187861) (lf 46732801187861)) (node (lf 92487031319406406334308386) (lf 837756396404949022) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1777875) (lf 116010289201200) (lf 1777875) (lf 1777875)) (node (lf 2089087) (lf 1044925284241702948) (lf 2089087) (lf 2089087)))) (node (node (node (lf 872488965) (lf 3195179) (lf 1044938478649671716) (lf 872488965)) (node (lf 123705863954585) (lf 79167521783824) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916332548268) (lf 136350985551916) (lf 103916332548268) (lf 103916332548268)) (node (lf 12986944728738600517712) (lf 8707529810309797806088) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10403029131) (lf 3473749) (lf 1098981674983522352) (lf 10403029131)) (node (lf 90068884532267570048622626) (lf 918817891967795224) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 98531217785703672605851654) (lf 1144030862041055286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004648) (lf 666609716033650700) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 7600842271574514024582) (lf 107212047826960) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34637770743847) (lf 102258876825628) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929432590) (lf 9372062995410194464846) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528305913909) (lf 747685509006147604) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 954862087250813060) (lf 95668450885678) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64324987297813) (lf 8265096195010743402526) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288981) (lf 950352990869733412) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 801734202898137130) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3277107) (lf 801731998506172454) (lf 13221601413)) (node (lf 1351717) (lf 79168461406224) (lf 1351717) (lf 1351717)) (node (lf 34638576082975) (lf 1144009971319963694) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925349) (lf 846766899026231304) (lf 1925349) (lf 1925349))) (node (node (lf 42334217805837) (lf 3473761) (lf 9003056040948131495986) (lf 42334217805837)) (node (lf 26941055131685) (lf 1008889885857595416) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 123157785346106) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960491) (lf 846767998806310924) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035389090457605734408) (lf 83567380529176) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105015105904807) (lf 954875276826345500) (lf 105015105904807) (lf 105015105904807)) (node (lf 53331750363153) (lf 1004393985495842824) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 8560027921910960783380) (lf 2023543) (lf 2023543))) (node (node (lf 1261056275853262856) (lf 139651063988278) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 9002857884217955877012) (lf 109955995058216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272217) (lf 1004407181917274154) (lf 15101272217) (lf 15101272217)) (node (lf 3326221) (lf 1062947379332612146) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 1044926380397887526) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 79169132609552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139650795946142) (lf 927840484519837748) (lf 139650795946142) (lf 139650795946142)) (node (lf 7047258181) (lf 846773496096096264) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891648401546) (lf 3309933) (lf 127555966189672) (lf 918828891648401546)) (node (lf 95119232770189) (lf 9371900836136794882072) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214411) (lf 954876376337989696) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 1062952875548573708) (lf 15906676941) (lf 15906676941))) (node (node (lf 792721505079361672) (lf 10939269148) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 26941055115281) (lf 94568603549726) (lf 26941055115281) (lf 26941055115281)) (node (lf 121510330671253) (lf 950352989393338382) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130805) (lf 846774596413046804) (lf 16712130805) (lf 16712130805))) (node (node (lf 7969714099905612644488) (lf 13423370312) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16644472984) (lf 13690830888) (lf 16644472984) (lf 16644472984)) (node (lf 2056413) (lf 122608701374532) (lf 2056413) (lf 2056413)) (node (lf 3408153) (lf 127554087092304) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597573) (lf 3260709) (lf 6567833613938326896676) (lf 1597573)) (node (lf 10551960982613777399830) (lf 15033983072) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911211163) (lf 11543248940) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 846754804398145544) (lf 15101305037) (lf 15101305037))) (node (node (lf 110511187435657) (lf 3440973) (lf 9003056036550084984874) (lf 110511187435657)) (node (lf 57727649128487) (lf 9371864802941729341456) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377247941) (lf 112155286831158) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 1062924286098538504) (lf 7047274535) (lf 7047274535))) (node (node (lf 113811198713999) (lf 3359103) (lf 113811198713999) (lf 113811198713999)) (node (lf 8707709976289488437388) (lf 11543085084) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629901) (lf 9372062992111659581512) (lf 130306960629901) (lf 130306960629901)) (node (lf 7852679219) (lf 846770197963816974) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516071190675) (lf 13087522846) (lf 99516071190675) (lf 99516071190675)) (node (lf 102816485367955) (lf 900806791725056030) (lf 102816485367955) (lf 102816485367955)) (node (lf 1777815) (lf 14966816928) (lf 1777815) (lf 1777815)) (node (lf 140204511772894) (lf 765703206855852070) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 1409392645) (lf 3326251) (lf 855774094523088932) (lf 1409392645)) (node (lf 123156108132504) (lf 900799095143366672) (lf 123156108132504) (lf 123156108132504)) (node (lf 35738356244527) (lf 1116988373153005614) (lf 35738356244527) (lf 35738356244527)) (node (lf 1013431976714764448) (lf 765699906710355976) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 11476885643) (lf 3408215) (lf 8560172052492199690288) (lf 11476885643)) (node (lf 102816082665643) (lf 8264852997332330070040) (lf 102816082665643) (lf 102816082665643)) (node (lf 15503843527) (lf 16643981366) (lf 15503843527) (lf 15503843527)) (node (lf 16712016103) (lf 801728703997820940) (lf 16712016103) (lf 16712016103))) (node (node (lf 44531361898509) (lf 1008895936393117712) (lf 44531361898509) (lf 44531361898509)) (node (lf 61027123585067) (lf 112155286831132) (lf 61027123585067) (lf 61027123585067)) (node (lf 122059683872910) (lf 9371954912317672259668) (lf 122059683872910) (lf 122059683872910)) (node (lf 13724918087123332661300) (lf 103364831641620) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 3691241495) (lf 12080930868) (lf 3691241495) (lf 3691241495)) (node (lf 12148170901) (lf 123155906297886) (lf 12148170901) (lf 12148170901)) (node (lf 6510288969) (lf 1004407181514620964) (lf 6510288969) (lf 6510288969)) (node (lf 3293443) (lf 93469226434602) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7231862348606289805445) (lf 3506485) (lf 882808892198256678) (lf 7231862348606289805445)) (node (lf 88255274414894044227608610) (lf 954842291477217296) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 69823216672815) (lf 113261375242286) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925351) (lf 738665113061720072) (lf 1925351) (lf 1925351))) (node (node (lf 81000834017453136398098442) (lf 3162467) (lf 1062953978281427006) (lf 81000834017453136398098442)) (node (lf 59926403964965) (lf 918817891968090136) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 918844280247222336) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 8560054939110678544396) (lf 16846250155) (lf 16846250155))) (node (node (lf 88520417992841) (lf 1008895936929988632) (lf 88520417992841) (lf 88520417992841)) (node (lf 7010555477762724118670) (lf 13825064988) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 942163) (lf 1004407179635572744) (lf 942163) (lf 942163)) (node (lf 8523800631) (lf 7231871355800711905300) (lf 8523800631) (lf 8523800631))) (node (node (lf 88520954929289) (lf 13087752250) (lf 88520954929289) (lf 88520954929289)) (node (lf 65424633258023) (lf 112155286831144) (lf 65424633258023) (lf 65424633258023)) (node (lf 1007709) (lf 1062965521945559082) (lf 1007709) (lf 1007709)) (node (lf 3326223) (lf 12617777232) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13745036271623) (lf 3522881) (lf 8560081977201117233194) (lf 13745036271623)) (node (lf 30239724199943) (lf 102264245534736) (lf 30239724199943) (lf 30239724199943)) (node (lf 565315) (lf 109963242962996) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 792708308590264328) (lf 7315693605) (lf 7315693605))) (node (node (lf 43431850270731) (lf 3244399) (lf 1098982770468323390) (lf 43431850270731)) (node (lf 130303739125901) (lf 139648178307096) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893197963) (lf 1144027563506122816) (lf 13893197963) (lf 13893197963)) (node (lf 1067481769849749676) (lf 720657313769357326) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013707411) (lf 112163272884252) (lf 12013707411) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 783713200876404766) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003002018649834406036) (lf 122606285127700) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712016089) (lf 1062952876085444628) (lf 16712016089) (lf 16712016089))) (node (node (lf 3959660571) (lf 954875284275494988) (lf 3959660571) (lf 3959660571)) (node (lf 67623924949035) (lf 14227767336) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826971) (lf 129757338894444) (lf 1826971) (lf 1826971)) (node (lf 3522841) (lf 1062977066146562152) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 6494001601647080685604) (lf 155653)) (node (lf 12550627475) (lf 1008922877850550356) (lf 12550627475) (lf 12550627475)) (node (lf 11585104749883086422042) (lf 16643981352) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1663131) (lf 122608298082366) (lf 1663131) (lf 1663131))) (node (node (lf 40134926016521) (lf 3260741) (lf 8707664936990316838954) (lf 40134926016521)) (node (lf 88859811120682653817520134) (lf 1008885487811166224) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 9371900851529957670964) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 855787292420718600) (lf 16443580645) (lf 16443580645))) (node (node (lf 43433863667727) (lf 3228021) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304812916909) (lf 900806791724777500) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928820162573) (lf 15033172032) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503516619794991923246) (lf 103364831592462) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46730922074131) (lf 1335324) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702673) (lf 98966650126366) (lf 11879702673) (lf 11879702673)) (node (lf 974937) (lf 90170691575844) (lf 974937) (lf 974937)) (node (lf 8255266875) (lf 765702107344224292) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1204363) (lf 3227943) (lf 9002803831672416895012) (lf 1204363)) (node (lf 105014166282383) (lf 17046986878) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227824150619963546) (lf 113261241024556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1040479) (lf 6272559592575707807752) (lf 1040479) (lf 1040479))) (node (node (lf 900803498022609030) (lf 3457359) (lf 9002812845468741419056) (lf 900803498022609030)) (node (lf 57727649128457) (lf 123154966773776) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670170696942895236) (lf 139646432968758) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 5460875833932270125068) (lf 15638257831) (lf 15638257831))) (node (node (lf 113811198697607) (lf 3277185) (lf 113811198697607) (lf 113811198697607)) (node (lf 61026184060971) (lf 11677319196) (lf 61026184060971) (lf 61026184060971)) (node (lf 8707854107422429315212) (lf 136353133035596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 103363623125006) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136316053) (lf 1597480) (lf 117110136316053) (lf 117110136316053)) (node (lf 1089970077883973778) (lf 1116979577060065310) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2023647) (lf 127558315409512) (lf 2023647) (lf 2023647)) (node (lf 8523817025) (lf 882796797167697958) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 4630814725) (lf 3211569) (lf 765703201487142950) (lf 4630814725)) (node (lf 319523) (lf 9663905808) (lf 319523) (lf 319523)) (node (lf 69823350956087) (lf 102266258800686) (lf 69823350956087) (lf 69823350956087)) (node (lf 827427) (lf 1044923083607834632) (lf 827427) (lf 827427))) (node (node (lf 42333143932939) (lf 3391835) (lf 1098975073887174704) (lf 42333143932939)) (node (lf 129205167055019) (lf 10200875032) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729796874309) (lf 7822320309438543102010) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899593) (lf 1044923083876270092) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 44531361882121) (lf 107212584484888) (lf 44531361882121) (lf 44531361882121)) (node (lf 91277957943850287122137102) (lf 524316) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523155985) (lf 139653010145376) (lf 44535523155985) (lf 44535523155985)) (node (lf 136905641074869) (lf 87970863235092) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10671546515) (lf 112163272884278) (lf 10671546515) (lf 10671546515)) (node (lf 16443220149) (lf 11543085096) (lf 16443220149) (lf 16443220149)) (node (lf 8120901657) (lf 1004399485067329574) (lf 8120901657) (lf 8120901657)) (node (lf 3178761) (lf 801737501433020464) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 1098981674312433702) (lf 4765048839)) (node (lf 125906229502117) (lf 9371720687753653223440) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551866543) (lf 123156980039726) (lf 140200551866543) (lf 140200551866543)) (node (lf 1925283) (lf 8560036922513145774088) (lf 1925283) (lf 1925283))) (node (node (lf 95117487743109) (lf 3178857) (lf 1062957276816310340) (lf 95117487743109)) (node (lf 59926403915789) (lf 7822320290746845429784) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 13422362688) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1639370194860933164) (lf 801717704855011340) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 97317584773261) (lf 89620801110044) (lf 97317584773261) (lf 97317584773261)) (node (lf 855780147877691534) (lf 15033171996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728659) (lf 87970326142988) (lf 1728659) (lf 1728659)) (node (lf 17114783975) (lf 765693305882492948) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268876937) (lf 548928) (lf 10268876937) (lf 10268876937)) (node (lf 11437512784544503480342) (lf 524328) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1007691) (lf 950363986791481392) (lf 1007691) (lf 1007691)) (node (lf 3490065) (lf 882809991307231294) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 155659) (lf 3440927) (lf 8560036937906308562980) (lf 155659)) (node (lf 10478164980977407000588) (lf 14227767363) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138001528627387) (lf 7527082324569524437036) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510321749) (lf 720652915320127496) (lf 6510321749) (lf 6510321749))) (node (node (lf 79791760605869319544422404) (lf 3375433) (lf 1044938479052324906) (lf 79791760605869319544422404)) (node (lf 126455515504802) (lf 7527172381168909221904) (lf 126455515504802) (lf 126455515504802)) (node (lf 97926681079912863791333380) (lf 102258876825654) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 1062952875280138248) (lf 15906676933) (lf 15906676933))) (node (node (lf 96216999387275) (lf 3252619) (lf 96216999387275) (lf 96216999387275)) (node (lf 130303739076749) (lf 1144001175226662940) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 7822338331533634011208) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1933544) (lf 1098966279539032078) (lf 1933544) (lf 1933544))) (node (node (lf 46730922074117) (lf 107212987351070) (lf 46730922074117) (lf 46730922074117)) (node (lf 32439284441139) (lf 1116979577059983390) (lf 32439284441139) (lf 32439284441139)) (node (lf 581655) (lf 122606687879206) (lf 581655) (lf 581655)) (node (lf 16846315707) (lf 855774099891798052) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1597587) (lf 3424553) (lf 855787294299766820) (lf 1597587)) (node (lf 8191210140627843072142) (lf 7822104113566684741648) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916332548268) (lf 9371900847131911159852) (lf 103916332548268) (lf 103916332548268)) (node (lf 2089183) (lf 7010429355525432049672) (lf 2089183) (lf 2089183))) (node (node (lf 2885787659) (lf 3375445) (lf 1044938479454978096) (lf 2885787659)) (node (lf 1400875) (lf 83565568294936) (lf 1400875) (lf 1400875)) (node (lf 6912860231) (lf 13825065014) (lf 6912860231) (lf 6912860231)) (node (lf 1908841) (lf 6051198665889813790732) (lf 1908841) (lf 1908841))) (node (node (lf 7600842263877932630150) (lf 107212047613968) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637904994319) (lf 4295409692) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465414) (lf 123159127523406) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66528306159701) (lf 855761999895183374) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 954862087250813074) (lf 13087637548) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 29140480991253) (lf 109961766567966) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023575) (lf 134154579869812) (lf 2023575) (lf 2023575)) (node (lf 1729451534196670528) (lf 91270203424806) (lf 1729451534196670528) (lf 1729451534196670528)))) (node (node (node (lf 13221568645) (lf 3162419) (lf 8560081975002093977638) (lf 13221568645)) (node (lf 1368227) (lf 86871082516496) (lf 1368227) (lf 1368227)) (node (lf 34638576148527) (lf 1008901980485582894) (lf 34638576148527) (lf 34638576148527)) (node (lf 876611) (lf 6125057697579801018376) (lf 876611) (lf 876611))) (node (node (lf 42333143965709) (lf 3375457) (lf 1098981675117740082) (lf 42333143965709)) (node (lf 8633913990596238000266) (lf 810731500105793560) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485877828) (lf 113262180548666) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449976939) (lf 7231862344203410636812) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389073414974177288) (lf 878304192119652376) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105015240155303) (lf 954873077803057180) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750395977) (lf 122606285029384) (lf 53331750395977) (lf 53331750395977)) (node (lf 1117027414004367540) (lf 846766899831537684) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1261021641035644936) (lf 1335350) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 134702859460773) (lf 954862082686615592) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564368537) (lf 950356289807319082) (lf 14564368537) (lf 14564368537)) (node (lf 3195149) (lf 1044931881311469616) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355786375) (lf 3162431) (lf 1044926379995037734) (lf 13355786375)) (node (lf 1026919682631049378) (lf 95667175669776) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 139650796044462) (lf 12080037940) (lf 139650796044462) (lf 139650796044462)) (node (lf 1876069) (lf 7010528434717234380808) (lf 1876069) (lf 1876069))) (node (node (lf 774698310208405636) (lf 3178861) (lf 12617367632) (lf 774698310208405636)) (node (lf 97318390292621) (lf 112160387203096) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302231115) (lf 1117004865827602496) (lf 5302231115) (lf 5302231115)) (node (lf 15906726093) (lf 882808890453426188) (lf 15906726093) (lf 15906726093))) (node (node (lf 792713258540826760) (lf 13086670876) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 26941189333009) (lf 900806791724859422) (lf 26941189333009) (lf 26941189333009)) (node (lf 102762089264516544363790356) (lf 122608164110348) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131113) (lf 7231916391796985692180) (lf 8121131113) (lf 8121131113))) (node (node (lf 119307817394313) (lf 954873085252239432) (lf 119307817394313) (lf 119307817394313)) (node (lf 16644472984) (lf 1008916274136809512) (lf 16644472984) (lf 16644472984)) (node (lf 1827037) (lf 1044951123972915250) (lf 1827037) (lf 1827037)) (node (lf 3277077) (lf 1062957274937262148) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 846770199440212004) (lf 1138821)) (node (lf 1279072873654419468) (lf 15033172003) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 103916399583387) (lf 11543167020) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241820701) (lf 630578719991365640) (lf 6241820701) (lf 6241820701))) (node (node (lf 110511187370119) (lf 3539273) (lf 9002866885365735079978) (lf 110511187370119)) (node (lf 22542605918217) (lf 7600977371862391160848) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907840344261) (lf 12482723894) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 855758703373565960) (lf 15369543845) (lf 15369543845))) (node (node (lf 113809185431687) (lf 3187075) (lf 113809185431687) (lf 113809185431687)) (node (lf 8707655931444491223180) (lf 327708) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629957) (lf 123158724870216) (lf 130306960629957) (lf 130306960629957)) (node (lf 1900720) (lf 747675608838094862) (lf 1900720) (lf 1900720))) (node (node (lf 83417800140907063963435012) (lf 954870333990141982) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 92487031301390908245950482) (lf 9150422816960100646942) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1827033) (lf 122607358967856) (lf 1827033) (lf 1827033)) (node (lf 8523735103) (lf 1062939682751217700) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1409359877) (lf 3244331) (lf 1062952877159186468) (lf 1409359877)) (node (lf 123705863954577) (lf 783705503086903312) (lf 123705863954577) (lf 123705863954577)) (node (lf 12685050028) (lf 139649520484396) (lf 12685050028) (lf 12685050028)) (node (lf 123709890961569) (lf 9002677715489687502856) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11476770955) (lf 3490133) (lf 7231979457584931782704) (lf 11476770955)) (node (lf 90068884478223274941366282) (lf 954846689523630104) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893181639) (lf 1117015860944044086) (lf 13893181639) (lf 13893181639)) (node (lf 13282128667113555558440) (lf 738678309214519308) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1187857) (lf 79169334018064) (lf 1187857) (lf 1187857)) (node (lf 25841409253391) (lf 12482723868) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644899552838074382) (lf 139651802185806) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13724918087124272316468) (lf 765699907515662356) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1237015) (lf 11678277678) (lf 1237015) (lf 1237015)) (node (lf 1387172460461703188) (lf 116558836432926) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5973385289) (lf 950356289404665892) (lf 5973385289) (lf 5973385289)) (node (lf 3227907) (lf 103365502828586) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074183301) (lf 3309875) (lf 8560090982201348735014) (lf 11074183301)) (node (lf 29140078370853) (lf 79169132494864) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216705583) (lf 7600959373956556062766) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990885) (lf 7231862342004387381256) (lf 1990885) (lf 1990885))) (node (node (lf 80999653353768227677749252) (lf 3490145) (lf 882809993186279486) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 10200989720) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147913) (lf 136351925076026) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 8560036924712169029644) (lf 16846266603) (lf 16846266603))) (node (node (lf 79724190736521) (lf 900827138058944536) (lf 79724190736521) (lf 79724190736521)) (node (lf 96218744414351) (lf 1008918473160097820) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396576851988690042896) (lf 950352988990685192) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523817079) (lf 6494001592850987663380) (lf 8523817079) (lf 8523817079))) (node (node (lf 1261056275853246472) (lf 918841538850160698) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 34638307680295) (lf 442408) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885001) (lf 950367284923760682) (lf 16711885001) (lf 16711885001)) (node (lf 3211535) (lf 1098976176351641650) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208417415) (lf 3440961) (lf 9003056034351061729318) (lf 11208417415)) (node (lf 1368103) (lf 900799095143579664) (lf 1368103) (lf 1368103)) (node (lf 1144019321196232862) (lf 12080119860) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7047258149) (lf 7010555456314998652936) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828891447050372) (lf 3342701) (lf 129754989445228) (lf 918828891447050372)) (node (lf 130303739125925) (lf 123155503644696) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 1008919572671742016) (lf 15772262603) (lf 15772262603)) (node (lf 15906676909) (lf 103363489153036) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422724115) (lf 13086752796) (lf 3422724115) (lf 3422724115)) (node (lf 35737416605713) (lf 9371720695450234617886) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704470204565) (lf 122608164126734) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130793) (lf 855787293226024980) (lf 16712130793) (lf 16712130793))) (node (node (lf 2080612379) (lf 1144024269602144328) (lf 2080612379) (lf 2080612379)) (node (lf 1531963) (lf 1008919572671741992) (lf 1531963) (lf 1531963)) (node (lf 1810587) (lf 14966816848) (lf 1810587) (lf 1810587)) (node (lf 3424537) (lf 129753110380624) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 846773497975144484) (lf 1138823)) (node (lf 10551960982613777399822) (lf 1144037461594194016) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001528610987) (lf 7527172396562072010796) (lf 138001528610987) (lf 138001528610987)) (node (lf 14832804045) (lf 7010402333927667777544) (lf 14832804045) (lf 14832804045))) (node (node (lf 684626317392527492) (lf 3457357) (lf 1098971775352291370) (lf 684626317392527492)) (node (lf 57727112241161) (lf 8265069165716397735952) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747289221) (lf 113254932676662) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 74774173319176) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911371) (lf 3383707) (lf 96217938911371) (lf 96217938911371)) (node (lf 1433647) (lf 95661135872028) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 139651399532616) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577896691) (lf 846773496498749454) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235091) (lf 109962102112296) (lf 117108257235091) (lf 117108257235091)) (node (lf 133603213615283) (lf 918821190502973470) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728711) (lf 116011228725310) (lf 1728711) (lf 1728711)) (node (lf 1148555360443547838) (lf 792724804620124198) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2483134469) (lf 3391789) (lf 1044925280483409956) (lf 2483134469)) (node (lf 123156108132496) (lf 918813493921284112) (lf 123156108132496) (lf 123156108132496)) (node (lf 35738356244511) (lf 11677384750) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709958095008) (lf 792721504474628104) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 13624500363) (lf 3424599) (lf 1044931877553176624) (lf 13624500363)) (node (lf 129204361732267) (lf 86871619387416) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893165191) (lf 1144050653250650166) (lf 13893165191) (lf 13893165191)) (node (lf 15638257865) (lf 103364831576076) (lf 15638257865) (lf 15638257865))) (node (node (lf 26939175854089) (lf 1008913528579162128) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026049810447) (lf 113254932676636) (lf 61026049810447) (lf 61026049810447)) (node (lf 122059683840142) (lf 136353669906516) (lf 122059683840142) (lf 122059683840142)) (node (lf 136905641320661) (lf 855771900063236116) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3691175943) (lf 13087703092) (lf 3691175943) (lf 3691175943)) (node (lf 16443154611) (lf 9371954882630858309662) (lf 16443154611) (lf 16443154611)) (node (lf 8120967257) (lf 1044951123033391140) (lf 8120967257) (lf 8120967257)) (node (lf 3318163) (lf 1044928582776586282) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3359031) (lf 103365233737766) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 1008885487810969616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216672799) (lf 8265096203806836424750) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990887) (lf 9002749773083725561864) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017453136196747268) (lf 3228003) (lf 104466222006334) (lf 81000834017453136196747268)) (node (lf 59926403964941) (lf 927825091357048856) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906121) (lf 927851479636181056) (lf 128107668906121) (lf 128107668906121)) (node (lf 15772246187) (lf 6567833600744187363340) (lf 15772246187) (lf 15772246187))) (node (node (lf 97316511015049) (lf 1008913529116033048) (lf 97316511015049) (lf 97316511015049)) (node (lf 855780697969082534) (lf 1144027563506122780) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 679955) (lf 116007604191240) (lf 679955) (lf 679955)) (node (lf 16712130803) (lf 747678907372978196) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805780631) (lf 116559171977280) (lf 10805780631) (lf 10805780631)) (node (lf 11437260579116744491030) (lf 113254932676648) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 761883) (lf 116009886138410) (lf 761883) (lf 761883)) (node (lf 3375377) (lf 127555966599272) (lf 3375377) (lf 3375377)))) (node (node (node (lf 22541129293831) (lf 3547567) (lf 9002803834970951778346) (lf 22541129293831)) (node (lf 56628540203047) (lf 9371783738148436525072) (lf 56628540203047) (lf 56628540203047)) (node (lf 581699) (lf 7822338320538517733428) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 846774595607740424) (lf 7852564549) (lf 7852564549))) (node (node (lf 43431850270727) (lf 3285391) (lf 1098982770468569150) (lf 43431850270727)) (node (lf 103915728511141) (lf 86864103194652) (lf 103915728511141) (lf 103915728511141)) (node (lf 8634004080183119200394) (lf 1008922871206674496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324303) (lf 6124985643284297842702) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013723795) (lf 113260637044764) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 8264925058224903012382) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9002984002601856041108) (lf 950352989795991572) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521933528) (lf 1098981673104474132) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3959676955) (lf 1008918479804039244) (lf 3959676955) (lf 3959676955)) (node (lf 11584834533905444192282) (lf 1144030862041055272) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1728715) (lf 134155385405556) (lf 1728715) (lf 1728715)) (node (lf 3375389) (lf 129753110397036) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 548869) (lf 3522845) (lf 6567788577942053109796) (lf 548869)) (node (lf 12550627467) (lf 1117009268907638868) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559987) (lf 1144050653250650152) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056347) (lf 1099000917376532542) (lf 2056347) (lf 2056347))) (node (node (lf 40134926082057) (lf 3293509) (lf 855787294702420010) (lf 40134926082057)) (node (lf 88859811120685952352403462) (lf 1116971880478670864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 123157382692916) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 882808890184990728) (lf 15638241477) (lf 15638241477))) (node (node (lf 81604190059559036492267526) (lf 3277173) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304007577741) (lf 954849988058529820) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 1144037459110920256) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584176538449985582) (lf 855771899660582926) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 46731190509587) (lf 548892) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686289) (lf 837756396002263070) (lf 11879686289) (lf 11879686289)) (node (lf 729111) (lf 116009483894820) (lf 729111) (lf 729111)) (node (lf 17114816755) (lf 792723705108496420) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1335435) (lf 3260711) (lf 846774597486788644) (lf 1335435)) (node (lf 8191075032088930599054) (lf 17047249022) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9224218816401005428890) (lf 9371873825534146887724) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 778271) (lf 6493920521460625080328) (lf 778271) (lf 778271))) (node (node (lf 900803498022609028) (lf 3539279) (lf 855787295105073200) (lf 900803498022609028)) (node (lf 10920688686960707141640) (lf 136349106503696) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8412670172895966150788) (lf 13422362678) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 846754804666581004) (lf 16577781927) (lf 16577781927))) (node (node (lf 113811198828687) (lf 878285499884830736) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637904994343) (lf 1144009971319816220) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062970472097415308) (lf 139651667968076) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16846315699) (lf 1044938477173276686) (lf 16846315699) (lf 16846315699))) (node (node (lf 117110136283269) (lf 1008900885470511148) (lf 117110136283269) (lf 117110136283269)) (node (lf 8929061900174174208146) (lf 10603724830) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1826967) (lf 129756533358700) (lf 1826967) (lf 1826967)) (node (lf 8523620417) (lf 91270203179046) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 9463472261) (lf 3244337) (lf 846773498109362214) (lf 9463472261)) (node (lf 352291) (lf 1143993478645252112) (lf 352291) (lf 352291)) (node (lf 35738356146207) (lf 9371783754641110941742) (lf 35738356146207) (lf 35738356146207)) (node (lf 876647) (lf 1062937482117349384) (lf 876647) (lf 876647))) (node (node (lf 15944059559941) (lf 3440987) (lf 855787295239290930) (lf 15944059559941)) (node (lf 6862972516324592599178) (lf 8264916047727113371672) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120437257) (lf 109963645616186) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016073) (lf 1098966279404814348) (lf 16712016073) (lf 16712016073))) (node (node (lf 44533509398541) (lf 878288798956634136) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318524510375) (lf 139646432968732) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750412361) (lf 139654620758136) (lf 53331750412361) (lf 53331750412361)) (node (lf 134705544077493) (lf 1098966279941685268) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671546503) (lf 116561319460918) (lf 10671546503) (lf 10671546503)) (node (lf 12148056213) (lf 95661806960680) (lf 12148056213) (lf 12148056213)) (node (lf 15101272277) (lf 122608164323366) (lf 15101272277) (lf 15101272277)) (node (lf 3227913) (lf 103365905481776) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 7231979452087373643814) (lf 9597689991)) (node (lf 125905692565637) (lf 6862972500923845558288) (lf 125905692565637) (lf 125905692565637)) (node (lf 140200551866527) (lf 9371954891426951331886) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990851) (lf 747672312316477448) (lf 1990851) (lf 1990851))) (node (node (lf 112709673787525) (lf 3228009) (lf 107764756889668) (lf 112709673787525)) (node (lf 11068532859376786243596) (lf 8265042148516679974936) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1044953874296258696) (lf 1144024264971190336) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13429720636300764741676) (lf 8560090967907697573900) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 97317584773257) (lf 107212987154460) (lf 97317584773257) (lf 97317584773257)) (node (lf 1450033) (lf 16643981340) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 122606285062156) (lf 1744981) (lf 1744981)) (node (lf 1144050661371822310) (lf 6567833605142233874452) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 119307280490633) (lf 1597504) (lf 119307280490633) (lf 119307280490633)) (node (lf 16711590041) (lf 139646432968744) (lf 16711590041) (lf 16711590041)) (node (lf 614427) (lf 1004407182319927344) (lf 614427) (lf 614427)) (node (lf 3522833) (lf 1062953976402378814) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 548883) (lf 3473695) (lf 747687705479266340) (lf 548883)) (node (lf 1279072873654468628) (lf 14228676692) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 103916399648939) (lf 8264952087519248678956) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321741) (lf 6567671468958578475016) (lf 6510321741) (lf 6510321741))) (node (node (lf 79791760605869320014209030) (lf 3408201) (lf 1062952877561839658) (lf 79791760605869320014209030)) (node (lf 1035923583015338118) (lf 7822320286348798918672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115941660810297348) (lf 954865381221548086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 103363220717576) (lf 15906676901) (lf 15906676901))) (node (node (lf 113809185431691) (lf 3424633) (lf 113809185431691) (lf 113809185431691)) (node (lf 130304812884109) (lf 4295295004) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871749) (lf 112163608428616) (lf 130305886871749) (lf 130305886871749)) (node (lf 15839592624) (lf 6125057700878335901710) (lf 15839592624) (lf 15839592624))) (node (node (lf 46732801155093) (lf 89620801388574) (lf 46732801155093) (lf 46732801155093)) (node (lf 32439284424723) (lf 10603642910) (lf 32439284424723) (lf 32439284424723)) (node (lf 974871) (lf 116009886548010) (lf 974871) (lf 974871)) (node (lf 16846250171) (lf 882795697656070180) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 7158066364012550996100) (lf 3457321) (lf 882808892064038948) (lf 7158066364012550996100)) (node (lf 8191210140077751713934) (lf 83572547584016) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685099188) (lf 123156845821996) (lf 12685099188) (lf 12685099188)) (node (lf 1826975) (lf 7231790284410349322248) (lf 1826975) (lf 1826975))) (node (node (lf 2885804043) (lf 3391829) (lf 1062952877964492848) (lf 2885804043)) (node (lf 32438747504683) (lf 83567178907672) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302181895) (lf 1008922871206674486) (lf 5302181895) (lf 5302181895)) (node (lf 66527500509225) (lf 846758103201513484) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600842271574581174410) (lf 878288798419763216) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 61027123601455) (lf 442396) (lf 61027123601455) (lf 61027123601455)) (node (lf 100948774286038799349235726) (lf 9371954909019137376334) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 64329148440629) (lf 1062927584633421838) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7822230218758660702340) (lf 837765192699297838) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64324987412517) (lf 112160789856286) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002143725928598) (lf 134155385176180) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3162371) (lf 1098969579281874982) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3195187) (lf 792724801264680998) (lf 10000375941)) (node (lf 1400995) (lf 9371657637358869921808) (lf 1400995) (lf 1400995)) (node (lf 34638576148511) (lf 1116988373153087534) (lf 34638576148511) (lf 34638576148511)) (node (lf 106994141370981130044981282) (lf 6493992579054663139336) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217707533) (lf 3408225) (lf 1044932977064804402) (lf 42334217707533)) (node (lf 8633913991695749628042) (lf 98966247473176) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99135164195684672269221896) (lf 116560715481146) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315742763) (lf 738667310071709708) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090457605750796) (lf 83567178965016) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 97318524477583) (lf 1117002666804314140) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388905489) (lf 950349690455752712) (lf 44535388905489) (lf 44535388905489)) (node (lf 1103514964915290292) (lf 7231862348601457147924) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10330573011789929414664) (lf 1597494) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 134702859460757) (lf 12080021544) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101272265) (lf 950357389318963242) (lf 15101272265) (lf 15101272265)) (node (lf 3244301) (lf 1098975076840013872) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 91266847735846) (lf 10134610055)) (node (lf 1026915284114751620) (lf 810727102059282448) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 139650796044446) (lf 102266661453876) (lf 139650796044446) (lf 139650796044446)) (node (lf 7315726437) (lf 765686708812726280) (lf 7315726437) (lf 7315726437))) (node (node (lf 918813498284261508) (lf 3195245) (lf 134153036005456) (lf 918813498284261508)) (node (lf 130304007577771) (lf 113259898847256) (lf 130304007577771) (lf 130304007577771)) (node (lf 7181279307) (lf 13690830912) (lf 7181279307) (lf 7181279307)) (node (lf 15906726061) (lf 103363488907276) (lf 15906726061) (lf 15906726061))) (node (node (lf 792721505079378060) (lf 102265520603164) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 35737416622097) (lf 954849988058611742) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974726248130400632852) (lf 950363984375562252) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131097) (lf 792714903646765076) (lf 8121131097) (lf 8121131097))) (node (node (lf 14563942553) (lf 1008916278633300040) (lf 14563942553) (lf 14563942553)) (node (lf 16644472984) (lf 954875276826345512) (lf 16644472984) (lf 16644472984)) (node (lf 1810643) (lf 1044957721042681906) (lf 1810643) (lf 1810643)) (node (lf 3293461) (lf 107762877841476) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 765702101975515172) (lf 1204357)) (node (lf 1302559) (lf 15033720928) (lf 1302559) (lf 1302559)) (node (lf 138001394393259) (lf 8264979109117012951084) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241755165) (lf 6272532570977943535624) (lf 6241755165) (lf 6241755165))) (node (node (lf 84122371432581) (lf 3375437) (lf 8560172049193664806954) (lf 84122371432581)) (node (lf 57727112241189) (lf 8265060158517142978576) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377215173) (lf 1144016568389681206) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 882780299124572168) (lf 1892455) (lf 1892455))) (node (node (lf 96217938927759) (lf 3219847) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707709976289488486540) (lf 139646432772124) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793800333) (lf 9371954905720602493000) (lf 121509793800333) (lf 121509793800333)) (node (lf 15839592624) (lf 8560036925811680657422) (lf 15839592624) (lf 15839592624))) (node (node (lf 83418980840614172431630340) (lf 1008913529518686238) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 92487031319405306755432466) (lf 102265185058846) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1777863) (lf 116010423418930) (lf 1777863) (lf 1777863)) (node (lf 115457101795695841518534718) (lf 90170691797028) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483101701) (lf 3260715) (lf 103365099765796) (lf 2483101701)) (node (lf 123705863905425) (lf 79168461307920) (lf 123705863905425) (lf 123705863905425)) (node (lf 1564735) (lf 98967723868206) (lf 1564735) (lf 1564735)) (node (lf 123709958095064) (lf 738678308946083848) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 13624254603) (lf 3539285) (lf 855780691592855600) (lf 13624254603)) (node (lf 90068884532266470469812234) (lf 10200776728) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15503794375) (lf 15033172022) (lf 15503794375) (lf 15503794375)) (node (lf 13282196222757367775272) (lf 747685508469276684) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 9346855575561) (lf 900827137522073616) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026049810471) (lf 1144016568389681180) (lf 61026049810471) (lf 61026049810471)) (node (lf 122059683872966) (lf 9150593983432754987092) (lf 122059683872966) (lf 122059683872966)) (node (lf 112434528969722038816768052) (lf 792721505279934484) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 2080579607) (lf 13087653934) (lf 2080579607) (lf 2080579607)) (node (lf 12685058227) (lf 9371900839435329765406) (lf 12685058227) (lf 12685058227)) (node (lf 8120901717) (lf 1004399484933111844) (lf 8120901717) (lf 8120901717)) (node (lf 3252619) (lf 855777398426681386) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 3326259) (lf 9002812839971183280166) (lf 13221666949)) (node (lf 55528894308389) (lf 900799095143464976) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216705567) (lf 7600977388355065577518) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876163) (lf 738665111048454152) (lf 1876163) (lf 1876163))) (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 104466221760574) (lf 81000833945388945089052676)) (node (lf 59926672416811) (lf 102264782405656) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906181) (lf 9372062984415078187066) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 6567806579146423091212) (lf 15906726091) (lf 15906726091))) (node (node (lf 88520417992845) (lf 918841536568459288) (lf 88520417992845) (lf 88520417992845)) (node (lf 105015105904783) (lf 13690830876) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396644407632368042000) (lf 1004399483054063624) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121147447) (lf 6567788569145960087572) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520954929301) (lf 954870335869190202) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638307680279) (lf 12482723880) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564270233) (lf 116009885892650) (lf 14564270233) (lf 14564270233)) (node (lf 3244303) (lf 104466222415934) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13356032135) (lf 3473729) (lf 846773498377797674) (lf 13356032135)) (node (lf 30239724216359) (lf 9664118800) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592305) (lf 7527172400960118521908) (lf 4362592305) (lf 4362592305)) (node (lf 7852630117) (lf 792708306576998408) (lf 7852630117) (lf 7852630117))) (node (node (lf 918828891648401540) (lf 3162479) (lf 1099008064067895404) (lf 918828891648401540)) (node (lf 103915460059277) (lf 136349643374616) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980235) (lf 1117005965339246656) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 1098981672567603212) (lf 15906480301) (lf 15906480301))) (node (node (lf 3422773267) (lf 109962102112284) (lf 3422773267) (lf 3422773267)) (node (lf 35737416572945) (lf 783713200205316126) (lf 35737416572945) (lf 35737416572945)) (node (lf 9003002018649834406084) (lf 1004407180038225934) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712114409) (lf 882808890990297108) (lf 16712114409) (lf 16712114409))) (node (node (lf 1946378259) (lf 927853686511222860) (lf 1946378259) (lf 1946378259)) (node (lf 34638576115755) (lf 13825065000) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827019) (lf 127558315638888) (lf 1827019) (lf 1827019)) (node (lf 3473689) (lf 10738319440) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 7010555471708161441828) (lf 1204359)) (node (lf 10551960982613777367054) (lf 1144037463741677664) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7010609527555859234970) (lf 7822320301741961707564) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123160135106764) (lf 639585919246123016) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 7379382255801213173892) (lf 3359055) (lf 7010564485504485965872) (lf 7379382255801213173892)) (node (lf 26940786647049) (lf 113259361976336) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172896167502018) (lf 116553870213174) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 1098953083654373384) (lf 6912794663) (lf 6912794663))) (node (node (lf 113810124955787) (lf 3473791) (lf 113810124955787) (lf 113810124955787)) (node (lf 26941189349415) (lf 837765192095219740) (lf 26941189349415) (lf 26941189349415)) (node (lf 990904631520952460) (lf 9150512914241415659596) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846332147) (lf 846774596010393614) (lf 16846332147) (lf 16846332147))) (node (node (lf 117110136283283) (lf 123156241842216) (lf 117110136283283) (lf 117110136283283)) (node (lf 133603213598867) (lf 927828389891932190) (lf 133603213598867) (lf 133603213598867)) (node (lf 2023635) (lf 122608298491966) (lf 2023635) (lf 2023635)) (node (lf 140204511576254) (lf 801732003874881574) (lf 140204511576254) (lf 140204511576254)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 1044925280886259748) (lf 4630618117)) (node (lf 1008894837821472912) (lf 927820693310242832) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 69823350956091) (lf 1144009971319881774) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709958062240) (lf 801728703729385480) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 7453250302387237781643) (lf 3473751) (lf 96764405874736) (lf 7453250302387237781643)) (node (lf 102815948431499) (lf 83567179005976) (lf 102815948431499) (lf 102815948431499)) (node (lf 8486430125394151096454) (lf 17046683702) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 855771899526365196) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 44531361898505) (lf 10939924496) (lf 44531361898505) (lf 44531361898505)) (node (lf 61027123585063) (lf 116553870213148) (lf 61027123585063) (lf 61027123585063)) (node (lf 999912930287337614) (lf 139652204838996) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641320629) (lf 882793497827508244) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10268893331) (lf 1144021519816441908) (lf 10268893331) (lf 10268893331)) (node (lf 103915996995733) (lf 136350046027806) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510288921) (lf 1044957720103157796) (lf 6510288921) (lf 6510288921)) (node (lf 3326211) (lf 1062942981286101034) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006706695) (lf 3408183) (lf 1044938478783889446) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 9664004112) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216607263) (lf 116559910174766) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892547) (lf 6494001586253917896712) (lf 1892547) (lf 1892547))) (node (node (lf 81000834017453136398098436) (lf 3260771) (lf 1098982775300456510) (lf 81000834017453136398098436)) (node (lf 26941055082509) (lf 954846689523925016) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296258756) (lf 954873077803057216) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1126029664986939562) (lf 846773496364531724) (lf 1126029664986939562) (lf 1126029664986939562))) (node (node (lf 97317584773263) (lf 10939990040) (lf 97317584773263) (lf 97317584773263)) (node (lf 792729753094504590) (lf 1117009263874179100) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1745107) (lf 122604673957896) (lf 1745107) (lf 1745107)) (node (lf 17114800375) (lf 8560036929110215540756) (lf 17114800375) (lf 17114800375))) (node (node (lf 10268893321) (lf 123156241842240) (lf 10268893321) (lf 10268893321)) (node (lf 11437512784544503578662) (lf 116553870213160) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 680011) (lf 122606955905066) (lf 680011) (lf 680011)) (node (lf 3408145) (lf 129754989854828) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13745036271621) (lf 3178821) (lf 846774597889441834) (lf 13745036271621)) (node (lf 88858040197222780681601030) (lf 900799095143661584) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614467) (lf 112162266251316) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 801715505831755784) (lf 7852564517) (lf 7852564517))) (node (node (lf 25840603766799) (lf 3342703) (lf 1099005860212703312) (lf 25840603766799)) (node (lf 97318390243469) (lf 783713199668314140) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 1117009263874179136) (lf 1679437) (lf 1679437)) (node (lf 69826438291535) (lf 738678309348737038) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013756563) (lf 116559171977244) (lf 12013756563) (lf 12013756563)) (node (lf 11215908654132547092496) (lf 95668115193886) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9003002017000365523092) (lf 116011094409236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 855765298430066708) (lf 2056315) (lf 2056315))) (node (node (lf 10671579283) (lf 13691805772) (lf 10671579283) (lf 10671579283)) (node (lf 11585104751532957909034) (lf 1117015860944044072) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2056403) (lf 1004410481794383934) (lf 2056403) (lf 2056403)) (node (lf 3391773) (lf 1099008062188847212) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p33156 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15a474b84a7238f13fc37351c59cde46a434e8e9ca387099c72b82d105a60b3473751bf84ce395c8df91c185a646328dfc3f504ce395c12182b323191f461338e57106220847318e770486191c14180090fa20fd48c691bb84860b4c15847d18d96009412887d11d3646ec8ded17b1cdd46ee16682f91d1146e63858e98a36f17242d751b58eee1d2a8d9c6ef0cd546b68d68e96a36301dc14851af849a1c843b983a5003e05f414886a90b5d46b61338e57075a0ebc7188e9f1217015c89a47c18f82242a473c90d11cd46ae1038205005d46a6123882110620a0c00482b48f9b245c3e64e71906a464473847af8f5e00428d3c205084546963d98010a347091418e828105060f540318e9306ae387a287c0510496143a8d0c48122a31464253451588f619f42b484908a1f0f0413942698a2a143c30442678496099c168915104ce09a473b868f1d360b8c70a8e89233f0f048c2426784ce3a228ccc91510991fee0e987c38f861fea8cbc7ef1211464e428890d1069461e36686990dca193c476891511b530368c783f2910b120425347b780ee16ba1e6c47b09221ce4178c885056f23f4483426787820f3474f8267232a3a5c33e87b70d1e3a6c8c28e150a42141c60682f11cde0adc3d8518584960144184826a8f631b3c12380ad0a0e1ec23dbc3cd1d3e465474b867d08f6092c136827105e20c24185803100aa39bc15b8e151d3638c412380ad0d9e141c2b482b5092220c448a887e879b092c34987b71d120f34178826ca2af01c414751538f9a451e48b884491070a2c146801d0cb60b3a3dec69304961ef23dbc69304961edc3dec3c904d91ede3498269049646143db831700a20f2413847b79cde461474d86cf056e091c1e68309232a385474b80ad0a0e19e43d8ce9505690ade73782691cee0c9474e4267a2ae0b441338e9f230a1ef2133c3ab0496099c13880551c62005c8cc82b707ea0ec48a94267a2ae465c8ab82d10d1e461c73782691d361a4c74f919304ce19b432883ab232a3a5c23d9199049600fc05685070dce23b447887b10f6e20c444182b509220c748a385670ad20a3c718801f036146763e088f4a33724544105199848e39bc8c3d18722ad0ade1d582691cee092c15b82d104da09ac34780511d360b8c70a42b78756092c15b868f230a09b215bc7bd1d3e455c8c38e6f23263a6c33b83ab232a3a5c15b91979c2a0c2474442b7815a141c74a82b6a32b092c02c869504e1455e1d582691cee092c136868922ae3a628c9ce9b0fa31b3474e47bd9d360eac125869304da09c4018805100b2015470a8e971c621ef436791928f7b3a6c33c850708f61b9c47888f30f6e1ef444187d10922064c06e80ad2327461c73751918f6e2092471c64f0f82238a8c7c1e31c8546368ac8e6ea3171b3c15946d78daa1b5c304518990422454421518785e23a228bac40f22e946161858e88a2d702b416a82b084d345ac1345183922e20ca293c24b068e460413786510ca6149a8c0c013002a0a3c32d82caa2ff05d41c8517d815a0ae48bdc6d31d391ee63dc8852a2f3120402c8695094545de24080590d2a12928bac6d9059945ce2e5857ca2e3065c3f7c7bd0fdd45be48a8830a2db208c48b884e8a4f0a3c00e82ca8a43149c2f88520a2d70bf4744516991e6459e46587d0a2cb1f3c8b0c90d110509a6125915f1d2e45841349151a2a209b28b1c349058d09a602a8e3100a238540188017002a11ec12586530caa19b4344868f0d2609a474c8e9b1d3e141c2b4849110fe1ec441888db22c639bc12386cf015a0b7415b83f5086710cc744516385960d1c74e8e630d9a1a64122864f0e360e9473f516184964544135515f8496016434a826ea2bb243440c515b8cf601041305159881e3a228abc6ad22ab0d9c38a5153874239fa8a8c3c11d11453e3db88dd0c9d45361958e9c9d2b1b9c418891511d939ee30c85c70c7139c61238063066a0a0a736c7dd1cd3247440441318b22203448888bc825f04bc00e81309c3b018434d82829c33386470e8e75067639ea70ec32506423a5270cce691ce20cbc7364e179c32385c73683231c39385e19683211c2d386673a8e19067239a28a5c0b90db20b3a8a4c6290f36180c29b48939202224a8a3ce631cee0c7c73751458c52173c31c4e5985360a4c72c51438c52174431d4e5da28638d41d68e5ca2870ec41d78e22a24b18a489251418c56448a89fc2450486091c801513d816a0bb40764d7189ae134c2d74d6f9ade35c42d747238b5e1824391866b0f121d9a89dc42722731e3c3c6866aa26f443c11784e9840200ba142c69b0509138e274859709c544d624085750d22129a35cc919115d1ade35c86410d6d44ce30a856d041a44c6458912f92222002896c611041a18cc895c7ff1232233a894c4ed0a15449e2e78629224217c431b512589e614e2891c4b50a79448625a86290a71447e3c5879ea23b18645da511b8c52186c31b511989e6147288bc809123a1fc288ac1fb0801105620a80bb0599444e263848d0aae108644089171151107e2108607083d444634c86d30e09443e0e281ff045d443631381f5220d442e1018228a2130e341f043b5871a0ed2883c443016f06ec10d40b3816602dc304510582f60e9272ac24304b9384e72a803d006e384a72acecd00663952881c04f01dd) (ReplayFast.packedGroup 6 0x5e41588e7f04ce395c121881911ba1c8c47a834d1cc63a7414b86d30d3a3a640038e9f0eee39c41f58e9b07564544130400784860ebc38d800704c139c61338e5704861ddc73848f58e4620640bc82671cae39dc1508e9911ea1c4a738c3eb07560f2c8ad8e3091eb0ac473f82671cae090c47a8e9f075e0984020803d1c62385474483c3061e10d247ac2671cae090c3bb915104c21f461d583ea8e47099c72b867f0cea3a7c74c8e8909af1ddc269c3c507d505e61588e7f04ce395c12181791cc60d341a983591cee39bc74e8e1f05a61b4c8e5883510762434437881911ea096c1d583ad075e38c474f82690cda1a0433a840b9d2e3a642ba87770ea109a61588e7f04ce395c12d83af1d3e0eb4718824304ba00c402291511d2e3a6c8e3913482f30c741588e7f04ce395c12191a31cde09a474d867b0d9e0b6c8d483ab075a0ebc7188e9f02f20e34205890d106a0ad4001800904ba472413f440b84862064412825d000209fa0bcc2671cae0b6c33d82431aba357c8c587d1106a24544868815104a09740188001008a00f41418e971c2a1a5c34d84810d2215d489a85171d3212940d9851103621ddc26b84d303b200ac0bc872284d33a248d18e6f063a099c72b8243235a0fd413482d31cee0d4470f8e9d015e1b4c34e8e71057109a674491ad081a102c1fa91a31cde0c741588e7f04ce395c12191a90fa20eb41d789151c623a7c40a826922a209728d6d1ad235247861d5842ea353468c737825b102a24548d48e9ca35b0b442184007800e193a8d1c2b11cfe099c72b824f069239dc74e869d2346208448a88ed102a46b416f82e11c2a3a2474d840923b946b674e82b11cfe099c72b824304b60eac744840923be3a6c33d86cd0dce097427f80452359477e17c842c84b7099c72b824304b2096c0188045008200f433d867f1d2e38c470a8e9b1d3e146489a51dd8db202d417d82cca28f451c40b51db8d161bea134c2671cae35746af8268a3b302ec304517b86921b641645163816a458a07bd17b04ce395c121831d06a20ad40578e1e81e703cc00a80f684d31a0433d8e971d36015c1349134a3af1c942d751d584a21a941a6828ca3a71a443a551a98da646a28e7ce9d1c3e472e369833d015e0ad28dfc34f0d4a455a8a4c5970b3245228d7c0af066a0ad28d4c3370d3a46a28c7c6190af5463605c91caa2eb191c373514d88f6141c248433985a210d2158d14d04ce395c8df8e9b05620b6c8c642b184ce395c8d791591d3e19fc8a683f504a20ac470a803d1d120edc20784071cde3a4c19c9175076638c48c783e885630ac48e783031d11473e1338e57239e01047188e89077610d28e7d1cf23a30eac21a8e88a39f099c72b91af22b23a7c33f914d048609848c68815122a20c48df8e9b04ce395c8a683f504a2090c8c583391d26101c74451cd802604a28acc251077a1c841d2433986720ccc8ac8e1f00e2398a8dfc2b11d120edc8df48879196221a8e5c34b059547268cd88148cc3195433086faa35f45341338e571aba357c012801702fe46bc1688e89081e104c73782d905b6385474d80f5238b144c28d8608a35f46bc74451b5896e139a8d7c2671cae05ec7188041229a0e6c00f83f5056209441218d5d1abe46d420784071cde3a4c8ac917507663a7c8df8e9b231620d4486881904ba0fac3bb87791d3246bc8e1c2971cc546fe1828434a2eb099c72b824304c2205448a883122f60aca8acc31d06660a2c731514da37e10bc744510582f6013c0d444b98f2a1c0a219c2d10865129e25c802e81bb02b406e42b184a2099c72b82431aba357c73b82b105260a847318e990d4a0a4400e801f00ee01d425383a107520eac1dd83bd0caa19843928e311d3e470c2d780410cfe09843bd881d0d92232c2608d71110e3a5c2b9c47b0ad2123a253ce7704ce395c15882931cc609441508e990d4a0a4403a8077003e35746af914d0caa1c941ce85af0ef60fbc2eb86c8856339dc12884a70ae60fd48ac8e6f05620a441338e570cba1a9474e8e990cea4412158c3f51aba357c009801f00ee01d403891751c3e1c94390839d0b5e0ac474f5159a2b215ca882c25104ce395c12182d3064a1b4c1598835121a206412d825d075601048828e30a2eb094400f914da37e0e92158c2671cae19fc121832305a602bc1588835121a206412d83b31c6207a40d4457384a245d48a6801f0ae545d6128865d237e0e8a8a6c4a704a20a422b9d1bf0741129e73b8e63229a39dc12882671cae090c6ae8d5f094e245440a8e89076e45d48da825d00620114020803d1d2e38c470a848102f606a40d881e903b215cc8e086550e4e1c9405985af005e12e425185110c1210441d051c184a244128dac3b704ce395c33f8e9f0e4246d28bac25104ce395c16882df05a60b8470a8e6f1d3602d48ba51b584ce395c3368675236a3a628a8c68b04ce395c0188045008200f474b8e311c2a12042ba9150894f129c8dfc3b71d11241e055813901a9129e7318e7704a2099c72b84a7074247041338e5707ea090c8c687d19062208415982b10c8e002414144a79062398c73b825104ce395c1218025002e00b40bd8e3100821f448df83a30caa198438c87211d3e19fc1d9825f1032206c48688fd11e2241c8e191c5059a3a2417c8e9b0e72099c72b867f0ace)) (q (ReplayFast.packedGroup 6 0x1f12006c6a90d4e16ba005c6710eda1aca003c24d0d5246c2002c2b11cfe099c72b82431aba357c07b8e7704d2001416882d305c20b7c7378e9b1c2a3a2412786d923ba02d420a8417238a001c7188041075a05d4005800d04be205448a884d072e1c6c8ed8e9e801b357c6ae80f71cee099c72b800505c23a6c1698e6f1d120b4412786d9082a0b7c70a91dd082e471433686fa801703dc73b82671cae00141708e9b05423a641688d5f1aba0b4c7378e89049e1b6420a82df1c2a477420b91c50d061bea003c04f01e9001613480f71cee0c741588e7f04ce395c1218005026a09fc0058e63050e3a64150867504b6205448a8831109a236c0038397001e00340ba91bb1c6239bc1aa8e9d1c3e1a6409c864f1c2a1b3405a804f1d363a2417c80ec800f09fc07b8e7704ce395c1438e990542096c40c890d11e2205c48b8845102a245447b884d106209a40038e93063a0ac473f82430c96192474e870306f211148bf8e3104fe002c7318005026a09a407b8e77063a099c72b8243056639bc1aa8e1f0272385402780b501da03bc17d84ff1d3619ec3734287850e3a221c9c2bd0cd50bde46b87f8850f09fc13482b11cfe099c72b824309ae3a7c33f871b05ee0f0c718804102ea0a1a17bc27f01ee39dc0038e9308ee31d213fc2b11cfe099c72b83ab075e3a7c13f877707d509fe1338e571d12001409a826901ee39dc0038e93063a090c74c82a10cea09fc4238843121a245440c883104ba00c4001803d2376385473782f7072302d4076427f88ee0de2002c0f71cee001c74984770009002e07b8e7704ce395c14982b11cfe001c74983d504d20c74121825b102a2454410884d04fe002c1c8428784c20e5c140d1991029001613480071d260c741588e7f04ce395c00283ab075a38c414088431092245447e886d124a3a743ca8461042e390c0f183ed04761da431887ac800b09a407b8e77000e3a4c18e82b11cfe099c72b8e9d04861e541be88471086243448a881910a223dc1438261000a0e5c32586490e050a1e32086430e050a0607b8e77063a0df2134c0071d260ac473f83f71cde09a41aa80f7050239dc1338e571c2a0b7c70f8139050e0a8474c86a507263a6c33d803d1d120fd418e824308160df4423890d10324784130440b800e3a4c07b84771ced0e663438d710d910e4e74982b11cfe0fdc737824f1d120fd436c82f9059a0074148428781ee39dc0038e93056239fc1fb8e6f04d20d5470f82811c2a04e41338e57007a0b7c0b68e8904860a1c12e867b1d360be4528428781ee39dc0038e93056239fc1fb8e6f04d20d5470f82811c2a04e41338e5705be0c74142c817122e21141bd4281800e3a4c1588e7f07ee39bc74483f505ee10c2134c0071d260ac473f83f71cde093c74483f501ee39dc18e82671cae090c73183d505263a7434e8281104224544768815050a38548ee81791d361b2c33d82e104d10a161338e5705260ac473f824305be00f412d825d07560eb41d7866d0d0219d4718840b1d3d05e612780b505ee0b3207bc0071d260c741588e7f04ce395c12181791d3e0ebc33f871b01ee0fd41fb8e6f1d120d2c1a38e1f1cc63a7403183d50d3a0a1c4108823122a245c40a884f072a00140ba82611c620f0c21940f7856239fc0bc8e9f0e36099c72b867f075e0c7412183991cde03dc731834f050a3a7470f80af057220d4486881910a223741cb8005001e098432782db0d32193207bc3991cde0ac473f81791d3e1c6c1338e57075e001c749831d04860f541c9885311fa209c41b8e9d0da61a7407b4399856239fc0bc8e9f0e36099c72b83af000e3a4c18e824306960d1c70f8e631d3a0f54031869d072645b4143417984ce395c1cc81790cf619d4326d1b91d350e6674e82b11cfe001c74982851cc60f54323864d0d960c741338e5704861b4c3668e6f1d36093c1a582ef22a2387c03182871046245c3d9839907ea0b3474480a9002205d471883cf23bd0e6618e82671cae090c1428e630c8e0ac473f80071d260f543698e6f0696387c03182871046245c42786cd1d360bbc32591d107250a161a391bc82f3001c749831d056239fc1338e57048605e414283d51cc60d1c1a78e6f1d3a387c1fb8699015e3a6415c88350e16243474d881905b639c2142ce9d0c92001c749831d056239fc1338e5704861a7434c8e631d320d1c1a78e6f1c3e0fdc05782b9106a24344288399072605d41d58e310eee30320bcce9d050a3a6c0038e93063a0ac473f82671cae090c4128917106623d4737834b068e387c731806307aa05e414348f584860fdc16d918a904b001c749831d11e90a160038e93063a0ac473f82671cae090c3858e99050a39bc1fb88251cc60d3c74e8e1f015e0ae4419891711eb23e425c4825800e3a4c1588e7f0e163a648a88e89060a0a1473783f7063a099c72b824307aa0a5c14088211046245448b88151066097c8be82b9075a385405480af1c62387c027872382b203b2142c0071d260c741588e7f04ce395c121834b068e387c7318e9d00c60f5414b828502f320943ca890d11f61c0a07bc28700120ae2003c2671cae05e407b8e6f000e0b4c16d8e771d360d347318297237103de0bc82671cae0d241a98e770526398a003c17904ce395c1218007121a20d407b8e770526398c1ac91ce800f) (ReplayFast.packedGroup 6 0x12ca008c7bf00211ed63da8010a51306ec10dc62704354a1e2df86338c4218ca1d3c025074d15de2e4861d0aed4a160e08228a20f189c88352458bae49126afc2511abd0a1e31782868a2b010c28a51cb848e472a8c6c24f2319455e1269156a297093c8a5511f8c5a447a139c24b04e509c61258270893f120424f44a589021292394c5630e5110561278414830315940c0426d849609b2137c24b04dd09ae125826a8523093414842c7849e0b1a31ec6290c7918e63148638851f0934147428d849a0a32145c24d051515fe2af857e8af3157c2bc457d8abe15f227ec48509f9128624084a08947120425144bf890612fa167c24f059d0b2612782c8859b093c16642cb849e0b2a29dc62b0a7514de31585368a7b18ac29e453f8c5614fa3cdc62d0f35395e1338e56874f09441d343a984a20ea21d2c25107490e8612883a0874709441d1422d8c5e08b2113c62f044d442e317910a845318bc114422b8c5e08aa3cec62d0f391e8631687a09ce31d8c73851dd849e47728dfc24d237d149e1748526a507173c88d510f8c5e443a117c62f045d12de25b85aea50308642f3852e835f007c0d74e9d837209a62df862103a63a74134527f89e6148a93ec5d524f71b1c3be5279808e027293bc1b907c949d635086c8a4e718648dc52718c5612d42d7526f853a4022936c867101549ae3af80a6821718bc0855269871a4142933c4d50b5d479e2a28eee9013202448e91e6915f22bc48c87f3039918fe314863ea4cb12ac89484cf0fff1ffc44c526390321332930c1c1231d497e2d584e6a4bb30340e6525b8c5208cc143525987860fa292bc627036e086a92ac615031635728b6c24b22d9494e74d81d291232444448456d8ab2062c6ae91310ad9494623c920d03a5493e2e181d2a49b105c900487da45211e2403c87d100d492e04392498c2a062c923c1cd14a23572458c809123a0ddc45848dd90120dac46e5245838208c404d81f2a4870a641f2524188d2484a428c90d10a148fe8be8189247b200474d81cca4771b1c38652398f0611448d15237846207043178385022e05c41138093012e07fc27452358c5208d431e5203810a480a3cfc62d0f361e7c2d4846b023614f229cc62f096a14e2919c62f02321e6c2d4853ca463161c44651238c5e448a073c0e7005d448e0939122a45f15642b6522d819a08423d6c1b70312185439987ac8c6f18a431b522b83161eb2914c43310e5480e9018151112224443f0522789561342912c5870fb947ae30b91ea8c9b064c32652238326083a910c80d10c20f923ddc01111961eea90fc6830cd548760db81d0a43702040e940b78c4e117405b52198c4e116405b51fd896a14da733c4330fbd396e30b91fc916b235c45a47e790fa1f9a44fce9b0fc120de7508e5b052e399a2c3c91d113d07561278836839b07542c381cca42f116c8f8463b8c5208cc31d52158efa39c426b52138c5a1e7a908c85d10e1483e2f485db041d483674d8874a417152c308862109da48143ee87e3123a240444f88d30a5e160c31952098b0e16141f252078ab216dc0c987330c2a15ba2bbc55f0aed48160668545029d096e2af825aa4071abc2e0808509561524268520186d647fe2208478a3fb033410a51fb8ec21aec3be51f98b5e1df436384be9ceb39d48248295203d47de32f802ea3eb045c12051ad8b7246b28f9d0610a0a3b4a8f8c27707c921064808840a3df062c10751ed826e0842897ca5103a11fd630b80cd0fea44bc106517d83f645f28f5c0cd041947a62798608a3cf1ff410851e583261854399864ca3c717cc2fa8422a3c30f0c1f951df8c5218ea8edc097012600ba8e8c1fd239f0f848e3c40110bf217c433c91910cd47162ac84890ad5217648e885c8c77174c31d51bd895622e648e88b90b2146ee3b187650cd546e631485cf0c6d21ee43e887a923f247c452c901114946c604181d2a35b062c0e851a98eae44228d1c38d2229463e3178467221545fe2b18608a2fb062410751738106073a8b6c68904d945462dd85530c6544d62af918e902721f44094e9f901a0f84430c91110c13a764688e9b92221fd273fc7610eba19aa6a4c0cd0b86020c2558d4903a616443f8891d117124164868904840308044044e7b8f121e1c3354e718ac61e1c3944e6f8abe45ca731c33d216114e608c85388af7157c30e857a9c3f157c2bd4577892615da6b8c55f0aed235646b88d49abf05ec1d04d5d83f6083a606c20f14a310cc3f943d583ea06dc1ea821a924b445c0e84821836e2082053c62d08d21e82052c0a50026029a26bc6c109ad246e40488dd923a22c6438847890db1cfc3a1866a90a7062c326c5590c99213e342874e90230e34408911511ae21aa426c38d218d080648e88cc8217080408582268f5b16e42ac87ac9093235446b8878906f1b641654833923a246a418c6c70e2d209e3638714904b12d427348218c4e10f40fe821a903322bc3ffc919111d1fe61c684008f8b244445847b3878a10d23d6c56f03a21b2e45789190fe519362b7864b91622444400820e89af1d7c31686bb0cd61e243cd446191ae2042219c9190ffd105e404891d10e1102e0fa910d07ab083c1bcc809123a1ff2143c1c1221509fe3148e7a84d316fc319425d808a097212dc61d092615e207bc5c503a5003e0458821122a))) (q (q (ReplayFast.packedGroup 6 0x220644087d4822b12f408a853ea72f07fc0e28228a6474c8c246529383fe4a4a9cac32b0f2d4d1e063934690b71ccc903819310b54e4e35a808b27231f24474538f83121844897d12f22f94e3602380eea71713b42985373819a122475851a9a3524dcc97053898576107a9c3c20507494a860e392a0924b062c2dc81f51249471e1c6844f238e46a29c2c5b70b822b929c1c1b9036e2c029c0c11704594dfe3b684cca6fb186c31e537b8b9e139a2c8c8930b2148ae30a81b924554de60fa9256a6ef171404192aea35306ec8d4537589fa18229b9c46110c546a622791a8924b06ec4929288839f12ac0e75371a2ba1f3a42dc85b07694dae9b5937326e241da9b9c2d305be3b629b8c2d91dbd4dae80e936b20294dbe16982e1211d4db616d90aea6d70b5476541af802606ba9b4c0550d2609ca9b3d36726d2117c22a8b86a6d32ddc22b8c38a6cf4d94228845d16f14d9622c844d08b62e629b1c1b7124a495a9b0c05711094d7e08d8170a6bb020c13441cf8106073a9adc6a30d4216ba573c5b30b7216d45735355a6aa3f8a23ac62f0c5a11d20e8c1b903a14d66244922ea6af1ccc53853559fa20ebc7c5535385f607529a8c2bb084922d6160866a90b722d442d485f83720e34228875b2472217c1f05183a306211299dd33b09bd4d3e0c481d0a69b06dc9a692d68403080499a41b3810207320d6c1b3002e06b2923c087248d245e2a880cd122d4d368c0880ca697175436384dea54716d49515349a316445c98f5347819a030c246888900214d1602880eca68702e401748e3824e14fa03dc8e300f600429a0c5f10c6d4cfe05a82caa67b21743f8527980d649e299dc04d11094ce603c84e2a66f02140a853358c1a18ca999c5970a6d4cc624490e0a65f116407f821ea65b39ec3cd532b810209a2994c78b08454b7e08092df0a614c9e080814ca5af07f496b532581023a72991c889103d4c862e9911aa63f07d405b531d83ea086a98dc4bf0b5d4c6608092aca62f1ff4734858725c74b8c10c5315911a1332989ce6904394c4632e874aa61f1a4424f471f8e3e1d2a986c0b101d94c2e25a8536a61307d4107530789da21ba982c75d0e514c0e2cc85ad03e54c0602984a0a5ff181429152fd8d22129297dc4ab0a594be608a802ea5ef12943468522a5eb08bc979c11d024200ba978c2010c654bbe3af879aa5db1a5444252eb8aa218ca974cff31f4e0a5c7c848d3914a234a972d2e50add4b9e91792e58d72233c31952e38b1a14ba970c44f03fa4a2296fc5e704314b76243922ea5b7173c31f52c7819a4b1a96cc4870a154b5e22b9256a227014c25141cf836e04040e78e9b22254b562d68228a5a7121c0c18578a56b4ad426752d18c061492967c067013d4b3623392cb8f161e72964c04d008e1482963c61708662264962c20d0bce142a961c04f01d94b0605980f0a57f19ac95ec4f90a6d4aee3c7918ca5731bb428e52b7840608ba889c80d1146444a95ac58d03a54ace8dd879aa56312d429f52af8372074a956c4ab0a5d4aae02684a0a55313d430452a78ba218da952c5970c6d4a8e244922f0a12227445952638c261224931922e8fff13343ff8508a5430714017529f8c0a14fa94ec227040611b294dc0bf005d4a6634884a28ea313cc29b474d8ea219543a651478ba218fa1bfce55228e0dfa94bc5e70a5d4a5633a8e54a52707140c048199032133a948c8b9115946be30b818b235d230e3dd88c2a51f1864946c5c70c6d1fa63d787e8a517016434a82728a5b13b429652818c224a1a919cd711c3e069c25152179ae2480e02b84a2a35f122491788b70f8646b28d2c5d12235462e0dc91aca3033a6c8d6517b8dc21c3a8b5c687093d458e363915b896a137a896c5cb22594546024804d0af1453603685aea26f126c6b851338d161a343be85a909bd44b630c8636a227188c9404e5988f6444a70ec54924051e7e919879e8c9b185432643d58c4e0f52429c61510a50f3633e83cc923b18bc89b49198ab244ca48bc621225924563ad92168f630b743d849118c42454212ec68104b9220e1278882921f0bb48b1490d849e45ea480c245235d23fe33c914c91fb0a6472c48f7853a3872477c24722d523ae123918a91c3093c8c048d78486456a10ec62704390e561248394872f09241cb4283848a0a0a15ac24705690ace12382b28573091c15c448d88f61232247c47b091d124623d849084c3090c130452f8c4614ba2b7c5590add15ae2ac856a8443189c11042198c4e086210fc627043d1e5e31287968a6b188c29a45338c4614ca296c6230a5914c6311853084bf090c12f4259848609623f2c8d70fc9201646b88048f6b24343da47eb921a1faa3e3c90d0f8d237e48b91a49103245c4404817922e205a46dc91711dd2276480889c8fc724043f1482f920220ba445c911111520b6488882c917f244448748599222216245ec9191179226648c8898907b246441e486f923a22fa432c91d10c920fe48e883e896721bc25948cb90de23fa464c86f11d5222643788888fb3232c3ec47c991961f223f6c8fd0fd9231648a88c48f5f24543d748c7922a23da327c8df0c9d231646d864e9187238432745eb919217aa460c8c70bd522fe46185ea917b23142f54591917e164245dc8c10b21222e45e85908f7f22ec2c844b39116) (ReplayFast.packedGroup 6 0xa42652c5ed0b2a387c175909d0c5218bc19683e703d6378ca2686f50dee08f40728715110a168c2ca86a509c21b22646c06b00ce0d7a5c0c2eb026617ec2fc843726a2220a175c42b11060baa53ecba109122e6a527ca4f087a29f2441c62d0c5e50d4441942b28522ea2441d4350c5a18bc5c48ca50f63115c64642eb85d610ac317862d08dd11c633c87b085d70bac1e08dba85d704cc18e909d05a20eac1e183c51b06381c020867f04c220548b782eb1bce0a84149829f1c0237246ad832f8d4a0c9e035829085d70b442d185a50b4e16541758303060a374c6b78e03015a1b3c15a41338c5e18b4099842b08e2427416883ab07820f0c1db83c5064e50546dd8e071b0637ac33f80410e36098440d82b718a2509439a43278c5e18b4238832726ca4d9c5c08ca4864f36ec7038d831bd619fc020871b02ea098440a9199072a09dc6e4828b110638140388dd3067a35da099d09d0c5a18bca2b8dff064e0a3414581330d4a01ac2399426864f37fca2b862d0c5e11cc1938dc906563812193c3271b8d04ce19781329bff5104a2b909d28c217ec2fc85ed0b2a0ee41e483c71c3e506c21194151b92381c6c182990536356c70093f51bfe15a462f54618c5a18bc146828b0d4a01ac1dc84730bf617e42119415284d5106a2b8367213a5114146828b0d4a01aca208dbf28bf0a946a8544185420a7ca20545d807a0982a2bd4571bc5516e1968d94a8b318b43149459284a351c3d38d40a8b318b43148d0b1a0a1e8c6845457870e5156a198d9aa8a736346c582951a9951461dc8422a89f01c414554279ab60a947004b81a84e2e02661c45f19853716a268dc51aae0a546db544da89a0a4c14c8d50a89b354c14f8db0a89731240808a68a8931b343734b818c5a18bc5c08c4708962de25c0c62d0c5e10f421f8b80a82b18b431793671702505461f54478a564442a22cdb91bc60a4c6e3544380d60a3aa20c28d05161a940358d62a87f01ac145543d80d650ee352828ea87350e4a1d8db10542372aa1dc29b052636faa1ccdb71bd20a5c6e251c9a3925072a1ac62f286a50de2258445087e2e1aa1ac62d0c5e50d464b843d172150d6316862f0872110c5cc54338c5218bc11e54318576109aa17c23b1b3550b658987a7162d50ae22e84511725504e0309412a853113c66154278c5a18bc224844708762e62a12c62d0c521e94a11c7a91a89508626586b49af318ac31780b11af1507e36982b49af305546bc53618d321ad22bac57526c1507603183412825506e316862f08e5505e316941728364d9c62384471985506ea0b862d0c5e2e645bc941988922e4aa0bc62d0c5e505ca0c8455087e2deaa0cc62d282e18bc5c0843b1751505e22b843d18a7114c6295415889e311aa09c69d050550460579182a6cf18b431793668de31bc4335540f8c5218bc11d8d8aa66b18a431781eb047543164669094a13b427486290fd8c523002862c7a717c942763168c08a12b16cc99a507d8d6a377e464882a9af3019c095432d8c5218bc11d4133863a18ac3178321065a377c6bc80b900e204ca1efc3df217241f419d90c487bf0f7c87e832521290f7e190832f21390f761ef858f07b950362ea85d90145502e05c83550595502601b8e54a31b1b64177918ca80b1a64a025407815a460aa02c675273a500e01e8e54a3071b4c192837b23060ad28c4c0632311454e1bd915301b1462634d917586520dec8c482828c8319048ba540191121f2a9ffc0ad063e0ad29fec4ab0a8e14ba4fcc9fb13f200ba9fdc72107494efe0238155277d4fe625d8536a7ef187427986f3093614729fac4db0d0e013425253278a8a4c9a7c0c2d11ede3de47c0830b061e3d44759803d05424a529f9c6830d161df28c3c66f230d4fc63ab86af0ee14fbe2e68097034607ca9f6cedf203a0b9485753eb85920b3c05a831aa7d3013434384db09454f9e17a85dca7cb0ea41e94ed78032393e01380ec9c9b393c150829b054a3932727ce4f05460a5c72f4e4f9dae393a8e6d1cd01dd3ea67228fa9052a3e4a9f1c04901454f860f281aca7bf40c416c8eeea0574f7c8158ed905b63b2a815c2dd20554f7e779903505b2423a9eec2dd21d54f6e009801f03554f6614b829b20394f5e86d908705ba3baa9eac1e101394f4e347826ea7a30104022803d1d614b962d992e4a79f1f9c46c42018b6608029e6c0cd02a54216349826ca0570b9480a50138fe610cc1055005a2560842774c2db1e853b5e14e90049d933b5c76482db05b23ba2764d02b05ba3b2276bd08520260b9476b53cb83724e3e2df938ea79300940d845dd8d1e09b210ac04f0361084e30b80d30425082e10585dd04294aee1018423083e4aec11553c79dee1db477853c5a4261e843b28e7aa787048c08f802ea783014c9dfc0b101dd4ef605a80eea77701542bf53b980aa01642bc43e3848a09241f153b7901e22944068627020212ac44585df8bbe14ba9dac68b0e954ece2f985f508491a463d092130b321d942f985791c3e1a4473d53b1802603ba9d7c4fb005d4eb629e853b0b561814117425b8b92096a9d5c2cb0db21c4a9d4c04f00a615e2274d397045a08ac0e384e8a74f46ec3d053a5821a044c01753a3816204b29d0c5a926594d762a9935ca73f19541d1539d8d6a232440f539b8c0614729ccc2030455)) (q (ReplayFast.packedGroup 6 0x38607080e5005d4ebe1cd936ca70b194c32d86c8a6db06fc0c0535f870a4d7a9b4d0a9216615a47b450df9eea43542b490de972310f45c8535989ce13843438884931b019c02380a09303156430988bc812325fc4c0802e811f25b44b5802e8003023c00080909317262c4c6802ea6a726644cd802ea69f070c04a81f2a697118c9cc510b88c6442a115c22d0456166c2fa8638a65f10fc21c8b30a613165c31c52e7823614f2972c6390b2e166c29f8605044d4ae63099358972310e421f8b90a3130a6c8c451c783fa471a916c61724594abe0dc934ea4c716d493151338d0644ca93cc4452855495e16a93fea3fb01249ea51b78c1a4b928d0c2d326d945d60dd932ea09b1714957500d8c224c22259c47d096537ce3168df29e73012c1354eb18b8a4e12750c62d23f90976121825c921f093c487490d85de243247fc03f11fd39e62d9860d25cd340e2e38d029ccb0f449b44e4d8a7a14ec25e93ae9c0f1d9473d92129bff157c8db4dfd8406089a6fac9e70f52288a6f9c561090617643af85ae9b7f171c30c8d70906f36fc41b829d0546403a6f8c4810cce195c2e685791ae206943a547918f221822503c5b50b82281a6dfcea120e60a5481f48fd9c9a36fc47e900d053e39926f1d3df2115372e129902a8837106c30449f7a7d60c4a4f5c0cd1d6127a64f485430a9a27aa4f4c9f70a8e27a26e4c4810906026c2eb84e09b8f15049984dc5890a120c29b4dbf9c9a39e48118295209936e62408483269536c63069005212936962e585788403080410d4d9b832618542054d8d9e720ebc79849f5940227d42448a129aa31ab43874d038c3215e267ec42b0576099418843ff88ca4b2a1fec3ff0bd20ff2429c5b910a5168e6e48de28b2b004c00e80f0826735441968133183633f47038d8d0b2a51546cd81611b911656314862f0b2a08f46cd4595865a18a45f0862b17ba18b45f385a30b2a37d42a38bd91a06026c27387a30d8e2f8a6c6cd511bc5360e029868d234136062a78ce09a0718a46c14cfd8b2a04cc8af85ed078e15e41e4832d0c5218bc6cd823b07ce33f46c08dfd0ad237ca67ec62d0c52340c67e87a319fd360e317942e9aa335441c294549aa317ec2fc8d511b0610dc21294169b07506c6f84d77936a26dc3354d6d8d4a1a241378013051d35466cd943302ca04cc1968c1b283635b46a885271ab21b64165801d051535b6315862d0c5e057c5ee8b6b17ce2f1c082845f1aed3546099832d1836506c2fd85f9071205940b38d5128a2359e16382c9002a501a6a8cd590e1635426b1c62b0c5e03fc0818bb09ab3359c6b64b81816a4d4a47bc6df0cd517de0319174848b091447b432d9bfe360c1968b81026617dc0b181651ac5354e6ac8db9052a371a2fbcdff1b060cb492b8b81026617dc2f683891aa650cc0798d8d28a6362c023829701da369400e870b0142136c28e4d538bf617e41e083b91aa5358e6c68d4d28a60a749b28da49aa7108c1a484269aa3354c6d88dbf053a35426a9cdc51aa60a5c6b14dc5852a0a8c6e54d839bfe2e04196813324ae360c1c4816302ca4ae46c58d4d054643f46d24d838bf617e41a68347084a0edc2144d5b82c649e2652c06b01390cb66ff945907ce516ca2c83e71b8a4ae41968ca51b05355e6ad8d56a81f196c16552b9a4ae2e0409985fb0bf20f0402883b904de108c2138653016a0d4c1654dc597024ae402380511b8a37fa95ccb81026651646ff940f26ca37143bb83e7170204cc2fc85a50bda165436086c70d7602940b08d9b07860edc70f8729094a17dc2f680a3003a008401180f5257219aaa07c5a50b2a1df41e49438a4af18bc316846f24ad4f4e02893d2a80f194c1375257a4ae220a9b3c0b5058d4d96344933580a209ba92bc1330861220e4418df0a3ef057c1a8812ea1fb1a94146509d8e360e5a703cd6d213a36e25c0ce071701427616f8de29c0f18a4317823b07ce5162702cc2f0f4e30d2701c7a717fd37fe31690fd0f4e30226fbc6850d9137ae0fe92569bd31a246f3c04b04dd359e6dc82e51bf5307646388e49703359c6f385a50b2a2e046cd83c1078a362c1728da9183a51625c0cd9b075618b431783c107860edc1e28d8b1af636646d7803d0cfe09840ba871b102a46641ca839707ea10e45c04de79ace0eac316862f1b2a11dc6cd8d9f07820f0c1db83c51b1635ec6cc8daf007a0b7c33f826102ea1c6c40a9199072e0fd42374dd385aa501a60ec70b0ef90bae2838c1c826704cc1c182ea9b93356414f8db89ab7356c6b1829f1b7d356e150945e994b362c14982a11b1a0cbc6d245a78bf217dc36f42eb8b4e0bac6cd4b8188de367a2d3c5a7170218b43178ca508de379a652c5a7170204cc84e85f90b4a18b43178ca5049a0cb40f5846f284e356c352829f052236ec011807104ca0ee41e487290cd60af41b04d7983c608ea652c5a7170218b4317846f213a372414c93351ab5169e2fc82eb0bf604cc15d84270736094484e83bd07720eec1888313194a169c6e98d951af2360e6a6829f1b1535e66bc8d829ba750e46e98deb1aaf36dc6ab82a31bd137aea07829f0542358a6e9c04700d6027414880e123ed169e2fd85f905d604cc15d8427077a0ee41dd83110626329484e85a70b2a07cc6bc8de31b0637dc1508db89b0732341af8d6f8d4a) (q (ReplayFast.packedGroup 6 0x45748b0916711fe036406f856701563c3c13083ab03264f8477e4f178cf2141c78b87d3233a1baa9e8c6790a0e00fc9e888f111e645848b3851501b202ac77e53d18dce1b348315073879250e2835c3c104d53c6615094029e2f41ac78c803f0a0e02ac06c4c39a0e63c5c83486cd015600fc2838c38a2a7018c19482829d9b3e1c8a98f949d5b4f44a968ead00863b32a96c03b007e3d3a9f6d52d27da0b7c779552d85ca0b8476f5507a06a541c9f651539f2e3bfc7c78eb5066202ac171850722a554ae7cc8f310ad23e3aa94c00d2635549e3ad83e485931b6c164552587061c3a972c18907a94a762768545020614c4912d225240947c62af85630e9d08b611981c1253a08b248fc75723e1163e08c92e5046a17c42fa853f0b56089a110c5e3044114d610f821d0b1a163c2f385e90a6a247c3cb422d838208cc11655238f161e6a333c7770d0a199c36442b38da60cec1595521802e004c1d2865d0521547e019866f0a0e132424641af86b20a2a037c06f00e616bc0f481af0b960fb2a8ec1931d5d1b7636e82caaa37062c1ea46c583fa10f410e46bf8d8a1afc73d53ff9a021e9c69f52df8b0e39a496f533786ee4cda89bc7410b9644da6f5d3ff1bd54b9611a92e4a7e317049f851338baa44ca95cc5b5257126360aa898ca69f175c9a754658dba51928fcd1fb23f14ede2a493b6a35f16e48d752658a82499272cc0391cb1546627a86deaa271c843a750c58a96544c86255178886112c65955158f164bbaa89c54b252d54463d38a24aa1f33943d38d1caa1b34243d38d46aa17096c68c5509862e516c188550785c63b2a52dca5b01062faaa82c68b0e9d540e15d8381062d54062b2856307492316462873485870b0c05f54ff8fe2074aa7ec5cb0af553ee36384e29d3b021c74e52978b0e39a4080821f043a163494b54f9836e087aa4cc0ff293153de36194f6a5f3014497c54f78d7a19aaa7ac6f70a46148427a9465232a0c62a79c6f70a4553c61ba814ea9df046ca7254ed8a963272a75c37506ee2f129fbc55f0c5613cc9fc93f6a3d318ac8f4449d893a15e2a74c0f90a75539e31584f327f2446437986ed22fd5396279853aa92f041454f52df82024b7c2c685328d5f13cc98544d18d5e1342975c60f25d54fde9fb9496a9c713cc9fc862b096a4af48bf86f3092a44628bfc66b227245fa971c4ed02024b8aa70c6c309bd537e84a89110a96339467c94dd89e63a82a6dc1650e2d40f625d853c9d333a6481e829520d9536622c81f5251115be0c5856e9c0f381c3ce54d7895e230aa6ac68d11092f9e5f087a317cd534e16d8fb4a9a30d5c0aa83108aff110c2bf482b919620aa94cc5792532387a102c19b0409533e0dd8443043d4ffe22593fea99b07d40c49362a9970a64a0954c984a2093c20f54c78dee53161c3831a899f12ac2a084cea9870d84a60c071052152fe1618364a3e306ec22c91f0a4431a343458d70a43306ec22c921904ee4882a5eca51243952ee2f9879aa5b313b496c526da4da100aa5cc067005d52de0db81bb15a952d606684891231449625e9124a9672d845a8848916ad5216663948519914ebe5518a9109122a62102c205275d4bde97b851ea96301240d548c5918a240aa41c61701a608428b8cc5b020229b28b4d483043930e606c91690dcd1d1e1b781508aff111c61c449b8e8e126c2bf485582ea00d48b88854a95f032c1084b1d888e110c58e538988564e229d4d3a901dd45268a494ad8be217cc29b85a90f354bee2a092faa957124c27153098c364c243a854a9a32a0c52a53c447088630f2a52c7031196207a989d31310e138761bb8e1ca3a715e48e98e1ea913121ca445317820213b498b8210a9470aec18a464d8b6e1ccc0fa864c8f6311743d8549f8912527aa50c7e7116d524e2769492a93f16dc309856aa5f30bcc97c549d8d1a127aa4dc27718c944a62a29128a9330dbc0a75497a2721822a4ad0e10a0e3bba3ffc4ab0ffd524e2a2852ea633153c2769318a923167c3cd548f88ca447a89ac5c7226952362e784b509c1129e24184a6a917153c0a954898306340a99dc4b50b9e4cec5ba54878d1a1a0c26f54858912333aa41ce6d029d45268a48636a90313b44c0547f8896110c65c547d8f92022aa3dc36b180151e62398424a8ef221c247452d89da161c43785890a594c4604381d28ccf194498846578cae199c3a54791801a0a42331c6670cc612143c8547599721164633547380ce04a2560c09b02e528b6560808514594bb602c92eca8e30614461546f913e0542a36c3c728d70154138546986ae452aa20c0552881519e145828d00ea0032a32c0bd059d518e36c82cca8c3092c1278310a8bf05ec1dd83a4a8b71a3c1385459820214baa2bc0670139515634982ff2669514e0298884a8a31c04081938aa89b1b6416454418d1e09ca97cc0b501e1043e08792f8857f0afc21254398d2609c2a1bce6922e950d63458748a85f046c29d4dff8c5612d46ff542b85760d72a14cea10e2a180c27c86c32565509e653808314ed50964328402a83701ac050541581fe0872a03c2af08054ffe221843d192d37aea1b8b911731309e9ac8013002a04a25bac5cf104903de21e81b71bd6445c07b4a6596ea309c0808a64a7d731d43998d00a7bf436c84783f721914f5624185610b5d) (ReplayFast.packedGroup 6 0x36a46d387ab8d4a2982372cd911b1e240215bc3ef056e134e3858faa856f0fbc7d08df71f060adc37284d31f5d1b961f78df71f063eb4366867b1f420eb446b881f233a1eac37248d79bee3e0c33d8fa1075a235c3d5c2d105ca3adc38d8fad0d9a05d421883f5072e215c8ce87c10dc61ce427f85670ad23e943439452856f19ec1d681750ed21ddc7d7871b0e6a240c15b89052332206c4919553072e3b2446b83f51f360b9475b8fad121e3e8c3ca84390f5537de3448ebb1bee3e8275dc2fd078209b26fbc6a50e16149c1468689063a0e0c136915f26ca0f046fb4eab8d4a24026fbcfd91fbe3ed42388ebc94d73f9c7db8ebf08e23f921f7c4c31f3a0fbc53586a50d12364e36482911b034d3c1f84c398dee1482535c6a51b2a364c53043ef9f3a1a946ca8d9309860fbc530c77b1203001c14880750b5d0fbe79b8f8700823e743528d951b26130c14883ef07e201d41d581cb269e0e64364866d0d0a24047e283b71f8d24061c58d8087df3cdc02086a51b2a364c14883ef003e01d40e5934f07321b247e486550cda1a141d28fcf1f8a0ecc8cb44c38b3216b43ba84c3065e2402489c81d0ad251da261c7750b5a1664261890183e60fc2476c3b311ad1a862638501091a221c47986e289873e747998a6b12021a843ba8f9d0e163eac7d686cd01523e8c18e85a51f4a010c535867900f21d4c35683831f4e37a428087951f0630e4a248bc511da23c415588c722c220bc383848d0a2a244c2a484c30ee2298261cc2e505b63adc89e8f9a94d71dd435085a51f4a1c2c7d586ad026a05740b18eb7070e30e46f482e51f0524067998fad0eea1a842d28fa50e163eac33c804307121c2c1688fab1f4e1b3428086e711e245842468515098237dc7d740a986a202a247fcdf51435169626d954888cb31a463287a918a110568e4825e82f305042958a6a81533aec3ba832f0b4a0fc40f281eb07d60eac1e083c5076e072c0bc84c109b6026420a835f0e163b1c1af870b08ca010c0548f951f323e243b3c679232d02a6021847b06be0e0c89f831d0d0223fc0548fff1fa63efc7d58ffd1e161c6c0ba80630d3a1b4c05788c281531a0402180a91f66465c7e140a98d02010c16d86cf1d92205440e916f110e0ad424680a909fe03c2232cf31008a119220ac349082a1c4a232cefb1e660d7c79a870b12023d0a0bccebb0b4a1dd41f583b7078a0f041d583f103d607940e5832f0d424e143649549219a195433686830ece1e4c2328eab008e05e41af838301d93b2616d88d69d8f3e3c7f68f091e7e3e947dc804112030b6c4804eab863a23fc7608f8f1fda3cfc7f78fa505ca235c366869d294923fe75688ff1d563b1a47fcead063a23fc1a48ec91d9a465c7ff8fc31e1a3e647d782e512013b3679a84711e853b267e98ec91f663e247cf89011e0523fe7568d8111fe04e477d8f0b1e063c3428383cc9d771dd419785a507e207940f583eb07560f041e283b703960c74350813501360e149c286c92a920d7c3368683081205e447fcead1b024f9475d8f991d8e23fc76653e59d763ab47558ecd11fe3cc48cb8f8891ff0b7c14988ff1f553b36766825f05be0a1275dcec11f1e3c247f78fa505be1a7414985f69d573aac8cb8eba9b033f247e78fc5232e3cda542cd811509433600e801501411056204824f0b5a1a0c17c86d9059a10540148227237611ba2d2c32f0eea1a842d286830d921c2c1af824f0db20fc41f581e503d64b6c86695590cd6409c6fa89a0a19b0bd46f450279f163f1c1498fa09ee73dcc7a690390762409a7b9d0cd1ee60ebc7be50cd87660eb486652c1803a005404e45a58eea0fc42d2832f0eea1a840f292c1270a1b2432a86890d0a1d9c23283eb07a60ea400f8025002e02841c2831b059a0d7a960c4db03d607942d2832f0eea0fac1d5871306920e0c6f48ead1f16372c7da8f051f423f7c480c67b04c220548b786cf120116962d287129c9f42a4817829320b516963ba955707e20fac0f2838302c6011c3508de92ab21d9c23287990b4a393c05086c9003e1a149f24e4faab2393ca7b802901d916962d2859f0dbe17c427a92c0aab31c7439283d2aaaf058c89ec047227913760f884dd014955560ba8196aaa71c6c1ca55518cfe0ecc020825eaa9f02bc8e581090fb220e2aa6c28300120ad29e0d3c1277e1382aa5c607045d087e08281bb043d552634386c8aa8f08dc8ef51b18b8646c2253c5d7094e00bc04a84e0aa8b183c2a89286aa5b0464a96554383fe089a457c8af257155062c38e6903ea4b8aa9fc1c304620444113519782ea15a438d8197232e1ce21e6c5690e360f320cac175032954f600f80250259542600a80b92a1154ee30b8d229aaf519c14686a51aad54e605c82ceaa6f119c88f54018ce6132400094010919535e25694d6937337cc4dc5535809654ce3448270aa6302e4163552f8aca157c0d8552d8382042c113817103fe476aa35c3d128d5541e02f8033026e022aa10c66f0d3650829f6c1eb01394f869038193116e201c10553d1a7da541a78bc0850a9e099a787c23525b5368e36d82cc9b4336846d18608868b09dc1a24efd8db21b5421241298a6e14ec25e81288e9f1d3c6d2874a987319e461c88ff00961a24839827107820f1c9e8906491ff19e4283803f1e2e1b3437388f111e6))))) (q (q (q (ReplayFast.packedGroup 6 0x50561fa8430a7d71b8419c936ea13b05d484e53e585a21b849f2936ea79f4f3c9f2c3c308694f3e151829502663ef2391c0b10e454eee1689084a447488c75e4fff9f860b6c7ff4da79b1e0b6c6d34ee99dd23cd27fdcfbd05b63fea9b7d4d31fbd4d5e34d8ddea69f07941f9534b9f1a0d4477f53278ce21db435853178b521df2971c503028a2a32944c77d0eba0e9291ecfb505b23e2a5a9c569247a2d4a92dc3c90bb92bae283856915d548f60678aa2a44b489454c80d31489489606580cf16ad488e7ef82dd1f6937fe16880f2892f12d48ad8dff257a125c73f4f37a41a11e2701c43d03fa3cda603c5cf26824c2a03fce03180d01ee03f807aa003400495c521580b24eea8fbc241047a070495b51f5888624928eac615031610f41ea51c9810615240a651a1887a246c97045338956152429951978bfe4bba8c9c75f242946069e79336a2b317648a6c75f227f235c3be513d88c6496a897c36908f1402e0c5922ea00322b42c392fa9ffb1d7c9654ff7836e46ba304c2030c1115be30a856e9fe348f41054fef819a55043ee93269fdb1d14a7e4fe788c64ada7f2c01d01dd3f4e30a818b04193f3e2a492ac9f931c043cb4fc58c2e03348944fbf8ebe4b327dbc203038208c41144fab838208c46fe4fa5846e1eaa7cac54525c53d1643e82109cdb3cfc73694989e8707d40668545262d1fa6aa087fc832f1fa40cb4f3f888e505279bc18f26c53cce08b934a8fcb1f9443c4f0d8d0e1df2785d18110013c262d484e09e0f17542734f038d2651aa780c2030f16119c2124efb8d3a1b4c19b954c9d9b3b34805829d1d313b3612982a31d31377e1418ddf0d653b2627692250a5d384e01c8e129d8f1874249851c9d7f235c3864eb788d2049c3ce86030c0e14fc2d5822e9c93153484a4e47aa0247043938608868b0db41a24e21a6d60c4460d4df78316021c4574dad888610f46494dab8042009c096425184a2093c2144b878382089a5bbc57f1b562e1c21d8b769b5710e42208b788387070c8a6457f887a15fa6d4c29103be00326cfcaa726ae2a8a6cbd3eb1a11364e126824f06bd182e305863688ef11dc7eb4d8182ca05641134d2f9a5e4dbc8d090769a5f407481a82d72029344e2dc81f503264d8a15fc02f23560afa5c8c61524452b961189260951f08cc8ef8a6b8be64bba532c2330f552986308840a94b708948fb4a2d83de07742d7492383ca01240ae945692270cac382490f8956171445d87c3236123de02481b091db09dc82c441783f6501a110c6271146229c4458813044101de03b828e843f110423c8417043d235e26b878725dd22061a8871490ff062489748578ba21d7c3be47af92364a2239dc6f30cd51b9e8a8929889d3063c45744d3845247d411744c38ebe1e821f7c7a90f4e30cc9778c34879b0d543529156875315842b185fd0bfe23da178c67d05e10e661cc8a5b010e02045474399945a2b9215bc68709490ace28084c7091904ce26183ef1bee0adc1e683990e760ea409982b30d4a1ddc3bd84d307662982269cd8b12010ace3e88133a37e1a941268133065e0a346b7834d068e004c00e801f004601d41f58d8109d20c743649549070a0e0c3d0866d0d0a39341f881f30b9a134c1598f8d1c6e3e3ca958f910f2a131c68942b380820acc16d8fb5076e3eca159c6cd0dc2098460d8815103e45bc8ce86e709fe03c45358b9105663c043ca8a6489a73e5c7e08e4920023fbc7fb82db098e134a099c3a90d4a1dec87e834d0f4204cc4808dab0f5e367a099c9010266366239dc3cd1f3e1cec3e0c3b71f411cee39d83e88f5f1e54645473b8e761ddc6fb8f831f5e0ecc7d68fa10f5e4bbca91878707451ebe64587951f46101c236835108de0e840e095428e771cec7d047ab8ba618fa39dc3b707d5134e33d8041122623b21ccc3cd1bee0e6426942f18ad215cc178873a87ef15a42b982f10e6d0e661cc83a90f561c2c6d44133876e04ca1d4c6a50aca158c2ff86011b2e4754146950107520d1c1db8424873346fc352870b1f2a3f4c6d38da91e16010447a832f051a35bc1cc8e47063a0d1c00f805d1fea3fb47df8ffd22b2131c09f8681015e14ac7ff8109110215ca1e6cdf707990ade1f78df7056e0f367988f33079a1c2c7a143cda37e3bec352832f051a35bc710831d068e017479a8f4505b63d0409f852b2a9d0ade26183ef1bee0adc35288d707ee0f343428d928dcb14ac2aa43cd91ae0fdc8df86a502ea09241e68dad1f323c346d788f50732010433d8ff108f63fe4280832f1c96017c263848d10fe1ebc0578fc3068e0a321e6cd9d11ae1a94146871b07ee46fc0ba831d069a0d1c37287c11b1e364435288f507323ee40208857079923d62cd890090af14047dd47c19d921b3c16d881522de23d415a80af1e0d1b9677f8f8d1f0a1b3c48743f78d4a1da43bb877b21fa0d341a380071ade01d46ce817512463adc38d87c11a5e0fdc37247c18cee215c3e087349d6f36b46d785ae9b3b0eb41d88f989247367c6ce85ae91af248c46b4d2f872e1c6c6d68a619b5e2402491d1bf0d4a05d434286831ffe3e5478583b30e360a3418e834d068e3f9c7df8ffd0da6243e05783f70572464c1cb48d7a37e1a943858f0b11ae1b2496d91411ffa3fd429590fd069a1e847f387951a6633ec3d48d2e91af) (ReplayFast.packedGroup 6 0x533a404c617019a07d44049106984706ec9db40278042009c0958d92984316a43ae92be98331edca944c17a9424f3260ac1f5201a0de410d4c1383722452608c0b12205302e785925496e71d8c1d14b1b819a45a2564c57913571d140d446b1804600b40e493d487df3cdc8d84365978a1ac41b2875f07de2c6c605879b0efe1e1c4d54a63a2aa11e24d6c087249d26ae3af87a1086e029c61789ad135630545b984d703fa4b84405880d10ce3a6c5318ac907ce1fe46084a639b12298c607c3850e29302e35883650ebe0fbc1ff8c1896371ac45638364963308d48a343ef8d620d941f78ac794d64a9a428d0471e3a0cd483b43ef8d620fbc2ec8ac9178a0fbc35885cb0baa165c42849a789124992428cc2f182a3084615860d1d3a151c2a68c250ea2308a1f7c6b106ca10b41f78c0a885b18b48cb946687df1ac41b2875f2a461ac41b28bc510a2305413b8c1b182a26ac4d686b106ca0fbc8a687870e5610b41f38745159230ac9158b1a885b306460a842d158e3042428cbc5134e26a46098c1704ee4bbc8a6878710a210b46078ac7874649a2428c3e70e8a0f141e58ac718523d640c58b1880af015c25043659836380c35888510ba22f1461a8b1b1842446c6118e0d159237dc1b24e0d978a30542228e3b14c6153c7064e3b846e451a706d4eb010a4f343f2c7e508f138160dc91b09c07306c4288e031e1e1ac42e89283178a308c58d8a6325b646e4363861729d603341198619159230ac2dc818b010207343f987f70d721f8c9178153090e15148ad8c249c0721443588c3516e6112c8dc8619163630ac4848ac907ce30446cd8c149bbf1b1c4124da78b7e4aba6c4c5bf1b0f06e490d48c78c3a4fda230c46125c11ac635888c69b0b21a443083dc98f348e40fd886b100a2e42358c6b10f560fc2358cb1b18361ac41f881ef183608dc119911b16e607d460a8a631846443463bc617019a2022619c55126492f36989847891bb237410e490f8c2248fa484c6152a35241630b8f42909b10e442648f98b72380a274c08309d123963ad81bb08861e0c1c691d091b7462c5289254918f1ac460d48519c0a306a424c1f526c51f46311890e8f7f020ca3791b08edf1c04800473988f2212484a46e397221ff4219885d10ca21cc1ee83fd063e11e2358cc2f0f5230ca350c585239d11fe1b7810309563b2223ec36f02063b221fdc7f10fe63a6c42e8833086621d4a93920f272a11e21fcc60f0c650f6e1b783d98e024a721b2d28f185509ce20383b70745077e094812e82671a1c88940a986ca09cc16e82d703be0b440548f8b22be3f62054c0a9233e457c76040a981523e1c75a8f8f1f220f640298d8b1b0e04cc71b806907b63e0c0358d5b03e21e421edc3890e6e014c33783db11ca0fe426093e487f31a6c358876907d60f149938f9887b73bfc18e88c7288e3e5a099c3d900a604cc3e842458d321ad4472919b066e0912099c0af00be04fc09943d9826a058c0ac8e371dfe3e44057805f02673e5c19e852b22220f6c08440a98d9e02a45e68f871d6a3e4c7c8843507560f141e183b71f323cc40998f8900c20f6409a81591dfe02bc19a8f9707ef1a7429581090e0a0f6e46587da87b31c6c0ba86771b0a3624367824707123e5c34e83f711f623e44288905229e236caa9909d0e6a1ce423f847d0dc60f6c1ec83f90ede1efc1fd898087ef0c7438287030a561e549a5436584e60b740ef82d107ee24241b286a1179b0f048b691851d891a8601c86790d9e1a847c8436592120fdc13982dd05ae077c16880a9979a361c6c58f871d6a38dc7c9804702c601a426e83890e6e0d9405280a100d602a40e143658d8e0d941e1934e979b0f048c2826b009638325e5c5cd1ae1192614e864892131b84a29482385a20e223e8d30d1dfd1cde02381632619192634d84c90cf241f412243f78dc2077c7c5922300a209cc16b8fc70cf20b44135936528aa0eac7ee8fe30fa23cec02183b91fa21c6c32484c10eda0fda324c76d0e36010c2b486790c921cdc26489091c821fbc0b1955503960292324c0430cf215cc1fb88870c9223a435847d185a2014463b42739f6a09cc7dc87d103be3e1416883c127763f0c1e0826b230a09b4009801700aa012c75c86510caa1a2479a8e3b0a0e3ef42b48c7910460a741488f9a90472f2c2bb8bcc8ae7010c2b9427383be3e1402c82d10d2a369c13947d183be3e1437082d110463ef48b693650fa1208e0ef8f8505a2208c6c8c05518ef0f1c1354823904638ec0ef8f8505a2457c7dc84c90dc23cd46c892231d72141c8358017078242141368fc30caa15a463b8c7987620e947d94c7798f231dc30e92149b4f0f047da4d9180a241ac7da482383be3e147da82d1009641aa3e8c3c12445077e37082d11b4e0b8433d82db05ca36447d88eb91ffe38ec023816307120c7403481df014202944c6805d00da01ac0f281f10b5e3e6c774804101523fec14b869b0506377c4118769102e1f4412f41df808e3ec40b182d128d603b2034c06903be0272a35cfb102c60b441c48d911b4e02c496081df03ca07c41b294531ff50d9626a81330b5e09d4054c0a906c9514e356870ca7d7027c00e80eca7cb433407653cf8eee0fca7ffc2d10dc24dbc17082db279e4f9477487b31ffe0eccaa8881523324fac1db8fb3213a)) (q (ReplayFast.packedGroup 6 0xf2c00d42098b5a4b320d5c99b2a6e279c4fc802283531d5c0dc88b8805b35c41e885788037120400d802d0352195c2be414d8382265a048d1f72731023e03c814c8047008c10489e7144628140488a03011e27040d5951513a506ae8d289c51b72270c43f81ab126521fe71d907d129506ae22581012632229c409896d013f07d410e408f940a288c5018989221a203c452808f128238ec4d5896123ea283a047cdb9234a27fc98c89f28047272c50d8d6514460244501801b005a26a411989ab0356249c04f892d0122280c00d8029004646946dc80ef011e21fc7df926b13ae25c409689b10316040c752487f890228044fa887f13d524b64b18fbf1299027e11989271356027c4a28959234a36e430a895712aa033424485b5125e499204fc9ab013e46946e4409f924e006c01689ab03561204014809f138e46946dc818b01de27149b989c2813f249c0dc875b1356188c00d8029004646946dc80ef013e24b44fd8d4913d924b60dc875b0c4615642dc91ad0fe222e425589f2924f26ac4998aa3124e24b449c81b91b7246bc49b49a99aca26a4511497192e203344ea49a98122276c50189a9139e25848d28db9228606e413f89ff13e637c48d78a0e9be3186c30c89451b9336e40474d6594462c64502c9cb143527f630d82352285272e511809113b654544ae49bf8122276a4d4c1c10052008c6c9812d1bf9269630e8da493431d7c1ff495d93ce1e9c513487f831221fc4df49478ad23dea49ec61123dd15b63838364812335942b689e70122280c3d48989090207ec6f889a50c2a251c4e5895d087237244d0893d06ee11e44398433245a08444fe80c10196148437b89a8928f37c44d28615003600b40148023140a37244a38a65128227fc7a19352940b37c44b049a5934a28149398958940b3fbc50749a583f6272c4ae8a05087237244d0893d06ee11e44398433245a26944fe4df19be2283c9398a1a9be3302c0dc89ce940f08c40e08a069acb02445114b8782022f32503c4692701265e11893808adb279c0488a03132e27cc4c4856d1ac9264608b8b868adb4a3c7d2856d12c2283c8ea89ff1322266a2b6d28f140e3e944b0928f141e185c244856c9acb359494781fb128248b4401889d141e12247e24d65928e27fa4fcc7a5144d27a621d9406937303a461c49a58c3a37c24cbc09111fd26561c3836493271bdc76349918c3648d24c5c23504fd25ee6818e651b7d251e240801b090a00a430d911b2506171c97b851d0dee03b2497c961010627ca43fc4810306062c7ff8a1290b340ac1b243b5a5e24c72104c01b005a00a4011935283af08cc497409193ce273c50180910412075c42c8961076a46944ff43b583fa441c43f877f25de0ed243fce3b1b7213b40fe86231016203c4c089f3114a262498c86171546120468186190306551c205892c90b321fc50d465f86ee11e2104c87f0122280c1048a1b1312197c11983b510b22c644a0485983f6006c014885913fe24be30d91de90b304d431184ff09da185c91680cd01de1ff46b2886e8cc7033476043b58f06289a104c95d163246946dc89ab128a249c4ab895512b207ec9168489100622747e241d7940621fc4cb8091128e00b400d8023005218a44c5876907ea12042b091a51b7238ec4c98991125e08244b38617019a07ec10888011006216444e8fc5091226546818dbf04fe18640c181a50e56075c33183b5137121fe43f899b134a10f40fe87a712f627e44f48a2693f308040da81bb1be6274a4f4cdf3036a1d7c21e84810f36283c2f98da51312060c60a49a58122258243fc7a7144e02444b0865f838237ca048ca03210a024450d90850cbe26240da87a710fe495421988cf212a25ee50185471b7227ca43fc62f144e1d7c9ea85cb141d197e4c4906b140642140488a1b210a072c2df87a70c22289c43f865f141d25e621994828cbf1d7c05384810cbe008c2e589bd136e1d144e7828f1ae215f43be89a50c3a4964363827713d24172048c1cb13562c648d28db9011e02444f688db138502464bc81b9012125e64e389331f1e2712048c1fb003600b4014802318162a8c4fc922d14a246c2047c01b005a00a4011808f012224b44bd8979037216e48d8808309121fdc449c893099d2b26240801b005a172c30e8ac91ae124e68d28938a10b072c4cd9085135626248ea8a0ea10b208473488cd087a06dc5018a1b0b7e0fe44ff898923aa184460a8a0f25ca060c7f689bc87f3150c1fc507d839641f44d58989185e283a83ec7a7143541ae60589889357120400d802d1a0626ac6df500183ea303490e4fff8b961d142be4ffb86de11e27f7c6191be11c260658ebc8e0f4dbc7c546478e0e191c3844fc39f8654346a14fc3a846342a7dec6f523653ee61a791568d9b232c41d43f78d9a0fda7d9d0730ef93ec605893b127453e66255848909da133c918852e9f2f22742854591895616442674f8f83f6170c24480cd031624627c2d37f293d3cd69cf82709e63394c14c90089dff049ca7248c58ade402c33e88c49dd3181428e4ec58372442275cc1a51fd93ad60e08231221538363a291349c0715147f74d938382442a40cc6150b8620648054d89831e48723f4c1f50fd247aa61ac5c322e530be22589089857111c4844c29917222b4a4f4c25a22e46c2611c7571846) (q (ReplayFast.packedGroup 6 0x1040228dd904be094c6e680e10542011c0b08eb7102a466c18a8ca51b850c5634d915285c3002c6f08041008a3764159825f04a60b8418a8d8f03d619ec6e682a11d6e207c46480e1008e1234967824d09821fb46e1467b856607ac129825f05c2019c0228dd905a2164c96080a51cca13046b5867b069e37746e18297280919ee8ad812c862b0acc0058de100ce01042af804d25fa13043d980451bb219d46e682a11d6e207c46493611bb90b860ae815501c30c44493831480170acc00580e102b6363a0ccc04d29a90386005825f05a201040228dd90cea0ecc130881d110e06640708dd50ae613146eb40e18566097c30085fd0ac2159402687ef1b86093403580e125350666005867b0565002e12f82d1008201146ec86750766098440f88c903323754170800b1b851fbe0228dd90d360a5c159804d103e232440a919b04be094c2af8dcd22a635cc3f784a509821fb23f7c6590d1a123418a400b808a376434d829700150b86159804d00d60b8404e47ed8cea0a5c763419984be0b4402080451bb219d41d98261103a221c40d87ed056615a428a8573098213fc2af819915450116159825f05a2157c9fa8dd5008a1a0440b83a91afa37444228de10ad22a8c1d98261103a221c3f785150ae613fc2608199814a43340e58199019a4e346b54845878a213a1d4c3a90565205e15988170abe4fd46ea8d8f04a6097c15988451afa35ac09a804505a2059c0ad8dd7062a0c446b98503124e02ac6f080d922ca1452422c55f0aca0794a5848179be60aca33dc1671b1d0ea647b8dd0856717f42ce85ef0b2635544228dd7056635cc09f867b07521a0c3438ddb0a3a37542708501098e2a321d4c8451aaa297414a8dc30d4a093440b8dcd0e160ea252ec67b1bae35541598d73027e017c2ce85fd0a7e352401b8eb714b2297440e854728f919ee12f8817070e373220ac3b308290ace40b8dcd1d4a355442288171b9a46fc6e18295006e3adc40a919b1866207c8ce881d110e375c12f82d10bfe17f42b185610abe16743858ddb1bba14dc36f867b056651246d594f71baa13fc8b548459aaa37647098dd91bae3c346aa803705463adc40f88c90cea205c6e6825f028a04fc6b58d73060e376ca1088449e1b355401b82a31d6e207c464881d0f9219d440b8dcd1bae132c045805f00c235cc422cdc31f721a5c35a48179aaa00dc12f82d1053e3adc40a881f102e466c46488451bae05246ee8ec106f6370c18e90fd1bb219d426593609d8f1a6c35a4ec18656532a75bc25f05a2395412c867f0cea0eac6f0884f1bb130ce18e834f1bba504c6e140bf8ac21594126806b005e18042fe8d5b013a057405f48f78abe15941e188f68f6727046c7425f8f66097c6a48df50e56164c2cf8a5b0efa47ec38586c10752278ca888a1694b730cc52d4ea582be363a6fac5ff292135262f785930c6d249e1e28d488f6737843d98dd0909f158c2af884e85c307ac6c7425f9b9a374412f8de1078a35244938dda84bf37341b282df05c235ac6ed825f05420a4c14f8dd91b860cbc6aa425f84be0eac1d98df51af9097e752867f1ba2097c40a9199086a0edc1e18dcf1afa50544d84ea58abe011401e8dd51b0635aa732c0470b3a164c26f80a29c27132c6eb4dfd862a0d926fac04f2a5d37ce0b08d8e8aab17f42af85ef25ee1282246c0470ac2159405894b88843123421085548dcb04fc37243f782760fda372c5010dc937c641587049b9308c40b74dc5a15e3b7c16e90769acb1a6401b82a309964e7472a4d498d1647c2619c7691f8627fc3d18d04985316d48e24b1b83064ae252dc9ff1a1127e60af8225047227e4112815f14b608f42e994ad0c6d28162d48536940717c429b4a01898e4b8a4ffcfc30f4e1e946a049fb8a9e3a5a4fcc22506a211ca4facce5091234023a3c7e50e8d27b65b387a516d1107611c823d0ba618da20dc41d08350fde03183f68dcb0acc263916111561b921fbc34101560fda4f5c2032651275e8b880ff292d0bc624f930f1e19010e02182f091eb16b447a49d5867a553a0bcc33102f1274e01c9400939702c4a84492d808a24b24e3c5c503a1073e2e181ce938b1e2436f460f8c1e30ca4e1c5b920150ace33c82b29383059c9f649bf85be3c62248c681092126c61d8909c935701e4709456f8b7215ba4d4c4f9261515ce33e857293371844a9d4997809641ca4b8c2ff26c91b7618693d2817b02f436e496d8c3a44da4b1cdc5003525661aa91570cb6502a4abc01b23f1255623d9346929b17149b1494b82ba5342296c6230a59251630992a28f6f03a4a6347b188961ec2248c045092111d623a828f00ea1eda1dac611076924e68c08910926f06ec60a4933808e4c32497d3d106360d92496c6812646097224ec61d0939249e17083648d431a847d683251f351a86195831f1f81195e0e08469024e3adc11785a9253d06461c6844f03fa06ec97288490bb61a82011c615018e0644106401b80461da46fa801a83570414223821c8037008c0d5898903ea195c50d8961036e006c507887f8c2a062c60691ac80371da4240801a8caf286c5018023035626244df85d303ea3e944f389f91282523c88d8101294e26dc4ff836f0a8a2c6a1e8c5b70ab2188c2558c28839f15240e743cb8ba608e20d5c1ab137d006e2e38d031b7e) (ReplayFast.packedGroup 6 0x22263c5886b887a110c64a485b836a15843c5842f0efe216c4358cd519762046408910c90d715843c5842f036a216c0fa85f30f52193443588e911122bd2474c7a90f161dfc4748cd3238e32da474c64d0f161dfc4748ccf238e32c2474c8f30ba61e1c2f988e8929b241465648f38be6477a42dcbbf0f522eec4798abd0ba61e1c3c585f3177e2e5c1d18b8f071a216c7e888e9176923ce0e583ec91d3078c8e94889a51a2bc2435c1891299206e19e8402866b0fa42b0886b03ea206c1b381b50f1610bc3bf85ff0c5a0fac2ec846b16ee519c82c8bcd0f5e11e464a8c3d10e20cd4a124887866a0cf4831486b836a1e2c2178787172e0e8c5c7846b1099213e2b081b50f162e5c1b3877f08f221c443291a3171d206e0da85610f1610bc2ff862d1036213c4438b7f16e210ec4354887909e1e1c3c5843d110e0e8c235884d17a9221e3c5886b88d6143a427c78b188a2f5c5cb844706d607d45e69047068242c2422c29917f5206ea3383e90bb20faa40bcfd11e760ec47f1480586221fbe9b583648fa70ddc5e447678b763462337c3131a5e0d922c2d3d106c915e694781ac87e717441f941b5836a15843c5842f0f0e1dfc1d18579086e11a43e987670cde311463291a3046621a45658e9b10c24abc2c28ec48cdf19bc6698233046a2b5c53d81b903120dbc23c887310ea10cc74d820b23620334663928319911d9e3c58561036a15e421b84690fa61e1c1d1842f0f521fbc11888050cde276c4ec8cd515ae369c74d88750ecd201662293cb15951fbe2b086110c621e2c0da8579086e11a43e982250f0e0e8c217877f04821fbc6228a6d03f60e348d18f1f10d607ac40291ed1cf91fbe3c587ef14f619be1c6866f21951fbe3d486110f16180c3bf85ff0c5a0dbc23c887110f2219446a91a31222335466385d91d422f5ca338ccd04ee040c78947d38f16180c3bf8c95187a1f4c56a8233046232dc53b836f0c2207ec23c887110e621e4432843311aa105c5c8922d12220d946588ca91326329a3e9c78b192a07ec3e98cb7046a29dc1b7847910e610cc5c8928f19611f4e4e789cd0f1632543c386110f5245f465d843310e61d9e26b8a628af31e2c0da8561085e1d9c1f482330f161e1c1d1884d196e07ec2f981ef03c615e421d8c3d24d632ec2de91e523a632c22bcc78b0f0e0e8c42685f3218e3dd40c983ad196240b48ca85788ecf1e2c0da842f0bfe18b464a83e90466334c0f787a919aa49ac6228bd728ce110447641b58f1610bc30381b50fa61d9c11447d38c0e1e243c58469188a1ece7f087b3044e1d9e0e083e8836b1e2c3c386070746158421787890ece3f441c681b5044e08a42348fe1187a1ecea9c8fb5066e513c7d041b5836a07049c78ad48ecf1e2c3c383a3085e17cc7e8838d196e450c8ef83ec8cf70d0419b8f1f2a7241fa2b0c78b085e1e1c59a83a3165e10e41c690c7219615845858469164a3f44337c439071a431c1128f1f06620cf423c83fd0c83219443845618f162cd41c684390efe07f4200846188c221aa28ac2a32011143e82c90a705260a6c14c902d21b254d474244e588c64bd2246c1eb01490ea635d8a5a87330d9c38942f985f20d9218ac2f506c90bae12785630ac20baa184c30905420a7c6b043099a9e0a946de42eb8db2487a170c6890cd50ace36980310d3220ec465870284bf098c1b2404586160d92018c325283d002e0058db30062012c6e885fd0ac6157c2b285ef008a37541598d6b132e378447b83c11afa516c2b48ddb0a4a141c63e83b1074a373a05fc04b27d901160058db31ba21a5402283090a1d01162af800b1b664bb46e885fd0bde148c18583c1251500c66e8825f1b9a002c6d985fd0abe17bc6aa8031039601146ec82e1054a0acc1858d6b1bb6050c05f850713a501160058db31ba20f046aa825f1b9a17f42af85ef0d122114a998de1230a45b48ca946d002635ac1858dd50a4a35f46ed85070ad22fbc14c8d6f1b8500c60058db31ba20f046aa825f1b9a17f42af85ef008a1a2442295331bc246148b6919528da00c46b582d1061637542928d7d0286376c283856915d6145463e888903121f4c06f4045801636cc6e88d5504be37346ec82a5056635ac17082d10616376c33780451baa1324a8f8507110e23cc47486410d6901160058db30bfa157c2f7804485c33764159800b1b6637441e08d550b3a164c9458dd509ca13241758927288237841708d7c85d737546b5825f1b9a17f42f78ddb0a4a0b8c17542e19aaa002c6d98dd107824a2c6ea84c904be3734152855f0ad22faa159c00b1b66467c6e8425f801636cc12f800b1b661ef46f082b3001636446d942b3801636cc1598dd90d123aec6e842b39afa002c6d9915f1baa15a41598d55006a16742c986ad0992139417081cb062a35ac02886dd04d6376c1d583b90ece373a18ac55f183e17f42f780c1062a147c686431581a62d32170c59d0b260acc35684e51aaa375426485fd0abe17bc1cc8d8f02ca35ac6eb851f0a063432159c00b1b660acc79c83c11ba10ace0058db304bf0bf46e840bf9baa011629192ec8017002c1d48d7c8017363c02080451bb219d415981eb0016059c05284c1017e370c14b869b273a3ada05fc2b302ce07ac05280450b3a164c05f80e1809a137a005c2b303d60b846b9800b1bc2)))) (q (q (ReplayFast.packedGroup 6 0x235469484178a9618ca103cc5f05860d94226820710ce21cc8978d00840f081c3bf92ee85871bdc1c38712840f113420b410d83224bba071c0e309ee081c08682c28e771bb439d4dcf8dee1edc1c389b901d21024a5447b7937246543db4dcd86d61eba6e2c75b2431370e37b92c881cf045c0b680e301cd36f621582bb1e0136ce065820a9b5b333c6d38dab9a7a1ea46804da7aa2a4ffa6c7c0cb1b1d369612a8eca9b1f0dcc76f42098412463a6c2d0f120660b94778402da2f200b24cfc5d3046607040f9499d8c3647a2498c931133a154c4cf46098c5e0e941d095010e4e18226bec3a51ee52f169b5831117892abe9378e5288c30144a99418f88c2063c5574d7388c64eb26b5cbe518121e9c6004be78f4e322a03fcd6b00fd2f8e5f38be29ad71ea43d28c029ac32fac10a42d385a60a4c6aac2951ce5109e2fa842685bf40e485982df1ded35261d990a482d3513ca1f81689a1b004c00e80f4998f018434d9392990342441988f1a986f121461b484b8d4a53023ecc7d910950b5e16b836498fb0e741f64c7b8736469a434c40324a621a235ec6bd0e292f3605a8bcc98ef165c98b4c6f8c2630a2169d04305a6411a61bc4830a7e006a619c1f5036e3c2c7e94c1f8c4652025f7d0b31dee0b5484942d79b8a0b5c5f782d51de52fbe84782d785c60b5c76c4beb804a005c07a4bcf8652410a5e6c04701e90b1e08c853a81770b1ca9880bb044d2e369ad86c896ef009400b80ec969b00549e443a78ca619541d382cc95d707f493692e0951b0aec1b24a639f520a5c14e8e36924b2b2c61e8b7f18be24945924a5d8f0e1c743ce49eb801a510a4edc5f50c75274e328865b274d26f61ce8728843318742e58d70841b18440fa87f10fe63a6c734843311a20864106813b0c6526ee63b931e93271e2c70347f583161fd48d6493d819a185c7a248f390fa52ba476cdad171a10e45ca48e98baa1d7c93d485b9b7e480c89a484f83262e4441bd131257120462e188911d364ad23d9c46713d51e6605c812c8f133f2c72181431d851a162ea83e9078a1df22aac04d0aa919ee986801327450d6678183588a2b145473044759e1624f2230c19303122b7a19ac5cb08c21d043be41b58a8e3a720c7c18f167d06460da81911689088e0818b2483231e640da878b198210bc11187870f121dfc1d18ca3071a432c0c8843708d244544088c5083231e640da878b04461e1c0c881c10c0e17cc11484c30669088e0da8223174d118634386851ae1088e3cc81b50f161dfc6608461194506461118799106e06d45d3878b198206240c88ca2844720dc3cc81b50f161ecc2178d05109e1e2c66087870f1217fc31683a319460e3486583ed0ebe130c2e884690446314433d847520a1213e2f9914307d921369168d22906f06d45714461889e11848d1433583c60cd468081930e9a10bc6cb8f7c8f671e2c66093cb19451e660da8c748ac3005c050441d8c2224420dac78b085e06d420e8a710ac2321c3cc87b30f1626ec4de87870f52322426b8c0f08d51ece0da8561190e1ea42618c888f331ea4644878b0f12181c9358c370f6608c41f44561836a107453885f3246a06d420e8a710f1631bc5c2843d170a2ca47d28acf251e2424641441d836a1e2c6378b2903f6180c2f98799083a11a46368b85221a202c40684331d3648b463f8837190e4a0c2b08c7b19124ddc9908ace906f48b463f8611295e08441b280c129e515860da8b290f1631bc0fd8799083a11a45c28c6d221a202c219922d234a31fa20ec1b5026a1e2c637842f0be615845c2843d083a3f5a2b0c799036a49ac64485610f52321a2b0c5f3237206d43c58b290f3249ac2f9863b159e31bc3c38c7b0106492464185790ac11e660da81350f1631bc2178c370876213464387991fae09045e787a91912176421688ed18d91e660da8b29186e0dbc3c58c6f087607ec3cc8b8501fe2f323ccc1b5186e1e2c21787890c0e1ecc0da89bd0f0e26ec594884d190e30dc63687a91912135c3cc878b18de10ec09a81fb085e1dfc2ff85f30c5a090411185d922b211d40f181eb179e0d6440b8836909b06d461b836f0f1631bc21d8135165207ec2f991492372320463d81030a9212ac7648c7f22364df42e98239046631b456781b908f221cc43a84331d3648b48d88c7f250631ea40dc36722f5205e13b905924023e84438822510ca206c7894475801a11d2408c67b1b09145628a905e8e9f476c0f945618b8e474a19ac5cd23a50b860e0823304510ace2f98638836b0fa43c582b3036a10dc435884c85671e1c3c583a2836b15840da878b0efe0acc5ea8b7110222f5a159c85b0bb21d7c19a878b085e1e1c3c485ff0be618b415981e303ba07ac51693d5000e0b843a7905f1cc20a8c3be835920111d3e2b0885b0f1610bc2f9874f053a0a6c14b8e731c56394c4278193232a07d43d78da519611d3e3af87870be63a2c14a877d20660d668ca86930e9d0b863bb935b1ee6092c17042b38ebe17fc7eb8fe105663f1c1a68fa106b23f743bb881726aa222602a953286b31ab414e82970efa39044cb8f8a85670c74316879306e222247d0835906a624047828fb50d4a02bc1598fdc91130a6414d82931c823f74a9a8f8a909b06d43c58b97085e1e1c1d1884d171d216e0da878b10b622245cb8439171d) (ReplayFast.packedGroup 6 0x9f60c584490eb6462c0dc83fa82ef11243ad918b245606e446d87f10fe63a6c7a1885d10661ae433e952707c209f40bb48c18d3e05da43ec44508f11e060c5918b14a23f9a39ac87d24a91b46092912480ef16bc006807682ef1c6c2dc86250c2a156446287350f02240c3cb91990da20e5c0bb88c09fcf36cc1b24fe58406118c9a84fa9824e3b12325c64b257139263ad8625263e06ec098487b9a4e2bec68e86e3837246ba269c20308c6134a1fec38d03f61b8a157cd5d0ffa217443283fc81770d9415780ba86f307d48868379295d08361068cbb1f5221ec2e9820d1c923f945538bbf223620246924fe594ca3ea2724ce4910f5246e8868443123539267d28fa88df316d4a5a46f18df21bc2631c23324c121ee7f38c63041a21ec65d8bbf03ea44340dd84431cd208044668a23154e0e1c7248d250dee1c4a724ca2111fe16cc72483f91a3250a46984bffa91e2ffa631c20d1976083443d83651fca3f9c5df81f511da185488681bb101639a4100843310e2520ca578d25154e1bb47f784648ddb288447f94ef070a34c438985470de61bb468c91bb0d7a4cb25ffcbff18c53f961068cbb291e083443d8fe5221a110c734887106ca44bc2324fe5841a2efa7ecd4c32855324e2a880cd1b6121ee1068fd919263f9ca9b8c3b197631a443d8aa706de1ce4511c54b0aa615447f28d3090f708345118a210b663ea42b382311baa0e1c692952d1a620fe446c887b1fdf48046024fe7841a3502649cfd9041a3504a9b83651f5207041068cd5086231a40fd82af017608c45538c93019636c42a985511fcb3464a6e8d24817702ec7da4fd99f5208346a08fd90cae006c2348a2107064f1437a87129fb33ea432b8a07041a0d94a478c93954e34c466a80cb0a9607ec6d84bffa4022ffa621c4ab0a82498a61dcc3b192611046214fc38b7232245df81f51b1229445c84fc18c3649fa7d4c20d07e13e6e65d88db19a93d0e30a91ad0d971b2c4e14f3b85963cce00a826e987710ec21c8c3a9e3f3cec7ec85691fc53c3612082089d4308940b94e639e3a398c83b4c458f42484c2d6954a95a74b3423385ad256d2b0e2338203085103be02390cd01dd08366eb820c868b040c1a24a6394c63e82189c31308c20c5a55dc01f037e4c6a106cac70419205e9158b8e841b0fa440b81f515761d7ca8a879b0c0608343d0843715864314a5b8aef0402154c7508ae895872b4c56188b1221908362dc818b036e47548fa921d041a324255dc3e9102e085c3af95150f36258c3c38abb08d61e8255dc75f0f4210dc484895f145e135c6074817902e2aea605c37108f12b9e7de870e902f3c7c7868ae70e560f143bc842d17ae2b5c5658ad5158a07ec21d827725de418c3bf881697af48ac42981fb19292b9e4b1875f11d22b9c1548bd715ae257c5658ac515d2235c21d836b0efa1ce42cb85470a9a2bbc3a88aec97af2f5c5ea8c952496329a5ebc18b03a206e474d8c0b10ea31149008bd685530aa457a4f1f8ebe4b3455dcabb1e1a3c7a55dc5b30b722aea78fcabd16fe2e3c5b8818b1e33074490692009e1b49aca4785338a662af2785ca711b3629da182c30506c93c1673d92ee90fb10ec43e43fd87ba0c7c1fe46018c02089a781c5f5044d3c066ae922924013b260c585b9037207446058e9b188a21d48ff4ec794f6236c53b4d3790fa2e42665c5d50ef90aa666988db196d098613082a890ff06dc0fa887e998b21f46ae4533972e236c5c742e188d218ec2fa82e0832f34f40cb853318be2ed465881f50eae227e90c8bfa832f34f40cb8d012a6e227a0cbc1971a7921166d58d36832f2bc46808845032e227c6478aa3199e0dbc8a481fb087611e4439887708661f8c9168d21250634a46888103010615240a84c8f846a48d431f85f30b321e6a422c53318bd177e31185c526ee152425587f10b0e177c0d445339a7a065c763948f1a0214cc5788bb5199e06dc410843d01ee203465888610eae468442283e48a67523c8a484692482029c2f986070b3216b48dc9235045e446c55180f91a42185c0668af10a663aec4008e9b19624ddc68845339996323c2998cc49d8f3b1c69e4e958372111492848eb8f0610fc0fd81b903a61fc43f98e9b10ba219421988752a4e100c916847904ea0ab4690836706be0d74112937c8d9f1b3c74a88ea9d8f340444fc7a51a7d14ce9bb889f2391065e6d58d3881a3040c29940c5818a03440cb4ec583823f9a75dc1fb04213ade11a8f329d4b0a4c81847fb8ff6225227cc4f90dbd3a169de83129cfb3ef43894e678dea1b0c38b4e6580263f92721c54f000914b62a2852c9c2745244828d289c0f2edc65994d918c137ce3018605084537865058a0f0a9a150c68894291a5137766c3933d1825376e0fd948282a7082c73381528f0b0b2497746418c82501a257c5e10f0a230c0de84af1171375607486f7070e26e41188dd49bb30dd44794207840e4ffc6d58dd78ebe1e6c1f381909bab05cc9fa87169b5b21948d14aeb99624b845da4207840e36b469081fb0c220fd431893ff196236ac261926b25de10dc11d8bb50be61dfc30192e115d6202c156843304220304291851f0dee10c41b2915f247937463c18d3e840f36b46908dab19624ffc5788c5f040e2a8c22681b90b7e1844680836f26ba11e4688887929ba)) (q (ReplayFast.packedGroup 6 0x460088cba90f73adc553846315ee3bfc88d92831a62166c68c8549256e020c0028f79259e370c21a41a18342000404f913d177e174c88d8d251f4a2a9c4048cba83430684429c001041a351a41bc5b50a823e621f1c61b29e506860008af707c632ea088c111046e0704085858f003606823e2cb1b133d1ce631193068343476c01781a1133d1b2e21f844b172916ce0fa81fb17290f8e46d83e2813f08344ff8001800216cc36587390f8a469471d883703ea112c4298b910ffa39a404f80f903ea2e443fe85871cd2366c7858ca91f2a213c6569127194d214e41b8c6d1c76469430a81f5221a202c219821118fe03345384837970a2e3c0c98e3b234a11145d78a4d019a082c219887308f220be1bb8b708f8b1b2c00087390bd21e9c6438d9b196d0de60fa910d06f2202c4bc8a988d9716cc000820d0d951ce61f385b28d970f9c5e18cbf1b36322a32fc7610eba3ef22d9c001041a1ce436585b3157a2b5c3d38af50ba218dc2f891a515da1e0c22581f50ace197c56a94b7221a202c4068c1f10c22b145778915285e2492365c6cb15f51ce6000820d0b662bec55e8c310ba2469431b85f30bea2bb422581f50ace2b54a5b8d9b0eb64434567880b101a10cc4308ac5290624541f08365124a0e2c21594308b67000410686cb185e1ce48d280010b662e3a39cc0010bd11b2e2dc818b0c2a40045e145e98f4e2eea2d9c011175d16862d08c97087630fa2d0c4410872311a20bc445087e32421fec48511c6006a0bbc2e51d7900060bb8a6502ee083400085a10bd21b2c1fe87a70b6618546458cd9032607ec48b8d5d1a4e10cc77f88cf082e34d2365c5e90d960ff63d38c8b19b231ac21d83fd197d1b2e2f487a71556289451392368bd335146698c8718f232da000c00102ee08342d086cb0f4e18545528c87196e064c3ad84450e7231941b7887d1a6e21c443985e9106610cc35c87971fce082c38080c1019a34b469186af0dee345429085b525b91ce665b8445190e064c0e085d90c5e3b14231812118020ddc43e887308663f9c1c1942b1bca1e42365c5d90c2a35142d98aab197e322c0c98c0906ee1b2c635844124021ce443985530a961ae468e8d35245e1b1c243915a8d970ddc64581930b6618547628fa901f234d42a586331cf224e446c84871a3a1f9c363933902a116861f38176800305dc10680011d6a04647db84370d3e080ca9f828b04620f9c36584770b421e9c7d08c011a5a319421a870106d60e1c82746cb9a8a302469a8c6b0a860dac39c469f9a4e1e9c691400182ee3edc101953f1d6a0a2c08c8231026a072c10683e71b9e10d47d08fdb0d3e1b2c04d92450d8e39046c88fdd14c61adc9c880008d9734742d08ca68d3f07142d08cad0a8e32da2d0c7a729363002154ccb9180609dc63341c59a8a151c69a417782ee2c648d2820d0c2a0aa40e28afb145e1684576465fa34a2bb430a8a2f0b432b545628ad7019a11141bb848b83f63d12158c54f010a4f320e2cbd70e56071410682b1031646942d080110915168666488db19510ac68d282b10e5607140fc42b1a456214c0fd8c9685530aa40bb85a105620fa2259c193106e082a158c203163246942e88567056246e436385f315da28bc1818743077a0f1499d842315de118c1ed8aca86071b1c25942b19632469430a8aed05621cac5178ae9158a153c6148377010a305a158d1a516322bb40528a2f15d22b1406684890a9e0ddc04293cd0fbe4b1c78b82b1000a385473b818307a60c0c1c445a18552083457d456fa1d240c414b905c89671df42d48f0709be12c60cc870c8553062c0bb8b19234a0aa4395922b0ade22dc4038a771cb632a2154c177234a08340e281f9234a2c640e282a88917329ca1388ae87c718942dc8559245606e48c5875b088a3d0c3f887f31d3622e423d867d10ba20cc35c952707c623041f042a983160aa4654848b019a082c4008e9b0f8a4ae40d98bd2891729d46fb8a528553462c22280111d362fcc54c88750cbd07e643d8cbe838b062c2e886150d8e1df42d48f0709be01e424386cb0399019603c8824802316e40c586250c2a156491581b923161d6c22286e31e861fc43f987c3117611ec33e848b10ba20cc21983e12a4e0f8c107920f0e36019434f81f903ee1e5c00888c30dfa12ca0bbc20d02ee0aa40e28cbe85571ed48a781bd0962222a0e2c1c505531e9c15441c599b2236c57d417787d2083423b820d038a0eac2d081770c2a2aac57d81b923163d0c3fb8e9b090e20bc4688c0918d635141bb827726560204488854b0556543c69a86ad0baa456a2d0c20d038a0eac2d081778f4e31940bb8af48b432bec91581b923163d0c39587f11d36121c42e887518d63024220912f04ee0d941f289b90ea649f443d4177943228540bb41c5838a11de7ff8cbe838b118c5288091024e006c12084d3038a071c2d6859b0c5e168422287a7142e2bd4979818b24563cf439583c307760f1c024877d1ade11dc9c492bb1cea30022d0c5a10b362bec0c5922b23161cac3f991fb086623d45558fe71f570e0ca154a5188c6134c3178117070a240c3958a511f563ffe3d38cb69f5748ac618c7a715e9294631784d308c6045c1c289030e562bec9158cbe920716842cd91fb11ea0d8a462cac506e20d921fdcc3106e2300a08cc1191f55) (q (ReplayFast.packedGroup 6 0x21cc68a84330aee21320e2c41715e90196071800100221e9c0d081c5196e172c101844507ce2a9450b8a1b190e0a1c632836f10fa21c4439887510ee20fc42e8433105a1f8c600827707ba0d1469688c71a460334158820b1a2a0eb43638065054d0d163808344850f286c50b8aa51f523b1469680f90a7209a443e88770fc64814691825b1a2a152499b8c0084d30ddc60042518406118c12884e4838b1e4c23b81a107d22bd455285cb0e8a3004040837715ea111474a84790b8621c468a885d0d8e304c3be8c650b5a134a0a7c43908f2331443885db1b59038e07181c508ee09a4308814f01c607140088aab19b207ec21c8c0906ee11e46628f4510f2060c46a89112a1e033412d8d2684d3038c6a281c5802207146eb875f0b9609a44e789cd07d21d1489f426984d20fa4308875f0b961d14474877d050e25844af88d6850f06e49ae89f113e6235a134c96307d21d7c2e587450efa24fc46b41c59bae1d7c2e583e90e8a1df450b8a1b11ad038e0a780011a7e00040088aa301c632c410380cd0c2249ac66781fb0872317c1b78f44829f053c7df8476829f00040088fbf038a0a1c1348499019a15441ac80f90c1231ac1b7814f0fc621dc9008c088c1303e47d48d35241616861bb8c0886b33efc24c855104d2185c0488ec5086e31ac6048277240221c443c885d11aa482431942699f7e126457d860f181107167df81c50b96157c101862f050e184424c895d144a349c463896d0c3a34d40ff854b04d22bec0e08eb90b5e302400385a101f201cc49c89572a1e1cf41ac86c704b6078c97445a18a963b14635810304ee3c52134c1b904d24d7403c80e72a1d14e60ce81a325e512667df8aaa850f3efc6a241ff8ec239fc89c92a8838f12642be41c59f7e071a008cb19002200040e281a1050e1e4c29c8c3108ee08c42178793088a3f5c23689910bea18140ff86091fa21e9c669838d190d14e61f38c30850f1e9c10185cb0abe1e4c3178af5038208c408c828727de3ad4a9f94670216006c23b8a17180231940178277033a4a4c2038fa0838b000400885390f4e071420bc79308ee334c42f8c86838b06843c984771436300420b81c518c9105e3c98cd30f0611dc20b862f022e0e143a28c0119a607ec0dc8a170b9647ec2af85a10eba39f43ae8a1719a60d94605887308661dd46ed870f0e76348a2d0cc0123f61df448086c706be345415685c3010e21a229cc0110f4e14e40e583e88a73000400881a10e8a072c3c984770b42319460081c59826484490041a18f26054e9ff8d3880232c640d080110002266c0e381c51a8a349c66c853904620f9c217815317cd14e657d853917ce4f2c23b453995f6172c3a2847718121b2c29c950f18d61b1c607415388ee054c1c689911fa207fc1d041c58b96157c317864b0f6e08c475a9467181231ac0e284768f6f0fa4325c5cb08ee1d141f38afb0c96349c60485a10a7231aa371c6c70e2e197c3be46cb8a9a3a7229cc5bf0372480478c887510f2060c74d88d51c3e074c1fc85f1010e34d429c950e8c9706e460185a118ce0aa4220920110e221d442e8e9b24120f940e98753010e1df43638d168b4318bc08b8463070a240c26941c7a7fe34ea0e2c27706d63e847ce83870869068600881a1021a172c3af874511d21df43608a6b24650686000899b1a420434000875f259a32c493583e701c62bc46678c5f03f610e45fd920106d621e47a288d501a64a041b283871bc1038e0008d388023000427f89fd034200444fe80e3038a10bc2d0895d17ce336451281c715f6070411892370f6e02ec63541c7921e01e4073950f010e30220e2cfed0e8a3ae40c1857715f63514308950f19b2491c60440e38b96157c4fe862f01c607142d08be718d611dc32582311f6e519c6048dcf04ee071a325cc6b08ee2bec0c485bf1e3235aa2d0c9fd1a89071e21a8fa0838b080c3a28eb908ee15dc5648afb1a8a1844a878a251812231c0e28e9c834327f49358fbf034204342e589631fda1d140c183bb2326285c30889d9136a268c78089cc834327f427f809e82a711b42d08fd681cf1b1ca5540e38c3a045c0718463070a30dc95b910f038e054c017915101cd054e126824f06b5027e1038d388023081c69d4001813e054c2e9911b00023e9400881a10ace214c5538bbf18d234940fa836f01fe0f6c0668f3f1a6239b4407854f0fc634640a59127096a01e4613420d8c2a192a0a9c011000221ec5df4011813e29944298153000234940088af682a7083404f861b0c7606840008aa715ee31a41b792831a32446c2cb81530ea234c20a9c083031612ac2a4881902a6121c06080cb0a4209f637b8364841b027c11a937d1e1e06840008fa5041a2bdc634827d19750836000820d15f2349c68d86e31979068600088bb0342230436586250b66027c45785d322363e9430a8559177e2a9c66a8d250f0624149168d310ffa39a4437821d09d653a2460c001034222ec2d9809f115e174c88d8fa5041a335c5e08aa91a4e10f4482922d1a661ff47348637043a17c4a7448bb813e2994457c1a100023e6c57b487b90fe2bda427c117246a08d42fa863f0b36089a0d0c09f10f6174c88d8fa5227a06840008bbf154e34940fa884f120a34646038d3090f706841d58567035a064c429809f00022bdc7e1887b1a4a) (ReplayFast.packedGroup 6 0xac20e4c1a11c762a8c8d28d210392375c5db41c9901224146599149195506860e481a1251e2ed40fa8cb118be1d6c44f41c983424a3c5638e0718c232cc9268bfc8343174431b85f325de17d42f8928f0c16469469081c9176a07d4a8b81a1141632c45788a0f221a26ec972880b1546320c21983850e7e520c1038364834317448fd951703ea18948d28d21141632c45788a0f296e44343ad89bb25ca202c4068e6910262a8c64184331d362184438942f290608441f284791a522fec1b280c1053213b40d081d3199e16046e885ea8393174431b85f325de17d42f8928f0c1646946908bb7142628445798cb303ea545c886880925ca202c5518c85086650bc1c294831a5630b427681c90e7e081e38a87130d763ef20e4c1f5196644344058433042203048d28d21290630b4a8b8af31cd221c423c880d10c23a6c9728c8510122a8c0db86271422284c2e891fb17fa06846688dd1117a16042c5924303a506861c28cfd08560aeca81913b073a3ef20c4c6d123562672071c4071abd01963d38aaa805700ac00880650312038c0fa810d0f4e11dc55584430b421eba0c4c0e303ea0434a3f8477154a09a43d740e397761e9c0868bc280cb0044015800107ce019407187a708961e4c5528477221a22c460040e38bd2019603280e3031218440d08cbf1556102c40481831fda349a0d0c7450b960cb43af86b106b247ec99692ef098617cc21b8e1f03060f542058948831335143a285cb065a1d7c47486b106b247ec996893b12b627244f781b7184a4432071caa31a72081c4048cb080cb2ed45e187450b960cb43af86b106b247ec4cc932c8057038c0c4802b0f4e07d46008cb71b8a3192015c0e3031207d40088065005611dc2218c091b9a31aa071c189002201940e4838501c606841ca87750f4e112c0fa8c01143632dc50b87af06e20c2c1b24395802201940e480e3031206843a983850056172c3b98775072a11dc308844303764434205880d17ce060c430857d07c246546ce439583ea51fc65c8a1f143a1ebc1fd830b8cbe1c5a0d0c1a10f4e112c0fa8c01190e286c65b8a1711ca1ebc0dd910d0eb6334c1b8880d06ca2184a9383e105260a6c1c583950eee54947ee830b1f250e5615d83590b961df48fd86c722721ca43358fbd068906860158d450c220e140fa8477221a29844058183086608440608715070a172c3bb857d29fa4fa40b940e3831206841c2801100ca072407181e303d61e9c22581f50b9630046438cb7037644343ad87af101a0dc443083652a4e0f8413a829905360e543bb88fd2a4a0c2c74543958afa465472e41a18312004403281c901c600ac2e58395077a1d843ae877303c61dd42be9195034210bc1d18f7317cd06868ca838503421a34a6d94a3086a16121dec01100ca0724071838506b20ef41edc7770e2906861c281f50342257423b87af181228941b88ae706c9068621b844313a206821dec1e30b96157c70f857d29fa17b42f88a2d285e1df435d86c70946004c25f41a1870a258c073866b227210d416281a0872b00ac6a243598b961d04360877c868b1b7ca8c85f1242e387a0c4c01100ca00ac5dd87a700222f0a073c2bb1fb1038e01580e301ce1e9c0738afb0b7e2f9c0c494bd2019039e6a28af508964de44068e9b190e062497294cd039a266c2e1807901ce3452071c02b01c62eea154c541255907261f38065002200ac2e581c905521e9c23b8c0915f6110c0dd910d0b7e203473488491d3623340c181d31fda01e40438d272a1e0fe436388251a690aa601580e28393004411d8065065a00ac2e5855f177607d4a3f81c908e611dca338fa305521d6c632921918010726008806500562eec23b910d1cd221c440688611d361d140dd838528fe172c23c8d4515ea286c50b8c012a4e0dc414c836503a6170c3718d14805704344b1875f0c5a172c2af87450efa23a48fd83e70d8208ec9968021003200ac05181c912ae4d7ca8a846b09850c0e0d1849c8343107c9c3842481c71e9c5e140658002019469c810d27fd0196008800100ca34e43088207199e4ffc57584c31cd20f9c4668af108d64a1c1c28de080cb01946d38bb3195e31748868e6910e248045fc40659342054a008c06514ca004203dc36f0fa50046008928f00c90046000801100ca06845518ccf03f601ec62f836f08764694071407b999e2bc403d8c831962217c9358d3e80f7333c0fd8a0d141217441d591a524d634841538d3f1ba2185c066922d1a5210fc3fe880309da151443285870a5a1ce444e850b0a1a100437e86ff0b0216242ad855d0cf2193ca4987b901f60e5403d88ea854f049c9a0853a834344b40d042879dea1e5477541c5aa7a443a0d0c1c5196206845788aa3234a3484066844503720a1c641818904161ff440084330b0e3a6c43992af186a073423c85831a2201e409e94930d8e2dd46944287834211143ad8af1234a348455185d1050e34448dc86c706060f143a183bd2676478c694846307b6317a143c1b91546153c04191b10fe21fdc42e87e307c24f341c5837506de0d9462f846327110716119914683434a3c7df8d3e81c724f4690406581c61e9c03280010022038c0d08fff038a2a946698c872472219c439826910f907161f38fff088a2a940e2874515ea334c0fd8c0101020ddc74a84790b86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b3424389930b3216a488d94e1275d07e60a5855d15562f0c11a8f0f26fa07e210ed48f15563adc5e141d1829615740e88205102e2af2102c23504110746517922b14ed044610281108297157400085b703a221fc0a5821d291e105c1bb8217229211f42e9911b080220245f9447d842e04d4000823915aa52dc57792db0eae44349db8ae8882f21ac8a481f5170e33348d08cac843b07442ae887f15f6174c88d8d27101232fa0a5c1d10aba21fc0a5821d06de2b2c8a485d318b6446c4828c58843b529c0fa8135002245244eb821d101e1f8c1f885d32236105c5fb920517e5105ea5381f5026a275c10e880f0fc620344308001082e481462c891f1951105e62d891f1959052e0e8855d10fe07d410b8135251e31ac57d836f1e7e03fc2e9880f22361f8c69380cd240a39b40a58d350a9e01e468e84b5184e449a0e8c55d0c2a074420b847d291e2e5c5c7853303f610e42e9911b175e03344178f4488fb0b84a4786df08fa0ddc5ea88db158911f61708135014e49042cc85f3223646e423e8ad5284e492223ec1fb0c2a236c21c8f45019a2bb220bc61509d62e3c5bf91491762040c1b786ed0ba6446c3688baf0fbe03342a2847d09da226420b84a90a164b6c24381eb09c11bb609a8001157a08e42ef92db175913ae03d8a650dda13ac61e8c950e6a2b52275d1490c2a3b245658ad715de10ec0fd810308f223cc7a2887106ca0304066858709d51bb663186e580220fc236fd28f15ae11a43d092410b3232542f9911b037246e4a428f4289d72bb494183e315d213ac7e746d1a292446c5d88baf0206481228ec73b0a3907465e181d114ca2bea0e8c55d197e00040c585b7037207443c08f430fe6121c219820b0182033461c8d268d23060c03c899e8abb4a3c00881970aba3e94551455da51e00440cb85d30d224a3c00886d1032d0f5694783d50aba000400881971f4a2a8c3d2928f00220f542ae81970ba61a4688d8d3f1c2634821eac3d50d211ac6781863a8d23004494786b10d221bb41d5874d0dca08cc36f842f1fc51bb61d58fa51b3d1b9634886b10dc73e9452646df98c61b2e7d28aaa8d6300043d286b10d2200041d5928f00221d34365842f0dbe064c3998f7d03c63f8a36fd28f0da329945da46cb80021b2c9f080cd1a4e318c5d746cba51e2ed49478c631a7d1ac6990869180220eac1f641ab8356041423fc47f101d193e96c8d028c970da410f4641916a1092305c5450fd1182634e89128bd7258c72645e9824e35ca241c0390dc90ff62a29540877f120c1fe40e3877e038a2d9c78b158516863c689bc8b17055449945898602496a2c2c615138506be03881ae8b0319d44df455d8c9a0002181c5cd0605156e3d4800080231da400842c7aa6e0b1c301879e848b0a74122452d8ec2308227bc9631d7d06a62e281a8894f0cf4a23449d80f23b32059c0b327510f3e12d83cf0aed1266006835c88ff2294154441797622eb45d7847f16fd10065c7894d19510fee00c93c487ab1e94000439583763a7c886432d8ec61e6a15dc469278909d618d83110dde0b3a0cfc4690d22067c622410b8786042a0f9c3832945042e1e291348003004408580011a79042e947810a829f1c4c1a894e481a31c04068410b8022350400880011b560aec085801119a9042e008950d03e609d4008810b0cae11a400d814f14421a420a7c1f304ea042c0d281912481042e00882bb1876053c085839508ca0dbc0fd8611002211e47a28879019a2354196439580222a9a0a7c0110c2209d40c181a508ca32240a78cba865b3494488950a83e70aec0088cd504ea07cc0d280110576042c476950d177e32ec55381bb1012288c69283b504b61d9a0f9c0110576042c11e950d085e0644a8684010f362dcc7e8410b87aa00441fd8275065a08c44b181c10c5e17342af8395034a07cca3381c10462042c2328cbb144230148ed82770f824a4a200cc89071a32ea196c32d00220aec2d983fb08ca32ec8838e6910e23fba1fdc01104ea0aec1fd832d11da0e143088a5b11fe32ec510910d1cd221c44668c0518160d942008d191cce1af43898e7b0dde4aca200ca5b0b7618cc376854d1a490fee5038a5a87ab00040088daa85830b0427c43bd89ee096c249819d094d0aee15d839580220faa196c011177d0aa627682a8857700441ca82bb04ea00441de81a507aa18445df8a5b291e31a465d910d101e39a43f188cd065a2a9c511891129323464066825b1a490cb600882bb04ea0ef45df8a5b197644344068861291e31a422381f5034a17342af832d07560fd40e5800107f60e1ca338c0506d609dc90c8f9d1eaa0f743ac81eb02ea0e5c42a8e5e87f7004415d8bbf14b632ec8868e6910e2523c634844706ca302c60243d580220aec6a18bb9196a4434734887117fd0ef6008800110890aee00882bb072b1e4c52d42bb802254dc6a342af838208c4085874e850307ec320912e83431d6c3c1885d10ca0f940d0840284eb00441f84207a14e41241e283c1076e0f0c13b90b9203e427c7b589b1050255420cfc1a7033e4bca0a7c38d08760abc0a741a184ea0ab41af402b8e8a0432008c001002200ac94781a0839306443cd41a1839206841038e3b154607d48d28d21137632c2103c1c917162dbc22281a11c762a8c8d28d2106ee44748dc8bab0fca) (ReplayFast.packedGroup 6 0x286a3f2d2a1045d1f7e00e82ca8ea71d4c54447d39de20a6c7694573a2c215ca191c3231e360c7c789432386462f3a3e0cd631ae91eee0a481431ddd1c0e3818e890282386a3dcc04b19491a7e34f8cee8ecf1d9c5f240bb8d3a02ea292c7510b2e446a06fc05100b2149206dc0db0006037a355c5970b321aac996440b8466102a3dbcb450f5f2d943d38b688f173dec75785071eed1e06832905b0ad23d623b9d28f25d91dc6708814704cd0b5e18b82d68387028405285d903851dae152829920bd1d9e3a78c048eb345bc77d4753954e1ea4552455b8d4a1dec2ad474f8f5230023a1cc81064a0c8c7954741a5b64aaa39fc73f1ca60a94819473f85420a7c74547359e620a7c1498e608e6707ac7ef435386a643f2381c149027a3c92376c69d1be2504a372c24f2272368a371c13d06f51b7e02f813f0211037606e937128050916265824481bb00f406e46db85da4cfa368c15d00ce0d2c3cc86af259202822c5c6a5068e510a28dc64324ad144e28d851323ba106c5c0832f0b160d8a365c1e527c51ac60f582408c834e449b046099d8220ac3044615aa0e4e4435a45db8d1e0c046f3457f8d1a444a2aeca33155a020c588455b8eea2402299cca1189a09dc5f044eb8b723622272d47f1a0e1174650448b88d2311223ec04728ad119e233932f166e1114595446796662d1c2288b2c882f17d42f98469082d110e221843b08922cda221cb1f087e2c9a20bd2d50f39102e0e086b088031b6ca9c43e1a85e046c29e83dd8be24a9207fc3dd289603fc0828a8287bb292c5cf810316f50b3e36c946523b20b3a1eaca47072b033c5ac438f887e29221bcc0010c2e33ba141ca7d17390a060008a4b019a2e72054c0a91fbd05de7ef81771f1509ee02393ea842b2414679417b82f6085213ccecb075e3b8a116c001045909a6168800101e63bdc116c0cb01a62a02115d0371dea0b64848421b88be344a0fcc3b107c102ce2af80b283a3241467b416982d229540438a7e82d3020c0408bd8822344e432040118eae06e400840c59fc20cdc7da40018002072c372401188820f82000c55b00021e94008409f9ce642ac26390a8802300440fc821b0222027c552822d02d232dc000875708860e54088948f19a60e3c0dd910d101a21841f288bf0716285c50d83670c4e30041b8829b06ca031469c85590b6e222c3b8872b1ce2074468a86bd1cf9074625484ab25ce34b2062c1bb00021d5c221910d101a21841f28111180209e445f880b0866286450a81f5075607442b3822b0c2e102c0628210845b044413441f983f2004404f948f022200041168cb684d3027c48d8cb68137026c2734011813e04440088cb7123651ec232421b8222027c65b8111026a086c48d422d99a646a4643409f82222eec00087a5013d086e1348aa4813f156c04f81d102d2086c50381111549086e0e8809f045a05a410d953704f60dd40658111196e34e466984390c2a122a13dc1110cae006c50b819e84c3080c272422d8ab6027c0e8836503f2281c32b801b08d204440008aa5142e34b41c193c5188a1bd407c870f0d86300470e8d14845730041168d22813f156c04f40bb850620ac381409f813e07440fc822b038208c4572811105a2004421884650176334a115c1f9013e54dc0888aa5022200442328cb719a610e40fd82810bb6376210ec3b72525027e2ad809e82d304446a2409f83a2027c1b28231022200442328387196e300413b836b1f8e3e7487e8169061e1c3a10dc01107d5027e10d81d1022232dc10e8111002211946698aa5088207ec1b7847910e221cc43a885d08661ae445f882d245a300400081111a4611043ab81bd06de07ec50c8a15075609dc90483dd071e08b404f861500463aec06187bb103a08ac3b6873104c108ae30a8757045508b62e681a504b615ec68a872b27e108ae9f8856b0ee219cc4aa421d822200442328c8719a62a94220838d06de11e4438885d07ba09dc600421baa6e07e6088801113fd06f613d81bc83a3044400087a915e906f60de83e48297185430b8d2080af4aac02b899e822300043d281d11f4a052c0888a7b127e250400081d103f21b2c0fa86270ba6157430a85b70ab2452488d8a9f14ee2a643ab910d037646841bc880b101a222c1b38365183e12ac3bf8a910f361af43b18e7c83f307440a58fa514ca29320e8c1d10aba21fc10e855d029604440e881f9070a07d431380010b6e156456b8afb12be258421e914915de52dc56a87130e2a086c3ab839523421ab4406888b071622fc255877115d21cac35e8e711f7a231210ec55d022207442bf89090aba07442009149022215fc0fa8acb15de041446e8ac483f328bc8ea8a7a83a304442ae8533043a07e40e8823508d2045c115421d8222052c2ae8ec7145d07460e881f902221574647853283a304440a5855d145e29ec5369255087610cc439847906d6297a088c14b03a21b2ca4781d11f4a00040a5811103ea29b453b87572432297a088c11102960872088c3d503a2052c0888c630dc504465558bc3144a322c088822c83a300042ae81d103ea21fc57d948f15aa2b2c3ab9219158910066358c2b15f507460a5855d251e000410e81f903a21dac200820516fe2af45c784410372462c3f8885d07ca09dc5b84401a292006c517893f149a29dc0dc8f4308ce)) (q (ReplayFast.packedGroup 6 0x155617483850f0905de40b817700024184769905b0a0e33ba291c36507120d241a58c45098608f43a98709102d03b60768505962a13de0008be481db053c021824f00fe03b41c2838712c60d94443817711ae1f020bbc46504ee205c0008ca281db010c0a7817709ee205c000875300fe14844b1824f0e1a1a1c9e2834908ca03b436884db10be53944c840ed8c9225e4299827701da154ca6e8c9889ef258c12788d70e6d05de0a7804300fe05dc3a98817000233bc066850510f23b4c9f4893a82ef093c27b414f808601fc0bb82e922be053a0bbcd6b008601fc0bb8385070e053c05e88c50d26148c30e85548f8314543c5c167126515561c38365110e1c3442c93f502be26c20bbc07f008635ac3db800115121a4c3918177070623142908a5b0fd2093c38686c10d8e21243c586d127ea4b2405285550f8218741f381c303fe53d23c5c9790aa63412391c5f525fd1a4e34f870d10f24fa4282c97923e61a4c14a90350a0a3b2a349ce8d0a0a38420bbc36507120d241a58177048208f420dc1c1045d010e03f804306320e1c8af824b029e13dc20d414f8a4221e434f40ed84ee53b429940438d26053c021807f06320cfc1c1824b136e03b2349c14f00860e0c23846499da639840a2905c88e30cfc462441b8a4221e440b82bb800233ba0a7c07f00860e0c18c824b10d626dc46280ed88ca235c125810d077209941e486ab2325010e03f8365071203b40218d6b08d2264a021c38900fe0c64125836501da0efc0218351029e012ca2b92f303d64e5a0a7c31904960d9407683bf22be0c742388903029e0aec134c6890e19053e52d87b700022a240658ef31c221924042894d0d8e2122021c36501da0e2418c915f1206122c0a78de71e721a4c1d588af14b61edc34f876907ce09a46c8878b014a1304021414f87120d94076848b0f6e000454480cb1c223a9c09f8eee81db08f4911407f829e0bb412780ed02b205940b18c37070a1c3436d897100fe235c4d88d6a80ff02f49b380b50ece296c03f8d5311d637d4029841b0a2e03d203fd38500fe2404164407f936201fa076c14f016a0bb49a280ed008e1c8c48bc51511630e241a489928e47053c17680b501e603b4023805325864d141c483491162264c52d87b7133225e436389a500021ddc42481531512437c2a987951a0d053e0a782ff06ca246c0a782ff00a21c8ca2a80f304d622be1b28389115e122c054c23d015122be8af8a5b04320f9c6c8815304823c7a39bc5150adb1ac4499414f8ada1cdc0a789630e1a1aec36088af021a235c1f38241018a19a633486651aed22be38686c7118a1edc6b5884910d600044c68a89010a230a2b6c165070e15b239bc14f07f722bc232414f87060e1476b870d029e258c36388d706ca245c5bb87b71ad621240008a89010a154c2a4892513be33d402387370bd5053e1c18365070a03cc4b1891714b6053c4c886c3137e4c341a883fa937f122c11e8706829f053c3a885a90f4126f61a684c2937339ac74682dd1c2126d60b18047283525e64bc8e8893633e8472082951f15267682e908b066e43b24ccd063206e0a5474749939ad6130c3b349918ea626442a985491a5926464c88cdd0a963382461ce6b11863a3a4c8cd190f5234524bcd031052a41724b0ca5b0c5a2e324afd03705b642424add0e720b60d0479149579d12384409d8e1a90bf217c82e4955a3963c4246ec8dd1d1d2536878908d05ba3bc24a4c93f21c6132c74349418f52347a49fc4c5098e3a2a43dc87b127604ec49ecf27052e3c4249dcecb052e3bc249cd0e920620a8c74449339f163e8414b8fdc924b394c74682db1cd5246e0b280a8922f21a48754915a1e6423419e8f269227421c81682db21b501fe03f8be2921f0a341458651002609ba457c86b067f0cfc4fc80c490f321e487588af1de5240e8728eed05ba4222480c5991e1111c682190611da611c482d48c18bb20fa228ac8c10a29227e44f829721e60d047934401aa2a100497748f59e523a9c1728f1091e740b486d82e51dd523b6145828d003a503a42cc859113e0b9487a83411e510b263cd9523059123ae88f82c924251e16a8a8784910f221c83048e5869a274c14848c191820a5c14e8e5291c73c4416d8f1a91bb39ac8e58e1a91b739ac747833d1c3523166288c650f4e31aa461c3371cc123068198e8b052a417a45fd0e31d0e0a7482d40c5818a3e8219fc8bf067e418c1999090917f421c86e833720b122f66fa862d0f421664a33433f867e0cec82148bb8912054a458d48f1b46484a457c50321c9227e81b83411e21221e76982e52011216677a83411d4d0c6618c885890fb43ac81882e51ddd21ee769813b1e2521e6a4a85050a023bb243bd1bf0d4a510c7948e8d00be14ac09f89d490d721ac8319043067a3c4a435c86b110e0cdc795486ba1220d0478d4869a1160b6c818485fa1da0d04792484d962a213459248558c364462429ca89154e1e94555484d84ee2cba424d50f1a2921160ba87b4907f04fc78e41eda85a2c3a0edc1ed03b616ba3ddc01d002a028a3b8c7bb0ee120be1b58b14905b3e941f8407b905a01ec522482d96422c3c1b68a3890574df41e5911a902f2d145b387a916c920265b38b690f4a2d12401c80305260a6c8194803a0120a8482f40659512019455247e992ba) (q (ReplayFast.packedGroup 6 0x153c2a68aa487f7258c38583650f6e363c3ed43239dbe3b4c1498eca8227118c1b140bb8176053c6b540bb8e16010a04fc0bb013e012c08980430d1e092c191875f12c6235c3558fb2864702ec04f804b08e2044c19180670e2a1b1ca9a83e701450c8e191835f1189027e04f84710e29027e2388113008602ec347824b0d8e1aec4b18f051ad62124a3687770ef60fec37b869f22f2027c2be815311761e0414c8e8687f71a3ca368d6b0dba0d948af85dd013e15f41f3837102a62b8c0f7808707f511c608980bb008611c4347824b0ebe1c2c4b186ab0b121df2238c0bb0086176c18082530e16457c27188491ad622fc49f8e57099243a21fdc2d51cd507be7578eed0ad23bda0eec7710d5d044e52d83fb017611c435b811308ca15b40ee815b0d4107761fd80430176296c08984650ada1a3c36e876711fe092c9e284710d6e07bc37786f711861dac75081dc8227010c05d8a5b0d1e0fec47f824b08e21adc0f786ef23761e6c0c882631cf61bdc6fa862d02264e9439a87150d7a028c0df81f126b51cd635b81170e2a0776021824b11fe1a3c8dd879b0f0e1b74a7b817322f2077411d41ef81760fec52d80430d6e1a3c137915f00960fc438a81dd91fe1b746fa862d0d1e092c0b981ef03ba25849ad93a109c11ade12580430d1e23fc3b386dd0ea61cd437b86ef23761e6c3018787102e000467780cd1dbe1f4ca7b8eef0d6e264239ac6dd0d1e0d94137837300961abe7398edf028a42aa1fdc6af070a0fea35bc537140a12ec99646af81761abc021870b06021a3c4b1824b0712220448146af808602ec36e85db0da21d4a334cce10a8233d2238c32306be119219fd0331de20b6484640f1a05a421c16c8eea818b48f475e40bb817603c42388bc5067e2f24191815701890cfe5e48d6b0ece0cfc4ce447181e202ec021814f05a61a0c4b1866908e20c8c2b6815506d63882334c04301760b4c4b1868301e211c42b6864786d60db4544456da08e41dc19b90b088e3231423286bb0cd2235a078c0bb01e2258c38a8d6b0ece268c46b433fa5de1e1c38a89630d8e24c426b40f181760d741af814f01e2252c0aa87ee862342ac752905c85a7200c82393d9215903c605d80f10622053c1af80430dee4efa0a7c14f0e6a411a078c0bb06be0d741b2936b05a602c4033898d008e03c4357871502561b1c2348a5a85a7053c169900881770cfc0008b1500861c2c05d851502ba15b219fc0430e16191c19f899d0ade2f1a19fc0bb0c8e010c38586b7070e1bd437b833f17c229542a88bda867f010c4b1870b08e224cc19f89f913664f1235bc38902ba145419f8bc68c8f02ec1a88993070a010c3858736817721ac05d864717911ace49e8f128c8f010c38585150f161cda05dc86b00861c2c1c280bb1e263cac7888f251e4e1a7433a82970d6e000452f8b130f4e1ea42a58647183a1aca35bcbe110f2295205dc38500861c2c435887710f6297c05d906321e640dc03186750e9e4d5a05dc86b0d6e4174818908b21d2018c369867526ae1e9405d46b78a561adc5fa94e522822fc42a78bec8d6f14ac3d387a90aa6191c47d88e723221adca0e905e90f721ac5f08a5510f24174818908b21d2018c33a93570f4643b436980ba90f315442a58bdb29ca2f7243bc38500861c2c28a856f122614ac43c887710f624cc0f5823f014a122c8918aa10f4e2a72489d06321e60a5c81b487980861c2c2b78515070a21dc43d8a8322821234499487780861c2c28a83850706011c49989c103d601b42ca823f014a146424584df0baa296a42cd533107f004c6b747dfa16241dc78e90ab0a5627523a1c7431cc51cfe39f901d1ce60a8c8564703865e1ba6381883f1ce5010e02187128da31b444ab40438e1a010c37487c1868e43f2375c6510ca61f7c14746e98dd2010c18c86eb211e1c3477991bf1e5243d4875813b0f820b441c188768f830d948af8d6d10f214841c2822d14791bae37580430dd20c641c383851ada1c32375c70d00861a948df8c370dd60e0c42c94430f81216602191bf186e1ba412686d10fb51f0602191bf186e1bac37488db0706255c38446eb8dd20c643448043237e09341b28d6d22be37a41a693c510b221e429086d1152e2a6c3d38a808dd31ba43e086e90e1a010c12691bf186e3ca437590eb1d1a04fc3ed46cd8d9a3a22471c001146521a60b48ae28d9b386c7358e8b11ba3a3c36684a68dd31c34374836500860e0c87e47db8ea6235c03246e992e2010c37586e912491bae8df8c370d4a09344da94430d8e1b0c1a689028dd325c402191bf11c621a409f895f0a561ba480a80af067a1b7c3ed88cb0c8e1e4c3ca8913069a2312374c2d1237e1ba400086eb01e6539451f46e985a246fc37486eb82ca4dba374c0f329ca2a0a321c6e90c861baa49dc0b505e64d1248dc4190741240e9e28a5a907f20fc85548afa1164f747774887a1ae0514775485f899643aa42cce1105ba39aa428c13f0e111fa64fc8fde8f8305947ef470994d2000451a46d18da23bbc09b8f248da3051409f8ea68d271374034935a86470c8c428464982c23f7a2aac7750ef601a493381c28a472a240428ce48087010c38941778bea3ba20a7c7351aaa4072076c93b1da501fe2f992d0808701fc021814f01da0ba48af8523070a14842aa81770ecd) (ReplayFast.packedGroup 6 0xfba39ac4ab0106152440c47038e06452439a870325064df488d82390b32029c6848ae315121cde67c8ce518a2040c2ef8ca28e6b1c0c8a4870325064df488d82390b324b34053843b80022cd45a88ab7148a2d6c59280830a9210ec1b781030e8d1c0e29286e91a161ba4429928f05f615649418ae31a1233e467287550fa206e465146e9800227b2103c369040d1b765718b4503163fc2368cba100022c1a366ca4b000228c2365cb9b00022c1222bca7f000228ea22ac45708aa2dea35bcd9d1faa0ecc7c446b39c7a3f341518f868bab175468546af8ada2a2a355cba708ba328a2b6c56d149517563d885d48d473acc1d68ee48d430eb4867466995c621fc5d3460799ca0f3c67745db8372168a2ead2791711168e0c59013235916563ab92768b130004225844516010e3e225838e8adf184c4d3456d88ae29e2289c1fb198110061e1899e860f112c57f430180022ada17dc197167d070e0e1853c85eb2a1c671854f19d9099e59e8a390a8a2cea0e1c53b0b2e17c431c416f94ae450452c40438386435a014c029008605bc0edc34f289d070e876833b211505be021802900e235bc38a40bb802e013c6be407583861a7a032c94903b5010e0218065287e00a2021c043017601d4032816f0da20c1c1c4424d8ca217520b7c70b14be29b41c482d105de0c043668915054615b205dc029008601d403286e914be29b43a182f521fa1cfa032c029049a02ec1a68347186e019403588e514b605bc6ad82fb0bf217ec212888282df02ec014806507060d9402185db068e01d435880c480cb00a405d8c37069a01d4126804302de0c1c0328a5b11ca4f14379859480cb010c0b780bb0dba0194014834d132624e44de82670a32138c4a4884884cf010c0b780bb060e01d4079416f805202ec1a3834d00ca01d41c186d106ca1d4c4de8a5f0802457c2718849129243a40b7826688031b4419f8de3022603c411582a309961e547888a930a56450455042fb80d61764148865123f60f9c8f88512838722ec42440bb8e2a019603a802900861c2c03287030ea50196014832f00861c2c3748029049a30dc46b806500eb010c05d86dd0386058c17d8b810e1601d4232856d122a236c151876680eb070c01480bb05f6100445e951525de181c145846b00ea3602200c1c3008602ec0b182fb0e162e0436e88c51ad615bc2b642fb870a070e38a81c321fa00a20e1c715186e02ec014824d00861a9434181c31cf635bc3cd8013003a1d8c7de873b01e9070e52d8c37005209340e18715063a010c05d8029186e04d436e8d6b065e168c352829100ba09343db800105f6343439d85630ab50bee16882fb0fbe0df4421916f11ba0a7c20040bb8052010c2c483870e160e141b286690d461aac23287670d421bac05d46ab9bea18b497785f30c061b54003828d287e0a2ca3386511e0e004c2e592f70df51a8e2c48387070a19a41b280430e1600a44628d6b11da1a8619f856d054650fc46d4669921e00a22eac65b0df516260148715065e05b22b7c9150546236a2b6d0371e220cf480a451380d617646d442f58db20bd43478f3a85b33c6c16c8f108227044c70844e580021eba238c6690a9a150c66e4401a06e255480a43fb8b2e16a49f9432380022c52188c75f19950b4e0be83a084e313945d141dba1d23a240b7c4c921c1038605294570baa0382089ce6b05b2394a04fc04b04e1025e03684de81270b547774029813e010c01482f50d1e024c79983fa8053010c01486f50126027c0898c37049e1b648dd879b012e0bec37b87870c0614ec0e1876705a6053c19194f727d20c4472785031a1e33bc69185471281044e08988ff08020d5c26141138db2093c8dd93c52a4651a2014c043013e024c04b86d9049e0fec01480b50172044c0b781c30ecd05be0148df50c5a0b4c0a78683237605bc3cd87871cf653dc35181db0f750fee0ea948f28c5044e1b28043013e024c04b83fb291e54545c0811287f730dc1b28043013e024c04b824f23ba044c0e1c8d70e29044e3b3875306e60c8c78e813b2155025e0498043013e02ec34780968177463461b86d9049e46ec9e295231219025e04b8043013e093c36c809305de463461b870b070a0754a268785059223ac00e84190ece16642d491bb0a2a1a2ca4383eb0d960f4a04bc043013e0bbc1c4870b012e22c2049c0930e2a027c02180bb05ea1a3c36c8113070a3cea089c043013e463405d85db0dba044a05dc0930e2a010c049809f231a02ec1c28d6b118a145444f81671f41044e36880648177010c05d86f7012635ac04b83888177024c05d871481db005c1d040bb8086027c36c82ef0df61a348c6809314b644cc05d83850d3e35ac36d88c50ade03b4281895a8177010c04f82ef012602ec86681d5012e35aa05dc09f00860bbc0498916812f027c021918d10ee1aca049c09f0126010c4b18a5b05ea1a0c36c824f0d7639fc9f3826f0cd621b400a85a128c5024e52d80bb0086027c36c824f0d761c2c1758d6b288a0c440e1809305f61bdc9f4869f1c9e140c191409380861c2ca2286d9049e1a0c4b18e7f0d760bac36386fb0a26044c04b80930bb20fec01280b90bd605bc25f81da87f7093c8ed81d529de2aea089d02702b608ec3dd81d50226518a0e1c6c710921a0c4b18e7f0386011c1fd86f70d3e)))) (q (q (ReplayFast.packedGroup 6 0x1ab43708b670eaa2d6c5a894b31d62184c27685410ffd06ae096842b16b62c945a28b2f0c960d92097d1b90be6042c97783f081e72cd45ad8b2516a22d140fe81aa804f042c563812d004e042c8a48b4516ce2d6c5228b5107e62cba013c10b229204b410b850b01e6009c10b812f166a2d6c52289d7164a1514229846b1e59009e8dc85f30216452400d84310f360e0c3b28763004e39f2079c10b229204b428582c30856523c0798217025e2d6c522836513ae15140678ea8825b0cac58592db0216452413f850b05860824218812d070e0aeca598b5b16a215047f5412da5b604b41e18b44825b042c8a482e10816100403390cd02590f0e085820925b64524258841708750cae195823516150cae277832b02161d1c4ba8973072d0cae08584ef0e8e0f0c222823302161d1c93591490d8e006c03d8397128624a44bb896b0e7625ba0a8c1030a8a41343f887f710ba161c3f1859527160cac0a844ef8786042c5228b0b16ce2cd41198b45156e12c42f98b2f08724904592836f08f221c442e884d0b2912c6085850b168a26244c29149237212c421d819f16c112c655b8b45148a45248dc878508762d44245808301f220da222c96712ca0e5a1e1c10b2a6e1e021e0c747072f135c1e283b71ce1084e45985e71f2d07de36e855d010a2ac208ac00118e624145c1410b822a000468581f7022a042c10a8212857745aca4e8716842b3e941f44213858605a415d420d842a2a8a0b4c1690f0107e645988b7113a201c96241f794ca0fa4085c21307ce042a0b4c1f500021f4c544410b822a084c085800105864a3c0b481f915c600040fb86d119be327c0db931f0b8620345ef8e9b262107de0c581f7041a06e49a491af0d9508360008b89041a32621c4c0010f021aac48441f78002326c9a48b9c82d34a3c00082c304724b6c0fb816915722b4451587db15b507de00086d1154634843ed8c9e82170b0c08a800104262c64085838903ee28ac56d80cd15b22b6c515854f15be12240528abf010a38549808e9683ef042c58c82c3000217440b48d211546327c66f8bdf0b8606e43ad86250002361c6ee87f10fe6312c21982a7245a33cc2f191bc82d30b0c1bc83c503160eac00082c3014a05a41e183b7078238a47118e350e3619fc92e81cd03ee07ec3f98397086646641058815045a51721c4c2130216174416186c70d0a16a426f84b109cd04565b481151689081e0438c13267a074a0fcc5d11c764a3c8a382c30d8e1a142d484df26f606640b38716822b07e47d28ab70ade04541618b57251e4e0c2c483890c4a2cbc59a8b0b16c21d6c97081fd0b72202c4068e691026260460f8e9b10c221c449084ef03a6549c23c86090f2d04561f48ab7042617440fc856f270618dc2f8928f085616241fa82c316ae2d841b285b90e7252cc5a8820705e211145ad83e127f20454239828f109a419a103c5d1165e4e0c31b85f1228e16242d48761088a2d6c1f081150a7e11cc592828f02be081a222c445010e2c5239ccb2f0d8e1a1458a85a906e24dec03c8e948adf084c58c81f886ef16d42b7425182024a5c3ee80cf29e107e65b48a4504a2142c1098b45156e2994585873916b616445a8928f16c2451c22583e716522cbc3ad81bb0a9e07ac0f18377162a21c4439808510ba1ae471881f918dd1ce622585450e7e21c41bbc47906ee2c522c8d1470ba21b1c0f58824888b170c3fd84ce84a329140e5850b042617441618251085e10c40858445167e2d1c2ac85b90c4a1ce459c854f0106122459684670eb606e42c88b3d228e1d0c11c82a708d91d0e74992ab21f11ce60858b3f0b7225cc4ba81cb0d8e2cb458786851bba197c3138b20888b11145b185b91662119c58b83771e6e361a222cb6107df16e45978b1506ee020474a4251968a2da40e582130dce072c10983e9039610ac1288365165e2d441ba81b9088a0fba373c239228d1b760e580810ab90e263c18b3484a310ac2e882c31b7246e436385f30c320f0c1db8685252616b42d48f0709be0664026871704a20e22285c2c316ad08360fa820c842720240008d0b1012000436e88531f4a4a3c17d82c306f233bc571818b0dce1d0c4fa92b9115a084c60d850b198210ac1f6450b8ab200040fd8783269a1ce43a98ba68427062c95c88b3113a000406982130bce07d42858ba70a821d4e2c78cf88dcf3c3c3a942138912062c2c2913104251b7637486dd1a1507860f086e6900703343fe8897041652247e247df9a4231c43268b9c8fb707d44dd46dd8dd21b741618b4519de29945d381f50fa726ec65147bb8106522a36ec6e90dba2b8a3d8d28f05f51b7637482c3168a33bc066928f0dba0bea3d7c10b05f51b7636e808117c9189e1c187128263189c0dd875702624b821f9c5c10202308a161d32105862adc0008ae285870b0c1f9911a8f4b065c5af478ba2361744374476b85f6065c4f6470396ce000468442c38e064a3c88d85d10eaa4df411a875322921c0c9be82352236174494787550ea61e042cc876b05851e165ad800119f11e065d3877180022c2a161c2c308611dae21583ff25960d9421b8909168a2d6c597864b16491d560cb8b608ea7202400086688e9f2bec3d28af68e8f0f1442b45d59bd617523a1cce51a3a1e9468c473fa5be1e5494b4703a34a1c0a39dc1b90872) (ReplayFast.packedGroup 6 0x2f9423a8d0101662a249ae860f0c0d02ce1c18ae313c6279c08b80b3194611440dc8be5010e0684a7f414d98a22b8c2df80190042296c5718ca303722f94609820710c6339417b86c700fe074c2d480791e0d02ce0598ce4825f008452d412d80421eda08acb0d00022ea2061c15f0e2502ce363830b00fd008e21f84548033006401081150045006605983e701660064a8a84308033008c00080b3025a2adc2158b3516162084734887103fa06dc21e8989130a1d7c00c879b16c21e1c06184790402135c5a883670a9a1c5c37b8b56825b02cc1f380b3025a3efc218412d804600042158b35004604b40008ab7148a2cbc0598023000249ac592836f0e762d441e288e8825b008c0008ab701661d7c59782c70f0a00645b0860d00fe2c540da8b50816703cc011c0b307ce008a063c24f26862472061c6bf078a0c42059c0211a0a2b8c1f8875f19462d140dc80191a0219a423a92cd0a2501fe363868480331d7c3a285cb06b223a492c83b71fda15f424084a30032464a011cd090ed203cc06387a90ed202cc1b2842b00fe008c3c08ca31982314409692e08047328c0a68769168a02cc1b2842b198207ec308807f18a204bc54481911a02324c67794df06ca2a245a281fb192633bc37b844d0eae18444f089e313ca279c2de88cd119e234442e84331122083c1088023030e03040618be504ee06f41f287b50b1a23c432181a519ca148c2a984d0834b53742908785092a040c2a593c51e5e08947fa4191968a18442de819112224bac3034191834a2d142158cc103f6233c219922d032233ba097c14d0ed22d140598365085633040fd89e313ce16f4118812f1a020b1c6ea83870f0a33bc1fc8543119e23446d886b9112203045608ce513ea12ac7c2414d8ed22d140598365085633040fd861115c605345448ca303724d7423a8ce50eaa0f3c677922d225655120a6c2c70f0a328c3b48ae3168a02cc1b2842b198207ec308807f18a216f422681b908ea1d540d5818317ca09dc2ca886311aa05320d5cc0d138d053694083f90a8e33bc12d8ce4825f17340d2821d055d01fe010807f02170454682407f8f5216f43b4807f01660d943c0842b168a330465192e10376113c73483b5119a0e0c38986f719de15441fc8a89021633e203fc02100fe00045b287a900ff01fc063c0211a0901fe3b480b3183636f423486210b7a2d14660861103f604bc0e08657029a1e14544854b0c66233446788d108661ae41078211245a060c0608cef0322340465180c70ad6121c92086f700fd031e5a281870ab21cb43988b45018e030c060858703f627844f189e513ce306c234831d0eae06ac2f2877f095e1e7434b84ad0ec61bc429780f90e4608ba0d5c86510de13c41558835056a101420183d729ae222a0c8c5cd078a15ea097c7690166306c6de8cc1168a07ec4f189e715c6328c0dc8475033e0bea085d48f021504560008b64816702cc079c00101e502ce0598114825b2034430891f17c904565a28ba703ea0b44218948f18a2328c3ab921917c9042e3cf8603285d03fe2a9855119b503ce010881681670b44a9b843080f717240e340278c3a126a010c021021603cc0978209004e01ec7d29149016604340e840b3800204345d2402781e604bc104810b1f4a174c0e58021000204b460d819122920b0c314820b042a04540d5827f0c3249cc0f080b3043e10bc8a48001291e03fc1108a8314fe29cc53485c109560aa40dd8757004d08860fa8001120a48b464e8c49286e1ff210fd273032245240008b9f05021b3436588030b0e0aa43cd80ff17121d8ca47838307462e4c1c68e0f027a3b7210ad28f0429082e079812f0412042c7d281cb00420b0c2b38215022a064c90388b7100e1934140820a842b00043ef42098216318c217412f87d203ce0108001025e278c079412f8216008409782150396082403d421580024a3c0cb887f15c504be0978a650f0104be01080010f5e00840008ae300f61e040858c8f004200040968c1b085600840008cc103f6328c0978a88825b04b419c4115a292000408a8acd1f4a29ba096c2d1086204b4010807b0216087c1108c63041208520e8c00103a22a1a110c021000225440798ae0843f04b4010800103964a3c10f87a513ba03ca10fc10b025a0084106887f042b0084000898f01e62e92106cfbf0e0504b6168812d086106ae10686d0825b04b40d5807a841b000410641ab8216008400081ab04134524000878515c624147d28a8883571e046318ae2825f06e43fa412d83961da403d802100024a3c17d80d30002176c65140f38216452400d83c080f7008400082c319dd008603d8021042901ee0798021021610bc096812f148626843848a31146e28e48a48a3f00f6087a097c0f3165e042c010842f0322523c09781ab08b245d473488711ff64bbc5a141aba5de2c8a097c10b004210bc096819125de2c22096cfbf16cd03ce010842f148a042c1619149291e2d5c0798b0b168a2c743c28545252e21c423c836f164903ce08587690042082411983ec804f116411040218042451c0138fa501e50086285810b0586452400d8027046e4a3c09780f30ba21d7c3a3839705e2008400c897712fe25f44b48943014612242a080871d2d03ce097812d0216452428582c3065606ac079432ba51e45241c287150e26)) (q (ReplayFast.packedGroup 6 0x3cc000812c81e703cc00c810c88130d7c2048362894700642518c74895f0c1438a44ad89da251437082808947000400c8b28893b08ec7c8449b859a080c1e14333a16e412c1999078855f176415744978d121c4224ad0a71dd60b5484344938ce6132408542d185a21ef21b2c2d10cc10a2e145836484c70b44131411182220d92072c0e506c908be117836484b7096c1b241a5834a0d92126c2d1049907fe0ff836484f70b4413d41f383e60d92242c62706c9120616886ea88fb0b445e642c985a20b2223ac2d126690f1616883c483a307441b240e781ce0d921dfc3bf06c911a67f2836483ab0b440ea43e387c60d92189c31306c9117e733836488ab0b4479c445385a23582228c2d117d5113e1688d0c874f0b441d3444d85a225ea222c2d10cf5110e1688958887f0b44a31443b85a236421dac3b506c910d6168916c88670b446f3443193960d9205ec2d1017910be1688de888570b449b2441d85a2359a20bcf8106c9101616885dc88070b449d5440185a2457a1fcc2d111c10c36186836485fb0bf41b2430f861e0d92179c2f306c90bfe17f836481d703ac1b242e985d20d92177c2ef06c90bb61768364857b0af41b2426d85a209b2137c2d104dd09ae168826a87e71bbc1b2438387060d921c0c38106c90f9616886fa81eb0b4407a42cd85a20b32165c2d105950f6637a836483770b440dd40e981d20d9208fc11f06c90f5e5f7936903de0b547b1856921110f4e8cd875885c74da40f782e31ef643942b490f68517258c145411192c6044208fc963023d0f3e4b193c2834b258c0d240c792c6031a1e2c9630dc90f0e4b187e4855f258c157418992c606221e0c9630a710efe4b1865e877b258c73f426192c609821dbc96327890ed64b18fbc8747258c296410f92c6043a1cbc96323250e4e4b188d68723258ca7b438f92c6539a1c6c96329c50e264b1917e870f258c463436d92c646aa1acc96310d90d164b191ba8673258c73d432b92c644e218dc96322750c5e4b1866a805f258c0174311a66618fa104c319298a0d9410482ca8047008c6298ba886171a2ca89430385fe457a17bc9e300022612163c24f049651843f742c38be64e6a160d01b204a0ec47a542bf857e2de4623844b18810afe15f844719850afea0c8b9885631cbc8c342ab99d600045aa428b849e22d213acb6b00022bf2132c49d1d32470c72b4263a7a20e4469742518b56137a0c6c5cd232a4ee4a1c8bca830b06340c287b4822344e48d5802f08460e7c08842318462116c22e8b7c846351d45de40ed81da3cd2072c019002a098c0728274840f1acc1038e37054a3e4a110c5cf26b1087e32a83a4842b1c94a2f4211851a0a2c32e801f0749082ea1f8d56840f1acc150829f1c890696a6482be83230b8c855411f86360c5c13283928233007c2b040d188be242204cc01918f5025604a820707d5025631882111f7e00044f1863114b60004685895d0c620aac10882150bb2070431786110002046454480951d8a3ea407c8cf90a9602642af80d10d8e087c0c8869f09da482c1b3811f112e22642c388cf0a5e160c975411f89da03348bd850c81a30aac00081191512025404c86310422212420e88cd119e161c21981a4813300043188211042a3ea467c854b1d8a04842318c750bb24ffc0c99095236e233c395843323f636cc1488fab06c9025600081191512257431882150bb207044628ca3013202540a980d1023e2122068c6310422257410188c70d3e107446c87e704a235aa04ac001055631d44ae82150bb20704318819301a2212436389a9012a456c2b2848724e239e473f8551092a1a7a068c631118a17642a991b70e5647ec6b5828d04ee3e9c0f18f5c8133000410a81190c62328c4628a8912ba17640e0862f19f202640a9855f01a2087c0c8869f07b20db46b540d18c62000442480d111a6107208cc0010c62084410a85d9038208c408c8eb51ad608846518cf9118a09dc3808fac834b08547d4800119f2157c76280f908c6080c1df85d9038218bc3088ce527fa0aa42f38cef295e18744b68c1b034a30647d5411f8d8e125a04cc54b02061c0484a88cd0b0e20cc29885e5041502562ec86c7104a026404a802f023e13ec95842ab87ce0852140cd511885096e1c3883083231874249857703221cf428e425186da0ac2068cd0b19ca33e40688c50845f3a1418d42218c5e513c3009466843f1d8425b421d896a038210ac20707d108460da8028841f131c66d420b8eb6116c7e44209870a4f42103c019040318c401441ff8032194c13286f513ed07f62a2825083c30e3c2b64191890a06420e9c001088507463c782c08137175c04d41c782aa11f20dec01907a506ee00c8434836b006421741ab8a3215fa0d2c59f03fd06863298344833f0064a3c419186060ef20b4c3bf033d05362b28aba82170a74663401b824e006c97940b78a9a29fa00cc0210032042a03fc78325ae07f4405886713d1006600c807f0167342c0008b6880ff01fc3d1870280ff0f9c3d380190042296c5718ca303722d142df814d00fe1aac5d3838903ea02dc60a8d011cd2060c3a285cb119a3fb470f8cef0be205a41fc942f0f0901fe0a680b3198200842698b450bd21e142d68ae3194618445f281b500fe3392059cae3194606e45a286110b7e05341fa81fb0862) (q (ReplayFast.packedGroup 6 0x505c6dd400b82420364018812f05f2011418782f70ac6002c47b8d4f1ad20ed40a186a51b820c246e9400d81b20064097811701360bdc0108a5b1ce20ed400683ec816f140c210409b822e0f6400c871f013602da08bc0d9025e01ec00c811728cd00360ec81e9001905ce1a2952303690486182804500f604bc01880d91b6e36d400c946703d20fa206cc121006201140b980d91f2505ce09781e3036a04bc17c8019004206b4120823b026a16cc0b982f700420efc52d417385f216cc0908031025e011418783050032008452d82f702e60ed439e831c82e71aec8118ed1203204746e9903e824300641f586ad00320c14022812f023a0f6403d82f7047e0edc1b0846b081a4bba07fc729076903760f281e302e500c601886ad095d02de01083c0806304bc03d82f9060a006405b80dd006203fc49381210556519a07fc4a303ce0ebc6f78ded2146519c14f81e901fe3a020f3ce092186382c14f94671d46079c07fc04900d650348f04031816e037425180ff00620ebc87f80b701ba0c3c07f84a300620ebc77c830521860be484d81471ba64402018c0ff016e037417c830f060a434c77390a3210619fc01e80ad1caa20548b7803121a1026e17b83bf013503fe05b80ff025d0aae3bc85710e990486317862d0bf217ec2398429282e380207fc3d900f6006401080ff2a0a1d2c2b8842d1ad503fe03d865d0519037603d90fc816f02dc06cc3f3060a0bdc06c835f00320faa06cc0190992199a05bc121025e09f417c830f060a128c01080b721463b8483d83af007a02b4861890b21761a04281831f04ba24b406e881d098200048b382ab01fe036218fc305008a006408e40b7824204bc13e8045061e0c1400c84a3016e415476a83af20ea242c83480db023b23f40f283e8816f048409783d904fa0be425182930742051c06d811d063e0dec423884322ba45bc05b411da1060ebc08e40db828e00f4340850304ba0dfc40e800122ce036a1d0c29305f20c3c76d831f07b504861d0807b05f20c14251802102421024829904520de0ebc19283ff20e1102614983928243128c0108121209641e485f833707ff1ddc23243a1860a42f417c906d05260e841edc07b17910e8618f909886c33efc0da435d86ba06d215fc44108ed04be097830500320f6c1f5412f836a0bdc1ec83f3057e04bc1a29522857f0d8415f437d847a038a1b0c5d9036a0bdc1df91fb06390afe0da82bf06bb3efc185431d87b20ed4195872886170084160c7b709ca025468242bf808a128c010823b01c50a26160827384e63d9c1d78f7084e70eb46a4402380460afa0bfc1eb01c71adc6c68f4681ab03cc58740b78a36500a04dc71d276901ee13e807a81230064208817f074101ee18280d50122197400c807b1abe038c073407b81aa0244392872700f6026c3cd80b682fb0ecc7a0409b8136035404887250e4e00843ce8a5a816f101c237409b81aa024439392ef0e42197403d80b7008a0c14251831d080e039a048c0d500f60be4182801905ee0ed4139809106ba0d8414486a90d4e54041f483eb23820e94a9085d9004a05f400685ed0c5604ac04d929906161df218ec5d508de43ec7bf83b32075098647e8d6a847f00846b540d580f602dc182826101aa08fc48581b507ea01ec05b831d05f201141878019004235e41be81e5093a06b47dd8ec31fd6159c477803d0d0220d48ae91610b02123c7f984c10ccd0df605b8045061e0c1400289ab1f223fac3c4829f0d0203cc1bf423f804235e47e540d5816e011418284a301aa102481040d5808a02dc0da83f504c201ec18e82f9061e00841ff8ecf202e3d4405688ef007620e48b7916710863e4411f80d500020df21ffc0b709460fd41ec83f3063a0be418782f700421a8c20b83ad210223bc41a915d09320ffa20bc3f507b20fcc05b831d05f20c1417b80211eca23bc41a915d082e12663bb84b714b5102685083ad1edd08fe09a8143047e07ac00243ff860a128c2c086a1082d0f063cd8a5a87270bdc0108767072635aa130c2f7004209842578a5b06bf0efc35d83b50e521e340da426187b20fcc17b834507fe06d2090c35f2181047684b85752135045e2e585d903590246352835c80f70c3c182838900f6045c6e4407b8712070403d8121293a011418782f700420f040da861f0122364c7d4811d03c61264130840900b51266101862f0aca4a4c36b841326e910260108389036a1ac46c943c188c606d21afc3af214104860da855f00f618bc17c830505ee118c10183891d8a07047d485cd0242126432e878d097e475c214407b881217242af81b50406118c31782f9060a006417b83891d8a07041e0835f0be610a424c839f00f5126624c83b480f70bdc13093fb00f510260da80210c3e0d7c1c4c01907d10d7e89183d907e6080c231862f05f20c1400c82f71d8a07042eb811d09fa0e241ae800d0bfe540421440b781e60d7c010840909a22a142a880b6881300841af827d07e60c146758a81099203fa1afc02108120d7c079827d19d50d7e07982f9061e0c1401084d108e2046c0b6835f065e1c52268c30507e6132617b80210e2a1b1c1c88a5b065b1e1c1964409860a06d426485430f0a046c97380070811132613e802105ee06d41f983d90d3e12de1a283fe896340447a483b1200d04b672e8e5081e7) (ReplayFast.packedGroup 6 0x1ae43c0811f25f6142463792b908161c6437e86ff0cee51c455b410580022ca4244807f0a9e00042748ab71306261c082811516b604943c0840b01f220dc0428b14824b13b42da84890c26153c22594590e7e04040fe88a7111a225c4568813099a142463782b10a6904562e8807f0002029c8a392a70be214dc2d482f1162a02140f58e96820b12a4255878514064a9a072c8b3113a22b42c384890c2644a409b82a880ff00045228021014e0aac947807f07c20e140008b5b104e00045b08b570576371c118407f9f4a0aac2e88b19251e00040538105156e1e045b08b25036e045459a92d700fe23e4406899516523a6c0ff80e5162a22144d6916316a1045658c810501b2174431b8793004211cc9d941058f262c6408a8fa5014e0afc092800116ae2adc5ad8231164a04140eb4125857e1e4c58c81151f4a174431b85f50be64a3c0008125156e2d6c5b08b2500fe0414380853506d22cd4406880f1d362104275834316520ab40cf41258d8e049215fcb190f0109a63478268841352749769301093e194c10442ab8f261ba20ebc47f29f1047e1da8383023d04c62f98426814f029c09881d71511029e05381310556469415f8b451946072c9a487b0857f186c0989235174d029e09882ab014e186c8d282bf058a48d45d442c5968e072c43f87b0857f04c40eb80a715150abe66e80011695088e111878483ef04d4434800103ed08fe1cd83ec83af08fc8d281d707e10aae99080a7234a09ee3a78ae28483338c0008b4e847f04d4415423196a2000467241318f16029e88d937d0ba604c411c911b0b32029c120823f0462000430d91b922922d443c28b250a92040c1b787bf03722cba120c231000204c4522423f8462446c2e983008463446c2e991a504622b841188131234a2a1c11891a5168608c430d91b9234a08fc671914919ee15249478cff04fa04c488d859926fa008439a8121090e029c1618c4f0f3a040c1128f24847f08c4098911b0ba6186c8dc9149234a00846718cf7010615245a180cb1dde09ec7444231847e08c488d81310b32186c8dc91490242029c39b423f82622a22118d11b0ba62b8a098c131168a186c88d85d3246a4a3c09891a50cd20bea098d1a50e06186c91a911b0ba61dc400085b10b324a3c8dc9149234a1d545a887850ab212aca918b3502622cba114c167014901b627184df00da47f2105ccf10a9e339a0f4c12f03d2451c11983e883d304bc94780d9004229940d6874d1b2e31d40c78f7c83cf14dc29e82251be5077e0f58b748303165c31f412f80b202dc05c812e82e7339467789f515122f9429189fa822f450408c85ea81c32cec59c8a391e2e2c3a06ec0011489036602c80d90172038408b80dd025f077c2f881218c6e0f2c31e41178242036405c80590c3613cc1f181d524fd03760b98995025e301c947916b0242016406c824f1f4a045c0ad80dd254e1b0435d83a30be217d438986d9062a452c1da85370b5606040d683590b41060602d810f073e06020c4c00116ad05ce06c8059017a14dc2cb817302be18fa0b9c05901b202e4201412f80b2036405c812503aa1c32092c9950e29048606c8121024a036405c80e100b213cc094412582ae4c22090c0d900b2038405c91cd02ae045e8a491470dd1036602c80d9017a14ea06cc0e100b2452408a80d90dd104560008115060e2c9a06cc117096a036494791a50576038402c9149024200044178b2482430004a5984732169036608b805905de0bb47e08995096a03848a4928f08e6036208bc53f0be24a9c06e4115888e112408a40e181ba4a9c2f8928f228e08cc8d285d10b1e000402c914916d229145928ab716ae112407091210a7e2d44a5985a90106153c17880a51d2d03868d28b57228e08cc55b858f148a4a3c11280e116a252cc041854f0e85038636384b501c22dd206ed1490dd1036e0428e4281b300043c08b6916ae2c54a598b51148a112c2a780850e85016602c80b681ab2f642a78bda80b3046c1a5805901aa036c36c80d90d061c5206dc02127a2098c6ff805310a9036629283e50e25035602c834b024e0d541ab811b2292008454680d5228e46944138239251e1c4c15d91dd07ce175485385d501b2175428740d99dd6435481680db21ad03561a58713069618a41ec8715180e49d436484bb27f217c42fe83f1145a18f202cc34b01720164389843f062901661a580d90236049405c8a8d058a035402c83e506961c4a06cc68f092d016612787510c363f04279859d09761a3c28f83c500b2062206ac24f00a24be41b6861b070e0e348bb838e816f14f41ee853a81370254587400f80c2003c760407b88b224da022c7170017002c257403f89ee0352018c8c10ef9002e005807b006200fc203846c807f0bdc01f83b50062002c1ec827d07e601ec17c8045061e0c142b1802114b623141c984c90ef60e24105809b22d601d405b836b057e42d205bcca31a1609dc22d90668137008452d80910ef6212434f88c50e4206d4272839f016e15f40f181e501ba191c04d81d9045102de01088490d3e231452d82f724064fa470c808515120abc04d829f0532403c192900281370ccc73a854d0462328201fc03100420ea2018c3d907e60bdc0b9400d898a00fc33980b6801700c403d82f9008a002c006862f0c5a17e42fd84730852))))) (q (q (q (ReplayFast.packedGroup 6 0x5c16c80a707060e146ff82bb06320d2c0658653069223cc00d8015059a4adc2d5859b1b0a0d1c1598dff10fa139c177401b802e0d241a5910f068e0b640538383070a37fc06586590ca60aec24d801b003a119c06382f10b36497a00dc20308c6006ca5f83c2821b070411383512509005e00b82d881531aac6854017819609a400b80cb05760e141c18125021a0d2c054870b0d8204ac1f8410d82424ecc2ea80f08153032c1c18385024a1c34346868b014e19b415d834b068e02a41f887ab03c607ac75684e30a2a0bbc15840a98d1a4a3c8a39133091a14540864017870a005c1f886e705b1005e15d8383002e0c2401440178692032c15d80170e161a2418c401786a20d341a480cb05760e141c181b707d6005c18c868d07f6378c899853d03ae00a40e781eb228d005e2378405002e04c495380a8836f06dc065868f0e1906de1f3834d0692032c15d838507060c6419f868d0de6378c52d87ab03d6138c15982ee825709043d540cb82560d2412783b701c20d1c1a581b704aa032c15d838507060b6453287ab0ba618dc120826d04a60ee48f142538baa416479090db21ba3bac1fb90d6848321f447a8853027e04ec0f58e10825704ac16c41df8b3216a4270927482570e0c07082bb036e0c6413683b90496095453285d30c6e17c42f98131025611bc17c41cf8a2a25240e741b785a6029c16c412b938a0d143cd40e187060954070830905b1038616c870b0dc2095406582bb070a0e0c1b380a7251e0f940db86650db21b543d581eb0ba64a3c53280a701c2100424f88851bc6044c0ef84e70026005409585a903ae1e6c09f885281c3138c0708de3022625241208457028a4f1a070c4e3014e094c17380e1045a4f1c17a8eee85cf029c37483b7086e11e4439883d244a0b9a184c0a70ba60ab212ac3f101970b6406582bb070a0e0c0538ac70ba2095400083e7228e0ab411c80070312291c06480cf23ce2d72183c001158e0c2212ac0cb158e029c1c2838304aa2f4452a8bdb019e0f9c55f81b9251e2f7c2d1820084ab0aec06585d1014e0954129838507060f9c183870b0c7e0f9412686d9055a378c19f823905460a5c0648267045a044c1938ed2860f0f9c15d85d104a60e141c183071b960d1c18e923b01490c7605382b31b0a1b1c1788b44860f029c156838284ab032c15d838507060b6412a8306861f029c169430787ce17440538307061e46e436390310c320ab499d831d04cd0c3e43480a51ca50c1e053840108ea10cc137844d00aa53ec4348e2b1d0e38441e482f1014e2d4c748425585b2032c15d8385070600040038ac7014e37fc5238b59019e3b2c200843307ce53ec0fb8e1084030c3c587410d958e029ca7d830f17be2f6406a933117b5032e15d8383033e09b4100810d0196095401482bb070a0e0c0538dff060e0c7451c8b3b019e3b2a18ec22d1d950c1e1c18385014e37fc318810d057600041838ecb000e0e52065c2bb0052032c187c0010613001c58b40cb87060e140538dff0576295458780cb1ddd08061c1826d04020fa41848a6505b10c261f4819f05760e141c18309061e00a40539147251e37fc0f18267045a5474765825517bd0c3e086819f05760e141c1830f161e2cb45a38b031682095422e80b706a240b2187c19f0052029c2c88dff045a369406a43098c6208f47c5825517c908060cf838304da0aec1c28201000200a400380a7158e37fc5ac8b17019e3692100c38504020c1e000810d148e01fc520420185760802182c12500510c06053802885f317549eb42f1800208b44348e1085df0c8c06ac0d514a90b6615d802885a70e146ff8382858b118c9d9409b81362f82002c0a510d2001215fc5530a9621246ef8cf8857706ec1c1426584ca2a2c0008a4685672abc15182971cc10ac67bc905d1e4a43bc818841521d90ab631f81651bfd0aae0b292da839f295c5b6810117d107267bb8f790a063aba015c1c900021d7c15585d1014e00ac178914900422d443c28b571b8e2d820e4c75f03920ab4155802b22920f9c3c08d01168a33e41188ae30316073a156c2ab0056029c7df8a8f15c633046808b4504623e3c67742ab94d646e2015c0a70ebe186419a802b10b509ae5158001145100be033802e84cb099454480010f4e2902132c07f1511088e49a80011255087e01d87cd01ae00040c38953129e237a10ecadf00022ad2049d08b012642aa0dec1bd1ee6067a0ffc77b05a616ba0ebc2d91d4d0756347805504dd07463d092130b320aca0dbc3652869005e135826d002e087a0cfc11518e9049e05c81d4824b029c6ff411580022ca205dc0510175041601c849281fb055c60840fb87e6074205dc3ab0175032609380b6800f01fc09a8793014e03248dc92db0dd24a3c2f886c7000e1e142c88b75043a4482003c7930dd21b1c0c480010a8a03ec0f58f0709c62c5400392ed04c903ee0008b6107de2ada064d28f00022d4405381890f261ba40008b610ba201fc2a781350002029c244810501921e148a38115254e08e455b85f1054e020c59284490e86089429f85a905e2123474b40c98b6a122403f80c90e5631bc45980e5112503262768529000201fc4c38983130a16d424486130ba2153c01091fb162a0214267883706ee223444780f90446040407e80fb0182033c06485871132) (ReplayFast.packedGroup 6 0x3ec145802110920cac00589951bfa0304074869f133611c40db81a102a501be1ae8031007e01140dd800b094601bc07181eb01e2037c04880750d4a0a341c0871281bf00fc2ec82f700420e5c6b5409189460a644ca828880eb12c403a83b3075a415a03acf61075e3d5a037c4a300420df2018c5d918ee01d401881e509cd00c6022803f003200c43b0875f00de128c010837d003200c43af830a80eb0064018875f004235ac022803f0ec201bc13284a31092021403a817f01e101d600c80310ebe011401f876100de09940108d6b1092021425181e303ca0532037c1bb001606d40108d6b132a01bc193828d03e6536c103406f8946006408e8112807f06ec00581b50bb200642038ffd007e00c4944806f00ea265438b40758042046408682c1047901be00c803f00621d842ec9289003e0a4410a81b5080e3ff404880450946008403784e500ea4a1465181c1025901d611e86b104c2209400281c480df06ec005825a807f06d42038ffd012201140dd86c700de2654002803f01be07ac03a40df84ca128c010928502fa04b427288490aa609c203ac6c7037601bc4ca8005007e06d42038ffd008a176401082c1036a3ff413284a3004208f40be812d09ca0afc138403f803208440da84071ffa099401081e303ca00fc27288491946231404282771c7101be36381b5080e3ff42078413012201140dd800b0bb200646fe806f00a604cc15b85110af603a428b8e4704ca50cc0f28da11b2a05246a6406f837606d42078045001637f436385d923f6101c7fe80192a020bdc01080751cde08646b8819d034647042f6875d0ab604c40ec81e51ad6212406f8c11021e01ba06fc02106b6231470b808502e2099203ac1bb036a103c022800b1bfa01d427f80e901d606d42038ffd04ca00640dd840f008a002c6fe817b0d8e540404883f5094600846b587b71092054c042819301be263420d823d1af6155206fce231c4a389c7198e2d04ae0c843674075803206ec0da840f008a002c6fe817b0d8e17648fd84071ffa01d4073821080eb128c0108d6b0f6e054c03a81931eda3d6c1498f4e808b06ec00581b50bb2128c00c8021233e465417e80df080e3ff46b587b723f60634132825b0a4206c40229535111215f40a9807503263db471782991eb506c62ec801910b20a4400f9288831b06d406f84071ffa00840dd82fd233e35ac0058019232a06c206fc5d90376002c06f8045003246548cf8021111215f4290861e81bf006417b85d9072e008427287b723f606ec17e800b036a128c0c681530326011434495330d8e0cac4249305062e03ec06f869f050233e206fc4f501bd01160dd82fd00890706685845d174d06de2518193091207e495c40cb81e6032a096c12d1f1906c600c80210e2e148436395350d3e3c5c4244095812a2d120cccf831f3e0ebc7d7412b8256362a096cf3d07663fa2089c289025a12c414d8112825b09cc1508293025905f67fc817d1f21053671f8e37075e392a098c1e3220904b67af9055076241d2095cdaf075e3662089d0411ea60ec4814410d842a4c0a078c12d1cba3a0c1d98e2881ab0bdc06a831681c303cc54440d581aa068427c814d036103560d081ac81972cb413b8b20803b151400e406f80de4c6a063cbe100022c4a062c0051045025e06686170df24ae4244821280db14ac1a08c56803b185c066860b07fa060c44b864e802f323404e4005803a001434780e0800b005c002401b845a032a002c01b0692001426183f08037006c00bc2bb002e00a200dc383003a100415d838500da00a400d94fb07e1006e200842f003501b6052806d060a26e2036c1f710d209ac22b8001010e1572015c1e1149e1aba00ec2d9061e0b64015801d069200141c280d4803b0074000802b05b2029c15d83850706025c6f180b7000e2d74523854516b1007601582d9014e0aec1c28383018e08b400e83191d4e1c2c115928f1bc602dc2958a8319e633a409f854f018a0abc2e78113033201b40e481eb03162b7200ec02b05b20e141a4801d01ab122c0e880170471007606a8349070a0e0c16c80a7018e08b415d8287003903561c2838305b2029c063822d05763bba063c02b05b2029c15d8385070628e459d80cf018e01641338eee818f029c6f180b704cd00ae16c80a7070a0e0c015822d018e032e51c80cf1675031e1c2838305b2029c015822d012e001c1ea402b86960e0c15d83191bc61c2c19f822b06a20d3c16c838501e21e5406380011d7a3b2c7698ed90cea0a5c1228a33162e044c01581eb07e1031e0538385003a025e563801707e100765458cf1041615146038cfa802f001406582bb070a0e0c05382e12292174c6ff81210f5609a42f9879b242616a41a4834d06a20c646f181d70e161a34a43848d039d001600b82d9000a08cc4ed810c800b032c13480048037012c052809d0b9e025a002c0cb070a006c00280a522660fc2002c0cb00361a3438582d9014e0e0c1c280171bfe0aec27180051bc60cfc00e83f1254e0b1415982f11292044c1a68467110e115a00ec0a7070a080400080d4800b032c00d868d0e16138c16c8385014e0aec1a3851504020bbc00080048037032c00d86c107e1006e16c80a707060e1400b8dff05760c641a5834901961964329801b014a4b042e782cd09364adc02682508037)) (q (ReplayFast.packedGroup 6 0x2a201ec00b206a00a4878829703b64182014c00b0072019c26e80290632011c4e080b48053002c033803901720d2c3cc94730052301c53280a4806f43c48df9060801f002c81a8061001e002c87590f10cea3592007c00b00c2003c85790eb001a40d48df9061052a00dc046908e806f002c14a803707a600f440a81cb2812096433f83ab279e43da046c00b21d600e41768ef3028a02264718a5480c3002c0078049215d00f619b941310521f243698061011a02242a486ec801f0d9c388800b001a0d9c337800f079a4182007c00b06ce24bc81a829f21d6052401b800f0982131c872868700a6033c252400d8e26002c875800b00923ca400682ed211e472c41d88cb067a1b4c01e8e8d0a56129c87880050e0a50f434e9060809300e4062403d801600347948039007a37fc0058f29007243aca72813f0a562a0c0008a3e807b002c176908f067a00e4002885121d500360059035125e0c64005824f1e523bcc875813b0a56032c746803d21e2003402490e480c7045c52c40498016013401c8df91bf601a408b8a59052e001483089eb09b2506a01ec00b01963a3401c8f291de643ac09d82230a56093c01e80ab0486162c8308063068204243eb87d522c21ed43e680d521ca14842818a950922035c08b818700923dea06ac0cf27e9032e0058f2921d614ac779813b019643c407080d50982037a070c00b1e523bcc875813b007243942908a010a06450454a40d5801643ac06a82950f82418206ac00b1e5214ac01c816e819719d434c82a30996185205ac00b0c7e00a2038c3b9042101b621582f28073002c03d803900da3a3405a90e500e243ac2638399215e0014a1d84e301960564779850319b600045a440cb801600e40388399215e001487a828f0cb602d4036943b09c643c474690e521d6131c09a8f29207a14ac0068c551de60cf436d908e80e301c438940bb80160a9414f90f1085640d2038c00b132a01b474680b521ca43ac263803900e23ca402e847b00f604d401480cf1f4a18c49ed844f1ef63bcc28180ab1a42155c72c88ab115219140c2821e816b002c0368e8d007201ec09a80b5017643c40658005132a0c0c0ac90351e5243ac01b82a30cea017c265808b0f96232435a8697089e0a3a065c717017701ec05a80530d0e032a05ac00b00da00e403d80b521e21a1c05d80052876004c065c0cf110902ee00582d7079a05b205ac00b0d5a00e405a8f290e2226542008443063102d6005806d1d1a43ac2658ef3006604d407c805f02da26542009035054619d4045864121e901b601c806d000a50fa036c039065e1c4201cc00b20c200e47468649001601ec83080391d1a01b487293e9016a43c4857829b0d3604d449784010bee02ea05ac00b00f6418401c8e8d00da439400581670052033c3a0406d8016418401c8e8d00da02d4388406d8016418401c8e8d00f604d4065903500da42bc337892f05260554794847d06520a1412e406d801643ac01c8e8d00f600140b3816302ba3bcc0148f2921ea140c0e1806c8197002c83080391d1a01ec06586491de5032e005953521d6140c0678d210016265c1e3894721ed00e6005813500720a6414a829d215e40d4878899512e20b4420080291de643ac87b90e50c62140c33e8e588073002c01c80cb0982035487280df10be43c206fc07b019e45aa06ac00b098e43aa01cc00b007200dc01a90e5206a3dec34a946c8197002c030813501161f2c46480cb21e204143f6810b21ca40d43389195079243da067c00b01a9032e06780ca81ab4a3c01440cf80161b1c014830717b1032e005882d005102ee794815b1fbd02d60b38fde8163002c14c82a5015341841e690f081230004544407b80160c0203ac713018a05948a3804f801600a2022c00b0e0d006600580210051002e00c800a805f011c058802e807f058c062400b87d2002c1f54021804203140108005033e2b1c58c928f1c761e0405980071a0231445a2821b15c5008601f819f014e174401080450ace013c03a892f06ca1b64a8283e505be4fcc03d806f042a489413c407b807e008403a892f014e013c36c83e5008a0d942b395050d1a2b1c0de83a7083202cc86f81ef000e489458c80a880eb029c1f48fa51bfd013e0228567007e029c01088050cde360c1b2950500e9011601f80a705ee00840228365049a013c34683170db220146c192730355013e053804506ca00fc010804f100a01d4947950480eb01d40538dbf08a600841d281bc80eb029c228404f814e01141b2803f033e174456380210db20f9434593f31b7e348402782df00ea085403d80d3167e001c5b1407b9d960ecc7574075814e34840cf80211ee601bc55180cf04f101be71d81ac809f008405d80b5014e03d2022c03f008a38ec1f4404580420494497403f886a10141f48fa5018a1c3a018c24d06721e6a005c0310376002c3bb870c8063037c018803f0376002c0da85d905ee01142fc930523f61b0414585a7062d011603a806f03060d74018803f008a06ec00581b50bb200643ba807b151a1b0436381f3009e47ec17b832b260a035203dc021019603cc2998781194601ec628407581be01bc1ae8031007e01140da81bb0bb20bdc251802123f60e5c36086c70f6e13941958849260a01d4070823d010a04ac0cc81e51a96156a03ac2f7062e) (q (ReplayFast.packedGroup 6 0x29145b0883700f203943e24011812a02240398065000208c45b28205148a2cbc0008c63156e037c1c58e050fe22174008948f1649025603987a900c902260398001166901ce0398a89198208140444073846233040398c63011302546824073826a3c34106914915a603e45718ca30bbe1e12032c00100ca2d9a031c18b012d00de0208033098e027200fc0ab0a0e00f200cc07b013e1aec36086c70032001417b803701aa02c436c82eb077a0c5c02786290ba2008402c92a7151a17cc3bb930503fe16ac25f8c19003e01cc48d8362806f027c00c800501b6013c363928f018e18a404d8001033e00dc0c78fa51cca03bc02fcd6f001900de044805f00c60a4c2ad8036818f2d3403791028137000436380c1033e2f645ed809b251e12cc5ef409b8c2e0004063809b0a9a16ec13a863303ea401206dc06501b607b4032820081b72d1404f811d01b6062208ec6c716a1036e04f8b450d8e047407780db001d04760328135023e0194272409f800a1c52030c065033e04d4947811f031d006600c804d800a1c4a00cc01907b2033c04f804f00320c34002804d1c76038c007404da8b60154027801904fa4bb4a7d830d000a01940cf80e3023a047c0c7804d0226083c030411f80fe02ca08ec0390156014401e818f0a060622032cac7009d008e01180028017002c03241198016145208bc00b115d024e00580928227002c0e4411180162492086c00b11e9042e00581e68213002c10441078016047a082c00b07ad03ee005849481eb002c23440f3801621f2078c00b058d03b6005826281d7002c08840e9801608ba073c00b0349010e005804281c7002c0ee40e180160b5a06fc00b0f6503760058efc81af002c21840d5801624ba065c00b299102fe0058dc68177002c6ac40b580164eca058c00b100902be005831a815b002c77640ab80163a1a054c00b2111027600590a88123002c82d408d80163bd2045c00b21b902260058f4c80fb002c81b4071801640ba036c00b063101ae0058e5280d3002c3374063801635fa030c00b1eed017e0058f6880bb002c7ba4051801638aa026c00b1ef101260058424808f002c211404580163a42020c00b215500fe0058eee807b002c708403b801640c201cc00b1d1100de0058f58806b002c76f4033801639ca017c00b1e2100ae00590868053002c8454027801639aa011c00b03223bba00dc1650089005e0e98022801f0374544400d8016053a004c4e30461000e00590f50e26012400590eb001a00e40018ef30012003c0a280171d19003e00780390111002600580031de643ac007800d00723ca4055852b02760024746805f13aa423c17490af06621b8c3ec86de8013092c02580628007002c875800f001a0bfc17990af211e000c79481412821000e005800d05fe0bcc0018e8d005e1c42001c00b001a0bfc85782f3211e0c94875800f0292460c1bd80030012211c42187c707a6022c83084cb109643c200bc067004d003e005800d002e006c01b8ef3001e3ca4014813b21d500a60058039002e03140078f29001a0ba4014908e8037002c00b800d0092006c174908e8037002c0068017001e3ca400d8e8d1de604dc01c8029867a0014384401b807200fa00bc00b001e3ca40068039215e006c00b8e8d00be04f415280bb044643c417983130d1251b484783b91ef6091c05791cb219200d402040178016003400d8051215e003c794824b007200a43dc9061053643c4036801721d6045c0bc4029801a006c01c893b001607c401c800d0036014403490af1bf237ec847802921e20a6c830806b0f2100a600581e51ef607c401c800d00360144034907321ee003c7948df91bf61a2421586930aaa472c2d28b8d106a439426085728037002c00680291d1a012c0078f29215e3bcc09c8039003600ac04f946d07560ee47bd90c9012205d4124803b0272088c05589070f9e1fac3da819500ba072c04e402b801600340078f29215e3bcc09c80291d1a006c01c868921e24624830806b004f02fc7ef401b8016265c77990af007210cc21d840106e211541718aa3004e006a014c00b001e3ca48578ef302720b5c198800d00be0a9414c803321e2418434486a506a651b4014883f04dd00a60058f7b001e3ca477980ab001a092c01c8709151a0af418b8029077203b2014c00b21b600e411190c9049205d446f87d5020e085c0158a5d1ce1003e005800d00523a3401e800f215e02c416b400f801600340148e8d007a3bcc01c800f008e46fc83080c505d2423c36980ad066e0ad441d88cb009a12e486d404d80161fa2023c00b00523a34006803d1de600cc01c90f1053a41841a785271f7206bc038908f0ca2436c864841f27be091c36980ad28da0cec53382b9135e3dec03e8041908a20d201ec00b007200f4857803f818a0bfa01ec00b054a0a64878884b20c100be005800d0072012ca2b824b005e06fc03380a10bae37e46fd868908c2135426d935b033616bc9e0817705864db4a8c8725062d00de01f82fe8053003401c804b00c2515a007c00b0d3a1a6401b400d8016003481a803921d6003c7468067007a011c4918029018a3dec87880410cea1a6494a881f11921ad426084c5014201348724047801600340078e8d008e24ba030c00b0e65011e0058733038d00f60059035007a42bc33782a10526) (ReplayFast.packedGroup 6 0x94062804f251e0094009807b005200ac2828237080201b40028031023245ac36383f080630fe4240888480571004036807b02d609fc05c92db021100a6029816525b609fc250401b811a0b9403e4013804a001403d870b0036033ca4e94d50026013c2e791b5051d009601287130052033c6c14029804a00242158025009e0024053844f00be1412013c0a9098e00a2012c71300f61c5401580b10d1e00940788365009e4a3c7d28773004e08c436389010e92075401881050ed5009e04980370066131c01e82d5004d00ce05682d5015100ae38a86830db201ec1f24025801e00940158041028a00d2015c149028600fa012c0330072051c01e401b8a0a002408c804f014e1dca00bd28319de2d145d3890500161e1200acab300022b6a006c0ed01d1002e005800d002a005c007801b132a031c06a401b802e003c005800d002a006c02c80a708fa02f406a853702ce060200dc06902c601b200bc017180e08c200bc4c1026a0054006800b014e005c077806d14ca04ba00bc4c1026a029200ac01500b2093c00b812f00364a9c31d8025046226a425a85cf104a45048a283912a7231f40854025802a006c94792a701b2005c097863b05f6003c0538021968a33bc0318ae2803717c49858015002e4a3c06c800b014e1c348b58172802f002c00b85f10a76030c00b85f10621005e005801500b2003400b80bd132a1c4a00bc5370a76165c31c815f02ae035200ad28f001a002c03680a7002a4c0402984b504410056a46800d001601b403480a7002a05cc00d8994802b452404d400d814e003430c92ed002a08c400b8021001e141478b8b57000205ca010c00b0e2600342f880db02be14ea00bc00d0be2008429f84bd002d00860338017809600540518fa50141005600685f126150036006800b0e19003600691b90d124a9c81e86c8801b18f400b801523720034953812f03d2048c11280210c0602f4a32825f0132039a010c68927f21b2200bc017002a46e400580e10c7a18dc2e98229001e08c48a480a70a0a3c5c693800719dd005e00589710e250056005871302be18f2006c04d001702dc00a811b01b600341128121001617c406d80b7001a089400a811b04724fe460386830d920f9c0104015801a036c05b8225229211ca006c00b180e08c4053928f293a1c2c8a480250be24fe429b84bd0056010c023801500de012402d8505051e0034007858f00c2005c02e406f808e036c01286350be20a9ca17823880b7002c94780150e9a02dc38591490092452c374809d1b2e0f7a024c2f700860094015800b0be214dc25e93f90bea029c603928f293a02dc34180dd016a0f9404f80e50172016c075401580161a0c01285f127f2301c3648049005614dc2d480db0c6a17cc2f780a7251e527405b870b229218a43bb8eab00de003c2c781570baa03c400a80f1016203ec1dc80fe80df14140068230809300942f880cb002a02d2006c037001a0dcc18680e2808f009400585f127f2301c341804707ce1b22023c0251f4a00ac021899f0be200869fc800b180e02dc341870b0d92008400c80d70251010e01285f127f2002c60380b7251e1a0c38586c900860084037857901ae006453281288087002c38580a7016e036c07e80f10be200541e380b0802b002c29b85a927f202dc34180590db20d6436c9539002a1684145402b801602dc05393bf01b6056c2f88537097a301c38580a1014a012c532812f0161009600580db016e18dc012815b09b9009631b8597004a03249738120804b002c31b85970a6e181430192bd0ba64a9c0538c07251e527405b8683004a032c02480471702039411f802b00161a0c31b8597257a039495385d3251e08fc5c080a7180e527405b858f079e07a41dd805a80570484087805b077615e2012c6370b2e14dc3018593229218a416780250b1e005c0058c070462029c947949d0e16452401b808b00560c9404e40258c52002c31b85930b2e14dc30182cf180e08c4053928f293a1c2c8a4800f006e027402181491c31002e053802516ea08c4947949d0015018e2a78062813f01645c04025814e037c01283d9251e4cec04f80a4804b037c0628714802b1b641658127002a00942f5409b81361ba2072c0a707ca0c5206fc0db02b602da06dc63f0c7a165c50140c782aa05840e1409f83d61eaa04ecc51000e31aa004c00b0011026e0038ac70165021611b804e80e718c40274065a5b6013a008d28f22922d14008823100e62e9c3c2800f014e052c0328d211c0602142824065801e029c0328cee80e745240538b45158e00441188fa5032e15640398ba5173e0a0c55c86230956161445681a9171101ce7d280a703ea01cc6778fa5012a062c5714095891215042da8919095a034c4ca4073a292029c6748ff715b9019606683fd0912225c89440578c7e1664a5d863c802301940279149014e004456382311a1233bc3c285c10c4612ac9478d0113ea328c3ab807315c608cc20582e11f4a015c7d88663151101ce2ac81b925221612032cb4500230004597800100ca08c40278073156e45243c280a716ae261400884390eae06e4044898b148a020c70287d102a21fc42f185e1164a21943fc81690229022611884ab0c462d5c2a085c116c252cc2ac83d111721db498a4073a2921e140538b570466102c7d2827f01f2)))) (q (q (ReplayFast.packedGroup 5 0x228c7e9945103f63144660800501ea37fc01140138316004c007401b80060004680818b1136004e74d8012802f000c00080731a0a029c677800b0f0a1514066837700421a4404b4011800600040398d05014e33bc0058785001e151406683790e0618ec8dc8ae304621714041806324ca34042438d030306004491388950f86004e0d985048023171c041854509da1ab400987e11136143440d87ba800f013c0018001000e004200ac0030f020004571928f18663402003c007001e000c00082f70012029c7d28f0f24e633bc57187811a0230cc48480d3086e117c1db400780060004003801700060004008400794ca006a001cb45004e000c039805716c9000e003800f010a000a003cb45002a02cc00f8135000e08f200fc0030466013a00acb2f009e007c592800304661e045a282f70016029ca47878516ae005459a401f800601cc5b2823704662b1c00787810e0645d44068861123e1412001c04f0052007c0538b5700161e145638703168a2cbc0018b2508822adc11a800f02a202042824003956e2cbc5a28025166a10e4015800300f2013c0148ac70e06413407b8e9b0f0221d411a847906ea003a015c04f00522b1c381800b0f0a00140538b2f0eae2adc0dc82f7065a4a3c38980890d7a0ed2014c09b1689009e0598007009d00960128781168a013ca9b809a804b2d1410b823b291e026a00fc239047604d45a2807f0166006e56383f0802b10f41fa82171f4a003c08081fd0d8a203c45282a9046246e42f9879b24260cb42358765076a1212009ce9b10224b4c0e64009809e2654416914702ce000e01280150026000c4b880088007004c0048025018a000c00a802502ca001401486db0ca6196c03a80650d91000e014801b002a004c012800302220b6c02780270462173c94182ac80370054009802500d601c403e80290006001401d8483098e013c01782310556002c2224015805600a405d806d00060094002801f0026148400480f30036013c0058505251e03147d2801504621b1c96d86c32372173c0ef815f0bde1384164810d0b560274241807706820242014c01300520092015c013004a00a40098009009e00ac0128005083a031400985210d1209bc02a8135003e113400585051f4a005411886c71e1e077c3c0952304f600c46938d2100fe21fc59d403182261d54374818b168900560438015043a02fc3c2402b804a007c00980030056031409a80030cf2045c280804f0c623962015c0ad05ba02a2014c70b0011007e012801f0e1600a200fc03d00060b940358013003e02ac027844d00521a24137852100aa3484028856905a20112014c0090027) (ReplayFast.packedGroup 3 0x341400580a70f0a33bc00880091f4a2b8c9478d010316004c3c081f5269a1eb404a8cc1033e08c400a91b90182034c2fa845f002e1af45468107073a02ba00bc011000600040398d05000e002c3c2928f1a0202cc7d28ae30316004c3c080d118a1004e9478d01014e33bc4278f0f18a21dbc1184011801e0044001800100e6341400380a719de033400587850e0602cc3c081f507fa380c00e87fd112e01e46808fd31f8a15642db8ae3090e27d42e984e1194612a47244011800600040398d05000e029c677800b0f0a003c2a280cd09da0de405980110be61864680801704624b6c1198ae30036143437080131002)) (q (ReplayFast.packedGroup 2 0x69c42d802d24420032009c001014e33bc58c800f0a8a033408194511142229c44c87e71f8a121c009823113ea186431d91c915c5004e04794fa80231e0402780030002029c677800b0f0a0044482800e8023000c3c08001009e001c0598fa5251e2b8c68093491945002600380b30006000417b870300e6) (q (ReplayFast.packedGroup 1 0xc0008009009e001c0088b190166002c3c2801318a2001400c800d1a02029c677800f0a8a033425683770d220082006c0a70ba2186470687452372) (ReplayFast.packedGroup 0 0x2400380b300060004027800b0f0a00440098c51000a00344138230801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33156 : (runProg 6 (evenMask 217) (s33156,get4 s33156 0) p33156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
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
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33156 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,(R (R Z7395 u16 16) u119 119),(R u1 Z3 1)⟩,⟨(R u109 Z659 109),Z4648,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1489 u30 30),(R (R (R Z5410 u62 62) u84 84) u126 126),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2324 109),Z6612,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z158,Z3633,(R Z7582 u104 104),Z158⟩,⟨Z958,(R Z4860 u96 96),Z958,Z958⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5636 u62 62) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),Z6834,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z309,Z3830,(R Z7846 u119 119),Z309⟩,⟨Z1134,(R (R Z5061 u78 78) u91 91),Z1134,Z1134⟩,⟨Z1955,(R (R (R Z5777 u62 62) u96 96) u126 126),Z1955,Z1955⟩,⟨Z2807,(R Z7055 u16 16),Z2807,Z2807⟩⟩,⟨⟨Z455,(R Z4168 u78 78),Z455,Z455⟩,⟨Z1230,Z5234,Z1230,Z1230⟩,⟨(R u43 Z2210 43),(R Z6200 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u45 Z3119 45),(R Z7278 u104 104),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3498,(R Z7428 u104 104),(R u65 Z26 65)⟩,⟨Z750,(R (R Z4722 u62 62) u126 126),Z750,Z750⟩,⟨Z1514,(R (R Z5479 u62 62) u126 126),Z1514,Z1514⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6748 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3682,(R Z7637 u104 104),(R Z190 u84 84)⟩,⟨Z1002,Z4888,Z1002,Z1002⟩,⟨Z1779,(R (R Z5667 u91 91) u96 96),Z1779,Z1779⟩,⟨(R u113 Z2603 113),(R Z6875 u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z343,Z3886,Z343,Z343⟩,⟨Z1150,(R (R Z5105 u78 78) u96 96),Z1150,Z1150⟩,⟨(R Z1992 u104 104),(R (R Z5826 u62 62) u126 126),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u113 Z2928 113),(R Z7137 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z499,(R Z4296 u84 84),Z499,Z499⟩,⟨(R Z1301 u91 91),(R Z5271 u96 96),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u107 Z2234 107),(R (R Z6270 u16 16) u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3262 u119 119) u128 128),(R (R Z7311 u16 16) u30 30),(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3540,Z7481,(R u1 Z43 1)⟩,⟨(R (R Z829 u78 78) u96 96),(R Z4763 u78 78),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1577,(R Z5532 u96 96),Z1577,Z1577⟩,⟨(R u49 Z2490 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z247,Z3724,(R Z7676 u104 104),Z247⟩,⟨Z1077,(R Z4946 u84 84),Z1077,Z1077⟩,⟨Z1837,(R (R (R Z5715 u62 62) u96 96) u126 126),Z1837,Z1837⟩,⟨(R u120 Z2665 120),(R Z6925 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z363,(R (R Z4044 u62 62) u126 126),Z363,Z363⟩,⟨Z1167,(R (R Z5152 u78 78) u96 96),Z1167,Z1167⟩,⟨Z2050,(R (R Z5866 u62 62) u126 126),Z2050,Z2050⟩,⟨Z2986,(R (R Z7182 u16 16) u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u107 Z545 107),(R Z4472 u91 91),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1344 92),Z5311,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u43 Z2250 43),(R Z6338 u119 119),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3328,(R (R Z7329 u16 16) u119 119),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,(R Z7535 u30 30),(R u1 Z91 1)⟩,⟨Z908,Z4810,Z908,Z908⟩,⟨Z1596,Z5576,Z1596,Z1596⟩,⟨(R u113 Z2515 113),(R Z6797 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z276,Z3773,(R (R Z7776 u30 30) u104 104),Z276⟩,⟨Z1108,(R Z5018 u96 96),Z1108,Z1108⟩,⟨(R Z1885 u104 104),(R Z5756 u96 96),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2734,Z6977,Z2734,Z2734⟩⟩,⟨⟨Z390,(R (R Z4116 u62 62) u126 126),Z390,Z390⟩,⟨(R Z1198 u119 119),(R (R (R Z5181 u62 62) u78 78) u126 126),(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6010,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3033 107),Z7213,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z602,(R (R (R Z4581 u62 62) u96 96) u126 126),Z602,Z602⟩,⟨(R Z1383 u28 28),(R (R Z5377 u84 84) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2307 45),Z6442,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3394,(R (R (R Z7367 u16 16) u30 30) u119 119),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3460,(R Z7402 u30 30),(R u1 Z8 1)⟩,⟨(R Z665 u78 78),(R (R Z4685 u62 62) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1494,(R (R (R Z5417 u62 62) u84 84) u126 126),Z1494,Z1494⟩,⟨(R u109 Z2328 109),Z6682,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z162,Z3641,(R Z7598 u30 30),Z162⟩,⟨Z981,(R (R (R Z4866 u62 62) u96 96) u126 126),Z981,Z981⟩,⟨Z1742,(R (R Z5650 u62 62) u126 126),Z1742,Z1742⟩,⟨(R u113 Z2552 113),(R (R Z6850 u30 30) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z323,Z3848,Z323,Z323⟩,⟨Z1138,(R Z5070 u78 78),Z1138,Z1138⟩,⟨Z1964,(R (R (R Z5786 u62 62) u96 96) u126 126),Z1964,Z1964⟩,⟨(R Z2812 u56 56),(R Z7061 u16 16),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z471,(R (R (R Z4184 u62 62) u78 78) u126 126),Z471,Z471⟩,⟨(R (R Z1248 u84 84) u96 96),(R (R Z5248 u91 91) u96 96),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨(R u43 Z2216 43),(R Z6235 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3145 109),(R Z7296 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,Z7439,(R u65 Z30 65)⟩,⟨Z773,(R Z4733 u78 78),Z773,Z773⟩,⟨Z1518,Z5494,Z1518,Z1518⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6753,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z194,Z3690,(R Z7653 u30 30),Z194⟩,⟨(R Z1011 u28 28),Z4902,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1784,(R (R (R Z5685 u62 62) u91 91) u126 126),Z1784,Z1784⟩,⟨(R u113 Z2617 113),(R Z6895 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z347,(R Z3978 u78 78),Z347,Z347⟩,⟨Z1154,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1154,Z1154⟩,⟨Z1996,(R (R Z5841 u62 62) u126 126),Z1996,Z1996⟩,⟨Z2942,(R Z7141 u30 30),Z2942,Z2942⟩⟩,⟨⟨(R Z506 u78 78),Z4352,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1306 u91 91),(R Z5276 u96 96),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2238 107),(R Z6280 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3283 64),(R Z7315 u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3548,Z7504,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4773,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1581,(R Z5544 u96 96),Z1581,Z1581⟩,⟨(R u49 Z2496 49),(R (R Z6776 u16 16) u119 119),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z260,Z3741,(R Z7701 u30 30),Z260⟩,⟨Z1090,(R (R Z4964 u62 62) u126 126),Z1090,Z1090⟩,⟨Z1853,(R (R Z5730 u62 62) u126 126),Z1853,Z1853⟩,⟨(R Z2678 u84 84),Z6935,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z372,(R Z4074 u91 91),Z372,Z372⟩,⟨Z1176,(R Z5157 u78 78),Z1176,Z1176⟩,⟨Z2056,Z5953,Z2056,Z2056⟩,⟨(R Z2993 u126 126),Z7188,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4494 u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u92 Z1348 92),(R (R (R Z5338 u62 62) u84 84) u126 126),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2270 107),Z6372,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3357,(R Z7336 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,Z7547,(R u65 Z116 65)⟩,⟨Z929,(R Z4816 u96 96),Z929,Z929⟩,⟨Z1618,(R (R Z5584 u62 62) u126 126),Z1618,Z1618⟩,⟨(R u113 Z2519 113),Z6806,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z289,Z3799,(R (R Z7782 u30 30) u104 104),Z289⟩,⟨Z1122,(R (R Z5027 u62 62) u126 126),Z1122,Z1122⟩,⟨(R Z1889 u104 104),(R Z5761 u96 96),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R (R Z2758 u56 56) u62 62),Z6988,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z400,(R (R Z4126 u78 78) u84 84),Z400,Z400⟩,⟨Z1203,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1203,Z1203⟩,⟨Z2175,Z6042,Z2175,Z2175⟩,⟨Z3052,(R Z7229 u30 30),Z3052,Z3052⟩⟩,⟨⟨(R u92 Z607 92),Z4592,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R (R u92 (R (R Z1460 u84 84) u91 91) 92) u96 96),(R Z5383 u84 84),(R (R u92 (R (R Z1460 u84 84) u91 91) 92) u96 96),(R (R u92 (R (R Z1460 u84 84) u91 91) 92) u96 96)⟩,⟨(R u45 Z2311 45),Z6476,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3412,(R Z7375 u16 16),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,Z7409,(R u1 Z18 1)⟩,⟨(R (R Z695 u16 16) u30 30),Z4690,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1498,(R (R Z5441 u62 62) u126 126),Z1498,Z1498⟩,⟨(R u45 Z2333 45),(R Z6722 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z167,Z3654,(R (R Z7602 u30 30) u119 119),Z167⟩,⟨(R (R Z986 u84 84) u91 91),(R (R Z4874 u62 62) u126 126),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1756,(R Z5658 u91 91),Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R Z6854 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z331,Z3861,Z331,Z331⟩,⟨Z1142,(R (R Z5079 u78 78) u84 84),Z1142,Z1142⟩,⟨Z1976,(R (R Z5805 u62 62) u126 126),Z1976,Z1976⟩,⟨(R u120 (R (R Z2889 u104 104) u119 119) 120),(R Z7073 u30 30),(R u120 (R (R Z2889 u104 104) u119 119) 120),(R u120 (R (R Z2889 u104 104) u119 119) 120)⟩⟩,⟨⟨Z477,Z4220,Z477,Z477⟩,⟨Z1275,(R Z5257 u91 91),Z1275,Z1275⟩,⟨(R u43 Z2225 43),(R Z6244 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3153 u126 126),(R (R Z7301 u16 16) u104 104),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3517,(R (R Z7455 u30 30) u104 104),Z35⟩,⟨Z808,(R Z4751 u78 78),Z808,Z808⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),Z5502,(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨Z2435,(R Z6758 u104 104),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z221 65),Z3710,(R (R Z7657 u30 30) u119 119),(R u65 Z221 65)⟩,⟨Z1063,(R Z4912 u78 78),Z1063,Z1063⟩,⟨(R u43 Z1804 43),(R (R (R Z5696 u62 62) u91 91) u126 126),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R Z2649 u56 56),Z6910,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z351,(R Z3986 u84 84),Z351,Z351⟩,⟨Z1158,(R (R Z5137 u78 78) u91 91),Z1158,Z1158⟩,⟨Z2020,(R (R Z5850 u62 62) u126 126),Z2020,Z2020⟩,⟨Z2960,(R Z7173 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R Z510 u78 78),Z4380,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1317,(R (R Z5296 u62 62) u126 126),Z1317,Z1317⟩,⟨Z2242,Z6296,Z2242,Z2242⟩,⟨Z3318,(R Z7320 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3557,(R Z7513 u30 30),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4784 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1585,(R (R (R Z5549 u62 62) u96 96) u126 126),Z1585,Z1585⟩,⟨(R u113 Z2506 113),Z6782,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z265,Z3760,(R Z7724 u119 119),Z265⟩,⟨Z1095,(R (R Z4992 u91 91) u96 96),Z1095,Z1095⟩,⟨Z1862,Z5742,Z1862,Z1862⟩,⟨(R u49 Z2693 49),Z6941,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4082 u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1182,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1182,Z1182⟩,⟨Z2064,Z5972,Z2064,Z2064⟩,⟨(R Z2998 u126 126),(R Z7196 u104 104),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4510 u91 91),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1353,(R (R (R Z5353 u84 84) u91 91) u96 96),Z1353,Z1353⟩,⟨(R u107 Z2274 107),(R Z6414 u30 30),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3378,(R (R Z7344 u16 16) u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R Z7555 u104 104),(R u65 Z126 65)⟩,⟨(R Z933 u84 84),(R (R Z4836 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1622 u96 96),(R Z5609 u96 96),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u49 Z2524 49),(R Z6815 u119 119),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z296,Z3813,(R Z7787 u30 30),Z296⟩,⟨Z1126,(R (R Z5045 u62 62) u126 126),Z1126,Z1126⟩,⟨(R u45 Z1904 45),(R Z5767 u96 96),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2770,(R Z7004 u30 30),Z2770,Z2770⟩⟩,⟨⟨(R Z404 u104 104),(R Z4148 u78 78),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1212,(R (R (R Z5206 u62 62) u84 84) u126 126),Z1212,Z1212⟩,⟨Z2197,Z6072,Z2197,Z2197⟩,⟨(R Z3076 u28 28),Z7236,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4614 u62 62) u126 126),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R (R u92 (R (R Z1464 u84 84) u91 91) 92) u96 96),(R Z5392 u84 84),(R (R u92 (R (R Z1464 u84 84) u91 91) 92) u96 96),(R (R u92 (R (R Z1464 u84 84) u91 91) 92) u96 96)⟩,⟨(R u109 Z2315 109),(R Z6572 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3432,(R Z7381 u16 16),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,Z7418,(R u65 Z22 65)⟩,⟨(R Z746 u16 16),(R (R Z4703 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1503,(R (R Z5462 u62 62) u126 126),Z1503,Z1503⟩,⟨(R u109 Z2356 109),Z6736,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z182,Z3672,(R Z7618 u104 104),Z182⟩,⟨Z995,(R (R Z4881 u62 62) u126 126),Z995,Z995⟩,⟨Z1772,(R (R Z5663 u91 91) u96 96),Z1772,Z1772⟩,⟨(R u49 Z2576 49),(R Z6869 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z335,Z3875,Z335,Z335⟩,⟨Z1146,(R Z5097 u78 78),Z1146,Z1146⟩,⟨Z1988,(R (R Z5814 u62 62) u126 126),Z1988,Z1988⟩,⟨Z2893,(R Z7092 u119 119),Z2893,Z2893⟩⟩,⟨⟨Z485,(R (R Z4246 u62 62) u126 126),Z485,Z485⟩,⟨Z1280,Z5267,Z1280,Z1280⟩,⟨(R u107 Z2229 107),(R Z6252 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3250,(R Z7305 u16 16),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3524,(R Z7459 u30 30),(R u1 Z39 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z4758 u78 78) u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1573,(R Z5521 u91 91),Z1573,Z1573⟩,⟨(R Z2483 u104 104),(R Z6765 u16 16),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,Z7665,(R u65 Z232 65)⟩,⟨Z1068,(R Z4927 u96 96),Z1068,Z1068⟩,⟨(R u107 Z1819 107),(R Z5701 u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2654 u56 56),(R Z6919 u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z356,Z4020,Z356,Z356⟩,⟨Z1162,(R (R Z5148 u78 78) u96 96),Z1162,Z1162⟩,⟨(R Z2044 u104 104),(R (R Z5855 u62 62) u126 126),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R Z2971 u62 62),(R Z7177 u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u43 Z522 43),Z4460,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1335 92),Z5304,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2246 43),(R Z6316 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3324,(R Z7325 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R Z7531 u30 30),(R u65 Z71 65)⟩,⟨Z904,(R Z4792 u84 84),Z904,Z904⟩,⟨Z1589,(R (R Z5564 u62 62) u126 126),Z1589,Z1589⟩,⟨(R u113 Z2510 113),Z6788,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z270,Z3764,(R Z7771 u30 30),Z270⟩,⟨Z1101,(R Z5012 u96 96),Z1101,Z1101⟩,⟨Z1878,(R (R Z5752 u62 62) u126 126),Z1878,Z1878⟩,⟨(R u113 Z2714 113),(R Z6962 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z382,Z4100,Z382,Z382⟩,⟨Z1191,(R Z5171 u78 78),Z1191,Z1191⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5996 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3015 43),(R Z7206 u30 30),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4546 u62 62) u126 126),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1374,(R (R Z5373 u84 84) u96 96),Z1374,Z1374⟩,⟨(R u107 Z2278 107),Z6430,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3388,(R (R Z7363 u16 16) u30 30),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3618,(R Z7572 u104 104),Z141⟩,⟨Z944,(R Z4849 u96 96),Z944,Z944⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5619,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u49 Z2528 49),Z6824,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z3820,(R Z7797 u104 104),Z300⟩,⟨Z1130,Z5055,Z1130,Z1130⟩,⟨(R u109 Z1930 109),(R (R (R Z5772 u62 62) u96 96) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2779,Z7029,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z437 65),(R Z4156 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1223 u56 56),Z5224,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2203,(R Z6160 u119 119),Z2203,Z2203⟩,⟨(R u92 Z3094 92),(R (R Z7259 u30 30) u104 104),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R u45 Z627 45),Z4626,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1483,(R Z5403 u84 84),Z1483,Z1483⟩,⟨(R u109 Z2320 109),(R Z6586 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3437,(R (R Z7386 u16 16) u104 104),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3455,Z7398,(R u1 Z4 1)⟩,⟨(R u109 Z660 109),(R (R Z4668 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1490 u30 30),(R Z5411 u84 84),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2325 109),Z6616,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z159,Z3635,Z7583,Z159⟩,⟨Z959,(R Z4861 u96 96),Z959,Z959⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5641 u62 62) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),Z6837,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z310,Z3842,Z310,Z310⟩,⟨Z1135,(R (R Z5063 u78 78) u96 96),Z1135,Z1135⟩,⟨Z1956,(R Z5778 u96 96),Z1956,Z1956⟩,⟨(R Z2809 u56 56),(R Z7057 u16 16),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z459,(R (R (R Z4181 u62 62) u78 78) u126 126),Z459,Z459⟩,⟨(R u120 Z1231 120),(R Z5237 u96 96),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u43 Z2212 43),Z6204,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3121 45),(R Z7293 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3500,Z7429,(R u65 Z27 65)⟩,⟨Z756,(R (R Z4724 u62 62) u126 126),Z756,Z756⟩,⟨Z1515,(R (R Z5486 u62 62) u126 126),Z1515,Z1515⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6749,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3683,Z7638,(R Z191 u84 84)⟩,⟨Z1005,(R (R Z4892 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1780,(R (R (R (R Z5670 u62 62) u91 91) u96 96) u126 126),Z1780,Z1780⟩,⟨(R u113 Z2604 113),Z6876,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z344,Z3889,Z344,Z344⟩,⟨Z1151,(R Z5112 u78 78),Z1151,Z1151⟩,⟨(R Z1993 u104 104),(R (R Z5830 u62 62) u126 126),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u113 Z2930 113),(R Z7138 u30 30),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z500,(R (R (R Z4306 u62 62) u84 84) u126 126),Z500,Z500⟩,⟨(R Z1302 u91 91),(R Z5272 u96 96),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u107 Z2235 107),(R (R Z6272 u16 16) u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 Z3270 64),(R Z7312 u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3545,(R Z7492 u30 30),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4765 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1578,Z5539,Z1578,Z1578⟩,⟨(R u49 Z2491 49),(R (R Z6773 u16 16) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z249,Z3733,Z7680,Z249⟩,⟨Z1082,(R Z4947 u84 84),Z1082,Z1082⟩,⟨Z1848,(R Z5716 u96 96),Z1848,Z1848⟩,⟨(R u120 Z2666 120),(R (R Z6926 u16 16) u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z365,(R Z4050 u78 78),Z365,Z365⟩,⟨Z1172,(R (R Z5154 u78 78) u96 96),Z1172,Z1172⟩,⟨Z2051,Z5867,Z2051,Z2051⟩,⟨Z2987,(R Z7184 u16 16),Z2987,Z2987⟩⟩,⟨⟨(R u107 Z547 107),(R Z4480 u91 91),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1345 92),(R (R Z5312 u62 62) u126 126),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u43 Z2251 43),Z6350,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3339,(R Z7330 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,(R (R Z7536 u30 30) u119 119),(R u1 Z100 1)⟩,⟨Z926,(R (R Z4811 u62 62) u126 126),Z926,Z926⟩,⟨Z1612,Z5578,Z1612,Z1612⟩,⟨(R u113 Z2516 113),(R Z6800 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z277,Z3774,(R Z7777 u30 30),Z277⟩,⟨Z1111,(R (R (R Z5019 u62 62) u96 96) u126 126),Z1111,Z1111⟩,⟨(R Z1886 u104 104),(R Z5758 u96 96),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z6983 u30 30),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z391,Z4120,Z391,Z391⟩,⟨(R Z1199 u119 119),(R Z5182 u78 78),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6012,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3037 107),(R Z7218 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u92 Z603 92),(R (R (R Z4582 u62 62) u96 96) u126 126),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R Z1384 u28 28),(R (R Z5379 u84 84) u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2308 45),(R Z6460 u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3395,(R (R Z7368 u16 16) u30 30),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3462,(R Z7405 u104 104),(R u1 Z9 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z4686 u62 62) u126 126),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1495,(R (R Z5429 u62 62) u126 126),Z1495,Z1495⟩,⟨Z2329,Z6684,Z2329,Z2329⟩⟩,⟨⟨Z164,Z3651,(R (R Z7599 u30 30) u104 104),Z164⟩,⟨(R (R Z983 u84 84) u91 91),(R Z4867 u96 96),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1749,(R (R Z5652 u62 62) u126 126),Z1749,Z1749⟩,⟨(R u113 Z2553 113),(R Z6851 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z328,Z3849,Z328,Z328⟩,⟨Z1139,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1139,Z1139⟩,⟨Z1965,(R (R (R Z5788 u62 62) u96 96) u126 126),Z1965,Z1965⟩,⟨(R u120 Z2879 120),(R Z7064 u16 16),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z472,(R Z4206 u91 91),Z472,Z472⟩,⟨Z1254,(R Z5252 u91 91),Z1254,Z1254⟩,⟨(R u43 Z2217 43),(R Z6236 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u109 Z3147 109),(R (R Z7298 u16 16) u30 30),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,Z7440,(R u65 Z31 65)⟩,⟨Z774,(R Z4741 u96 96),Z774,Z774⟩,⟨Z1550,(R (R Z5497 u62 62) u126 126),Z1550,Z1550⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6755 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3691,(R (R Z7654 u30 30) u104 104),(R u1 Z195 1)⟩,⟨(R Z1014 u28 28),(R (R Z4903 u62 62) u126 126),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u43 Z1789 43),(R Z5687 u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2626 u119 119),(R Z6901 u16 16),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z348,(R Z3979 u78 78),Z348,Z348⟩,⟨Z1155,(R (R Z5127 u78 78) u91 91),Z1155,Z1155⟩,⟨Z2006,Z5842,Z2006,Z2006⟩,⟨Z2946,(R (R Z7142 u30 30) u119 119),Z2946,Z2946⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4362 u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1307,Z5279,Z1307,Z1307⟩,⟨(R u107 Z2239 107),(R (R Z6284 u16 16) u119 119),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(R Z7316 u16 16),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3550,(R Z7506 u104 104),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4774 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1582,(R Z5545 u96 96),Z1582,Z1582⟩,⟨(R u49 Z2499 49),(R Z6777 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z261,Z3756,(R (R Z7702 u30 30) u119 119),Z261⟩,⟨Z1091,(R (R Z4977 u62 62) u126 126),Z1091,Z1091⟩,⟨Z1856,Z5732,Z1856,Z1856⟩,⟨Z2681,(R Z6937 u30 30),Z2681,Z2681⟩⟩,⟨⟨(R Z374 u16 16),(R Z4076 u91 91),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1177,(R Z5158 u78 78),Z1177,Z1177⟩,⟨Z2058,(R Z5966 u16 16),Z2058,Z2058⟩,⟨(R Z2994 u126 126),Z7190,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z565,(R Z4496 u91 91),Z565,Z565⟩,⟨(R u92 Z1349 92),(R Z5344 u84 84),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2271 107),Z6384,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3359,(R (R Z7337 u16 16) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,(R Z7549 u119 119),(R u65 Z117 65)⟩,⟨(R Z930 u84 84),Z4819,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1619 u91 91) u96 96),(R (R Z5586 u62 62) u126 126),(R (R Z1619 u91 91) u96 96),(R (R Z1619 u91 91) u96 96)⟩,⟨(R u113 Z2521 113),(R Z6809 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z292,Z3800,(R (R Z7783 u30 30) u104 104),Z292⟩,⟨Z1123,Z5030,Z1123,Z1123⟩,⟨Z1890,(R Z5763 u96 96),Z1890,Z1890⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z7001 u30 30),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4142 u78 78) u91 91),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1206,(R (R Z5198 u84 84) u96 96),Z1206,Z1206⟩,⟨Z2176,Z6050,Z2176,Z2176⟩,⟨(R u64 Z3053 64),Z7230,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u92 Z608 92),Z4596,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R (R u92 (R (R Z1461 u84 84) u91 91) 92) u96 96),(R Z5384 u84 84),(R (R u92 (R (R Z1461 u84 84) u91 91) 92) u96 96),(R (R u92 (R (R Z1461 u84 84) u91 91) 92) u96 96)⟩,⟨(R u45 Z2312 45),Z6504,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3415,(R (R Z7377 u16 16) u104 104),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,Z7412,(R u65 Z19 65)⟩,⟨(R Z696 u30 30),Z4692,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1499,(R Z5449 u91 91),Z1499,Z1499⟩,⟨(R u45 Z2334 45),Z6724,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z172,Z3656,(R Z7603 u30 30),Z172⟩,⟨Z990,Z4875,Z990,Z990⟩,⟨Z1768,(R Z5660 u91 91),Z1768,Z1768⟩,⟨(R u113 Z2557 113),(R Z6857 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z332,Z3862,Z332,Z332⟩,⟨Z1143,(R (R Z5083 u78 78) u84 84),Z1143,Z1143⟩,⟨Z1979,Z5806,Z1979,Z1979⟩,⟨(R (R u120 (R (R Z2890 u104 104) u119 119) 120) u128 128),(R Z7086 u30 30),(R (R u120 (R (R Z2890 u104 104) u119 119) 120) u128 128),(R (R u120 (R (R Z2890 u104 104) u119 119) 120) u128 128)⟩⟩,⟨⟨Z478,Z4224,Z478,Z478⟩,⟨Z1276,(R Z5258 u96 96),Z1276,Z1276⟩,⟨(R u107 Z2226 107),(R Z6246 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3211,(R Z7302 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3519,(R Z7456 u30 30),(R u1 Z36 1)⟩,⟨Z810,(R (R Z4752 u78 78) u84 84),Z810,Z810⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R Z5506 u62 62) u126 126),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R Z2457 u16 16),Z6760,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z225 65),Z3712,(R Z7658 u30 30),(R u65 Z225 65)⟩,⟨Z1064,(R Z4913 u78 78),Z1064,Z1064⟩,⟨Z1807,(R Z5697 u91 91),Z1807,Z1807⟩,⟨(R Z2650 u56 56),(R Z6911 u104 104),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z352,(R Z4004 u91 91),Z352,Z352⟩,⟨Z1159,(R (R Z5138 u78 78) u96 96),Z1159,Z1159⟩,⟨Z2021,Z5851,Z2021,Z2021⟩,⟨Z2962,(R Z7174 u16 16),Z2962,Z2962⟩⟩,⟨⟨(R Z511 u78 78),(R Z4382 u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1327,Z5298,Z1327,Z1327⟩,⟨(R u43 Z2243 43),Z6298,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3319,(R Z7321 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3559,(R Z7516 u104 104),(R u65 Z68 65)⟩,⟨Z883,(R (R Z4787 u84 84) u91 91),Z883,Z883⟩,⟨Z1586,(R Z5550 u96 96),Z1586,Z1586⟩,⟨(R u113 Z2507 113),(R Z6784 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z267,Z3761,Z7725,Z267⟩,⟨Z1096,(R Z4997 u91 91),Z1096,Z1096⟩,⟨Z1866,(R (R Z5745 u62 62) u126 126),Z1866,Z1866⟩,⟨(R u49 Z2694 49),(R Z6950 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4083 u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1185,(R Z5166 u78 78),Z1185,Z1185⟩,⟨Z2067,Z5976,Z2067,Z2067⟩,⟨Z2999,Z7197,Z2999,Z2999⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4512 u91 91),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1358,(R (R Z5354 u84 84) u91 91),Z1358,Z1358⟩,⟨(R u107 Z2275 107),Z6420,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3380,(R Z7349 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,(R Z7558 u119 119),(R u65 Z127 65)⟩,⟨Z934,(R (R Z4839 u91 91) u96 96),Z934,Z934⟩,⟨(R (R Z1623 u91 91) u96 96),(R Z5610 u96 96),(R (R Z1623 u91 91) u96 96),(R (R Z1623 u91 91) u96 96)⟩,⟨(R u49 Z2525 49),(R Z6820 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3816,(R (R Z7788 u30 30) u119 119),(R Z297 u78 78)⟩,⟨Z1127,Z5046,Z1127,Z1127⟩,⟨(R u109 Z1918 109),(R Z5768 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2772 120),(R Z7005 u30 30),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z4150 u78 78) u96 96),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1213,(R (R Z5220 u62 62) u126 126),Z1213,Z1213⟩,⟨Z2199,Z6118,Z2199,Z2199⟩,⟨(R u92 Z3082 92),(R Z7239 u30 30),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z613,(R (R Z4616 u62 62) u126 126),Z613,Z613⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u96 96),(R (R (R Z5395 u62 62) u84 84) u126 126),(R (R u92 (R Z1465 u84 84) 92) u96 96),(R (R u92 (R Z1465 u84 84) 92) u96 96)⟩,⟨(R u109 Z2316 109),(R Z6576 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3433,(R (R Z7383 u16 16) u104 104),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3493,Z7423,(R u65 Z23 65)⟩,⟨(R Z747 u16 16),(R (R Z4704 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1506,(R (R (R Z5471 u62 62) u96 96) u126 126),Z1506,Z1506⟩,⟨(R u109 Z2357 109),(R Z6739 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z185,Z3674,Z7625,Z185⟩,⟨Z996,Z4882,Z996,Z996⟩,⟨Z1774,(R (R Z5664 u91 91) u96 96),Z1774,Z1774⟩,⟨(R u49 Z2579 49),(R Z6870 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z336,Z3880,Z336,Z336⟩,⟨Z1147,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1147,Z1147⟩,⟨Z1989,Z5815,Z1989,Z1989⟩,⟨(R u49 Z2902 49),(R Z7098 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z488,(R (R Z4248 u62 62) u126 126),Z488,Z488⟩,⟨Z1286,(R Z5268 u96 96),Z1286,Z1286⟩,⟨(R u107 Z2230 107),(R (R Z6260 u16 16) u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z7307 u16 16),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3525,(R Z7462 u104 104),(R u1 Z40 1)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z4759 u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1574,(R Z5529 u91 91),Z1574,Z1574⟩,⟨(R Z2484 u128 128),(R Z6766 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u65 Z237 65),Z3718,Z7668,(R u65 Z237 65)⟩,⟨Z1070,Z4932,Z1070,Z1070⟩,⟨(R u107 Z1827 107),(R (R (R Z5705 u62 62) u91 91) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2659 120),(R Z6921 u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z357,Z4030,Z357,Z357⟩,⟨Z1163,(R (R Z5149 u78 78) u96 96),Z1163,Z1163⟩,⟨(R (R Z2046 u104 104) u119 119),Z5856,(R (R Z2046 u104 104) u119 119),(R (R Z2046 u104 104) u119 119)⟩,⟨(R Z2972 u62 62),(R (R Z7179 u16 16) u30 30),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4462 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1336 92),(R (R Z5305 u62 62) u126 126),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2247 43),Z6320,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3325,(R (R Z7326 u16 16) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z87,Z3569,(R Z7532 u30 30),Z87⟩,⟨Z905,(R Z4793 u84 84),Z905,Z905⟩,⟨Z1590,(R (R Z5570 u62 62) u126 126),Z1590,Z1590⟩,⟨(R u113 Z2511 113),(R Z6790 u119 119),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z271,Z3765,(R Z7772 u30 30),Z271⟩,⟨Z1102,(R Z5013 u96 96),Z1102,Z1102⟩,⟨Z1879,(R Z5753 u96 96),Z1879,Z1879⟩,⟨(R u113 Z2725 113),Z6966,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z384,Z4102,Z384,Z384⟩,⟨Z1195,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1195,Z1195⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6000,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u43 Z3018 43),Z7208,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z596,(R (R Z4548 u62 62) u126 126),Z596,Z596⟩,⟨Z1375,(R (R Z5374 u84 84) u96 96),Z1375,Z1375⟩,⟨(R u45 Z2300 45),Z6434,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3390,(R (R (R Z7364 u16 16) u30 30) u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z146,Z3619,Z7573,Z146⟩,⟨Z953,(R (R Z4857 u62 62) u126 126),Z953,Z953⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5623 u62 62) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6826 u119 119),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z304,Z3821,(R Z7806 u104 104),Z304⟩,⟨Z1131,(R (R Z5056 u62 62) u126 126),Z1131,Z1131⟩,⟨(R u109 Z1931 109),(R Z5773 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2785 u126 126),(R Z7037 u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4160 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1224 u56 56),(R Z5225 u96 96),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2204,(R Z6172 u16 16),Z2204,Z2204⟩,⟨(R u92 Z3098 92),(R Z7261 u30 30),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u45 Z628 45),Z4628,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1484,(R (R (R Z5406 u62 62) u84 84) u126 126),Z1484,Z1484⟩,⟨(R u109 Z2321 109),(R Z6588 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3439,(R Z7388 u16 16),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,Z7399,(R u1 Z5 1)⟩,⟨(R u109 Z663 109),Z4676,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1491 u30 30),(R (R (R Z5415 u62 62) u84 84) u126 126),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2326 109),(R Z6620 u119 119),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z160,Z3637,Z7584,Z160⟩,⟨Z960,(R Z4863 u96 96),Z960,Z960⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5642,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6848 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z320,Z3845,Z320,Z320⟩,⟨Z1136,(R Z5064 u78 78),Z1136,Z1136⟩,⟨Z1959,(R (R (R Z5781 u62 62) u96 96) u126 126),Z1959,Z1959⟩,⟨(R Z2810 u56 56),(R (R Z7059 u16 16) u30 30),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z463,(R (R (R Z4182 u62 62) u78 78) u126 126),Z463,Z463⟩,⟨(R u120 Z1237 120),(R (R Z5245 u62 62) u126 126),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u43 Z2213 43),(R Z6233 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3125 45),(R Z7294 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3501,Z7432,(R u65 Z28 65)⟩,⟨Z758,(R (R Z4730 u62 62) u126 126),Z758,Z758⟩,⟨Z1516,(R (R Z5492 u62 62) u126 126),Z1516,Z1516⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6751,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3684,Z7641,(R Z192 u84 84)⟩,⟨Z1008,(R (R Z4896 u62 62) u126 126),Z1008,Z1008⟩,⟨Z1781,(R (R Z5671 u91 91) u96 96),Z1781,Z1781⟩,⟨(R u113 Z2605 113),Z6884,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z345,Z3890,Z345,Z345⟩,⟨Z1152,(R (R (R Z5113 u62 62) u78 78) u126 126),Z1152,Z1152⟩,⟨Z1994,(R (R Z5835 u62 62) u126 126),Z1994,Z1994⟩,⟨(R u113 Z2934 113),(R (R Z7139 u30 30) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z501,(R (R (R Z4308 u62 62) u84 84) u126 126),Z501,Z501⟩,⟨(R Z1304 u91 91),(R Z5274 u96 96),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2236 107),(R Z6276 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 Z3271 64),(R Z7313 u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3546,(R Z7495 u104 104),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1579,(R (R Z5540 u62 62) u126 126),Z1579,Z1579⟩,⟨(R u49 Z2494 49),(R Z6774 u16 16),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z256,Z3735,(R Z7685 u119 119),Z256⟩,⟨Z1083,(R (R (R Z4950 u62 62) u84 84) u126 126),Z1083,Z1083⟩,⟨Z1849,Z5719,Z1849,Z1849⟩,⟨Z2668,(R Z6927 u16 16),Z2668,Z2668⟩⟩,⟨⟨Z366,(R Z4052 u78 78),Z366,Z366⟩,⟨Z1173,(R (R (R (R Z5155 u62 62) u78 78) u96 96) u126 126),Z1173,Z1173⟩,⟨Z2053,(R (R Z5868 u62 62) u126 126),Z2053,Z2053⟩,⟨Z2988,(R (R Z7185 u16 16) u119 119),Z2988,Z2988⟩⟩,⟨⟨(R u107 Z551 107),(R Z4484 u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1346 92),(R (R (R Z5325 u62 62) u84 84) u126 126),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u43 Z2252 43),Z6356,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3351,(R Z7332 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R Z7537 u30 30),(R u1 Z104 1)⟩,⟨Z927,Z4812,Z927,Z927⟩,⟨Z1613,(R (R Z5579 u62 62) u126 126),Z1613,Z1613⟩,⟨(R u113 Z2517 113),Z6801,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z285,Z3793,(R Z7778 u30 30),Z285⟩,⟨Z1114,Z5023,Z1114,Z1114⟩,⟨Z1887,(R (R (R Z5759 u62 62) u96 96) u126 126),Z1887,Z1887⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z6986 u104 104),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z393,(R Z4122 u78 78),Z393,Z393⟩,⟨(R Z1200 u119 119),(R (R (R Z5185 u62 62) u78 78) u126 126),(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6037 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3042 107),(R Z7221 u104 104),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u92 Z605 92),(R (R (R Z4583 u62 62) u96 96) u126 126),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1385 u28 28),(R (R (R (R Z5380 u62 62) u84 84) u96 96) u126 126),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2309 45),Z6462,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3397,(R Z7370 u16 16),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3463,Z7406,(R u1 Z12 1)⟩,⟨(R Z693 u16 16),(R (R Z4687 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1496,Z5435,Z1496,Z1496⟩,⟨(R u45 Z2330 45),(R Z6715 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z165,Z3652,(R Z7600 u30 30),Z165⟩,⟨(R (R Z984 u84 84) u91 91),Z4868,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1754,(R (R Z5653 u91 91) u96 96),Z1754,Z1754⟩,⟨(R u113 Z2554 113),(R Z6852 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z329,Z3854,Z329,Z329⟩,⟨Z1140,(R Z5072 u78 78),Z1140,Z1140⟩,⟨Z1967,Z5790,Z1967,Z1967⟩,⟨(R (R u120 (R (R Z2887 u104 104) u119 119) 120) u128 128),(R Z7066 u16 16),(R (R u120 (R (R Z2887 u104 104) u119 119) 120) u128 128),(R (R u120 (R (R Z2887 u104 104) u119 119) 120) u128 128)⟩⟩,⟨⟨Z474,(R Z4208 u91 91),Z474,Z474⟩,⟨Z1255,(R Z5255 u91 91),Z1255,Z1255⟩,⟨(R u43 Z2223 43),(R Z6240 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3150 109),(R Z7299 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3510,(R Z7453 u30 30),(R u65 Z32 65)⟩,⟨Z775,Z4745,Z775,Z775⟩,⟨(R (R Z1567 u96 96) u126 126),Z5498,(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6756,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3707,(R Z7655 u30 30),(R u1 Z200 1)⟩,⟨Z1042,(R (R Z4905 u78 78) u84 84),Z1042,Z1042⟩,⟨(R u43 Z1801 43),(R (R (R Z5691 u62 62) u91 91) u126 126),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2628,Z6902,Z2628,Z2628⟩⟩,⟨⟨Z349,(R Z3980 u78 78),Z349,Z349⟩,⟨Z1156,(R (R (R Z5128 u78 78) u91 91) u96 96),Z1156,Z1156⟩,⟨Z2017,(R (R Z5845 u62 62) u126 126),Z2017,Z2017⟩,⟨Z2949,(R Z7146 u104 104),Z2949,Z2949⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4364 u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1315,(R (R Z5283 u62 62) u126 126),Z1315,Z1315⟩,⟨(R u107 Z2240 107),(R Z6286 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 (R Z3289 u56 56) 64),(R (R Z7317 u16 16) u119 119),(R u64 (R Z3289 u56 56) 64),(R u64 (R Z3289 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3553,Z7507,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4782 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1583,(R Z5546 u96 96),Z1583,Z1583⟩,⟨(R u49 Z2500 49),Z6779,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z262,Z3758,(R Z7703 u30 30),Z262⟩,⟨Z1093,(R Z4981 u96 96),Z1093,Z1093⟩,⟨Z1858,(R (R Z5736 u62 62) u126 126),Z1858,Z1858⟩,⟨(R u49 Z2682 49),Z6939,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z375 u16 16),Z4080,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1179,(R Z5159 u78 78),Z1179,Z1179⟩,⟨Z2060,(R Z5968 u16 16),Z2060,Z2060⟩,⟨(R Z2995 u126 126),(R Z7193 u30 30),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R Z4506 u62 62) u91 91) u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1351,(R Z5346 u84 84),Z1351,Z1351⟩,⟨(R u107 Z2272 107),Z6402,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3373,(R Z7338 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3606,(R Z7552 u104 104),(R u65 Z118 65)⟩,⟨(R Z931 u84 84),(R (R Z4824 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1620 u91 91) u96 96),(R (R (R Z5596 u62 62) u91 91) u126 126),(R (R Z1620 u91 91) u96 96),(R (R Z1620 u91 91) u96 96)⟩,⟨Z2522,Z6810,Z2522,Z2522⟩⟩,⟨⟨(R Z294 u78 78),Z3810,(R (R (R Z7784 u30 30) u104 104) u119 119),(R Z294 u78 78)⟩,⟨Z1124,(R (R Z5034 u62 62) u126 126),Z1124,Z1124⟩,⟨(R u45 Z1892 45),(R Z5765 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2763 120),(R Z7002 u30 30),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z4144 u78 78) u91 91),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1207,(R Z5199 u84 84),Z1207,Z1207⟩,⟨Z2177,(R Z6068 u30 30),Z2177,Z2177⟩,⟨(R u64 Z3063 64),Z7231,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z609,Z4600,Z609,Z609⟩,⟨(R (R u92 (R Z1462 u91 91) 92) u96 96),(R Z5385 u84 84),(R (R u92 (R Z1462 u91 91) 92) u96 96),(R (R u92 (R Z1462 u91 91) 92) u96 96)⟩,⟨(R u109 Z2313 109),Z6514,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3417,(R Z7379 u16 16),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R Z7414 u30 30),(R u65 Z20 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4701 u62 62) u126 126),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1500,(R (R (R Z5452 u62 62) u91 91) u126 126),Z1500,Z1500⟩,⟨(R u45 Z2336 45),(R Z6725 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z176,Z3660,Z7610,Z176⟩,⟨Z992,Z4876,Z992,Z992⟩,⟨Z1769,(R (R (R Z5661 u62 62) u91 91) u126 126),Z1769,Z1769⟩,⟨(R u113 Z2558 113),(R Z6860 u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z333,Z3866,Z333,Z333⟩,⟨Z1144,(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),Z1144,Z1144⟩,⟨Z1986,(R (R Z5809 u62 62) u126 126),Z1986,Z1986⟩,⟨(R (R u120 (R (R Z2891 u104 104) u119 119) 120) u128 128),(R Z7089 u104 104),(R (R u120 (R (R Z2891 u104 104) u119 119) 120) u128 128),(R (R u120 (R (R Z2891 u104 104) u119 119) 120) u128 128)⟩⟩,⟨⟨Z480,Z4232,Z480,Z480⟩,⟨Z1278,Z5265,Z1278,Z1278⟩,⟨(R u107 Z2227 107),(R Z6248 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 Z3220 64),(R Z7303 u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3521,(R Z7457 u30 30),(R u1 Z37 1)⟩,⟨Z812,(R Z4754 u78 78),Z812,Z812⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R Z5508 u62 62) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨Z2474,Z6762,Z2474,Z2474⟩⟩,⟨⟨(R u65 Z226 65),Z3713,Z7660,(R u65 Z226 65)⟩,⟨Z1065,(R Z4915 u78 78),Z1065,Z1065⟩,⟨(R u107 Z1815 107),(R Z5699 u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2651 u56 56),(R Z6917 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z353,(R Z4011 u96 96),Z353,Z353⟩,⟨Z1160,(R (R (R Z5146 u62 62) u78 78) u126 126),Z1160,Z1160⟩,⟨Z2022,(R (R Z5852 u62 62) u126 126),Z2022,Z2022⟩,⟨(R Z2968 u62 62),(R Z7175 u16 16),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z512,(R (R Z4414 u62 62) u126 126),Z512,Z512⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R Z5301 u62 62) u126 126),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u43 Z2244 43),Z6302,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3321,(R (R Z7323 u16 16) u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3560,Z7517,(R u65 Z69 65)⟩,⟨Z894,(R (R Z4789 u84 84) u96 96),Z894,Z894⟩,⟨Z1587,Z5552,Z1587,Z1587⟩,⟨(R u113 Z2508 113),Z6786,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z268,Z3762,(R Z7769 u30 30),Z268⟩,⟨Z1098,(R (R (R Z5000 u62 62) u91 91) u126 126),Z1098,Z1098⟩,⟨Z1873,(R (R Z5750 u62 62) u126 126),Z1873,Z1873⟩,⟨(R u113 Z2712 113),Z6954,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z380,Z4088,Z380,Z380⟩,⟨Z1186,(R Z5167 u78 78),Z1186,Z1186⟩,⟨(R Z2072 u56 56),Z5978,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u43 Z3005 43),Z7203,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4524,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1371,(R (R (R (R Z5361 u62 62) u84 84) u91 91) u126 126),Z1371,Z1371⟩,⟨(R u107 Z2276 107),Z6422,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3384,(R Z7351 u16 16),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,Z7559,(R u65 Z128 65)⟩,⟨Z936,(R Z4840 u91 91),Z936,Z936⟩,⟨(R Z1624 u91 91),(R (R (R Z5615 u62 62) u96 96) u126 126),(R Z1624 u91 91),(R Z1624 u91 91)⟩,⟨(R u49 Z2526 49),Z6821,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3817,(R (R Z7791 u30 30) u119 119),(R Z298 u78 78)⟩,⟨Z1128,(R (R Z5049 u62 62) u126 126),Z1128,Z1128⟩,⟨(R u109 Z1924 109),(R Z5769 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2773 120),(R (R Z7006 u30 30) u119 119),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4152 u78 78) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1215,Z5221,Z1215,Z1215⟩,⟨Z2201,(R Z6136 u30 30),Z2201,Z2201⟩,⟨(R u92 Z3087 92),(R Z7257 u30 30),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u45 Z622 45),Z4620,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1466,(R Z5398 u84 84),Z1466,Z1466⟩,⟨(R u109 Z2317 109),(R (R Z6580 u30 30) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3434,(R (R Z7384 u16 16) u104 104),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,(R Z7425 u30 30),(R u65 Z24 65)⟩,⟨(R Z748 u16 16),Z4706,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1507,Z5473,Z1507,Z1507⟩,⟨(R u109 Z2360 109),Z6740,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3675,(R Z7630 u119 119),(R Z188 u84 84)⟩,⟨Z999,Z4884,Z999,Z999⟩,⟨Z1775,(R (R Z5665 u91 91) u96 96),Z1775,Z1775⟩,⟨(R u49 Z2588 49),(R (R Z6871 u104 104) u119 119),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z340,Z3881,Z340,Z340⟩,⟨Z1148,(R (R Z5103 u78 78) u91 91),Z1148,Z1148⟩,⟨(R Z1990 u104 104),(R (R Z5816 u62 62) u126 126),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u113 Z2921 113),(R Z7109 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z489,(R Z4278 u84 84),Z489,Z489⟩,⟨Z1287,(R Z5269 u96 96),Z1287,Z1287⟩,⟨(R u107 Z2232 107),(R Z6262 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3260 u128 128),(R Z7308 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,(R Z7474 u104 104),(R u1 Z41 1)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z4760 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1575,(R (R (R Z5530 u62 62) u91 91) u126 126),Z1575,Z1575⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z6767 u16 16),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z239 65),Z3719,(R Z7673 u104 104),(R u65 Z239 65)⟩,⟨Z1072,(R (R Z4935 u62 62) u126 126),Z1072,Z1072⟩,⟨(R u107 Z1828 107),(R Z5706 u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2660 120),(R (R Z6923 u16 16) u30 30),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z359,Z4032,Z359,Z359⟩,⟨Z1164,(R (R Z5150 u78 78) u96 96),Z1164,Z1164⟩,⟨(R (R Z2047 u104 104) u119 119),(R (R Z5860 u62 62) u126 126),(R (R Z2047 u104 104) u119 119),(R (R Z2047 u104 104) u119 119)⟩,⟨Z2975,(R Z7180 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4464 u62 62) u126 126),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1337 92),Z5306,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2248 43),Z6330,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3326,(R Z7327 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3572,(R (R Z7533 u30 30) u104 104),Z88⟩,⟨Z906,(R Z4794 u84 84),Z906,Z906⟩,⟨Z1591,Z5572,Z1591,Z1591⟩,⟨(R u113 Z2512 113),Z6791,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z272,Z3769,(R (R Z7773 u30 30) u119 119),Z272⟩,⟨Z1105,(R Z5014 u96 96),Z1105,Z1105⟩,⟨Z1883,(R Z5754 u96 96),Z1883,Z1883⟩,⟨(R u113 Z2726 113),Z6971,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z385,Z4104,Z385,Z385⟩,⟨(R Z1196 u119 119),(R Z5177 u78 78),(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6006 u104 104),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3028 107),(R Z7209 u104 104),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u92 Z597 92),(R Z4566 u96 96),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R Z1381 u28 28),(R (R Z5375 u84 84) u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2301 45),(R Z6438 u119 119),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3392,(R (R Z7365 u16 16) u30 30),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z147,Z3620,Z7576,Z147⟩,⟨Z954,Z4858,Z954,Z954⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5626,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6830 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z307,Z3823,(R Z7815 u119 119),Z307⟩,⟨Z1132,(R (R Z5057 u78 78) u84 84),Z1132,Z1132⟩,⟨Z1939,(R Z5774 u96 96),Z1939,Z1939⟩,⟨Z2801,Z7039,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z446 65),(R Z4162 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1225 u56 56),Z5230,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2205,Z6182,Z2205,Z2205⟩,⟨(R Z3099 u128 128),(R Z7263 u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u45 Z634 45),Z4632,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1487 u30 30),(R Z5407 u84 84),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2322 109),(R Z6596 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3451,(R (R Z7392 u16 16) u119 119),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3458,Z7400,(R u1 Z7 1)⟩,⟨(R u109 Z664 109),Z4684,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1493,(R Z5416 u84 84),Z1493,Z1493⟩,⟨(R u109 Z2327 109),Z6624,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z161,Z3639,(R Z7597 u30 30),Z161⟩,⟨Z962,(R Z4865 u96 96),Z962,Z962⟩,⟨Z1731,(R (R Z5645 u62 62) u126 126),Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R Z6849 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z321,Z3847,Z321,Z321⟩,⟨Z1137,(R Z5067 u78 78),Z1137,Z1137⟩,⟨Z1962,(R Z5782 u96 96),Z1962,Z1962⟩,⟨(R Z2811 u56 56),(R Z7060 u16 16),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z466,(R (R (R Z4183 u62 62) u78 78) u126 126),Z466,Z466⟩,⟨(R u120 Z1243 120),(R Z5247 u91 91),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u43 Z2214 43),(R Z6234 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3143 109),(R Z7295 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3503,(R Z7435 u30 30),(R u65 Z29 65)⟩,⟨Z772,(R (R Z4732 u62 62) u126 126),Z772,Z772⟩,⟨Z1517,Z5493,Z1517,Z1517⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6752,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3688,(R Z7652 u30 30),(R Z193 u84 84)⟩,⟨(R Z1010 u28 28),(R (R Z4901 u62 62) u126 126),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1782,(R (R (R Z5678 u62 62) u91 91) u126 126),Z1782,Z1782⟩,⟨(R u113 Z2616 113),(R Z6892 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z346,Z3976,Z346,Z346⟩,⟨Z1153,(R Z5114 u78 78),Z1153,Z1153⟩,⟨(R Z1995 u104 104),(R (R Z5837 u62 62) u126 126),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u113 Z2937 113),(R Z7140 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z505,Z4350,Z505,Z505⟩,⟨Z1305,(R (R (R Z5275 u62 62) u96 96) u126 126),Z1305,Z1305⟩,⟨(R u107 Z2237 107),(R Z6278 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3274 64),(R (R Z7314 u16 16) u104 104),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3547,(R Z7503 u30 30),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4767 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1580,Z5541,Z1580,Z1580⟩,⟨(R u49 Z2495 49),(R Z6775 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z258,Z3737,(R Z7697 u30 30),Z258⟩,⟨Z1089,Z4961,Z1089,Z1089⟩,⟨Z1850,(R (R Z5723 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u120 Z2671 120),(R Z6930 u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z369,Z4056,Z369,Z369⟩,⟨Z1175,(R (R Z5156 u78 78) u96 96),Z1175,Z1175⟩,⟨Z2054,(R (R Z5872 u62 62) u126 126),Z2054,Z2054⟩,⟨Z2992,(R Z7186 u16 16),Z2992,Z2992⟩⟩,⟨⟨(R u107 Z556 107),(R Z4492 u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1347 92),(R (R Z5330 u84 84) u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2269 107),(R Z6368 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3353,(R (R Z7334 u16 16) u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,Z7539,(R u65 Z115 65)⟩,⟨Z928,Z4815,Z928,Z928⟩,⟨Z1614,Z5580,Z1614,Z1614⟩,⟨(R u113 Z2518 113),(R Z6803 u119 119),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z286,Z3795,(R (R Z7779 u30 30) u119 119),Z286⟩,⟨(R Z1121 u30 30),Z5024,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R Z1888 u104 104),(R Z5760 u96 96),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R Z2757 u56 56),Z6987,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z396,(R Z4124 u78 78),Z396,Z396⟩,⟨Z1201,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1201,Z1201⟩,⟨Z2155,(R Z6040 u16 16),Z2155,Z2155⟩,⟨(R Z3047 u91 91),Z7227,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z606,(R (R (R Z4584 u62 62) u96 96) u126 126),Z606,Z606⟩,⟨(R u92 Z1455 92),(R (R Z5381 u84 84) u96 96),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u45 Z2310 45),Z6464,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3399,(R Z7373 u16 16),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3464,(R Z7408 u119 119),(R u1 Z16 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z4688 u62 62) u126 126),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1497,Z5438,Z1497,Z1497⟩,⟨(R u45 Z2331 45),Z6720,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z166,Z3653,(R Z7601 u30 30),Z166⟩,⟨(R Z985 u84 84),Z4870,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1755,(R Z5657 u91 91),Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R (R Z6853 u30 30) u119 119),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z330,Z3860,Z330,Z330⟩,⟨Z1141,(R (R (R Z5078 u78 78) u84 84) u96 96),Z1141,Z1141⟩,⟨Z1975,(R (R Z5794 u62 62) u126 126),Z1975,Z1975⟩,⟨(R (R u120 (R Z2888 u119 119) 120) u128 128),Z7068,(R (R u120 (R Z2888 u119 119) 120) u128 128),(R (R u120 (R Z2888 u119 119) 120) u128 128)⟩⟩,⟨⟨Z475,(R Z4214 u96 96),Z475,Z475⟩,⟨Z1266,(R (R (R Z5256 u62 62) u91 91) u126 126),Z1266,Z1266⟩,⟨(R u43 Z2224 43),(R Z6242 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3151 109),(R Z7300 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3512,(R Z7454 u30 30),(R u65 Z34 65)⟩,⟨Z776,(R (R Z4749 u62 62) u126 126),Z776,Z776⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R Z5501 u62 62) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6757,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3708,(R Z7656 u30 30),(R u1 Z206 1)⟩,⟨Z1044,(R (R Z4911 u78 78) u96 96),Z1044,Z1044⟩,⟨(R u43 Z1802 43),(R Z5693 u91 91),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2648,(R Z6908 u30 30),Z2648,Z2648⟩⟩,⟨⟨Z350,Z3984,Z350,Z350⟩,⟨Z1157,(R (R (R (R Z5136 u62 62) u78 78) u91 91) u126 126),Z1157,Z1157⟩,⟨Z2018,Z5846,Z2018,Z2018⟩,⟨Z2956,(R Z7159 u104 104),Z2956,Z2956⟩⟩,⟨⟨Z509,Z4379,Z509,Z509⟩,⟨Z1316,(R (R Z5290 u62 62) u126 126),Z1316,Z1316⟩,⟨(R u107 Z2241 107),(R Z6288 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3317,(R Z7318 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3555,(R Z7509 u119 119),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4783,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1584,(R Z5548 u96 96),Z1584,Z1584⟩,⟨(R u49 Z2505 49),Z6781,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z263,Z3759,(R Z7718 u104 104),Z263⟩,⟨Z1094,(R (R Z4989 u62 62) u126 126),Z1094,Z1094⟩,⟨Z1859,(R (R Z5741 u62 62) u126 126),Z1859,Z1859⟩,⟨(R u49 Z2688 49),(R Z6940 u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4081 u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1180,(R Z5162 u78 78),Z1180,Z1180⟩,⟨Z2062,Z5970,Z2062,Z2062⟩,⟨(R Z2997 u126 126),Z7195,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4508 u62 62) u91 91) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1352,(R (R (R Z5350 u62 62) u84 84) u126 126),Z1352,Z1352⟩,⟨(R u107 Z2273 107),Z6406,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3375,(R Z7341 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,(R (R Z7554 u104 104) u119 119),(R u65 Z125 65)⟩,⟨(R Z932 u84 84),(R Z4828 u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1621 u91 91) u96 96),(R (R Z5606 u62 62) u126 126),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u49 Z2523 49),(R Z6812 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3811,(R (R Z7785 u30 30) u104 104),(R Z295 u78 78)⟩,⟨Z1125,(R (R Z5040 u62 62) u126 126),Z1125,Z1125⟩,⟨(R u45 Z1898 45),(R (R (R Z5766 u62 62) u96 96) u126 126),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u120 Z2764 120),(R (R Z7003 u30 30) u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z403 u104 104),(R Z4146 u78 78),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1209,(R Z5202 u84 84),Z1209,Z1209⟩,⟨Z2178,Z6070,Z2178,Z2178⟩,⟨(R u64 Z3064 64),(R Z7232 u104 104),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u92 Z610 92),Z4602,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u92 (R (R Z1463 u84 84) u91 91) 92),(R Z5391 u84 84),(R u92 (R (R Z1463 u84 84) u91 91) 92),(R u92 (R (R Z1463 u84 84) u91 91) 92)⟩,⟨(R u109 Z2314 109),Z6516,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3418,(R (R Z7380 u16 16) u119 119),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R Z7417 u104 104),(R u65 Z21 65)⟩,⟨Z724,(R (R Z4702 u62 62) u126 126),Z724,Z724⟩,⟨Z1501,Z5459,Z1501,Z1501⟩,⟨(R u45 Z2338 45),Z6735,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z178,Z3671,Z7613,Z178⟩,⟨Z993,Z4878,Z993,Z993⟩,⟨Z1771,(R Z5662 u91 91),Z1771,Z1771⟩,⟨Z2575,(R Z6863 u104 104),Z2575,Z2575⟩⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,⟨Z1145,(R (R Z5087 u78 78) u84 84),Z1145,Z1145⟩,⟨Z1987,Z5810,Z1987,Z1987⟩,⟨(R (R u120 (R Z2892 u104 104) 120) u128 128),Z7090,(R (R u120 (R Z2892 u104 104) 120) u128 128),(R (R u120 (R Z2892 u104 104) 120) u128 128)⟩⟩,⟨⟨Z483,Z4236,Z483,Z483⟩,⟨Z1279,(R (R Z5266 u62 62) u126 126),Z1279,Z1279⟩,⟨(R u107 Z2228 107),(R Z6250 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3237,(R (R Z7304 u16 16) u119 119),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3522,(R (R Z7458 u30 30) u119 119),(R u1 Z38 1)⟩,⟨Z821,(R (R Z4756 u78 78) u91 91),Z821,Z821⟩,⟨Z1572,(R (R Z5519 u62 62) u126 126),Z1572,Z1572⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6764 u16 16),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3715,(R Z7661 u104 104),(R u65 Z227 65)⟩,⟨Z1067,(R (R (R Z4919 u62 62) u78 78) u126 126),Z1067,Z1067⟩,⟨(R u107 Z1818 107),(R (R (R Z5700 u62 62) u91 91) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2653 u56 56),(R Z6918 u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z354,Z4016,Z354,Z354⟩,⟨Z1161,(R Z5147 u78 78),Z1161,Z1161⟩,⟨(R (R Z2043 u104 104) u119 119),Z5854,(R (R Z2043 u104 104) u119 119),(R (R Z2043 u104 104) u119 119)⟩,⟨Z2970,(R Z7176 u16 16),Z2970,Z2970⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4416 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1334 92),Z5302,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u43 Z2245 43),Z6304,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3322,(R Z7324 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3561,Z7520,(R u65 Z70 65)⟩,⟨Z898,(R Z4790 u84 84),Z898,Z898⟩,⟨Z1588,Z5559,Z1588,Z1588⟩,⟨(R u113 Z2509 113),(R Z6787 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z269,Z3763,(R (R Z7770 u30 30) u104 104),Z269⟩,⟨Z1099,(R (R Z5010 u62 62) u126 126),Z1099,Z1099⟩,⟨Z1877,Z5751,Z1877,Z1877⟩,⟨(R u113 Z2713 113),Z6960,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z381,Z4092,Z381,Z381⟩,⟨Z1188,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1188,Z1188⟩,⟨(R Z2075 u56 56),Z5984,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u43 Z3009 43),Z7204,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z592,Z4532,Z592,Z592⟩,⟨Z1372,(R (R (R Z5371 u62 62) u84 84) u126 126),Z1372,Z1372⟩,⟨(R u107 Z2277 107),(R Z6426 u104 104),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3385,(R (R Z7362 u16 16) u30 30),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,(R Z7569 u30 30),(R u65 Z130 65)⟩,⟨Z941,(R (R (R Z4847 u62 62) u91 91) u126 126),Z941,Z941⟩,⟨(R u64 Z1634 64),Z5617,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2527 49),(R Z6823 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3818,(R Z7792 u30 30),(R Z299 u78 78)⟩,⟨Z1129,(R (R Z5054 u62 62) u126 126),Z1129,Z1129⟩,⟨(R u109 Z1925 109),(R Z5771 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2776 120),(R Z7007 u30 30),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4154 u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1218,(R Z5223 u91 91),Z1218,Z1218⟩,⟨Z2202,Z6140,Z2202,Z2202⟩,⟨(R u92 Z3093 92),(R Z7258 u30 30),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u45 Z625 45),Z4624,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1477,(R (R (R Z5401 u62 62) u84 84) u126 126),Z1477,Z1477⟩,⟨(R u109 Z2319 109),(R Z6584 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3436,(R (R (R Z7385 u16 16) u104 104) u119 119),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,Z7426,(R u65 Z25 65)⟩,⟨(R Z749 u16 16),Z4708,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1513,Z5475,Z1513,Z1513⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z6742 u104 104),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z189,Z3680,Z7635,Z189⟩,⟨Z1001,(R (R Z4887 u62 62) u126 126),Z1001,Z1001⟩,⟨Z1778,(R (R Z5666 u91 91) u96 96),Z1778,Z1778⟩,⟨(R u49 Z2591 49),(R Z6872 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z341,Z3884,Z341,Z341⟩,⟨Z1149,(R Z5104 u78 78),Z1149,Z1149⟩,⟨(R Z1991 u104 104),Z5820,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u113 Z2924 113),(R Z7119 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z495,(R Z4294 u84 84),Z495,Z495⟩,⟨Z1299,(R Z5270 u96 96),Z1299,Z1299⟩,⟨(R u107 Z2233 107),(R Z6264 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3261 u119 119) u128 128),(R Z7309 u16 16),(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,(R Z7480 u119 119),(R u1 Z42 1)⟩,⟨(R Z828 u96 96),(R Z4761 u78 78),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1576,(R Z5531 u91 91),Z1576,Z1576⟩,⟨(R (R Z2486 u104 104) u128 128),(R Z6768 u16 16),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩⟩,⟨⟨Z244,Z3721,(R (R Z7675 u104 104) u119 119),Z244⟩,⟨Z1076,(R (R Z4942 u84 84) u96 96),Z1076,Z1076⟩,⟨Z1833,(R (R (R Z5707 u62 62) u91 91) u126 126),Z1833,Z1833⟩,⟨Z2662,(R Z6924 u16 16),Z2662,Z2662⟩⟩,⟨⟨Z360,(R (R Z4042 u62 62) u126 126),Z360,Z360⟩,⟨Z1166,(R (R Z5151 u78 78) u96 96),Z1166,Z1166⟩,⟨(R Z2048 u119 119),(R (R Z5862 u62 62) u126 126),(R Z2048 u119 119),(R Z2048 u119 119)⟩,⟨Z2976,(R Z7181 u16 16),Z2976,Z2976⟩⟩,⟨⟨(R u107 Z542 107),Z4468,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1339,(R (R Z5310 u62 62) u126 126),Z1339,Z1339⟩,⟨(R u43 Z2249 43),Z6332,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3327,(R Z7328 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3574,(R Z7534 u30 30),(R u1 Z89 1)⟩,⟨Z907,(R (R (R Z4797 u62 62) u84 84) u126 126),Z907,Z907⟩,⟨Z1592,(R (R Z5575 u62 62) u126 126),Z1592,Z1592⟩,⟨(R u113 Z2513 113),Z6794,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z273,Z3771,(R Z7774 u30 30),Z273⟩,⟨Z1107,(R Z5015 u96 96),Z1107,Z1107⟩,⟨(R Z1884 u104 104),(R Z5755 u96 96),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R Z2731 u119 119),(R Z6973 u30 30),(R Z2731 u119 119),(R Z2731 u119 119)⟩⟩,⟨⟨Z387,(R (R Z4114 u62 62) u126 126),Z387,Z387⟩,⟨(R Z1197 u119 119),(R Z5180 u78 78),(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6008 u104 104),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3031 107),Z7210,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4570 u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1382 u28 28),(R (R Z5376 u84 84) u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2306 45),(R Z6440 u119 119),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3393,(R (R Z7366 u16 16) u30 30),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z152,Z3632,(R Z7579 u30 30),Z152⟩,⟨Z957,(R Z4859 u96 96),Z957,Z957⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5630 u62 62) u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6833 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z308,Z3825,(R Z7835 u104 104),Z308⟩,⟨Z1133,(R Z5059 u78 78),Z1133,Z1133⟩,⟨Z1943,(R Z5776 u96 96),Z1943,Z1943⟩,⟨Z2804,(R Z7053 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z449 65),(R Z4166 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1227 u56 56),(R (R Z5233 u62 62) u126 126),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2206,(R Z6198 u30 30),Z2206,Z2206⟩,⟨Z3105,(R Z7266 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4644 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1488 u30 30),(R Z5409 u84 84),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2323 109),Z6604,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3452,(R Z7393 u16 16),Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33156 ok33156)
