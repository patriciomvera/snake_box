import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s34375 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 114362363281476) (lf 57349)) (node (lf 1062952877562298508) (lf 16643981340) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8707854109071898083468) (lf 1004396184787566604) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1925227) (lf 10738630676) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 3162467) (lf 10403029131) (lf 10403029131)) (node (lf 11363716797751741415444) (lf 105564391079976) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1744981) (lf 116010288349232) (lf 1744981) (lf 1744981)) (node (lf 1144046262788341966) (lf 104466222415934) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 3691175955) (lf 131952334995484) (lf 3691175955) (lf 3691175955)) (node (lf 69823350956087) (lf 138552693194836) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056413) (lf 87970057486344) (lf 2056413) (lf 2056413)) (node (lf 139104664330421) (lf 846774597621006374) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1384489) (lf 864791194952532022) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 7600959383852160712768) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 9395699724) (lf 1876069) (lf 1876069)) (node (lf 139104664527069) (lf 9003056039848619868208) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 134156257230956) (lf 7158066364012550996100)) (node (lf 7449600043) (lf 1144013269854748700) (lf 7449600043) (lf 7449600043)) (node (lf 8781650092566125297862) (lf 1004393985898496014) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224444023324234301610) (lf 96766955749396) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112159649513604) (lf 3408241) (lf 112159649513604) (lf 112159649513604)) (node (lf 1499191) (lf 123157382692916) (lf 1499191) (lf 1499191)) (node (lf 974937) (lf 1062965522482430002) (lf 974937) (lf 974937)) (node (lf 13577312605488242360368) (lf 15973220462) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 118757323341960) (lf 13087719478) (lf 118757323341960) (lf 118757323341960)) (node (lf 1441187619047669808) (lf 8264961092519480180776) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241820749) (lf 103363220275208) (lf 6241820749) (lf 6241820749)) (node (lf 17114800375) (lf 846773498377797674) (lf 17114800375) (lf 17114800375))) (node (node (lf 57727112224777) (lf 1144019866924638272) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 8855446067257749012544) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 103364831592462) (lf 16443547845) (lf 16443547845)) (node (lf 140204578889967) (lf 104465550524466) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 11074117765) (lf 3342667) (lf 11074117765) (lf 11074117765)) (node (lf 7583834161) (lf 918844280247222300) (lf 7583834161) (lf 7583834161)) (node (lf 53331750395977) (lf 122606687879206) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091621) (lf 8781695095570539806740) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5436219407) (lf 3375485) (lf 5436219407) (lf 5436219407)) (node (lf 9076653868811560468630) (lf 112163071557696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826967) (lf 14966833214) (lf 1826967) (lf 1826967)) (node (lf 1085498367650955440) (lf 801730897383931940) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 319523) (lf 16107724912) (lf 319523) (lf 319523)) (node (lf 614467) (lf 9150593959243499175976) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 6493893502061884063756) (lf 1843423) (lf 1843423)) (node (lf 13872496542763149099064) (lf 8781713122063677227050) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1044931881915957412) (lf 1117004870861127756) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15772262603) (lf 8265069198701746569292) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 8781415869095107444750) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 13959299128) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 3490133) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 1080977167783411740) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556937) (lf 14161313828) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523751535) (lf 96767761121328) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013756563) (lf 1597468) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371210584090) (lf 113263388508236) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 15101272265) (lf 6493884492663606050824) (lf 15101272265) (lf 15101272265)) (node (lf 66528305913909) (lf 107763145932836) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12148056197) (lf 1008913530189774888) (lf 12148056197) (lf 12148056197)) (node (lf 8412634141899923931268) (lf 9150666023434607001652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843877) (lf 846767998806310924) (lf 843877) (lf 843877)) (node (lf 17114833147) (lf 11811618864) (lf 17114833147) (lf 17114833147))) (node (node (lf 15906349227) (lf 1117024662070427760) (lf 15906349227) (lf 15906349227)) (node (lf 114912724082829) (lf 1004379691844468744) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803301) (lf 12617629710) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375389) (lf 1062963873886077008) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 8707908152260916215888) (lf 1204357)) (node (lf 3288686607) (lf 864783491727163420) (lf 3288686607) (lf 3288686607)) (node (lf 100949364644900102929465414) (lf 116007872430092) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315742763) (lf 846766899831537684) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 99517816152213) (lf 116559507521576) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 950363986791481392) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946257) (lf 882809991307231294) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1499287) (lf 138551552344092) (lf 1499287) (lf 1499287)) (node (lf 1040447) (lf 138553498501216) (lf 1040447) (lf 1040447)) (node (lf 1826971) (lf 10738532360) (lf 1826971) (lf 1826971)) (node (lf 9298276040563618382004) (lf 1044926379994841126) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 57727112241189) (lf 918841538581725238) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 8265060184905422045248) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852630117) (lf 8560145011103226118156) (lf 7852630117) (lf 7852630117)) (node (lf 1139548161054703836) (lf 130853695766576) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 4630585349) (lf 4630585349)) (node (lf 7449403407) (lf 1116992771199516700) (lf 7449403407) (lf 7449403407)) (node (lf 8781650092016033906830) (lf 122608164126734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930637) (lf 97866467393556) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 647183) (lf 3506545) (lf 647183) (lf 647183)) (node (lf 93694038668630720082395158) (lf 139650057355316) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 974871) (lf 1826872) (lf 974871) (lf 974871)) (node (lf 132507192107185) (lf 747687701855387684) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 237595) (lf 13423370312) (lf 237595) (lf 237595)) (node (lf 175926222979120) (lf 7527136365566029725736) (lf 175926222979120) (lf 175926222979120)) (node (lf 6241755165) (lf 936852085713534984) (lf 6241755165) (lf 6241755165)) (node (lf 16577880247) (lf 8560090984400371990570) (lf 16577880247) (lf 16577880247))) (node (node (lf 57728185999369) (lf 954873083104755784) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311039013001) (lf 9372026958916594040896) (lf 119311039013001) (lf 119311039013001)) (node (lf 1892455) (lf 846766899428884494) (lf 1892455) (lf 1892455)) (node (lf 1148555360443678942) (lf 8781713126461723738162) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221798021) (lf 3490125) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607913) (lf 1117002666804314140) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510223437) (lf 122608298491966) (lf 6510223437) (lf 6510223437)) (node (lf 16980517101) (lf 134150351650836) (lf 16980517101) (lf 16980517101))) (node (node (lf 5436219401) (lf 3473789) (lf 5436219401) (lf 5436219401)) (node (lf 35737953558569) (lf 131954281152576) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002143725928598) (lf 13959323728) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846332147) (lf 97867541135396) (lf 16846332147) (lf 16846332147))) (node (node (lf 1368227) (lf 16644595832) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 9298275998224501112872) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 8707502790911056789516) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905708437736) (lf 7010564485504485965872) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1400875) (lf 1008922877850550356) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 9150593979034708475980) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642281) (lf 7674638246268285353998) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293453) (lf 1071986461069115448) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205152082650513412) (lf 3391835) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339638579237) (lf 1117009263874179100) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855446076609906966728) (lf 122606687027238) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 110621361578709332567834702) (lf 1062946279820984368) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 46731190509587) (lf 107214463729692) (lf 46731190509587) (lf 46731190509587)) (node (lf 1414197356559417370) (lf 136353133035596) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 1777865) (lf 8781280757807751200776) (lf 1777865) (lf 1777865)) (node (lf 136905641320661) (lf 130852890460196) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3691323431) (lf 1144021519011135528) (lf 3691323431) (lf 3691323431)) (node (lf 5302198343) (lf 8265006136212335362102) (lf 5302198343) (lf 5302198343)) (node (lf 1925349) (lf 7674611223571009454092) (lf 1925349) (lf 1925349)) (node (lf 17114816747) (lf 1044938479454978096) (lf 17114816747) (lf 17114816747))) (node (node (lf 15906250917) (lf 1144050657881211000) (lf 15906250917) (lf 15906250917)) (node (lf 130306155323589) (lf 1004399483054063624) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835899561) (lf 8781587005880947834894) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490077) (lf 1071984267280367720) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 129756331606096) (lf 1204359)) (node (lf 7449485351) (lf 1008898681950502940) (lf 7449485351) (lf 7449485351)) (node (lf 100949364644899552838074382) (lf 1062926485121818636) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846266603) (lf 93468420816916) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859460773) (lf 138549740404776) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470204565) (lf 1071979318672736304) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856716849) (lf 12751994942) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10134659209) (lf 11275624488) (lf 10134659209) (lf 10134659209)) (node (lf 139650863194294) (lf 139654083887216) (lf 139650863194294) (lf 139650863194294)) (node (lf 1663131) (lf 91268592222216) (lf 1663131) (lf 1663131)) (node (lf 2023543) (lf 1062952877293404198) (lf 2023543) (lf 2023543))) (node (node (lf 31338833174537) (lf 1135007172595253302) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485861384) (lf 9371864829330008408128) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6778560549) (lf 8707908114877520871436) (lf 6778560549) (lf 6778560549)) (node (lf 9335178535360133824700) (lf 1098976173398360114) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 2483200005) (lf 2483200005)) (node (lf 4362477609) (lf 918839882200645660) (lf 4362477609) (lf 4362477609)) (node (lf 62127843434573) (lf 1071979316391034894) (lf 62127843434573) (lf 62127843434573)) (node (lf 13429788191944845590604) (lf 9932570644) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13825597578) (lf 3408249) (lf 13825597578) (lf 13825597578)) (node (lf 105015642841255) (lf 113261912113206) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777863) (lf 134154580099188) (lf 1777863) (lf 1777863)) (node (lf 132507057856721) (lf 6567806592340562624548) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10478164980977407000588) (lf 13825761358) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557105825) (lf 9150449844055423057960) (lf 106115557105825) (lf 106115557105825)) (node (lf 16980386013) (lf 114358336749576) (lf 16980386013) (lf 16980386013)) (node (lf 9372063017957968363702) (lf 855787294702420010) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 97318121824393) (lf 1117002671837872200) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560226109437932765320) (lf 7600977402648716738632) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 846767998940528654) (lf 16577798375) (lf 16577798375)) (node (lf 9408965512754617893054) (lf 127555966140472) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617319431) (lf 3440975) (lf 2617319431) (lf 2617319431)) (node (lf 63225610018867) (lf 954875276826345500) (lf 63225610018867) (lf 63225610018867)) (node (lf 7583965257) (lf 1004393987374891044) (lf 7583965257) (lf 7583965257)) (node (lf 15906676941) (lf 855774099891798052) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023605) (lf 112163608428616) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901717) (lf 15839420524) (lf 8120901717) (lf 8120901717)) (node (lf 9224480056519836713138) (lf 1098968476816965668) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10773132748219717271556) (lf 17046683683) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 97926681115943859833552900) (lf 7822284277342989189172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457315920) (lf 792721504743063564) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 136905574121688) (lf 8781451916583824146480) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 11879669925) (lf 1144030866671910996) (lf 11879669925) (lf 11879669925)) (node (lf 44535388872717) (lf 9298276022413756923988) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487820840) (lf 96766553096206) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440913) (lf 1062953978281427006) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11342520453) (lf 3318163) (lf 11342520453) (lf 11342520453)) (node (lf 64324987412517) (lf 1117024657037197340) (lf 64324987412517) (lf 64324987412517)) (node (lf 1080987069898670280) (lf 14966636582) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192058063) (lf 855781796473192498) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10182836931262867980292) (lf 109964249595932) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16980123837) (lf 123159127523406) (lf 16980123837) (lf 16980123837)) (node (lf 761883) (lf 6272532570977943535624) (lf 761883) (lf 761883)) (node (lf 139104933028069) (lf 792724797640802342) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 100616656707719) (lf 918841538447507508) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503794375) (lf 7822338321638029361206) (lf 15503794375) (lf 15503794375)) (node (lf 1990887) (lf 846773496364531724) (lf 1990887) (lf 1990887)) (node (lf 1711436586065756268) (lf 104465416306736) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12684927117) (lf 12214255644) (lf 12684927117) (lf 12684927117)) (node (lf 130306960629957) (lf 1004407179635572744) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789159081) (lf 8781695092272004923406) (lf 132506789159081) (lf 132506789159081)) (node (lf 3227941) (lf 15973449838) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335435) (lf 3440955) (lf 129757942218856) (lf 1335435)) (node (lf 4228210727) (lf 1144006672784883740) (lf 4228210727) (lf 4228210727)) (node (lf 114912858267791) (lf 14161117196) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943819) (lf 7010555462912068419604) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167620109) (lf 3342701) (lf 5167620109) (lf 5167620109)) (node (lf 1098981675319574692) (lf 109963242962996) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9002984002601856041108) (lf 116011094655026) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129454063665) (lf 1071984265401319528) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563942537) (lf 12080930868) (lf 14563942537) (lf 14563942537)) (node (lf 17047216310) (lf 7084360464600666636328) (lf 17047216310) (lf 17047216310)) (node (lf 6510321749) (lf 8707655911099364409352) (lf 6510321749) (lf 6510321749)) (node (lf 8523800679) (lf 8707908129171172032550) (lf 8523800679) (lf 8523800679))) (node (node (lf 26940786647049) (lf 927847087293972544) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035271) (lf 8265096213702441074752) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241445) (lf 134149814779916) (lf 15638241445) (lf 15638241445)) (node (lf 14093884496544902398014) (lf 1071960077353467954) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10000343173) (lf 3408201) (lf 10000343173) (lf 10000343173)) (node (lf 7583834161) (lf 1080969471201902620) (lf 7583834161) (lf 7583834161)) (node (lf 5436465225) (lf 116011094409236) (lf 5436465225) (lf 5436465225)) (node (lf 16175177963) (lf 104463537258516) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288457229) (lf 3506553) (lf 3288457229) (lf 3288457229)) (node (lf 1107989974220161190) (lf 136351656640566) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023635) (lf 1827004) (lf 2023635) (lf 2023635)) (node (lf 1085498367919587536) (lf 792723698129174564) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1279072873654419468) (lf 15033172003) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115489988768) (lf 9371873823335123632168) (lf 106115489988768) (lf 106115489988768)) (node (lf 1135030266232471756) (lf 134149546344456) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 13872496543863466164280) (lf 104465013653546) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 128104984289445) (lf 954875282128011340) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 8265096218100487585864) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 846770197963816974) (lf 16040911047) (lf 16040911047)) (node (lf 3293443) (lf 12751192120) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134610055) (lf 3375445) (lf 10134610055) (lf 10134610055)) (node (lf 100617462112403) (lf 1135019264605519900) (lf 100617462112403) (lf 100617462112403)) (node (lf 132505178595533) (lf 122606552809508) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826572574827) (lf 11141382182) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10403094675) (lf 3506559) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289750364200) (lf 131954818023496) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 15101272277) (lf 5239505895649074839560) (lf 15101272277) (lf 15101272277)) (node (lf 68727329415253) (lf 1071960076413943844) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12148088997) (lf 810740302842593320) (lf 12148088997) (lf 12148088997)) (node (lf 125908377247941) (lf 9150503893848021368884) (lf 125908377247941) (lf 125908377247941)) (node (lf 8302034753247350751392) (lf 6493992581253686394892) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1024123) (lf 936845484885475376) (lf 1024123) (lf 1024123))) (node (node (lf 12684976293) (lf 1117015865977405536) (lf 12684976293) (lf 12684976293)) (node (lf 100344237589254090412032012) (lf 9298276029010826690656) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789404841) (lf 9529917454) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424531) (lf 936856487249707076) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1006739467) (lf 3473761) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864341) (lf 1144050653250650140) (lf 64325255864341) (lf 64325255864341)) (node (lf 1745107) (lf 1071979318270083114) (lf 1745107) (lf 1745107)) (node (lf 9372026984762366017742) (lf 12617777208) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12147925125) (lf 116559171977244) (lf 12147925125) (lf 12147925125)) (node (lf 4362592311) (lf 139651802185806) (lf 4362592311) (lf 4362592311)) (node (lf 104576584825608356753915930) (lf 8707502788712033533960) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641205941) (lf 8707655927592038826022) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1035927981128999074) (lf 1080971125033140276) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15503777927) (lf 9371900852629469298742) (lf 15503777927) (lf 15503777927)) (node (lf 1925315) (lf 8707655913298387664908) (lf 1925315) (lf 1925315)) (node (lf 1711436585663037532) (lf 8781587024572645507120) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 846773498378748044) (lf 13825064988) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8117504253868195217548) (lf 950340894631034892) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855486620552901755048) (lf 738678309751390228) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162407) (lf 127556100358206) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 127556503011396) (lf 77978150488493595035746308)) (node (lf 1062952877964951692) (lf 16912449564) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1695823) (lf 950356287794053132) (lf 1695823) (lf 1695823)) (node (lf 7449976939) (lf 6493992585651732906004) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 3228003) (lf 11476770955) (lf 11476770955)) (node (lf 103915996995749) (lf 109962437656616) (lf 103915996995749) (lf 103915996995749)) (node (lf 64327135043605) (lf 122607358115888) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144045712696983758) (lf 130854501482606) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3691175943) (lf 131954482479132) (lf 3691175943) (lf 3691175943)) (node (lf 8523358271) (lf 139652204838996) (lf 8523358271) (lf 8523358271)) (node (lf 1810587) (lf 103364831543304) (lf 1810587) (lf 1810587)) (node (lf 134705544077493) (lf 8560090982201348735014) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 26940786663461) (lf 878307492667850806) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 8265042170506912530496) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 936852085981970444) (lf 7315726437) (lf 7315726437)) (node (lf 139104664527037) (lf 127555160834096) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 872488965) (lf 3408193) (lf 872488965) (lf 872488965)) (node (lf 7449436175) (lf 864791188308672540) (lf 7449436175) (lf 7449436175)) (node (lf 8191291231262545068174) (lf 1004396184921784334) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941613) (lf 801722101290909716) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3441009) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 131953475846196) (lf 31339772796967) (lf 31339772796967)) (node (lf 729111) (lf 122608297689144) (lf 729111) (lf 729111)) (node (lf 13577312604388730732592) (lf 16375873652) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 118757994446984) (lf 12886237248) (lf 118757994446984) (lf 118757994446984)) (node (lf 175926223028280) (lf 9150404808059149271080) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389369941) (lf 855758700152291336) (lf 8389369941) (lf 8389369941)) (node (lf 16712130791) (lf 8560081977201117233194) (lf 16712130791) (lf 16712130791))) (node (node (lf 31339370061833) (lf 918844280247222307) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107668906181) (lf 9150593972437638709312) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 855771899660582926) (lf 16443547813) (lf 16443547813)) (node (lf 140204578889919) (lf 8707908135768241799218) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 13221601413) (lf 3375437) (lf 13221601413) (lf 13221601413)) (node (lf 12953460905) (lf 927851479636181020) (lf 12953460905) (lf 12953460905)) (node (lf 62127843418185) (lf 122606956314666) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823949) (lf 127553281785876) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3288440841) (lf 3391869) (lf 3288440841) (lf 3288440841)) (node (lf 35737953558581) (lf 113262583201856) (lf 35737953558581) (lf 35737953558581)) (node (lf 2023623) (lf 1098994320709419076) (lf 2023623) (lf 2023623)) (node (lf 1085497268139327664) (lf 7010564478907416199204) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 352291) (lf 16643981347) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 9371954888128416448552) (lf 1614019) (lf 1614019)) (node (lf 1827023) (lf 846754804666581004) (lf 1827023) (lf 1827023)) (node (lf 136905775554793) (lf 134151828045866) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1044928033423917192) (lf 1135019269370642508) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13758980235) (lf 8855365009061525962828) (lf 13758980235) (lf 13758980235)) (node (lf 62129454243913) (lf 846773496498749454) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211529) (lf 1062977062656868408) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3539285) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1089970077883973778) (lf 1117005965339246620) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 132505178579145) (lf 14966620196) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211023) (lf 103365905481776) (lf 7584211023) (lf 7584211023))) (node (node (lf 7748434236364146507923) (lf 92369915805724) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414197357364789290) (lf 116561923440716) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 16711950553) (lf 846753704886501384) (lf 16711950553) (lf 16711950553)) (node (lf 68727329300565) (lf 114360215797796) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 15369412773) (lf 1116999921246863400) (lf 15369412773) (lf 15369412773)) (node (lf 8412670170696942895236) (lf 9298239976024551850036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876647) (lf 8560036924712169029644) (lf 876647) (lf 876647)) (node (lf 16980599027) (lf 855787295105073200) (lf 16980599027) (lf 16980599027))) (node (node (lf 15906201741) (lf 1135039060579942512) (lf 15906201741) (lf 15906201741)) (node (lf 130305886871749) (lf 1004380791356112904) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789388489) (lf 8781505941087655018510) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391773) (lf 1071971073140834384) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 8781695128555888640080) (lf 1335429)) (node (lf 7449485355) (lf 900812289282998300) (lf 7449485355) (lf 7449485355)) (node (lf 100948774286038799349235726) (lf 950363984375562252) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449960523) (lf 7674584206371291693076) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624270987) (lf 3228009) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573477) (lf 123156577386536) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726246480931749908) (lf 1004407182319927344) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856946225) (lf 936853186835775550) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12282159251) (lf 139648916504604) (lf 12282159251) (lf 12282159251)) (node (lf 8523341879) (lf 139653010145376) (lf 8523341879) (lf 8523341879)) (node (lf 1728715) (lf 90169080578056) (lf 1728715) (lf 1728715)) (node (lf 9150688575524852891828) (lf 11140530214) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 31339370061863) (lf 954863187500105782) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754491495030974873608) (lf 8855355995265201438784) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7315693637) (lf 104463000387596) (lf 7315693637) (lf 7315693637)) (node (lf 1139548161054703804) (lf 134152230699056) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 1409392645) (lf 1409392645)) (node (lf 7449600015) (lf 1135007169977434140) (lf 7449600015) (lf 7449600015)) (node (lf 1712209) (lf 1004407180038225934) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623630630988) (lf 103364025581588) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9597698182) (lf 3539313) (lf 9597698182) (lf 9597698182)) (node (lf 93696104730989123407855654) (lf 105565330604086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038938879508502) (lf 116011228954686) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192074449) (lf 846768000416923684) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 221203) (lf 13690830883) (lf 221203) (lf 221203)) (node (lf 106115691421873) (lf 7822284270745919422504) (lf 106115691421873) (lf 106115691421873)) (node (lf 8389369885) (lf 1044938476770623496) (lf 8389369885) (lf 8389369885)) (node (lf 17114783975) (lf 97867943788586) (lf 17114783975) (lf 17114783975))) (node (node (lf 97318121824421) (lf 954873085252239432) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035209) (lf 9298276011418640646208) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449944167) (lf 8781388847497343172622) (lf 7449944167) (lf 7449944167)) (node (lf 1148555360443547838) (lf 134152364916786) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 7231862348606289805445) (lf 3539277) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131954281685160) (lf 1135017065582231580) (lf 131954281685160) (lf 131954281685160)) (node (lf 7583965261) (lf 129757338665068) (lf 7583965261) (lf 7583965261)) (node (lf 16175177933) (lf 801730904363253796) (lf 16175177933) (lf 16175177933))) (node (node (lf 1225023082331226124) (lf 3506557) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 66524816023607) (lf 136352327729216) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777753) (lf 15571083368) (lf 1777753) (lf 1777753)) (node (lf 16443662515) (lf 103365099323428) (lf 16443662515) (lf 16443662515))) (node (node (lf 1400995) (lf 16912449571) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 7084369478396991160372) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 8781289767206029213708) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905708437720) (lf 7231925414389403238448) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 352267) (lf 1080980471888609364) (lf 352267) (lf 352267)) (node (lf 1679437) (lf 8855446074954330406990) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 8560081961807954444302) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326221) (lf 15838576696) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11342520455) (lf 3473755) (lf 11342520455) (lf 11342520455)) (node (lf 31339638579221) (lf 1135023662652096540) (lf 31339638579221) (lf 31339638579221)) (node (lf 1008921229322191048) (lf 122608164323366) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203907735787) (lf 1071953479075741744) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29139004465157) (lf 100066497314844) (lf 29139004465157) (lf 29139004465157)) (node (lf 11585104751532353863706) (lf 138552156323916) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 2040025) (lf 76974940848136) (lf 2040025) (lf 2040025)) (node (lf 136905641320629) (lf 134151425392676) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3691307015) (lf 819754099167117364) (lf 3691307015) (lf 3691307015)) (node (lf 4899528711) (lf 9150449851752004452406) (lf 4899528711) (lf 4899528711)) (node (lf 1990885) (lf 8560054939110678544396) (lf 1990885) (lf 1990885)) (node (lf 1144052860663513322) (lf 1071960077219250224) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 12685025421) (lf 1144052856904466556) (lf 12685025421) (lf 12685025421)) (node (lf 114912724033677) (lf 122604673761288) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108474212521) (lf 9002947934765865107470) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522845) (lf 15570796648) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 130855843250256) (lf 1335431)) (node (lf 4228259855) (lf 1080956277062172700) (lf 4228259855) (lf 4228259855)) (node (lf 131405666967755) (lf 1071979316256817164) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906726091) (lf 6567833605142233874452) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3195245) (lf 1155085) (lf 1155085)) (node (lf 134702859460757) (lf 139649252048936) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406084) (lf 1098994319367241776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722695761) (lf 13154648132) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10805764233) (lf 11274838056) (lf 10805764233) (lf 10805764233)) (node (lf 139650863194294) (lf 138555109113976) (lf 139650863194294) (lf 139650863194294)) (node (lf 2056347) (lf 6494019600652427411464) (lf 2056347) (lf 2056347)) (node (lf 8523817079) (lf 1071960076548161574) (lf 8523817079) (lf 8523817079))) (node (node (lf 57728185999399) (lf 1135014320695902262) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614661) (lf 8265069192104676802624) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906709733) (lf 8781695091172493295628) (lf 15906709733) (lf 15906709733)) (node (lf 1139544861982818492) (lf 11945836594) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 4630683653) (lf 4630683653)) (node (lf 401449) (lf 927847081589604380) (lf 401449) (lf 401449)) (node (lf 5436465229) (lf 9530138638) (lf 5436465229) (lf 5436465229)) (node (lf 13429788193594314358860) (lf 855787293226024980) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13825597574) (lf 3424633) (lf 13825597574) (lf 13825597574)) (node (lf 135801968418983) (lf 116560447045686) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023641) (lf 1540179) (lf 2023641) (lf 2023641)) (node (lf 132507057856689) (lf 846770199440212004) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1279072873654468628) (lf 13826023502) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115624304816) (lf 9298023796645367906344) (lf 106115624304816) (lf 106115624304816)) (node (lf 14832804045) (lf 8781695088973470040072) (lf 14832804045) (lf 14832804045)) (node (lf 2039929) (lf 1044938479052324906) (lf 2039929) (lf 2039929))) (node (node (lf 128104984289447) (lf 1135017070347386952) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262138234951729288) (lf 8265060189303468556360) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 8560036925811680657422) (lf 15638257863) (lf 15638257863)) (node (lf 3195139) (lf 130854501072952) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3457359) (lf 9597689991) (lf 9597689991)) (node (lf 3691405331) (lf 1008918473160097820) (lf 3691405331) (lf 3691405331)) (node (lf 7584096337) (lf 1004396186398179364) (lf 7584096337) (lf 7584096337)) (node (lf 16980484301) (lf 936838893184614436) (lf 16980484301) (lf 16980484301))) (node (node (lf 3422724115) (lf 3408255) (lf 3422724115) (lf 3422724115)) (node (lf 66524279119913) (lf 113263120072776) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510288969) (lf 15973736558) (lf 6510288969) (lf 6510288969)) (node (lf 2007157) (lf 11006312484) (lf 2007157) (lf 2007157))) (node (node (lf 10773348927599102173218) (lf 17046986878) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 117111747322053) (lf 8265006135112823734324) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709890896033) (lf 103364831576076) (lf 123709890896033) (lf 123709890896033)) (node (lf 2056315) (lf 103365904629808) (lf 2056315) (lf 2056315))) (node (node (lf 12685025451) (lf 1080987068958376032) (lf 12685025451) (lf 12685025451)) (node (lf 59928820162573) (lf 9372081013107238862932) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807456308923179341512744) (lf 846774596010393614) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457297) (lf 1071961177536184382) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13490266249) (lf 3375457) (lf 13490266249) (lf 13490266249)) (node (lf 64324987412501) (lf 1135039055815114780) (lf 64324987412501) (lf 64324987412501)) (node (lf 1080987069898653896) (lf 1004399485335765034) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140203907735759) (lf 936846589766008882) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10182981059645083369476) (lf 112161125400604) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16980091061) (lf 131955220676686) (lf 16980091061) (lf 16980091061)) (node (lf 1007691) (lf 6493893499862860808200) (lf 1007691) (lf 1007691)) (node (lf 139104933028053) (lf 846773498109362214) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 127005875314855) (lf 1008905283517022260) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490512007) (lf 9150503894947532996662) (lf 13490512007) (lf 13490512007)) (node (lf 1892547) (lf 7231916387398939181068) (lf 1892547) (lf 1892547)) (node (lf 1711436586065756252) (lf 7674728336952530599984) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 15906349221) (lf 12885426204) (lf 15906349221) (lf 15906349221)) (node (lf 121509793800333) (lf 1044957718224109576) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835670185) (lf 8781713106670514438158) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260709) (lf 16376103028) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597579) (lf 3506491) (lf 130857453863016) (lf 1597579)) (node (lf 2886000655) (lf 819754091852234780) (lf 2886000655) (lf 2886000655)) (node (lf 131405666967695) (lf 14966423564) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943787) (lf 8560081965106489327636) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887797112474035109892) (lf 3162479) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1098981675319574676) (lf 112162266251316) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9003002017000365523092) (lf 855781791305809970) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510992432) (lf 15570567272) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 87970997764232) (lf 12080144436) (lf 87970997764232) (lf 87970997764232)) (node (lf 1581121) (lf 8264952085320225423400) (lf 1581121) (lf 1581121)) (node (lf 6510321741) (lf 8781442887394336833544) (lf 6510321741) (lf 6510321741)) (node (lf 8523800631) (lf 8781695105466144456742) (lf 8523800631) (lf 8523800631))) (node (node (lf 57727649128485) (lf 1116998271643877440) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147913) (lf 9150539929242110165056) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 9002677718788222386190) (lf 16443613413) (lf 16443613413)) (node (lf 14093884496544365527102) (lf 12617924658) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11074084997) (lf 3424585) (lf 11074084997) (lf 11074084997)) (node (lf 925745) (lf 1116998268757737500) (lf 925745) (lf 925745)) (node (lf 62128917192783) (lf 950367283447365652) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127639757) (lf 107762072190996) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5435940877) (lf 3539321) (lf 5435940877) (lf 5435940877)) (node (lf 1107989974220161174) (lf 138550679928886) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728663) (lf 1044957721847988286) (lf 1728663) (lf 1728663)) (node (lf 1085498367919587504) (lf 846773497975144484) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 15101075617) (lf 15033720928) (lf 15101075617) (lf 15101075617)) (node (lf 1597507) (lf 9150539916047970631720) (lf 1597507) (lf 1597507)) (node (lf 794719) (lf 720654015100207116) (lf 794719) (lf 794719)) (node (lf 13872496543863466033208) (lf 114360618450986) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 128104447385737) (lf 954875284275494988) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302231115) (lf 9150539933640156676168) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 7674611224670521081870) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 936856480001851448) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 11208351879) (lf 11208351879)) (node (lf 133602945179827) (lf 1144026463994478620) (lf 133602945179827) (lf 133602945179827)) (node (lf 123709085573321) (lf 950363985986175012) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211051) (lf 103365502828586) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013707411) (lf 3539327) (lf 12013707411) (lf 12013707411)) (node (lf 11511308769138242404392) (lf 136352864600136) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 14564368585) (lf 720652915320127496) (lf 14564368585) (lf 14564368585)) (node (lf 68727597867093) (lf 1098981674178215972) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11342749829) (lf 819747502097350696) (lf 11342749829) (lf 11342749829)) (node (lf 117111747289221) (lf 7822347327737772490804) (lf 117111747289221) (lf 117111747289221)) (node (lf 1013431976714764448) (lf 90169349013516) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1040507) (lf 1044931877552980016) (lf 1040507) (lf 1040507))) (node (node (lf 11476967565) (lf 1135030264486920288) (lf 11476967565) (lf 11476967565)) (node (lf 100344827939109294114947084) (lf 9372063005305799114848) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915977) (lf 855787292823371790) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227925) (lf 1044942878306795588) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2885787659) (lf 3490145) (lf 2885787659) (lf 2885787659)) (node (lf 64324987297813) (lf 1144052852273938460) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728707) (lf 14161362986) (lf 1728707) (lf 1728707)) (node (lf 1144046262788374758) (lf 104464342564920) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14295408773) (lf 116561319460892) (lf 14295408773) (lf 14295408773)) (node (lf 532543) (lf 123159530176596) (lf 532543) (lf 532543)) (node (lf 1827037) (lf 8781289765007005958152) (lf 1827037) (lf 1827037)) (node (lf 136905641074869) (lf 8781442903887011250214) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1035920284480454790) (lf 1116991674574110772) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486430125394151096454) (lf 9150593966940080570422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925283) (lf 8781442889593360089100) (lf 1925283) (lf 1925283)) (node (lf 139105067245805) (lf 114361021104176) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1062952877965000868) (lf 14227767324) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8707800064226900869260) (lf 87970326142988) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150634525732254580904) (lf 801728704534691860) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522863) (lf 130854635290686) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 1106053) (lf 3424565) (lf 129755526299716) (lf 1106053)) (node (lf 3288686631) (lf 17046683676) (lf 3288686631) (lf 3288686631)) (node (lf 61028331806735) (lf 1004399483322499084) (lf 61028331806735) (lf 61028331806735)) (node (lf 8255283307) (lf 6567779561946705330196) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624254603) (lf 3309923) (lf 13624254603) (lf 13624254603)) (node (lf 103915996995733) (lf 112161460944936) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762974726248130400632900) (lf 116011094638640) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 134153036365940) (lf 1974385) (lf 1974385))) (node (node (lf 1237139) (lf 136350381572124) (lf 1237139) (lf 1237139)) (node (lf 516151) (lf 131956428636256) (lf 516151) (lf 516151)) (node (lf 1827019) (lf 855771899257929736) (lf 1827019) (lf 1827019)) (node (lf 9298276040563618513108) (lf 103365233541158) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 31338833174565) (lf 900827140072210486) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 8855337980866691924032) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258181) (lf 12617613324) (lf 7047258181) (lf 7047258181)) (node (lf 139104664395965) (lf 8781713125362212110384) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1409359877) (lf 1409359877)) (node (lf 4228177935) (lf 900819985864507420) (lf 4228177935) (lf 4228177935)) (node (lf 8781650092566125297806) (lf 950356287928270862) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930667) (lf 7674647256766074994708) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 122891) (lf 3457393) (lf 122891) (lf 122891)) (node (lf 34638441930791) (lf 136351522422836) (lf 34638441930791) (lf 34638441930791)) (node (lf 974919) (lf 127558314950712) (lf 974919) (lf 974919)) (node (lf 132507192107241) (lf 6494001601647080685604) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118757994430600) (lf 13087801408) (lf 118757994430600) (lf 118757994430600)) (node (lf 175926223028272) (lf 9371765736944066543656) (lf 175926223028272) (lf 175926223028272)) (node (lf 6241820701) (lf 9127264264) (lf 6241820701) (lf 6241820701)) (node (lf 16712130743) (lf 96768432144426) (lf 16712130743) (lf 16712130743))) (node (node (lf 57728186064937) (lf 918844288233209928) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595131529) (lf 9150666030031676768320) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 10738581518) (lf 15369543845) (lf 15369543845)) (node (lf 140204578824383) (lf 8781695112063214223410) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 11074183301) (lf 11074183301)) (node (lf 16174686377) (lf 1008916274136809500) (lf 16174686377) (lf 16174686377)) (node (lf 5436448841) (lf 116010289201200) (lf 5436448841) (lf 5436448841)) (node (lf 16175177957) (lf 8781713109969049321492) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435924489) (lf 3416479) (lf 5435924489) (lf 5435924489)) (node (lf 31339772813353) (lf 116561118134336) (lf 31339772813353) (lf 31339772813353)) (node (lf 1630359) (lf 14161576004) (lf 1630359) (lf 1630359)) (node (lf 7852679219) (lf 7674647265562168016932) (lf 7852679219) (lf 7852679219))) (node (node (lf 417827) (lf 16644333688) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 9150666016837537234984) (lf 1630403) (lf 1630403)) (node (lf 2089183) (lf 7674485122781442850828) (lf 2089183) (lf 2089183)) (node (lf 136905641238745) (lf 801737494453698608) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1044931881915957384) (lf 1144026468625399884) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15772278987) (lf 9150539935839179931724) (lf 15772278987) (lf 15772278987)) (node (lf 62129454227529) (lf 7010555459613533536270) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293449) (lf 1071984262045827128) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (node (lf 1089971177395601554) (lf 1144027563506122780) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132506252353741) (lf 1004396186532397094) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735147) (lf 855780696961564720) (lf 8523735147) (lf 8523735147))) (node (node (lf 1220629) (lf 107213658325020) (lf 1220629) (lf 1220629)) (node (lf 1414197357364789274) (lf 123158993305676) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1843417) (lf 8559919828922833928200) (lf 1843417) (lf 1843417)) (node (lf 68727329169461) (lf 127554355527716) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8412526037914533249156) (lf 1134999476013858856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 7379562420672666271798) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 8781397853597086302220) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980599019) (lf 882808892869345328) (lf 16980599019) (lf 16980599019))) (node (node (lf 12685025445) (lf 1144046259834699888) (lf 12685025445) (lf 12685025445)) (node (lf 112713566560397) (lf 1004392885984198664) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388457) (lf 104463134605326) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440925) (lf 13960183888) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 127557308317776) (lf 1597573)) (node (lf 4228259879) (lf 918826688060915740) (lf 4228259879) (lf 4228259879)) (node (lf 100949364644900102929465358) (lf 1004407179904008204) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7181262891) (lf 9002749779680795328532) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3309929) (lf 11476885643) (lf 11476885643)) (node (lf 134702322573461) (lf 131952670539816) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771141) (lf 950373882396278832) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856913489) (lf 1044939577892864062) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282159239) (lf 139651063988252) (lf 12282159239) (lf 12282159239)) (node (lf 140200686117047) (lf 136355548954736) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056403) (lf 6272640657369000624136) (lf 2056403) (lf 2056403)) (node (lf 9298262528114529304756) (lf 855787294433984550) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 26940786663433) (lf 954870335600754742) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527523827993837576) (lf 9150503900445091135552) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315693605) (lf 8781587004781436207116) (lf 7315693605) (lf 7315693605)) (node (lf 1139548161054572732) (lf 855781789896474674) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567661928462) (lf 1144014369366392860) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 44535523156041) (lf 1004417075643023374) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429788193594314408036) (lf 936830091722686484) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 113259295359110) (lf 3252619) (lf 113259295359110) (lf 113259295359110)) (node (lf 93696104730989123407855638) (lf 109963377180726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777875) (lf 116012436914256) (lf 1777875) (lf 1777875)) (node (lf 132507192074417) (lf 8560036937906308562980) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403070090) (lf 13691543628) (lf 10403070090) (lf 10403070090)) (node (lf 106115691421857) (lf 8265006128515753967656) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101305045) (lf 12617580552) (lf 15101305045) (lf 15101305045)) (node (lf 17114783927) (lf 103365501976618) (lf 17114783927) (lf 17114783927))) (node (node (lf 92919941079177) (lf 1008916280780783688) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 9372062987713613070400) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274535) (lf 90169483231246) (lf 7047274535) (lf 7047274535)) (node (lf 1148555359906676926) (lf 104466221613112) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1105927) (lf 3359055) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 1144024264971190300) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 130856850292846) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590605) (lf 90170691354660) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1225023082331226120) (lf 3539325) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 66524279136297) (lf 138551351017536) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288981) (lf 1071986468652433516) (lf 6510288981) (lf 6510288981)) (node (lf 16577880243) (lf 936838887815708708) (lf 16577880243) (lf 16577880243))) (node (node (lf 1466531) (lf 16912769148) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 8264961099116549947444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348696) (lf 78074720927756) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1121531563521933528) (lf 8560090987698906873904) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 876587) (lf 1117009268907638868) (lf 876587) (lf 876587)) (node (lf 44535388921869) (lf 9150666041026793046100) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500509225) (lf 8707655914397899292686) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375377) (lf 16375513144) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13490004103) (lf 3490139) (lf 13490004103) (lf 13490004103)) (node (lf 64325255864371) (lf 1144030862041055260) (lf 64325255864371) (lf 64325255864371)) (node (lf 1080978823360118984) (lf 1004407181648838694) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192090831) (lf 11812470832) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46731190509573) (lf 107214597963804) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953559221) (lf 139651667968076) (lf 12953559221) (lf 12953559221)) (node (lf 761931) (lf 720654014831771656) (lf 761931) (lf 761931)) (node (lf 139104664576213) (lf 6494019617145101828134) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6912663591) (lf 878301994975412276) (lf 6912663591) (lf 6912663591)) (node (lf 6912794631) (lf 9371810780636921724982) (lf 6912794631) (lf 6912794631)) (node (lf 1876163) (lf 8781415867995595816972) (lf 1876163) (lf 1876163)) (node (lf 2072701) (lf 1098981674983522352) (lf 2072701) (lf 2072701))) (node (node (lf 15906349233) (lf 11274616860) (lf 15906349233) (lf 15906349233)) (node (lf 121510062301325) (lf 122608164077576) (lf 121510062301325) (lf 121510062301325)) (node (lf 136905372803273) (lf 114358739402766) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178789) (lf 1071986466303623276) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 134154378182736) (lf 1597575)) (node (lf 7449600049) (lf 1116985074618007580) (lf 7449600049) (lf 7449600049)) (node (lf 114912858300559) (lf 1098994316951322636) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906726059) (lf 792714902036152340) (lf 15906726059) (lf 15906726059))) (node (node (lf 1946263563) (lf 3244397) (lf 1946263563) (lf 1946263563)) (node (lf 134702322458773) (lf 100067638165556) (lf 134702322458773) (lf 134702322458773)) (node (lf 8117540287063797563540) (lf 14161412144) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695729) (lf 13959954512) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10805747849) (lf 13087604776) (lf 10805747849) (lf 10805747849)) (node (lf 17047224511) (lf 139654620758136) (lf 17047224511) (lf 17047224511)) (node (lf 9224371956932425629850) (lf 8781415865796572561416) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8121147447) (lf 12617826342) (lf 8121147447) (lf 8121147447))) (node (node (lf 57727112241161) (lf 900825489529700416) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 8855365002464456196160) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443580645) (lf 127552744914956) (lf 16443580645) (lf 16443580645)) (node (lf 2089087) (lf 855787295239290930) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 4630814725) (lf 4630814725)) (node (lf 7583703081) (lf 954868679756480540) (lf 7583703081) (lf 7583703081)) (node (lf 53331750412361) (lf 14966439950) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091627) (lf 1098981673104474132) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113259295359110) (lf 3449251) (lf 113259295359110) (lf 113259295359110)) (node (lf 105015642742935) (lf 123157516910646) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777815) (lf 1728700) (lf 1777815) (lf 1777815)) (node (lf 132507057660081) (lf 93469494558756) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1279072873654468620) (lf 14228414548) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115624304800) (lf 9371810772940340330536) (lf 106115624304800) (lf 106115624304800)) (node (lf 16980353237) (lf 127552476479496) (lf 16980353237) (lf 16980353237)) (node (lf 66528306077753) (lf 1071960076816597034) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 128104447402121) (lf 1144024269602144328) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769480) (lf 8855355999663247949896) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 8707610878401625505806) (lf 15638257831) (lf 15638257831)) (node (lf 3227907) (lf 134153036005432) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3490127) (lf 11208302727) (lf 11208302727)) (node (lf 7717969971) (lf 1080976068271767580) (lf 7717969971) (lf 7717969971)) (node (lf 114912858317001) (lf 950356289404665892) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298240007368016167116) (lf 11007164452) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 82814444134824463330082835) (lf 3441023) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524816023593) (lf 116561655005256) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120967257) (lf 16376291444) (lf 8120967257) (lf 8120967257)) (node (lf 68727597867123) (lf 855787294299766820) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10773348921001831055364) (lf 17046683715) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125908377215173) (lf 9150449850652492824628) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709622460577) (lf 855771899526365196) (lf 123709622460577) (lf 123709622460577)) (node (lf 8523849851) (lf 855780690384846896) (lf 8523849851) (lf 8523849851))) (node (node (lf 11879669901) (lf 1117015860944044067) (lf 11879669901) (lf 11879669901)) (node (lf 59928551661581) (lf 9150666047623862812768) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803303) (lf 7010564466812788293646) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490065) (lf 1098982775300456510) (lf 3490065) (lf 3490065)))) (node (node (node (lf 900812293645844612) (lf 3408225) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 31339638464533) (lf 1144046255204073500) (lf 31339638464533) (lf 31339638464533)) (node (lf 696403) (lf 1004407181917274154) (lf 696403) (lf 696403)) (node (lf 140203773485263) (lf 1098976176351641650) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12147925139) (lf 112163272884252) (lf 12147925139) (lf 12147925139)) (node (lf 138551351550132) (lf 136353267253326) (lf 138551351550132) (lf 138551351550132)) (node (lf 614427) (lf 846754804398145544) (lf 614427) (lf 614427)) (node (lf 139104933028021) (lf 7010555472807673069606) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 127005875298439) (lf 1008913530995081268) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503843527) (lf 7822347328837284118582) (lf 15503843527) (lf 15503843527)) (node (lf 1892515) (lf 7674638245168773726220) (lf 1892515) (lf 1892515)) (node (lf 1711436586065690716) (lf 8560226095687728234544) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 15906152589) (lf 13422362652) (lf 15906152589) (lf 15906152589)) (node (lf 130305886822541) (lf 1071979315988381704) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150666052579048063176) (lf 129751902421006) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309861) (lf 7674728344649111994430) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 134155988795496) (lf 1335443)) (node (lf 7449436199) (lf 864790088797028380) (lf 7449436199) (lf 7449436199)) (node (lf 131405532717199) (lf 122606285078542) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250155) (lf 8707655917696434176020) (lf 16846250155) (lf 16846250155))) (node (node (lf 13758472331) (lf 3285391) (lf 13758472331) (lf 13758472331)) (node (lf 1098977826827436180) (lf 113261777895476) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729171) (lf 1004407182454145074) (lf 729171) (lf 729171)) (node (lf 111225344864161882050265136) (lf 1071986464424575084) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 972865490509791368) (lf 13087703092) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 35738356228145) (lf 9150395800859894513704) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389402717) (lf 96766150443016) (lf 8389402717) (lf 8389402717)) (node (lf 7986798647) (lf 127554489745446) (lf 7986798647) (lf 7986798647))) (node (node (lf 31338833158153) (lf 1144019866924613667) (lf 31338833158153) (lf 31338833158153)) (node (lf 119311039013061) (lf 9298113881832055013440) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676933) (lf 792721504877281294) (lf 15906676933) (lf 15906676933)) (node (lf 14093884494345342271550) (lf 8560145031993947045938) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13221568645) (lf 3457353) (lf 13221568645) (lf 13221568645)) (node (lf 4362477609) (lf 1135012667535654940) (lf 4362477609) (lf 4362477609)) (node (lf 6510223439) (lf 1062965520469164052) (lf 6510223439) (lf 6510223439)) (node (lf 16980484331) (lf 114359142055956) (lf 16980484331) (lf 16980484331))) (node (node (lf 3288457225) (lf 3187075) (lf 3288457225) (lf 3288457225)) (node (lf 1107986125593821334) (lf 139650191573046) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827015) (lf 1062972120357503038) (lf 1827015) (lf 1827015)) (node (lf 8892402629997261095088) (lf 8560081973902582349860) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15033958561) (lf 15033983072) (lf 15033958561) (lf 15033958561)) (node (lf 565315) (lf 9371900844932887904296) (lf 565315) (lf 565315)) (node (lf 778319) (lf 6124958620587021942796) (lf 778319) (lf 778319)) (node (lf 113643491687329514818043960) (lf 8707908131370195288106) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 128104984289417) (lf 1008918479804039244) (lf 128104984289417) (lf 128104984289417)) (node (lf 99740291179273090748661770) (lf 8855446071655795523656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781927) (lf 8560054940210190172174) (lf 16577781927) (lf 16577781927)) (node (lf 3326211) (lf 1062963868517138488) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3424597) (lf 13355835527) (lf 13355835527)) (node (lf 819754100241744018) (lf 954876376337989660) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 132505178595529) (lf 1004407181514620964) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826572574823) (lf 11409817642) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10403111059) (lf 136352529055779) (lf 10403111059) (lf 10403111059)) (node (lf 11511308769138242388008) (lf 138551887888456) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 16711885013) (lf 6124949611188743929864) (lf 16711885013) (lf 16711885013)) (node (lf 68727597867061) (lf 12617809956) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15369314469) (lf 878301994170105896) (lf 15369314469) (lf 15369314469)) (node (lf 8412670172896167502018) (lf 8855392017465150701620) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1013431976714698912) (lf 6494001588452941152268) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1007731) (lf 1062946276330897456) (lf 1007731) (lf 1007731))) (node (node (lf 15906201765) (lf 1144037461594194016) (lf 15906201765) (lf 15906201765)) (node (lf 100344827939109294114897932) (lf 9298276037806919712880) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835915945) (lf 936852086116188174) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277077) (lf 13154877508) (lf 3277077) (lf 3277077)))) (node (node (node (lf 5033517067) (lf 3514795) (lf 5033517067) (lf 5033517067)) (node (lf 11363716797751741530148) (lf 98967321215016) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1990867) (lf 14966669354) (lf 1990867) (lf 1990867)) (node (lf 1080995317913796814) (lf 114359947362360) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14295670933) (lf 123156241842204) (lf 14295670933) (lf 14295670933)) (node (lf 8523358271) (lf 131955623329876) (lf 8523358271) (lf 8523358271)) (node (lf 1810643) (lf 78074452492296) (lf 1810643) (lf 1810643)) (node (lf 139104664461525) (lf 96768163708966) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8486322021408760414342) (lf 1116999922052169780) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 9298276005921082507318) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 96766418878476) (lf 1990851) (lf 1990851)) (node (lf 139105067245757) (lf 8707908134668730171440) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1062946280492531852) (lf 15033171996) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8707854109071898132620) (lf 950349690724188172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579047833768) (lf 87970862792724) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3309875) (lf 134153170223166) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 1138821) (lf 3522869) (lf 134153572876356) (lf 1138821)) (node (lf 4228259883) (lf 819747494782369820) (lf 4228259883) (lf 4228259883)) (node (lf 61028197556239) (lf 950357387305697292) (lf 61028197556239) (lf 61028197556239)) (node (lf 7315742795) (lf 738671706507608084) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403045515) (lf 3342691) (lf 10403045515) (lf 10403045515)) (node (lf 134702859460787) (lf 113260972589096) (lf 134702859460787) (lf 134702859460787)) (node (lf 102762089264516544363790356) (lf 122608164405296) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946281) (lf 1540256) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237127) (lf 136352529055772) (lf 1237127) (lf 1237127)) (node (lf 8523341879) (lf 136354475212896) (lf 8523341879) (lf 8523341879)) (node (lf 2056415) (lf 1062937482117349384) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618513076) (lf 855775192826708006) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 22542605918217) (lf 918834390481076278) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 9371846814931498893376) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258149) (lf 7674701295563557027852) (lf 7047258149) (lf 7047258149)) (node (lf 139104127525053) (lf 129754184122416) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 2483101701) (lf 2483101701)) (node (lf 7449600039) (lf 1008906378532012060) (lf 7449600039) (lf 7449600039)) (node (lf 8781650092566125265038) (lf 1004399483456716814) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930661) (lf 9002812830075578630164) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 122887) (lf 3482023) (lf 122887) (lf 122887)) (node (lf 34638307680295) (lf 138550545711156) (lf 34638307680295) (lf 34638307680295)) (node (lf 581655) (lf 1728568) (lf 581655) (lf 581655)) (node (lf 132507192107217) (lf 6567788577942053109796) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1269787) (lf 13423108168) (lf 1269787) (lf 1269787)) (node (lf 1441187619047669808) (lf 7379562412976084877352) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369933) (lf 882808890184990728) (lf 8389369933) (lf 8389369933)) (node (lf 17114783987) (lf 846774597889441834) (lf 17114783987) (lf 17114783987))) (node (node (lf 57727649128457) (lf 927851487487967304) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668971721) (lf 9298239982621621616704) (lf 128107668971721) (lf 128107668971721)) (node (lf 9003074085041038983332) (lf 6493992582353198022670) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 140204310388927) (lf 127555295051826) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 13221666949) (lf 13221666949)) (node (lf 16174817457) (lf 1080973869248479260) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192781) (lf 122607358967856) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091597) (lf 129752305074196) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5436219405) (lf 3441021) (lf 5436219405) (lf 5436219405)) (node (lf 66524279136309) (lf 123158187999296) (lf 66524279136309) (lf 66524279136309)) (node (lf 2023575) (lf 1071979320820219984) (lf 2023575) (lf 2023575)) (node (lf 16577896691) (lf 9002812838871671652388) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351843) (lf 16643981379) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 9372026945722454507560) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 8559928838321111941132) (lf 1843297) (lf 1843297)) (node (lf 1121531563521933528) (lf 846774598292095024) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1044931881915941000) (lf 1008919579315667022) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 13893197963) (lf 8855446073854818779212) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642313) (lf 7231916388498450808846) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244301) (lf 15570108472) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4899282953) (lf 3359067) (lf 4899282953) (lf 4899282953)) (node (lf 1482805) (lf 1080980466318344220) (lf 1482805) (lf 1482805)) (node (lf 132506252353737) (lf 1004399485067329574) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523735119) (lf 1044931881311469616) (lf 8523735119) (lf 8523735119))) (node (node (lf 29139004465171) (lf 98966985670684) (lf 29139004465171) (lf 29139004465171)) (node (lf 1414197357364723738) (lf 131955086458956) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 16711885001) (lf 8707493781512778776584) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028083) (lf 129753378816036) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1368103) (lf 1135014319756378152) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 7822284278442500816950) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 91268860657676) (lf 1892581) (lf 1892581)) (node (lf 17114816755) (lf 936852088397889584) (lf 17114816755) (lf 17114816755))) (node (node (lf 11879620749) (lf 1135043458626453624) (lf 11879620749) (lf 11879620749)) (node (lf 121510062301381) (lf 950356287525617672) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835899593) (lf 9002893891570336563214) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473693) (lf 1062977068025610344) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 8781713142954398154832) (lf 1138823)) (node (lf 3288653839) (lf 927833887449874460) (lf 3288653839) (lf 3288653839)) (node (lf 100949364644900102929432590) (lf 936825693877698572) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040960235) (lf 90169885884436) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3342697) (lf 13624500363) (lf 13624500363)) (node (lf 103915996881045) (lf 136350717116456) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771093) (lf 1044957720908464176) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856913457) (lf 1062953976402378814) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805764245) (lf 11274616867) (lf 10805764245) (lf 10805764245)) (node (lf 12886466742) (lf 138554572243056) (lf 12886466742) (lf 12886466742)) (node (lf 2056395) (lf 8781397851398063046664) (lf 2056395) (lf 2056395)) (node (lf 9298276040562678857908) (lf 1044938478783889446) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 57727649128487) (lf 1008913531129298998) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877768) (lf 9298077853035035983936) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 114358605185036) (lf 7852564549) (lf 7852564549)) (node (lf 1139548160517701820) (lf 936846584397103154) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 4630618117) (lf 4630618117)) (node (lf 1450033) (lf 900825483422728220) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 1071972719321268238) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429734148749317144652) (lf 1098959680723943444) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 113259295359110) (lf 3375481) (lf 113259295359110) (lf 113259295359110)) (node (lf 93696104730989123407757334) (lf 112162400469046) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827033) (lf 130856850522222) (lf 1827033) (lf 1827033)) (node (lf 132507191877809) (lf 91270471270436) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1279038238836817932) (lf 13691805772) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691323553) (lf 8855301938875533361192) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305037) (lf 104462731952136) (lf 15101305037) (lf 15101305037)) (node (lf 16577781943) (lf 11408965674) (lf 16577781943) (lf 16577781943))) (node (node (lf 128104447402149) (lf 1080973874818842696) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 9372081002112122585152) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 6494001589552452780046) (lf 16040927463) (lf 16040927463)) (node (lf 1148553160883421374) (lf 114361826410552) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1006706695) (lf 3408207) (lf 1006706695) (lf 1006706695)) (node (lf 3691421747) (lf 927853678659469340) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 1310803) (lf 6510223433) (lf 6510223433)) (node (lf 16980484325) (lf 103365100175396) (lf 16980484325) (lf 16980484325))) (node (node (lf 1225023082331209736) (lf 3359103) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 35737953542185) (lf 139650862661696) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973385289) (lf 1099008065611399276) (lf 5973385289) (lf 5973385289)) (node (lf 16846315699) (lf 1044925280483213348) (lf 16846315699) (lf 16846315699))) (node (node (lf 1351717) (lf 16913031292) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 9371765743541136310324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348688) (lf 81373255860236) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905708339416) (lf 8707664940288851722288) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 128654337392778) (lf 1135023667417153620) (lf 128654337392778) (lf 128654337392778)) (node (lf 59928820162629) (lf 9298239993616737894484) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205487820872) (lf 8781442890692871716878) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408145) (lf 1044939579771912254) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110512261111943) (lf 3539291) (lf 110512261111943) (lf 110512261111943)) (node (lf 29140480991253) (lf 1117015860944044060) (lf 29140480991253) (lf 29140480991253)) (node (lf 1080987069898670284) (lf 1062972118746890278) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 140203907735783) (lf 103366039699506) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801187861) (lf 109962102112284) (lf 46732801187861) (lf 46732801187861)) (node (lf 139101174472885) (lf 116562057658446) (lf 139101174472885) (lf 139101174472885)) (node (lf 1007709) (lf 6124958618387998687240) (lf 1007709) (lf 1007709)) (node (lf 139104664576181) (lf 846770199574429734) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88859811120682653817520134) (lf 918833290969448500) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893181639) (lf 7822320307239519846454) (lf 13893181639) (lf 13893181639)) (node (lf 1925351) (lf 93467883945996) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675347548) (lf 12617908272) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15906250893) (lf 12080021532) (lf 15906250893) (lf 15906250893)) (node (lf 130306155323533) (lf 950363984107126792) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803241) (lf 8707908115977032499214) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195173) (lf 15839232108) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204363) (lf 3391803) (lf 8781713156148537688168) (lf 1204363)) (node (lf 7449485327) (lf 1134999473395925020) (lf 7449485327) (lf 7449485327)) (node (lf 131405666967751) (lf 9395920908) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846282987) (lf 846773496901402644) (lf 16846282987) (lf 16846282987))) (node (node (lf 1946263557) (lf 3309933) (lf 1946263557) (lf 1946263557)) (node (lf 846776247694688404) (lf 105565196386356) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9003002018649834406036) (lf 14966718512) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722499121) (lf 1062977066146562152) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14563942549) (lf 12080021539) (lf 14563942549) (lf 14563942549)) (node (lf 139650863194294) (lf 139654889193596) (lf 139650863194294) (lf 139650863194294)) (node (lf 1810525) (lf 846773496096096264) (lf 1810525) (lf 1810525)) (node (lf 8523800691) (lf 114360350015526) (lf 8523800691) (lf 8523800691))) (node (node (lf 31339370061861) (lf 918839888039215168) (lf 31339370061861) (lf 31339370061861)) (node (lf 110514274869385) (lf 9371873836529263165504) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241477) (lf 8781713105571002810380) (lf 15638241477) (lf 15638241477)) (node (lf 14093884496544902529118) (lf 936852088532107314) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 9463472261) (lf 9463472261)) (node (lf 532529) (lf 1008911876090232860) (lf 532529) (lf 532529)) (node (lf 62127843434569) (lf 950356288330924052) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873101) (lf 12617678868) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1006739465) (lf 3473785) (lf 1006739465) (lf 1006739465)) (node (lf 855784546461073558) (lf 131953610063926) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728711) (lf 1540191) (lf 1728711) (lf 1728711)) (node (lf 132506789224625) (lf 6567833613938326896676) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10478164980977407000588) (lf 14228676692) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115624206496) (lf 8855364989270316662824) (lf 106115624206496) (lf 106115624206496)) (node (lf 16980353229) (lf 8781713103371979554824) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543863466164312) (lf 12617859114) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 97318121808009) (lf 927853686511222860) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443753096) (lf 8855365006862502707272) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577847527) (lf 91268994875406) (lf 16577847527) (lf 16577847527)) (node (lf 3252619) (lf 1540152) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 13355786375) (lf 13355786375)) (node (lf 92487031301390908245950482) (lf 1117004865827602460) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085573325) (lf 1004399484933111844) (lf 123709085573325) (lf 123709085573325)) (node (lf 1957999) (lf 103365234393126) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 3473791) (lf 10134659219) (lf 10134659219)) (node (lf 11511056563710617616424) (lf 123158724870216) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 8120901705) (lf 16376389748) (lf 8120901705) (lf 8120901705)) (node (lf 66528306159701) (lf 1044938478649671716) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10773348927598900822020) (lf 17047249022) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111478853765) (lf 9298023803242437673012) (lf 117111478853765) (lf 117111478853765)) (node (lf 1013431976714764496) (lf 10738565132) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 8389615723) (lf 882802288551723056) (lf 8389615723) (lf 8389615723))) (node (node (lf 15906250923) (lf 1117015860944044099) (lf 15906250923) (lf 15906250923)) (node (lf 100344827939109294114947140) (lf 9372026976508780085344) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404873) (lf 103363622928398) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522833) (lf 12752224318) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1138699) (lf 3440993) (lf 1138699) (lf 1138699)) (node (lf 64325255864357) (lf 1135043453861691420) (lf 64325255864357) (lf 64325255864357)) (node (lf 679955) (lf 1004417077522071594) (lf 679955) (lf 679955)) (node (lf 140203773452495) (lf 11946688562) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295408787) (lf 113260637044764) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 138552290541646) (lf 1564735) (lf 1564735)) (node (lf 1007643) (lf 8559928836122088685576) (lf 1007643) (lf 1007643)) (node (lf 136905641205973) (lf 8560081975002093977638) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 819747502366670982) (lf 1080962877555081268) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893165191) (lf 8265096208204882935862) (lf 13893165191) (lf 13893165191)) (node (lf 1990891) (lf 8560081960708442816524) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675347548) (lf 8707800048277673082928) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15906349197) (lf 13690830876) (lf 15906349197) (lf 15906349197)) (node (lf 8707854109071898132676) (lf 1004380791624548364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579048063144) (lf 130851414065166) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326245) (lf 114361960628286) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 130857722298476) (lf 1597587)) (node (lf 4228210703) (lf 1135006070465789980) (lf 4228210703) (lf 4228210703)) (node (lf 131405532684431) (lf 1004392886386851854) (lf 131405532684431) (lf 131405532684431)) (node (lf 15772246187) (lf 8781442893991406600212) (lf 15772246187) (lf 15772246187))) (node (node (lf 13758472325) (lf 3375473) (lf 13758472325) (lf 13758472325)) (node (lf 1098981675319459988) (lf 116560312827956) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 729159) (lf 950367285460631602) (lf 729159) (lf 729159)) (node (lf 13577312605488510795824) (lf 15839002732) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118757994446996) (lf 12215148598) (lf 118757994446996) (lf 118757994446996)) (node (lf 1441187619047669808) (lf 7084369471799921393704) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510321693) (lf 801715504221143048) (lf 6510321693) (lf 6510321693)) (node (lf 16712130803) (lf 8781713119864653971494) (lf 16712130803) (lf 16712130803))) (node (node (lf 57728185999397) (lf 1144019869408149568) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035269) (lf 9371900858127027437632) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676901) (lf 801728704132038670) (lf 15906676901) (lf 15906676901)) (node (lf 115457101795695841518534718) (lf 9002866889763781591090) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000375941) (lf 3244363) (lf 10000375941) (lf 10000375941)) (node (lf 7583703081) (lf 1144019866924613660) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 14161182740) (lf 7583965263) (lf 7583965263)) (node (lf 15906726093) (lf 8707908119275567382548) (lf 15906726093) (lf 15906726093))) (node (node (lf 5435940873) (lf 3219847) (lf 5435940873) (lf 5435940873)) (node (lf 1107989974220062870) (lf 109964048269376) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023647) (lf 1071979319612260414) (lf 2023647) (lf 2023647)) (node (lf 1085498367919390896) (lf 96768029491236) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 303139) (lf 16107462768) (lf 303139) (lf 303139)) (node (lf 581699) (lf 8855446054063609479208) (lf 581699) (lf 581699)) (node (lf 1040479) (lf 6272532573176966791180) (lf 1040479) (lf 1040479)) (node (lf 13872496543862660726840) (lf 8781695107665167712298) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 792726454291169416) (lf 1080976073842098252) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13893214411) (lf 9150666034429723279432) (lf 13893214411) (lf 13893214411)) (node (lf 15503777959) (lf 8707628892800135020558) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 1071971067906097208) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3473749) (lf 11208417415) (lf 11208417415)) (node (lf 1089971177462849698) (lf 1008919572671741980) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 132506252353743) (lf 1044957720103157796) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826572574799) (lf 801737501433020464) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013723795) (lf 1335324) (lf 12013723795) (lf 12013723795)) (node (lf 4228276267) (lf 139651399532616) (lf 4228276267) (lf 4228276267)) (node (lf 1777877) (lf 6272523563778688778248) (lf 1777877) (lf 1777877)) (node (lf 66528306045013) (lf 104464611000356) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 99517145063557) (lf 918841537642201128) (lf 99517145063557) (lf 99517145063557)) (node (lf 7822338331541218279556) (lf 9150593965840568942644) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1013431976446263456) (lf 747674507715854348) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1007723) (lf 1071953475719856176) (lf 1007723) (lf 1007723))) (node (node (lf 12684976269) (lf 1144037463741677664) (lf 12684976269) (lf 12684976269)) (node (lf 114912724082885) (lf 9372063014101892137072) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608430249) (lf 1071960074937548814) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293461) (lf 1044949475376562256) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597722763) (lf 3539297) (lf 9597722763) (lf 9597722763)) (node (lf 11363716797751741530132) (lf 100066832859176) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1728659) (lf 950357389721616432) (lf 1728659) (lf 1728659)) (node (lf 1144046262788374734) (lf 1310776) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 954862087049461892) (lf 123158389325852) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592311) (lf 136353669906516) (lf 4362592311) (lf 4362592311)) (node (lf 1810635) (lf 792721504474628104) (lf 1810635) (lf 1810635)) (node (lf 139104664461493) (lf 801731996895559718) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1035927981061849222) (lf 1144021519816441908) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 9372080996614564446262) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 801717703244398604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139105067180221) (lf 8781695110963702595632) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1062952877965000844) (lf 16107044892) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8707854107422429315212) (lf 1004393985764278284) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052578913616040) (lf 103364831641620) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3326259) (lf 8560226106682844512324) (lf 3326259) (lf 3326259)))))))
set_option maxRecDepth 524288 in
private def p34375 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15328e1c53b0e2a1d6c18391c18f32453c2a651bf859614ec26a851f0a9a21ec43e8829237b0be419151bb849e04928dcc0fd092d46de26b91b58b8e1cfa2a4c4d3089a15228d9c5b50bf146c60408020989b19fc62651af894a0e3a8d6c52f08ca155a8d5c5e1235215fa8cfc53f0e36467a8d4c6350eca1e2287cd0f9119d469e269844f0a95469629a8496a347198435050d188f243428d0c2fd0a7e21cc43d88d110fa2054467882905ce1e6c1058324a33f0c2c3cc480d916a20328cec6292041466e391871f0afd450618091412291440e88188cea33320841905197846e39b28cac721232713ac3a551918ce610828c7c41b0cf946363b487670afd462e23e87670da1462623c8533092d461e23c8496a30b0d4c2495183812604d28c0c479092545fe43e887aa2fb036c12e517b825204ca8bcc5310f1945de11b8324a233178488c50b98b5e164c85c5175846e0c7a8b9c4f9081621a4462884ea2e302646c2516f814603328b6cf9b1dba09a47db516b8b2a1d3a8b4c24f1f35459e37586f90afd459611c8326a2bf1c842a286e70de21d848af511f88ea447a8b1c875118a230c8b0c7590ee5457e3d4915d8cd619bc2bf515b89d6047a8acc4eb222d44f629f913ca28b15048a25157a0564556191915390f621f4414515189ce17b43a7485ba246216a8a7c873229b2344467514b8a6e191c3c751498a7e1c6c1808798a28f03bc895514589ba14b42ad51438f32450646788d110420c8a89fc6610f3544f628e90fb224e230c25088c510ea153289dc3051f4144e638d8301224d44862a09120a26f08e4192513586de0ed2899d05d0ee544c646288c2a25f231c42e8488a25b0e4441cc85b118a20e242ec8b510b944ae292912988ea133424490672055449e29f875521f61e64892c8c322472314469512189c6442288fc48910ba22d43f28132a23b16bc3d4511b8ee6153482ed05d1185446639085450baa15fc3b4866b0f51445e084811ea22b11e437b906d0afd444e3698772a2231b9c378857ea21f1c943a5510da0be04ca885c8c50fc54426298855aa20f131c3a5510590f621f445c510391a22082880c1090e5a0aea87fc2cb1cf543f62a287210f5543ee3aa8772a1f323443f0508b8a82422a87bc72121eb1bec879c4dd0e95055601a8154a1e314cc1a98494a1df0f1c82645bd8b7e16f426450ed8c3619ea837c1490b7e41ba875c5770af6038413150e98af615bc02a817aa1cf164c2fb50e58b2e41cc2fd50b78b6a42da871c08d0a2943862d781c2a1bf139c26450d5829a435286ec5a10e0d436e2da81b32145436602c84c8a0f712c4259907aa1af16bc33d50d581b60a3444150d38fba22743f950d18a5a125a867c4e70be61d3241ac871106943363fc87eca197182431850c98b6215fa860c68721810dce1b98020a18f01ec04d50c5829a15bc2bb817f00220992861c14d001e005c0bf857104c94306301862ca17f136c26450bd8b2a17e285dc047092203fa85cc6a50bf141be030817c8ea3011c83747498e9212cc3a8488b915a222a85bc05b02fd42d6186867aa16715dc33d47b38f66000a858c61d0a2942be456889486cb0d0c1fa8364a15b0cf42c7848306a10f8e1f883e30a291e4e28783fc8f171e2c2808792a157017426450a986860d92853c061099142962d785f8a147016c0bd50a182ee05e4007856f039d226600880fe8f7f1efc44c47f9917a1fe284fc147009216940b2509d912218ba443c5650f7e221a84dc34500ba107c2dc837aa13315fc01081750afe00843979097821a0afa3efc343009216941b047bb868601242d28362880303cc3dd87de87f7100427f83faa12b026c849c8970f9321c43e450918f8e423e4568832a11b22543f8c8ad0fe1220e36582628f6f1edc4418564a11714b426c8558a11316bc81d50878b2e17d2059c59d0f1102c6058800f01652ede365828b0e152ec68438bb1176a10cc5db4bb1889610fc5d8508788a2111421c8bc29a7334e41c19006a10b023c28a50838d9616543824d399a4a1cd469c5081811218540e7507f8b76183c341507d864e22cc45a8824a0f715042aa87a90a1e108283cc8b7107b229c41e45ff95322a942e38aa28bfb17fc2b385fca0ef150423c84d9099141d62a084e30ab5413e2a1904ea0e70e8c1ca84c8a0e3186c33e4c0b9816303426443b7a0da19e21d8c3b709620ec2837c343092216841b2506d8c32185c28a506b89d20482834c4e90245419e43a9065918a216a831c85d116a1f92830c51f0262152c82fc7e320bb231443a505b87760f6282cc1470292070a42ac54509921e8c28a47c18f82215282bc13b13e54156270854108b6413427f8556a0a703f409050518a860dbc1df84550845413e1b78426a09b0dbc2a0845b0845412e2968531160141262a084610a5e155a823c3bf07ed411636782628d03186c0e7467f8d0215bc33f50438e5a0c52820c4eb024540fe397857e824b04a4172411b824a12d408d503d8c1218b281dc5950be918ee31d864d0afd40e6120844b0132032a81bc63d0c9e15fa81ac2c305f240ce12782aca063130c259902f80e60eca816c24f04fd25ae38086fd12da25ac2bf4fe78d1a1a247f3502b8a76133428c854ca053146c22483d8810302040428514a04f036c1305025827e0552811c03f0141) (ReplayFast.packedGroup 6 0x211645a88b2900b22d440247d9918a1f6241fc8c51089200e4628802903f234441f481591a220523dec81f0f7921ae40f888e906f207c41b47c590e21f12409c89d10251f7644e87dc8acb22f42b24869917a226a2b2c8810ac9219e442856489f321bc27c486590d613e2420c86d09f120fe43384f88fb321a427c44ab90ca12aa1dec83f07791ef642083bc81ab1f6406a40038f7a000a3dac7b5000505be2d68141828205ba2a4c53b0a91152e29d854aa5a3005c131518589b614cc8c2479d8a7e1e721aac53506a944762a2911ca4c713ac931517d829a45f2884c545221142b601990aca16f052485b50a38292428a840c14b21012ede2d18bb6910705344415045829a4112340c14b0d0105960a3816486bb0d0c1ae436386860d8a368c47d0da1038e23f80e282fb05240be417f829205fa2aec5410ab9156e2a0855a8ab315042ac45578a82155a0bdc14902f505e60a4817882ef05240bb449b88f2126a24ac4790929126623c849887930d1c1e4435f86860d7a1b0c34306c1108e2a184228abf15042af437b868a0dea0e7c14b039d10962a184248843150c21044278a86109a214c54308511ec62a287b08f5315143d447ad8a8a1eb2131c14d04c509960a6826484c30534130425d829a097212fc14d04bd409e0a69026a59f042482047ab8a8a1eaa3d7c5450f5d4ad627092b4a59b1d8487e52cb861a47d286dc14921b541262709048a593041408e51ab8e961d2477d871f23554b1e1b884c8a58b0efc1fe52c38bda1d1a1aac4790dfa0d5288ec72b22394b062a1836f09914afe369874ca57b0c2c8e052bb84f209ec76552b98736132295bc3b901260ff2897c6e5225d4ad62a0852f08c21562959c54109ce119c2af52b190ea230e46288c30fc714ac8b0454d8a5614ec3f1854ca55f08fc35050af8c5e20ce85788328fc721d446287e3255b14ac8bd529f8dca4a7a955c8cb109321f4424512f88ea14ac89752a990c2232a8d6c54123594a9e241806707214a962cc85f8a25f1dcc077912ea54705a478a52a18e421d2c3a786eb22314a7e2959248a53b14ec2a6529b8db64a5a94cc2cd0e2a1cea94bc75922354a5618491c0a5270efc297845707ed4a4646288c30ee54a3e4588736a51b03f48f948a58a8a209441388b5114e22cc452873f0d421c4432b87a8a51710d4927487b90f621f4414928985f60c92943c0e5230d4a16072811ea507440c19051a1899a4682940c7650ec615fa93fc825107722d441d527da4c60c3a93cc64124f149ee43f917b0fd720b43f552798c6a15fa93bc53123a149d637786ff22b947b629f875b23d9233e468853f119e1e62939c541221148a61649228a34304a428f853b0eb646842a65271a20a1cfa937c8d1119e467a936c87324d7234446792698eb64992933c7250dea1d2a932c309227f14fc89f519f8eb6467a891c71b24c2483440bd123102d498e392874ea4c31d6c18391baa4bf1bd43a447d180ce1f4292ec2cd0e2a1cfa92dc875118a1f8c09a51b989be46e292cc6ff0f1148363ad853f2419121e23a8486a4af026409a521189aa147c389875b0a7e484292ac13324a7442c41152518c1e474a3e8d22f019a20ec45a87d0a49f0da41c747cd909a1f32905c5292415469626e91a4a23f149488f524d828e0a62925c74f0b661322924c0ef223d491e390874aa48b03bc099524384e604ca3dcc00310e21ee28dcc7012371125e23c8535092d49060d48d0aa47f11d40728488a47b024c098519186de464291dd10b0f9d218643e88608faf20b43eb484d91a2213291cc53f0e2648e290dc30b243548e633086a10f3a48de8a6889ea3171d1c8c59118a46b13dc2778132a34b11e48d242af89461284157521d85aa4872919c47509a203bc37085250911461623c9184a463026421980caa1e311e4878522f8b9a135c033836908720e3a916c87f245720ac194522984620bfc18f521d8a76471443d887d10524872913c6a1244b229c4525107896a441a911c5370c8e1e2277dc7230baa1d1a6d7ceed1b5e088c77d44938a6e1e221aac355092548863c592210e95469637991a4a37311e429a91b8a443190431a919aa43f14dc3c747fb905a1fea90ec2310651486616a9218a43705a4157521984620c9a90bc4792371485639d82b98572230a909d1311045450e29f9142a423153443988d1119e4832907c6dd223548361848798a41702640985209877e1452903c2fb10f621f44149136a40b03dc01052038dda15fa900c0f90041470629d851d0eaa47028ffc7e1026947f607785250dc2447a15cc8c511610ade15b84c7057147ee3f4887d119547e63ac91f78dba1dca8d7d1af0e6d47d639691caa3e7042426f811ea39715148e551f181ca04ca8f7c4750db612228f6c71305fa450a8f4c54123d147ae20d80b0a3d313942ad51e78a7e1c4c17e875b04821e648f2d1030649478e29d91c510ea23143f1851f01ca45ea8f0c4df2311477e36d9160a3bb419445851db8e26449a88dc53b09aa147488d51d989d2047a156c2ad10170b9440591d7918a205a8eac47506961212404c8d11011474e393872b0afd125e26f8496a3a3150423384e10aad20ae416882aa39f235c429c8a710a540a681491cd89ea04d28e5c7610f55472638091c78a6a1e32819c715058e40ca8e2c4d50a3e)) (q (ReplayFast.packedGroup 6 0x1c4c51652158a5e4852a29c6290eb21dd2a28c34b0db6401a1eec52106960f72a27c6dd252d513628e8d9ca897210446554498fe21f1aa23c84d08192dfe38a871316fd367636e8d9ca88b192410154438ae21c2aa20c5c7247150fe32481faa87b13bc94e514f8f3a453c2a5543b8a421222a1cc3a707321322a1bc5b30b6213229fec59527f950d67f994339f3609c476e48cf919e152aa18c545063150be1a58486a85b1cec882854aa8570d2c9e3542988be1572a13c24304054856232855c9b3b48548fc4d3b825214ac09a4ced9a7633b40618d9ca84b0dbc22e83b4a847114c2a7542180e60424834541fa7ea0eb2a0ec6ff0f15506e0948134a08f191c82354198e4a4542467c8cf10e5505e3f4881aa82b14dc32383f6a827149493d902aa8231224403c863100e09faa07c449013222caa06c6db0e75502e4399409a29a4832a03c4e70bda0eb2a02c5b502fd500e271910ea5cf1b4c97354018eb21b4c94853ffa4da40aa8d1c23b2345197604480208cb3197432c87b707794ff62c9878aa7f71d5489753f989fe155a9fbc45908494fd601e90a8a7e70d1c28a53f180ce03329f7c0a9081d4fb628c854aa7d717a43a452bd8e364af29f4c6e522c14f9e1df83fea4cb1d5493253e58e4a491c186874f0f561ebc37c93e38b5e46329f0c7ab0f5e491c3a787690ece4f7e2d785950afd4f76389920c8bd7177c2f5857ea7b7166c38553d98b364f5e307857e90cf219c41a834ca7ab17cc3a753d3861a46343d553d183323d829e7c8370fed4f3633b86750afd4f2e8c391810f1203ec9e4c59d06c14c0e1bd84c887bb121498183dca78f148482d9303090947768ee8736a78b014c05753c38ae21c1a9e0c5a106b92076172881d11994efe09e811aa77b45fc94e53bb8d921c1a9dcc10700e94ede3eb88cca76b14d43799392a7670b1c39d51cda39a0f62889d1130e914ec60848122a75f0dbc21053ad8c764eae9408788a75301ac083811ca5ef442c89892f6a74f14cc8c484950da60d2496b53a589e60f6a9d1c84510764b5a9d0d17f0a9d4e7e035810726d54e7633987a8a7370eec40f539980860d7a9cbc4eb27124e56263811ea72713ac8d5539180864e3e2d08362a71b460c1ff538b86d24b4a9c4c4eb270f17bc3a7510da21a152a983d30709114e1602d817ea7070ee4054840aa7034d143c8537fa6d6131c3a7504788b2411a84ec565213946be03385cd235d4df6390874ea6f71d849bcc7210f514dde08f937581ca4ab29b9c4b1098a04829b8c71b25f1000e3de8002a6df17a42bf536d877e10a29b5c4eb02414da62d290a8a6cf01cc8355365852e420c14f5363898e048a9b0c85310f14d7e38f825ea6bb170439b535b86de11ba9acc5c10d45430626c90c0a6af1384233855ea6ab0d243699180a6a714bc83a53518da61f8a9a7c5af0cf944b61a58521225a121a3b7d2a90edd4c9e99388d6a69b117498b534b8bde1d229a4c83b071d4d1e1a480e509294d1628783fea6870f6c9a0c8470fcd4cee389933aa67f4a0428a523f8da648fa99ec4a90e754cee32f8796a6730fdc0218362a66f14c42ab533587820fda999c72904b61b42998c4f30f2d4cbe3699186a65b15fc995c3c50cda1082461c8c311a54ca630185830ba618bc4368888a64f214c20653258eaa4c8e3898796a64315c43824839872220e424242598216096298fc75b263b1c4c3cc531b8cce1e7298cc34907f54a1e3699286a62f0dbc21153158e264702989c36908154c4601e835e918b0434462530f89c6155a986c7550edd419e8338484a6171dfc28a5309a29e4a72983d06510ea4a72982d1cf08114c0e423885ea603202481952ff881e473c3cd52fd90ea152a454c7c111514bee38992f98eaa1e6297bd2350ee54bd6314869ea5e717043a6425984b2038a978c5a106c11c3e1df84208e131c3c2b58708a5df138c2af52ed8b0e4092975c5bb02fd4ba63f89024a5cf188c3c552e58ec21eb23dcc7b910cd4b8e330879ca5c31cb43d552df89c2155a96ec59706c1425e0b89096a5af4b5c39b52db8a5a13642ab52d9a20a154296bc4a5070d4b563b087a8a5a70eec204524989861d321ebc3d709e61dd290dc4c30e9d47160238360a3871984185879ca34f14bc2ab51918b2e0d72894c7250e991f0e3d987c2a22b0dbc1d650c18a5a156a850c0e52311418601c803d0929414e086805780ae13221acc359230125ae072849891a31b4c311876e918b042c01048bf8dd2445245ec4eb25411f4621c87d0916b149492448b38a764182456c6ed12d5229e38d921a913b1464894489b89aa470a449c2c32059223e22e9190910b14ec8d341558b220552440c52b21f521f629d91c490e3052c850486f8b064302416c4df20a5154629d855084af051412b434d867a0d321a7c33d069d0d4619e835082a704fc0a94157827e055a205c53d0815122623a8488890b11d4242448b88ea122a2a7c53b0a9d1e6629f87988f3714fc3cd47978a7e1e5a3cfc53f0f3d104629e8410881f14f420744098a7a1022206c53d0819054609f8150903b20b440e4807905a201a420c87d10811f5643e87d48fd321f43f447b5915a1ed23edc8ad0fb51ece45f87b2906322fc41847ef917e1fba436c8bf1125211e45388468fa7229c3e944ab916a12aa06ac8b501a9) (ReplayFast.packedGroup 6 0x2d2155c2ab194a320c0cd8c5898bf13ac3a744a984ea3b6a155c2ab191e067c62b42ab832e069462f42a9855612a415454d5804e4092a67c06100b6108aa61c58d294252ce846862ea90b16ac2c394852941463e30785bb0d4e463aa50c02d20493e3e1d087de8ac315842b1862e9d9b198c21d840c937326ec4dc80209d8b139409d811e977f13542698bbe9c5b131c3d487ab0b760ad40bf42618d960982705ce0b1c5a3b341378f8e9d6f00dca594e2584ea09ac75b4e0b9c16389413a8ec49c1709a41358e0aa8b7183c32a4e019c02395413a8e7e9c7b38f477182751f814f6e26e85350de646029c2c67106ea108299fc537267d49461d28597007a0d8a735c4eb01fa4624735849887bb133c1ee4f9d8b26166c3a34f0389a65282780c4d30aa11cf638a85cd0e793a7626b85c727453a6628f9155253939ae39281090e9a04844d6c03d0b2e0e941b0495b9d3a39ac34a8e9891e3240c2e388f0854f472c39382f112b626b400f82a7259609947cd4ec3a44a21e2753c5350a6e42a24adc2f123961cac3b087ad259a256c75394cd0d5a0cca758c37d0be9256e4ad8ea78296051c005801905e2090c0fd81f90ca602824adc2f1054e052c0a681470292256c7808eb11d860864753495ba596256c182814d054e3e82780cf03029205340c48f009e07052c0a681491e05291e2ce85a10f15282e52385c914153ce650985c714153ca600480a0935b0bc48e5872b0e4e26b481b8f389e073ca478182191f393ce63c586ff05e20a9c96594971f353cce211867c9e5b0a7c6c4c0db04c926b615382f123961c9c3b087ad259a4b2c8e9860f0c361e3c3c585350a6e26b47cd8265002e00246c449ad976e3e6a4bdc0ff0241257604380aa915b27642e389ac854f0bc43b088ad0f1e0a9c0eb8332854f4b2c8e587270e560bc43b088ad0f1e3b0479692cd0c92439c9268f331dde1e3c4bd8f39054e3acc0c4895b12ba40da799c2f105be3f5a796c14902fa005481b4ec184860cca456c8ad049a0bc48e5872b0e4e130c25987610f5a4b3429a85310a6e3b04799815902c2058c8548f2d22ba4f34a66846f075a2ec47f24f2d915a3ccc0ac82f123961cac96692cb002a05f4199824703a253344bd8f2d1e1a3eb415192509e5b0b7c7778f2d054e49460c9895ca49b07a41994f33915a09341788f330f020a62799c2f1049a22b48e587610f5a1e2c37f8f33270a186c100803f052d3cce17887610f5a3ccc8b8c1fb0406186ca2d4f91938e3e444d7844713493e462268441137d271e4e989ad086e271a799c8ad05e21e2c37f824d1d821d843d691cb0486091c79982010c361a0400d91d29e674b2c8e5872b02f24b3417894cd115a1e2c37f85370a6a42a42988727098612cc3b087ad03aa028400d807f279a11bc1d68bb108de3cec78b821b1bd93b0629b80190016051c0a5924d0f0236260508200930f0b7c79b497b9f9e0b7c799496f8fae21fa456c2f10666090c12392cd23960bc496588ad0a62145c388896f049e14dc2988535155e2ad44f894cf156525be54a8ec115462a844738a7c92b3026406748e7859a3e42456c2f10ec21e3c45681d705e20cca456c2f123961d843d6878f0c1e12cc96693db0166530c25c8545115a494400d8347025a1452456d1cb0ec21eb4178878f0c1e12cc96693db01664e143c6872b259600640a38987115a25ec47386490ca625dc050896f03f2026412190e712b217241828d88930f006417891cb0ec21eb43c7860f09664b349ed80b3270a4b2c32980a1049e261c8b888eaa9a7115c2ab54d1827649caa67c0ef116553369fe85f6a4a30bc48e584b30ec21eb496693db0f1e02cc92854cb807e0482059c5350dfa02cc8c048b5825222d297ed10b25f9532616f8e5ca98f09a472a527180d600827c8c4d50b9249c494e4ec79cf609a47284ec1954a093c55c4e2796be093c5bd4e23802e03fa702ce231c4e3b1c13c8e049c4f09dc13a8e269c473e44711827b1d813e9e7c98fab0e6a3e9aa62c4d123f9530e00e801f23a5530601f80fea70b002c00691d2827316ec9c2412f825e13c409c54bf89aa4a72a5ed26f253952ee29a86410dfa1e22a5cc51b0a9552de28d84470a9552d602194b380fe0282814c875107e442c28f9028a963020c05054af8d86106c35d54ad860a3f5aa55caa50e2a2a52a54c04500921252a53c5730af219f2937d26f10e5529623192d98c8e1b0a8dac4d5089a4b648da54a3a44a1a7aa50c51d0a95527e2798408a93b1b2ca4dc59b0e0d526681b878ea92f097c36786cd0f55525638385a10929524e94093baa92300140504dc581523712a47c3c7004143c626d90f0a91b00fc0218494a60b199c1b483bb260a1e7aa45d1d30f5d522603f80aea90f3dec0618d8ea90b174ca41c86b0fed52063ad88cea8ff143c1fb547d81121a02a3dc4b5098a0ecaa3cc6e11d4551de2bb870aa8eb08ec7b754738e364702983c519260d51c69e7834ca8df097c36786cb0f1951b629b946b8ca61e3a459c4cd0a4a112404c854b116621d427a883f20ca0f6c9738488a8d3194c1ff5467a46603bc1278806a8cb106c2375463806e0282a30c3bb0819517e0fd945d8406516e04181ce9137147c44d54598c921e3a92bc52924ad4f6e8e587610e4e1e349ed878ea8af02649e354558e2a))) (q (q (ReplayFast.packedGroup 6 0x1c6c8e1447784f212a206ac47701a90ef61a083bc8f7b0d043de545b8a8a516a177c2ef28290b8e2d082e2a9e71d548a454d38a5e534a716c05f1c5953c62719246911f15144474155827e0552629c4d918a5534627294d0a9df14c4987435589b60d52a76c75b05fa4c72141c24d05d207240ff828303f93b160848ec4a9031344a4054eb8cbe527c3cd548f884e10941bb948ea9d31524226887929cb489435154e382764302a6fc72b0e4e46348ae87aca17f11e485f482d821201cc41654d9853e0a5c3658704a9034a7c27b912ea8b711ec1a284eb0e421322a0ac6f50f15501e0bd82bca7c313642969180a78b1b6c80e536f85da0ce297ac52f0ab5496e3908c5ea22b0d0c2be856d09be12548c080fd0e0d41fe3b585148edf1b6c3b7502f80e632fa804d0091eea1a2c8054e2f8e265202706ce051c5e09a47064ed98cf610a2666c5130f1d22b645689d2997f0d0c1a284e9076532f62748343068a17c48174cbb8a8a11ec1a28caf8e5a31ba4dbc459195d269e4db842f0882269a4dbc9b7086a2692657c343068e5052651c64905e61e2a645c343068a501a643c51924b64fb263cc4eb24cd31d626e849498e713ac23d83450e4a31be08484c898db0c348804c6b82b2090c0e34c698dea4652633c1e90f1531967cc8fb304d23b6262ec15905311846a2d86550c221ea23b7c5230ede122262cc44b25e9315e22e911498a714b424a42e389220d8a170c2e309ee0b82628c5dd26dd31362d786170afd1de6271872127c11dc63b884ef0ef1312e272910886cb010c2ce836496672cc459586db1665033e03280ce98930cbc18a4b398636151418a8b389887150426084af027a047a5f1c31b17c530c62da817897cb06d45f24c298f8a1fd260dc3ab00e92fce2da817c97e32b141a58abe97cb16d402a817c83bf077c0c084bf0a8a130465c82ed062a309c6518be503ca2fcc62e8bf1057d2f9625f84c117ca306c14182ba97e3067c0ce8cbb18022fc25f9c181194631740c2819f033a2fca613c54517fd308e2dd817884b303d412c4c2180b605da60fc6030c5d306e0c08c8b1946062c0d181a517e72fcc6364beb807201d25f4c5b503c12f961558be517d6320c0c2819d17d12f96155818118ae31640c581a318a230045f24beb8302060c0cb819918d230045f54be983020aac6338c0117d1304e02a817a97e705e40bb85b500aa2fca606c05502ed300602a8bf58b6a05ea5a3c50709f65162106c5430a8a083259bc5430a8a2d1c3338b36841b198c1064bed86122a4a5f1c2071891077e0ef8cb896730bec660420d8cc22ce20f0c17b002a15fa0efd4e303be0bb41068c1f03c2074c6298545062a087c62e41e183c20836176815905220a3c5f1820d13d92f8e2a08a8a842b0c5415d420d89f612bc8c38a810a8a2a4c8d08a8883c3077c1768c1f18ae1514109831518b9077ea7181e103be0bb42a0813d016e30720f0c1df029e0bb404981e10c462fb4600820d03fa30345f18c9117e208543408bf497c715140448be3062a084c5f84c0d83be024c0a781e10c460bb45f68c0103fa083460680890a8202e409e8c1c981b150c2a080b9027a4f1460e4c0b8ad2073a106c1df05da07845f6820d1803074c1038c4297db188c0a780930a8a07240fe831517da2ffe17d8bf786122b3a5f6cbf129c630ac10d822318da32fc5f0c1b1150f0154115c5bb02f5078617681e11896081e2a0813c83c30784176854103da081a106c541040f04f462341e183be053c1768093045e081c0f081fd045633342a28315190e32f41068c6e8457151410a822a83c315140f08a8718f2085418a8c74950f150c2a2831520fe31d41068c64840f077c54382070126053c11781c903fa082c2a18545197e081483f8c6c950f0bb4648422b862a32f20efc22b05da12f425f8545098212bc0ef8be103be08ac5438c0503a6300410f94e317ed077e543822b05da150c0f581df18e63244645821f0432309c61a8c66950f08ac1768a8717da150c2a2831517fe081c109820d18992ffe2a18c75041208146158c3518d92fb625e84bf0a8a13042578c01040e2f8618a8c0a950f077c5438c1b18252a1e2a28c87062a2ffc1068c0c845708ac5438543017a537a0a0c05102812a1ea72822b045e2a1c5f081fb29c6150c2a28bed20fe30a46118205184130a610494d897db31e41048c3097c353941158bed03c6304c5f085430a8a41fc5ff820f17ee02249e24beda9ca08ac1178a870406020c2a18caf17da321c635820f278a30a2a73c5430a8a19faa72c22b042e30a4a71c543016153863478c8f8b56174a626cc65184630d602d94889837084410b8bff191e2fda115cc970456075460d422b992e08ac66085430a8a3244123832f0162313463e8223186932462a2831484572a1ca70822b03ae0754184854515260beca138ace8457538460280830d0232441138c67191e08ac61354e198fa087c2a194df816230d2a6dc68528b518fe31f857e990f150c2a2861b29b52a1e54381db18352a1e60d81e7150e07c464354dd8e9e1d2c2ea91669cd71bec73553ed899a4fb2543cc7d02b21514549875b0a822a2c2a18a87087a27b428f854f10e6081c105914d0f35536e2dd8682a9b3083c63254d78d0a19fa76dc5bb214532960168150991f150c04480b580b6) (ReplayFast.packedGroup 6 0x50f6457943d117153f6a7e8872ac430424189561f892a4bc48c3561da77a20a2b0dcd091caa061c72c435789d203ec1ab5619a3e2461aa1ed14d22fe50f2b0bc14d02920b02b0ac823221648d2b09cec30d4158463808b62ac1f1b4c5b1560d863a398ab05d3cd0f61582617b91f4a4471d8491156078eb2148c9484b9dab8622c48988b9cac0b0da42168388ac0716742cd9180ac03019492754c9a99239da8dac7152369575e16995d6abff4bec42d8fc8a1b3017486c55fd919645fc2a455fb82ce0af2a06c4d1281957e636d92d6abef134415cc5230db6562c15c9160abeb0c949298134abe70c5c73d4a6b94d6292c1a58a58a87b50f498e55f184160b9aaf7c07101f2046aaf6c6d30b821ce2af5d2b514b157a618a8e908803034c20055e7850e0852af2d1610ffb0904a8b440188021ff2af1c52323bd22a633188a8abc31f8c04988cb0fd234ea02dc05b0155577ea4680a086af0d5c830948d2952012aaeed4290ce6117c27f85010842130c3d455db8c5214ac04c844b026a4a0e3f387eb108e2334941538b885a4e2a9a0c3bb26820f62aecc4d52b9d3f262918fc8abaf173439c55d58a464582ae9c7592a2e1dcaa29c52f08ae514c387455988ae1562ae8c0e5223d573e28e929ca85b1354a1648a98d4222a420755c78a2a41b41e4522ba45622ea99ec4a326792f3eae38241179d573620b84c8a1bb125486e918687af149c1eb55cba3f604d2ac1c3492b0557267368d09033239528b9c4a322e5571e2e384d7108a0e1c25291b68f831f0441455c5863651e617a8e86a5af110c96b4a1fa8f2287a9a1c0992686495aae1c2d32b4957061a595c0a5af14841a585c725ad43461dd90d0ab8313442908484ab7f35f468e80b71ba14b1e39792c6ab7b418409050bf8a8a042439690bf072e41aaaddc59d06b94b5e26b92d6ab73042409055b78ec256d618787aaab6704249b355b186263e8471c826f1dbd56be37f86ef0afd55aeab59000ab5b117c96d55ab85a247b2ad4c5c10da61cdaad3c4e108b6155aacdc7df2b360d8296bc48510be419441e88b125ad56962e48738a0fb41f439d55a38c3e0f22ad0c2410651567e219905aa2e7211499e50d18866102a619c369186645ca5e7c82506512d8e26c90d096bb2f3c5ae8b62ab3b13841b7845b075d0dce1a28372ab3716740fd551d889608eca8e558381ca314aa0fc4d9291a55829aad2812b0522962e388a48e83116c1b784e1283e4e921c3c84510761d049aa8386ab33217424254298ce6117ca14907b0aad565e9e687a8ab2b45743d455938cc637daac8c72d0f51563e1dc80a32099563636993e0ab171c54165873a8beb164c2fa55898db61dcaac3c6fd230d10464268410ab0b1d84a2c55838f1e1e343769036ab030104aa153c38ace4f0a40ec81d22c12f3e5ae86e1179d55fe0bf83750b7610a2abec56d0ae617da83fc57d0af20d1c83f557b8ada15cc2fa5579a86e17d276cc573068a15e41a38ed8aaef304c091557580fe55c2ab9c109057d55c602980aaaadf090c19c536980924da2ab6c6a70f5155ae523835ca99b4474a6642eb8ad215bc2fb4145808a05920a1c143028a0baaab4c159053d3cb67968298aacf01fc055556581b6098aaa9c5c72aa5558e0bb817900be16f2ab0c4d921a24bc4629555f874241841b0555d915e45342544fbf8d163efaaadc08f039d08361068cd2aab3051c0a581f8aaab071c2f59554aaaf12cc25a82bcaaab071c0df85b52075554e11d9238a9cb539446452dd82b2509a8f7c39f25b93f2626891ee9f7b3d747e486911f79167e2cf8164aa93091c19c5537896a12cc15e950b2a6d526eaa4949aaaa30c34970554f8ad215dc382410b856e0afc08582629f873d747e1868f1f9154960e09525038d5506aa49540aa9b1cb43d7554b8d9654a2aa4c56b0aee19525dcc4d109ae2ee2a23c3bb0152511aaa3c42f2971551631181feaa87168c0b255418b361c12a9fc377085154f63b0878eaa7707ec3b2945caa73150c1b790beaa6f05c40105535848e0ccaa99c30d066554c618488ceaa5f17043888736aa5b18e42bf535b87664d6c1d853b38e2a4ecaa95c34b2001419e02a8074888311041a590670a9554a62d1870696bb1b6c36e8b5caa4f166ca2f552580aa05faa3bc56928ed548e0a38296aa4308e417d866306421a84a8fd225104d484e19092130ee15476331951911521a7aa8dc44b0cc654644548c58aa33198ca305517a4260c92a8ac005000e02aa9d2c4e108b644d2941c77509de4e925cec6dd16af18a43b845e585fa4a0ca7645d98bb217948c64b5196ae1b7436d8b5096af2d5c3708b9c9e7305640df4a0b9416173479c55138a8a11e429a876101014b2626f80f72591544608280e2aa1f12b425d811ea72b12cc9ca550d820e018aa85c14d02920af2a84cf651eda120c70b5507876a0ebca82c5972151540e029803700e923e647c88fb0041540647688eb00411ce639c84a10e8153fe22185c7166d53f68a694ec8edf13443b754fb853e0a5c3658264a9f3247c4908020a9ef25344a78020a9eb0bf438985210db6449a516c2fd05f228b2a29c4b10ab150be290942ea3870be417e8abc83c305240f04be982922fa239ec2cd0e79239e38a88e6a25b149ca294b37899e44b2106c20d166d3b061768ec08953)) (q (ReplayFast.packedGroup 6 0x50e42ca9437057a06d42fc576385e254d2bb0c50123d15d7e392975eadb30cd4b6c8338aebf4d448c9575d8eb20492badcfb906563d82bacc2c306455d5e3249414a62b135498a561dac3a0c929dec4a127795d563698880aea71f8c072824d0da60a72ab6d56d29dd5d461799584ae9f0b2c8de574d84725102ba5c1ff051e07f2ba4c71b060258aaba3d2692e8b236cba1c82b2e715d06030817aaadb1d84390956d22be1e22b9fc4e326f95cf688c876726f15cee0ac81c903f9513638a944cae7308e4944573785ea3eda40ec75910395cd63ac824f103943a69679159021213ac3908761248e4de493186e70de243542d7857f057a06d4874530989aa4c24a7657338f1a1d243a585b125015cc6083806d20d15cbe25d84ad0241190e321857eae5b4184b0f572b8a5a4184ab057298b261d22b93c09d013e0082433c33d10cd5836740960d1cf15c9639087aeae4716d48515721879e0e041a6571f873e0d72b8ec4e50abd5c6e35b94390bf90b7e74082df1cb541be08484e9258d05f6837817d00be1322b87c3a52e1d5c66007800700e95c5e3458c1eae2b1a2460f5713806200d471d40f381a603ca362c6c504ad5c46a5a8eb7075d5c3e2cb85fa86e713a41b9802100da0ebab86c053291147a609d91e8a68314a45b193e101ca0d249a0812ea773047c9dc811aa99353247484e299c5209d41378f929c5338c41348e28ae17034c078570984de39dab83cedd1c6e09bc7cd57059a5a0e0c7ee5703851a409ab80c68f0d2a407ab7fc0d902595bf61ea94c294a3146428d851f14a15bee5488a8d0c522a12b7cc2f10f155bde0a38149037d5bd60fd87910eca073a5cec6dd173925beb64896f0195441626a85c70a92441439b56f3919645fc9f656f1a8b625f2b77c03b2ddb16640b2530b88fe11e407f47878f0e4c2ab75cf830e6a3e2ab74d6e91f061a347bd56e98d221a3c80656e78d96097a97ec52701324bf469d52038a6a52ec9018788828b0a540a256e58112073ab71c43d2ab55b8691980ef10c61fac09756df888a34c290bc4df242d5b7612782c51dfd5b6e1628169049e3bfab6cd6b3063153f6a7e96d789aa1542998c84d229a4cc2b07c52b221644c4956916101ca583aa4ac4df0a6652548c452b1a56240aab6ac16904595a1e391871f0afe4444b4356d38ce64deab68cf7b1f82065c77156cf884210941bb80aa8e0f1c3463a8706ad9b066ca504ecf9d723b3c0c78ea89c0f381c1398ed0ad9716f498151798ec245e2a0ac2f328295b2628d84490a9d4e6e29e851b27355b1e8f294ecad8b0eec21980a9081a1f363e69230ad8714d43b087889c9339247e682751dd55b0623c847d0e195afe18192e2ad7b01cc9d256bb85fe4592b5cc72d0f614cc6207840d094a4cc230ec72d039e18743d456b78046160c1ea96b587060d3212ec25d04be00442b8817e89535a2c25456b389d6042496791590e4a498c88790d5037a300415e56b18e424e22916c241245a508ab57c4a1224d513626a944cad5b01540d8817a93032604b55c1090e4a542ab54c2c3063d5a9e18792cca447457c91156578bce176c8c6555b8a3a153aa8cc013003202aa1acc6f709ba0d62218c4312a311cf626b873ca85f1334b2b4bb989aa2ee2862c4cf285d187e30f955aa1870ac486190c5039d4e9e26b93a6a35f135c8d753cb8a6a4f2a982c42d26094e8e26b93a29073133c41c53d38e5a4f4a310c3c10c41458e28e91632b9d5a8e26e96a2ad4b1b2c38656a38de6443a90dc4b124355a860d9824a9e03113c7805291a522208ab4fc5a30e195a763aa969b85864502b4cc1ff0b3e07e2b4bc7230e9d5a568bf80bb0a9d5a4e439854ead2331440e356418bb61d3ab17c34706860ffa6e4c7550ee935166a280c31b910c9e1648326a9d71e7425294eaaa7f0efca9f4b85ac8258bc5c25641889a5902b47c51d0a322f42b46c4dd23115a2e9d088d8ad13005400d83450156108ab43c5e10e915a1607295b2ad070c3cb18547b80e651eab40d1530aa150f626a943c8baf178c2eb547b89d251ec090567f816e34bab3ec51d23f1175e2eb857eacf7192c1fe83fb0782556c10081ff048a427a9f9c47b27e559e632583fcaca3114cb2888d8acef04540e2567585aa5692b39c4530aa1033e04980ceace30f042dc867cacdf0ffc1fd83bf08e159b60848214acd715b42be870a9a7334e480e56698a3a43eab33c64708c60fdab32c47d0e15598e8298074aa470534a91566180da41aab2fc3bf084959763298790acb71b849d95659a0ba1dd2b2bc5190909595623f847d04c9594e1df845907f959468bf8550a7ef0efc9fb52098a8648221adc35b09294db6051865706ce4db2b27c6570d3d59364188888ac9708ec62c564980ce0e3ab23c3bf08aa4ebab22c0652b71590e396830d0f5d223e1df888eac5f1134b1754e98b8e53a28eed1dd0911590621d8b80ac7f1b8496b51b18976041c8d8563d846a48e2b1dc375099158e62a591052b854d8e2599362a4bb172492e56378ec2452a93ac761244649d43d45635812604bab19c2f32ad158c63b094bb29bd126e8c3849b09b61f7aa6fd4df0f5558be21a8b94ac5b1674854562ba2865854191562981b6589e02280feac4b16340a9503ba23a17d481d878885c7011c171406382e2018ab11c44d0aa1) (q (ReplayFast.packedGroup 6 0x1914a96585789c61d1a81fc6cb2dce220c085801f207d5bce05c8de0a7d31474b7993e8b0ab46ec0779234b0a70eec40f87e124ad608629e83bb103e608266dc0b919b5524603f949129114bee42383d891874bec36d88c2b0a30d0c9ed584f849e39dac26d5cf09424be2c25c5ef0d7561260cb8efcaabb557492e5405837e50140e358478a6e4822c22d14d221648d48a457718cbe5dc2c21c239303161068f2919eb07f02641ee583d84820c048ccd4eb233140ee3b0903aa4ab04a4b9c80e524a9499e2719266a93f0da421b865f293e4c8ac1dc1851eb54cce3779332a1f3495c87c94ecb07308dcc0d58378cc260caba6c4512e9960d627193878e4a4e1ac19c75b30315d36181974cb0630bec7eb582f90f640aac16d2612d9160ae04c96c920be04bac14c0fd0931609e07e97b0b04b138c9c358238df62d8aa75d14d109a197c21f94ea9d8f13dc92b4e719d8e39c2c10c84307b5607e3699216b03b116cb8e544ba89644b2c0dc2fd2d8d60668f2879ab02f1c6c1859304a7eb138c8e884670bda4544296874909864fd2c0ac09928555e2629791e8a7eb0eb4bc485a127e94cb6261871f26595b2e85396caa3df4b6c5b193e10b2e011c8f7839f08ca17e2930d05f24ad205e38d875b24c2205c3cf5813836a3002823c537208d60162919804b0230424c07d0d505795c0e3659702aaef0424abb45d58e4617543a75031898e40c4039875120d540d64049034b01b098c15d54678dc20b1ca334807a46603bc40356b580525ad29e9c30d2a9a19bc9e9580b861a0afac04c4dd0e9d601e39084e72cae1d3a784cf0903363bc2c02c4cf09113bfe1508169058a093cbff8efea7c71c84b9293e30f555cf6390973d18bd600e7798dc304363c82c00c8bf0e8d5ffe2a28c232ac614349bc57fd808e0d7abfdc9590faa0c7a405c80b05515fe60bc8c230e564b52bfbc01b003e04b49f957f588ba4ebabf9d2610252206c3f49244a83b019c290941cafe3119496d57ef88ce4b6a3e6c23701520da43e657ed8dee1ba48ae57eb81521f32a14d4290ce65fa62809378afcf08dc33396c4afcb5b3c05857e387d647babf0c4230d055f7e28a8761076d5f769ca8c5eafb714cc90b51b3836646cabecc03d27915f5e18882df85be39babeac1b90e915f4e26f9180afa33a8c74d87351cfd5f3e9299738864f08f419357cd90f621f2be5c82b2f930bec8bb57c781ca4aa2be2c6d323255f0e07e8b628f831f0419057c1ac1e208abdfc4e108b64fe49d757bd85fa3a629eac4e70e4a4f521a7c591069e4f3e9e78154a8b30bc4a2c57bb8e4a13ac93190bd0e955ee639682beaf6f0da421c840ea5ff199c97f518b8e42462abdac43d29f913b626a871309e613b446757b38ff6215a999c7632665502ea0594bea60f1b6c98352aba5561dd2bd8c6fb2d195ebe00780a0af5b17ccbc4523ba47604baacfc5290132567abd5c129103d5ea60949256af4f14d428a57a585fa449a8fdd1fb11014eae27285310aae1bcc9ed91a501f6464c3a4872323de165c1f493aaaf4704ccbd0c7e12216453443a879909424a72bcfc06520d55e7637a9192af37046c9ca83ab18bd2cde3a491930b822cdaa15c4d70db650aabccc7230e3e40dabcbc07102415e5637d921690f708dc43d579389fa1322aeac75908ea1b6c42088cb2ba95e4636992468f831f0420647d58faa20a2acbc4e70e42491c3a786f90dd6595cacb578f8b2e1d1abc6c5670b5e5da2bc5c10522b54c6e184931aa70314dc3299380a8d314dca34578989ce0ed2bc3c3eb296905162d18144af0b13241cd8122af0705340a482b6ad6b1614b5a469d8c521a723e6c3bb0f9a102abc0c7130f395dfe7f88f372efb087478a56a58e4a13ac931874b0b2a5a92b6ac07320d1598e11996d4a603041407a915a966f4e549b180e500ca2cda957c5c9255d48be237918508e145ce1659140995f3544657507995320d2c54f4d9d88fa098a5f5c109057e048c08f88a980aa2faa40cd079245d13c605488a8855b1d6436e82d1049e1c5415684f123ee367446084a326010ab638a82e5055a45cc40c560b9546093c55b4bc58dca2f12959cd51154932be6578aa69aa3354458986e515fd354636e86e1160133fe6a880b719fd46c68c6960a9f0317f47c05091a122026a657c6db153d2eae2a28cae80af041c02b4b5196a22eac5cd86e516a92f7636d86dd153d2d765ae8bdd16c21b945e650df82120c3a839c10523613fb622885c71ee9012e07c804a9fd34b3c084915b00721c94272854120ea4e2495984fd2cc53f9e2d8943720e60d8c26e85fc9fc717e42fb872521bd3f867f18fe71fbe1a1c7f04fe39fc63fa43498feca5531b6c3f192a91f915dee7db8edd030a3c52a66cff30e6a3faa95dc761299938ae71592bb1f695de6186872d220241143d557778a8a0c3439684c90a1a1eaaa0ec44510730d2c41c46418c825072bbac66d275d5dce62f8595232949162929244a19b13ac9ea4141804e05048669024a64f1634a5047978cce02a49938796aadb14c4ab65771909a453496984a50f2d5dbe39282baaedb1b747e645598a5e1562bb5d159259e00e407f57698e1a1d32892d12522595d9e09d956eaecb4174a5c529589aa1c4c94a540389d604243928541280604ec76291e92e3a317c96790d509fa) (ReplayFast.packedGroup 6 0x26aa4f2c34508f613945d584370b8e27a49e289e5131927a62e38437068a11ec2728bab18ee264c4f2c2cb2a410ae623d8345135e278426b84e518ee2eacc3189e3156e0ae44e5479b83c226e4492879b13ca60e44f048dbaf96236a3cdc92503c224cc60789e92e8a1e6a607c92523ce255a4dcc92503c224cc73889291372303a60bc52107765752607c907193623d46078cc11219303e64d8c7711ea618c4848907068615f42b688fb0e0a51424e2d4ed11a644c41a1800d003e006c00a94f50a4e43ecac688f8937325244e2800d0036326c05089b918ee618c29483bb025214f404c92570fc21f9c60b8847139e0d2cacf49b9993626e463b89c29373003400f801b002a1d6429597c9104644c4b0787730db626e24e2c00d0036326c0508129181e252477689c50eb60bf4a7695ab23da5b1c469897105aa08bc8eb895f2e760b9a660c75b05fa3302776c12924ae1f848a694ed12ad303e64d81290c46303c2158eed13820eec29493429ddb326c77683bb001a006c64d80a10a7a192429481291f3e27ac04c9257182e1f827cfc12921f13e36469910b24ad3bb6c1c89c49917139499b4c0f801a006c64d80a102521924645892f0a520eec29e843924ae02643f08c0f103d305e3ac8c17103d39c64948933124a24f421a84d310f61542706c5332229381e05080991b1d381623d834509be2eaa663c42d07760da49c58cc70815367e389875b09aa54c2663c229042e088c7764cc18e264c1265fc77322624a3a64ec65307ed326e1a183470a5e119432583f698ef15143b085312fed30b67f2832d1d2924563b085450a6e5fda3fec4cd08811dae7068e0504da09c470344f990e6551a0f0c4f930ce0784499876b127a255c21e89c68ed71dac00a801b015a1ff44998c2d2d62091c48a80a90466370a616c0150ae60784150876b02fe15e433e85790036073cbbf476b8ed6516c39087fd18ee13ac1a1857d0ada0bc4176870d185a0cb408787ab0a021252616c7fd002a006c05681e112660bb400f857d0542099448e824f0152367a3b5cc770036007c09684f930ce1ff40f082a1126630b465f876b06320cdc616801f0afa0a8413281e505da39c448e476b8afa15e43b58c8b185a006c00f812d27360a84132853d0ada0cb4176870d123a093c64e82e519364fcc40d88410a660eec4974cbf868600341a3847b003e4f6c37a87850efa03fc28a84c122b60cb46604c778ffa0bc48ca81e105420c643fe919519160784616939b09f2619c00f857d05420994176891d049e0b947c68f9f103609e43f4813311c130b618389568ffb1ff449249c7ad16467a0f0c7fd124a13ac27c89330af211ec1a2801b0ae600540f09877175631cc3929389015a073c3418c7708e230b421e89c698ef01cc2f98cbe985b331c616822318ed53e6c08812083c3003400f801b002a61bca7c85790afa15cc2b681090e4a078415f586fb0de0cb4c3b8cb918e561de006801f00360054a7c586f801a007c00d801529f215f400f8573002a0424639872522b205ec15e8263050a32e2c36c343001a007c00d8015126e4f6ca7b557789d61c948ac95773022443ac33d86711fe14ac292986eb0cf1474c3657df8346064477e539b82522382432c43b138a27ac645890d02524e6c896849d2ec913e63fe892523d214bc497893302765c748f497df08ea0eec28b94d10a7a003400f801b002a2384a7b81290eb2026427c88650fd6211c09b959f01ca0d2cbcd8928afbf538c49b56f18e4256d283fc31b2d4d3fee372913897f714f41e583bb0a52495c04c80a10fc22fec40f4c8b8eb61d644f54b398fce211cacf47fdb0ce0c6c499800d068e11ec00f801b0ae6005449e854118e653e417c8c8b12821ff4298812d2fee5f7c3b08b3912ad1ff649998670ff92ce6189865f1ff51ff600a801b001a007ca7b893d0a8231cca7c82f91916250483f89370a4615e42be87fd225a458459c86d329e21daa83fc34318a64f8447080fd0da604a429597351239322e00f800d002a006c2a08c7329f21ccc1a1847b30e2322c4978929025a23842948099025204d43f287e7100a211cacf834b126e4f6c62993e1218214b407280fd0da6043c83f88932de1619e499986709d60d0c006847b003e0d1400d8015129e4f6c49b902b10e64534c3b89410f36255c5d592cd18d253e417b891d0586455a3cdc2fd0f3561de18d800d003e006c00a987712ae1d6c17e8799233e1c44a7c938918e631e448a8ca9059e2472c3bc4eb08f60d143908bab2b6d619ec3b800d003e006c00a96e312ae21cc8a6919f30ce53e2c3bc7210a3a5b8c43a91312f8a4582c3ac42f273621ccaad586d8a3e1464c365873887a153a645c467191561c627191ac8f371d6c32f879ab0df0d0cc374b39925e24f459c852f2fed61be4ed93db139161b61a1800d003e006c00a88f927b62422c35c24f05f23e32a06d40d0db6581c458526fa4de40aac34c6fb1da1619e59c8c72b0cb137c24a530789aa4c1ac31c52d222960a63b097f6a8171c4ca0552dd85da4b72768c4df305138367028e0d04d609bc76856ef83765bbac30c0e522b1617e286850709914a2e27d84fd286d4236269928a8c5b180c2c6862d211a5352666c503199961763318b96b0b752a4b7651a98a6a46a48c083430afd616629a9180aa5b))))) (q (q (q (ReplayFast.packedGroup 6 0x15e22e1c2b903c224cc2e18700915f0394369833a8e035344c3188fb139e04a429594d1139e04ec8f4852f189e27a44dd45c38572170ca68894e8b8712042be81e10ada0ae4a688705053b1b6c14e45798e0a0a7609d8ea2803f007c49e829d0572078449985c305ee5d8c2bc45c3887a1354470851f125e15e448a8e2f12ad15e64978441929e383494d8936853b24cc00f939b11c224f426a92612a8d007e15c8933001a006c09d94d129c648549ab801f053a23ec4e781290eb22fea14ec2b902765c74a688933085623844949815129d007e15c94e329a223d44d289bb138604a426b86db2ba20ae4a7189bb11ea15f40f0856d29a21c1409d84e5001a007c76282651312519c4b8829d02364ee40dd97d0886b274436d89ea87f3272c36d89e2857310d415c892503c224cc1fc84410af25f342e146798686125424c85350da64a5c4c945c389aa003400f801b002a540417c8cbd11ca10f4b4083268af311042748343001a007c1a2801b002a15e447f950108ce49dcc318715075a242447c85c10a4619e22bcc441068604a42e185250af2263c16582f9197a258411e831f1046442c92b8135137a024c231864b07f515e622085c30a4a13a41a1800d003e0d1400d801508ce49dc1d685c10af2474428095b50e2253dc33cc4d10eb21b6c65f45c38b8649dcc3189368b8704a41a18347131e272416582f9197a258411e831f1046442c92b89bd0a66599c706444188f60d142748cbd175611042bc88ff121a49dc64d8909138a23d22bcccbd088204a42bc94ed11a6442c09491ed05aa258492b8c9b12bd15e665e84410a7a277c93b8c9b30c627ac5768c1713a11106220851f261248744b44441af6a24321fcc435057224940f089330cf211043808525025213441a1834707f2274c120981b13be13a465d898f0e2a0b2c17c907d2bea1b6c049809913b651a44de43f99282138438081290a4a00342bc801b0ada090421f83f9115e170c46e8099116257d417c899291bb13444e189890db61c5416588ad85f241f22e1c241303600342bc801b0ada170c4588cbb115922be120981b18ee255a380c8ff120610fc12085790ada0fe447a8701115e242432a86db233922be21f824118ee243417e94eb0cbe227c95786a111ca17048174701887e1344240800d0afa007c00d856d002a1b4c3828c77121a0bf4a75865f115e216444f92af2b1650ec47296852a01110633c8435124a0784499844111f623fc481986304820d0c9f0870118ee23a448682d105fa4662220c679086a0ae449281e1126600342bc801b0ada04a422089cb1392090421f981b13a20fe44dd8529013222c4afa89cf05ee0be48fa898c87f313841a18347068a14bc23083f9075a0ebc1fb957d037a07dc7b348b18a561db409483cb013218a44f480a10caa3042220c67905720784499800d00361104c3189d313b610fc45886d3230a48bc70389bc916304a43f1833b119603943f490f124ae26f2220c2b9124a19e421a84db068614d424a91810e021b4c072844112ae11ec1a28c77175622c44c7880310465d3a220c2fd23da5b1c1208440916311ec1a28c77175625d4449898e915b277c8248aec8cf310d449297cd11c1170e23d834513d614662748baa88d30be489b443583c2252219dc52b255a1fac4669160857307844dc82b9067610d429a84690a3227644d884d30686137c48384950a3e039493d96228a3324cc0f0892513720ae419d843508d214d41a184df237212548c080e50da6146426a843b0b86562c33c85c7130a3814a7e89b48cf3562c39c873705a21c4c4bf8e0512d9170e006801f0036005445788b111724534401917f29da21f448688e91c0a224ca804519867610d429a834309be4604369849501ca46e40f0892513720ae4abd88ad12ea170c1688e050e72263c4588803112511a629a89e113a60d0c26f890323c61252220c2d1237225e221ac2b9137219e47c88469124a10d45dc81e12af60d0c46e89af13a6272c4df8519069611047ff87351f75237615c89b90cf2249421a89330cc607847c884692af624a42e394a720151e6ea5b9361271519e615c89b9067614dc1a1834708e232722e1c5790ae6274c49989df0cf2197c80d443583c224cc4ec89e1139a10ec90393ec86770ae40f089b92af624cc19d879b086a23c44ec88dd13625a3c4f389cd08763c0c3ac93e910ea25f4885913122c21dd437186d90c4a269c2e585c30d0e258c2b281590fda054ca538ee8934f0d0c8018483255a241a478c57d0ada0ae40f089b90f361c14abd88f1115a276c9e289c891e30ae449981e113721e6c21a957b087623c44d985c708e24032478c93303c224944dc82b90f3610d421d8bb90a3a481c2a54435935e27844e989e3139610d49f686db2c0e21d23cdc1e112660d0c3cd89af13c2274c4f184350eb214747818875226245848fb86d31da225e23cdc1e112660d0c1a3879b13b226c44f3843b1e061d6428e8875226244b43ba89c10c4614cc23883f68f3707843cd8e0d02520784abd893308d23e44664900d115a171c4d989a50eb261d23cdc1e12af61e6c29988ff11e2269c234900c8f37078488a42b983c226e4abd892512661e6c15c857d0ada31dcc31870513ca25224f4c7590a7a0eeca2549e5868a11ec2728bab18ee27944d989852bee) (ReplayFast.packedGroup 6 0x18740e892d11b51374e0d582b11b5336a41348dd29d670c3c11182291e123bbc0d582b11d6609a47934f09861e1d840a5861d00363bb45894ed98ed20c747848ff10416085c76c8f369e131e947eb4dd79e121d8418d82f50ea62a4409482fb059e08c47d687a51f663d4c17d8fad1cf20c7c1e388211f76375a7fdc4eb22324df27ddc81504460b9a789c21b04463c4a7cfc4dd0e42144c28085450b7260027c8c7612b893cc66e996e51e4d3c263b08a029df320544104ef78f4a4402776c7670ed214342a2810909d6498cc03973d18a250dcbdd4ee985a21d8418d97369bb708a410e8ddb2dca3cc276cc1cf011237826cec47f1b393b3e17b95d29d87115c1df933925893af609495f49d5b18a4a72912c9d531d6c17e832322864ef44144ea5897212ec15d4e978b2e5c7a738c3a1262139a6285847909fa4da43dd839f07f938d62dd817b1c5f003c340447b88fa11ec9ef4e2b88fa11ec9ec4e0d835a304a704c47d08f212e425685a30522381e3a7870a9abb59342e94d3988f211fcb134cc9807a58b2660c587031216b42e94cbd8d565192354c6a9193b183c33e4c9b8e6a2c7263bc1b11801313e01f930a989306f41254c0f82c60a625e2c5670ad219ea02dc07f00b52ed6227845317691e9e0b182008833005400d80aa878f0cbc5e2832f061e0cbc05883c7027a139420c91eb0212617c28844f9899e47521e3cc4909f20f1ca8a80b10a860cbc09e8c8b181e577496d84e50496534c2ab927d185a0d7c27f85010f4e1ea420f8bab099204e408981c302b22d443848abf1a722b2a616c4e900e644d25d9c44b08a62eca3d3c4c30f4e108227ccc49078e545419780b1014604f464595dd25b6139412594d32d7a0d7c27c8c119772317a27ccc1109f21144800900d0b8e2ba41a58afe9853171c228900c89f32b444fa8adb15aa2b7481c8629276e13e2608cad915ce2bf4222952a97f713fc210495d8a161082288c30f2b220c5223bce2b08ee382413b8e34878f02c419783c7027a577418a441d991604f220ac011002e02aa1e3c32f061e0c5409e83c7095a30421e3c0b1065e545486d824b037a2fec1e3813d178a0c3c2a190df09ca0af426495b901b60174142904512ba03fc2968514878f0cbc18a80b109fe142c28883c7083a02ac09e805900ba41ec20a4855acde11ca20ac855082a155a60bc02702a230a40344c0f8a1a12e427e832f027a139460787a897f70cbc09e84e5049606e40de90db01620c3c18a90df2b721cb415e90d529e22fec608c4fd0a1a5644607d1eb0aad2fee396854317564b04a1b805d0bea02ac03f808904012f16821830e97731c94390831696f31ca4864425d856209725b8c37f12e12dbe1ae93c12f1d27ae9e6937a93d31b6cae040b580fe106c05a49e78d5e51924f2c44925f9278e4db9274937708ec4dd4971806a25c24f0c52b1b91276e0449570902f0c1c40b434f806a0d3a4ecc1092f71274e26c972a93a326dc91149cf8b165c824e6c7212ee5272e163944c9393163486547fd8a361ff21a8c59106a127163909856878b0f14bba49af868e26ba4e1ced9003d023e04795a286b314cc1ac49b7936e007a1c3c4d7070d2706b489554937f5e0c84c49bd89a247724ddc0a92a3526e626f93ca936b02a4a8e49b381fa42fa4d8c4d12cb526beb44801e934f14b4a0f4351806a0d424d2d1cf2f6d263e3508ec327d92626a18817f00be429a4c2c7230b6a317a4bfc5670ae21c8c2ee897db0121c324bcce7f1cda068c4bc8be51a1125e67368e7f031639624b7c44912dd25d6414917f284525c62c8947102a925b62c6902492d30a1c070888292c743ac836435b8a660d6a4b0c46d25ea11c24afc96112be3b3c0c581931d7925864b08f09032e067c77b49619d523a940d28eac92bf060c0c4983a92b734940c38ed292671b745e249158b1a5352486c95b121a1a2c3478e96921b39a43438e669213242478f82171b692426108820f1be5241e6ae8d7b04523502481cef91f0a08a46e648fb86fa0dea47ccafb16121b6c58348f5959a2b14478c6db1595223e094851f05f65f2411b8821105257d48a6917f0132221494e942311e22dc45b784a1156e2dd4906888f16f123c628f8237251220a48bf987291d345fc78048e5899a44ba46ec525012e03b409848b182b24d92432d00d20221a1c80947018152378233cc85111aa527a2b6c303262914e633383030f3913e636d87708883148c7fd4435905645da1fcd3312d250ae6269938b109a13e20f0c53318e9007e0f0894911c224cc1fc856d0a3e135421d854b10e645342bc88752262078415c801f13d621943f18e0d0869007e15c83f903c2110400f82b907f2147c49984d50ada10ec2a588752216151c0f0846f0e0204a429c911524ae270c94d89ba8a73151c29c8e0509be147c09483430266039424c86790da61c5494b910513650ae649983f90ada10ec15c801f0a8e22c415385c30a6e11bc61648b192660ae400f83f90ada147c26a843b0a9621cc8a685790a8e078417888b12af611c44da85c71fbd22c6499801f07f215b428f84d50876152c43a910b0252151c0f0870108de14dc32991832c5d1c062748343068a0eb41d780732af9170e2a298288af31d6c99d456d803e25021fcc93d003e0ae40f0857d0ada170ca68986307f2)) (q (ReplayFast.packedGroup 6 0x289e49d89938a56153c4c1cdb110e926068fc8b0692fb1d4c5528aa12dae446c43a8db1195d09767418ef7132613ac390876105ea238c3d0812904ba1d9c3b48501144e26047768b691306396c5b388fd0afe2d94c2f897d163e441c4c28b7d2ef52d9639085b306e21d1c5b28f098da6134c8b14a27944e3bda5bec14516f93a0e77b89930ec20bd447187a104ba3c2412e899305ee3a0c182898113061de2784c7671e1a206c40a87e911824ab47848f310542097c7cd4f3193022aac776c5451dd93c363a98545237626045558eed98e63bb2784c2730fc53bde12e8a969ddb22fc77b8eec9cb7133494f4be982e60afa513c7670542097c3b082f522d11956b018654944b0424b6582c093271d8417a88e30f4204a4295825d0ece140454b89931bb6039409987eb119a47e4565499396a23c2247ec4dd11f924061a2801f083219cc21448fd93261bdc3a348ed84323962475c6dd0a3a44cc2a448e39e1a1e843b389ef1ed6097c47688e11cb61c8427588fd11d624049c48eff11c523f6275925b0ece1da4628911914263bfc55b48ed8ece3dac12f89ef1e1a1e843b48be91cb6465492d84eb2e4a1b4c17b88ed11fe23f45138c511dfe2842476c51d22c2232c8bf85491e625cd447588ed300e2892798d39b11be601c4fa4e5b93fa3cc44e58a0097d31e9472d87671ed6097c5f48337066a074ca644f6b9cb60c345f48d519aa2590a7b1d6590a953cd63b3830d02124404ab2811e9e6328a4a278a269e4f17640bd4be99cb63c343d087670ed21d8428089ef13fa237c470944f1402465492d84eb18a2165462689ed0e1a2fa4196985b2ef53c36bb08e5b84ba27ca45fc7210ece1d842a2825f2d4a22fc7764e57849e26426d4c24f227531d68b5910e8f431d843d08a02989b1d9cb92925b139a31323d1c4a5269221da3d0c25d0f421d842808acd23d22c223d0cf0d04ba1d9c3b08acd0f420c343d1825f15761d8412787670ed231d45898da909d63bfc54849919f323d1c10582171e611e8678687610f421d9cb928b131322097c55d824f18eb0b1c7c949938b2e16548c049918ec25c9458984d502521d9c280872d02120aecab28ddb23fa2c024b2c305237522fe289850109ba43cc3a785af117d1e8679a87670ec2144c28085450f42465492d89cd0b5e1c344b28967129a22fa4b3c34328b6043c63a4965a4b616bc4e684eb0f4a3c343b387611cae0cdc12f86ad048617e44c889652cae3bfc4b349658ec23bfc4b249918ec226444c996568f431e9479a8f271e1a1d843d08d5115763c3479387a51e6a1e846a8876704be613a6a8c9d92ef2440419b80db17a32f8408d47a18ec22c243d0876116021d845e88d5111692f4626a84cd17a11e863d087a50ece1d842808ddb01ca396c08787a10ec23d8c57b86732a722c4c55d8b0f15ba0b1c8da4f638a3e10f4589812909aa443279ac25d0ec22b32741ce831cad3c9e12e87612ec22b32790c00900e93c4e28f88848d8b13948d6425d84ba1b14786c761154d3bce28f897592ea45da777ceef10e93b66a8b87748d8b1b143b0831b05ea0bec18d8707861e3f5a362c25d13de1c1c12e8aa50a560bec150825d0ea63b6488591d722625d748ef877322f634ec200c0d3005610043624ed985f61d8418d82f510460c8c76c83249ddf137c6d8470785f61d8418d82f51fae1e94759425d8ec20c6c17a82fb1f221c1c12e4ee98e42138c8b594f09baf09ac71b47078e421d9c286854509d63ba43d28eb304be1c1c087919318be516ca1b8595231a051c8b647078ece1e94759825f0e421da43b08501232a317c2ca870706865c1c0a38dd69dd33ba47198eef1faa09e47d64eef8ece1da4286854509d63eb413a826b1daa3e540a385a304be40fc63981090b7a15fa774c4eb0e421d9c3b487610a1a1514ab28115021e396c7ca8fad28b6617c161826d04d23f5476a8147028a168c62896b10e1a15fc7e78ab71f3e16f47e981c50d0e07a47e8425d84ba1d8418d82f51dd212043728f089dd33ba417d825d0ec20c6c17a87670a023edc16182cf1dde28a45348a150e5a04246ed9565057a3b648b681ab1edd3bbe7db87610ea614ac777877311961fa47798f098e123fca779c7670ec214049ba8dda9ddf09e41368ebba55a505cbae4eb38a8a5aac6398eec9d071cb408496170a8a31cc3bc813c9cb70424ab282ba9caf1d9c8ac95652201376e26f90dc9baf314484f4dd3a52256826dcc1391e2936c629587530a02442c8988133250e1dca5bed09f0b461c1a30ec0452dd9097630e87a504b918763b082fb06360bd47db8ed905a20b0c6eb87670ed23d8c30e87a11b622df408591010356559476a82751c6536c63d087670ed21d8462f85ef036617a42ee810b0cfa26444c993cc9b5325344a78b1312fb314462f461d9ec63f4c6ed8f0d03563b5413a82691c6655947ca425d8ec20c6c17a8fb71db20b446eb87670ed21e8c30e96e512fa0f1c7418e5b043a395c0d5825d1b6125f67b58f21043a3bcc12e8f4704da09a47b68ebb2a5205740d7897c8c3b0c3c3b082f50ece1da46d48f6b1b86088c1148f211de6052c30e82b102e6006c7a3857f04d2057475d4db19c9e09a47374da9861e1d8417a8da91bbe3c2479a8f1303560ac46324da9861e1d8417a87671d66374c6d8821d1b72) (q (ReplayFast.packedGroup 6 0x2c8a265c33509962d2418282c72eb5132e26590c12005132e38484cb1d452c961218b251d214276094881ca133400c5484b25a0c62c943928bed02161eaa83dc2492aa12c9618483051649418e39082490f5541160839660a087092488e503f8ca614dcb37502f81524bfa2c4c589213940b644a862ea01744948cf500395163f464f681290a3a1d6453f876d079a201c94d91bf2bb24a5c5448a8110e621d436984df01fa205488591311fa2462469d87750126188cb7d824705053ffe903902a9ff70be48dd8ef92eb10f3654784eb079a2a4c094851d060a3fec9238a7d0da65cd27fdc72109d6491c87a86d325622a221e6c1290a3a14ec3ac871b060e4be44e394732f42234c24e84d3099a4ab469d87d915062a2407283cd21e22a127e9d1d72eb93f46176829a9f9f0924b7848078e66201c7e78a8a900f29f45488a7f13da0b1c36e824f100e2a2429681290a56207417c91e915013f3e5478a7d289e2a42366c25f2dce1b348c94fbb82525cd27cfc045218203fc14783389303112c31489809093457c78647e981321fa442491cc9f330c944108829229a45fcc26441d815227e417d8129083a2bc428f82372f9257d4b4a8828883b02a44fc841d15ee3e6457a8f9f13c53e660548af70a56139417d82372f22574a625d10b13c7208cbe448a5ad960af220ec0a913f20c6c625841d08561d842728129015208dcbe488232216495c57091ad20922bcc5698f9915ea278c26b88a49f3324c400f93ab18d22bbc9228a9c93c75f24414917f104e4894411910b104220540548931046e0c6c16882cb10fa2a745588af10e5a0bec094925715c23e647cf8af70ec2278c288904915e6195c5698fb38b8e11443504f9fa26214acb0791df15dd3e6688091f5049a5d7457b48338b16313441986309f230be455c4f6b858661aa39fc2cb24561cfa79ac26904da3baa798c2fb060a2aaa326c64d07fd3c9e29a95869e1b139c39092c29def1b8444e4eef897241b48cd4eed8a564bda741d3e1238a2d8a73ac45f25dd396e07792451caf418c8624b6980a6106c5b44da98516550a60fc687183d31362c5802f06992f36343932896d302240574b658b0e068481246d18dce1b425b0c53707f92d7626e8362967714cc9624a278b3206e42fc49918992016405549878f1e14dc0504983835e3b6a4c0c4f509ee4aac1ed497d9d6e34b24b9c1292bb5259e381918692cb2ec474a48eb847639b41968f6e91cb5d6c471cedf04d23e82085c7670e5a042cb2185bb02f60044086980c903704a429595cb0fc5202e7eb89871f3520063b3876922ba522a3d0cf6f1bc217661078f1489971b743728b3a8493097428784cb0bb21cb418681092c2e240412445d98996097412388e302521d4c3d088e509962004475824f0ece097c4b289cb060a0b9440a88c110361fa429585d90ed2202c3d286bb1322188c3bb81f30da647c43b5480b8f422394265880111d61d9c12f8da88bb325144a4824f02521d4c2ec8a8f058a0c140b4880a92cb1d9c287872124b613ac9c4890122323bfc48848eb8ece247c4908ffb144d23963d088e3099620044728761154a04a494b95d91dde32ba124c25d099614342a2872d061a0424b21977927a635444ec91010cde19cc00880db1e4e05ec12495b32d96057408c81c691cb1d9c287925b1202246488c48019002140412e91e91541200612e84cb11c6200407280ef0a0247a43b38761127a24ec57d8ffb1bb52006265850104ba47a447187a10ece24f449d8ffb0a0247a409487670ec22c1c4008ab50e5a0c3408482bb2aca376ca628afa90031b743a982c7205a200440a8964917f04a4a6244cb84ba238c3d0896712e622fc26584eb1e6a1d9c12f84eb24b614048f487670ed224f455a893b18a23bfc54544cb8f42238c12e8973117e259c28091e90ece1d842658f3504be23944c08dda91cb1c2457d86e501de4aa47138e74899714048f4875309be132c8978afa917f25cc12e88e30f421d9c3b488e5127e25044758b0d24b613ac7768c51117e2adc77f8a8c91d7259c3a989cb09aa2adc8978f3509be2bf2472c7a111c609744b989670ea623944c1897d1e6a13a426f8ad511d62bfa4bec75311ca04a451389cb12fa2bfa513d44f1571260e3d088e304ba25cc4b381290a561d9c4c149939da609ac7644983a32a13ac3698f351cfe1f8c12f88cb1cee1fa4135813292fb137c229899292ef111cbb2912c92e7097428091e915422a8c47187a112e6097428091e911c61e8409487610ea62a94229897d2236137c6574973923a24642959195300e1b4c54c95fd0fc5259e4b382f7061a1e94196832f12e62a8c094852b0ea63fc47b7868b0eea230440a95f092e71d9c12f876928ea395c55b4967944e25dc229897712e6260c49f896693071d4c9078b0c92ef2da428091e91276259a4b9ca270a0247a44b9896716d204a43b0845316ba2d8426f89832bb1259e3b387610a0246544e68c4d12ce1c324b9c97708a625ca513c50123d21d9c3b08b65232a13ac4e6870d12ce31340948a2696cb2d945b4c50123d22c1c3b387610a022a844c094811bb62bea5b2c501025214ac3b387610a9e21d48859131026645840728ddb195e1d84280876701ca376c9594b5d82522d7494b8b611cb62f324c0c52b01ca4ab43f588cd1301) (ReplayFast.packedGroup 6 0x2004a6f51659ede0cbc7eb5153926a1de4581513baf1244ea8a4c5c709e30da411d84f0a2770f2c7548afaa25f0724aa251198c464b727e8c4512aa53d8e7db8e371bae09e44418ff29e2714743ac8f629d5305f44fd4e4f89aa44ea5f5c51d12e92f4e24f902e97a33be41724bbb85f625d25add26d12f12cf6250920c93a30af48ce801102f526ae8b59738931745fc4bcc51f2845236e3ad88db229105f657189791356262c562817d15fa2c0417d82a10a3e478ca11498b95c625e44c5817d135615143b085372fee151c56289d115fa44bc57f49d1ad5604f487449ab95c625e40be888f158a0be428f897515f92296b5288a482fb05f44c5854713562b14be68afe9357151427596ab18e62744950813d28f105f6447898b0a8e05f456291bf15fd0996179963682fb151427587212d6256d4adb813d0a1a491c9be85d502fa09924c5c51f0a8e262c5629113027a26ac57f9309160526ae094851f22b2039462581329317147c2a3898b027a26ac5628bbb15fe4c2416a8b3d28422d6a5ddcea916052d6e5ad8873229a47725adc87d1e262eea4d5c547027a1c94275915127120c545f5498b8a8e223c189813d1d220c1c17c8b9e92f32b8c5e9897913160c3488092cb16ea0934094851f0a8e2bfc43e887310ea21e440a910b2262489409a809313561d64a27975d0eea0ba43118a9f25ba2bf42298221255e393a4d5cae317a6262c9658b00931725e44c58b671356232c8b2826715fe21f443a910b1fa22aca4d5d17f10fa2bfa4c5c9790a3e46543698b671316153c2298afc92f325e44d4c72d061a1eac8e28248931b0a145e8497992f22d9c8b2812915fe21f443988751316205488586d3160234ec9568759012603948a949798a8e13ac390919524b62dd4b5891510da65ffc8fb826512f2262c78989ab135222f24c5c87522621f8c5804979ad622dd492d872109d6151c12490630d9a42649bc939d065a2d6c355843d1fc90996b588e591cfe25e498086eb04ca39dc151898b131a44624bcc24921324de4356897897a72b8c5e98b030a3e502c57f4bd397a6147c57e84530a9e46ae439914d23bd444e28f8afd160645745594eff85e23a1a5e9c4eb1dfe2f4c28f8b031602444c5599419221e2b5436991331e2545ce92886c29dff13ac2ea8537136e24d48d586f123e12dd627596ab197645ca5adcb751dfe2d6a8fbc93513a147c64db82f12502452a8f6d2630bde13ac2ea9576a3cf08e4c1b51e390e621d440a910b080344c42004bd38eb61d645e951df960649a457e5153848e192c1769152a38b091c8e251dd96064f7457f51d5848e4dba7e8c51f16022a7c57f8afd0eb234ec3ba88e70126188c96e8fd096cf14dc17886532a79223e4478b66a39f0a343a651cd827a61828e2c2ed066546f61249378a2e70c3427593e520c5190e3aa91728c6f18dc32151bb80e206fa8dac2d10651467627585d5271225ea8ccc935126e22f28c1c46300e65eb2193c16905920c9c4108829101245fc157929ca3032c0c5598a9f2d3a2c028b6c66115f945ae9d0882892f705ec609800512f545a609e8e86985b1154616516596022acc57f89cb153d444e3aa92bd0616134c9b88ad511a617b48989112a2bf0fac101515d88a612a28a9c2830535450e17d8400a27759cc8a99164a06b0bec7794e9985860be474c91bd0946128481a8820a26b1d647fd49c58da617044e2512fa40e21f2200c1292eba14ac3f192ad1a76490c200512585da517a398d6cb0b7a1cc21a8d3cf06a1445602096ec9f9b34b476e81a11fd53eae888878a9f272f944af4f35859e3aa2764c6c70e6109c61388f931d9209dc7d54dd79bae3e6a138cf351da609c47e650d7a1ae3b9468581a71d7d4436b758f60a1f343e47928dd104363bf287ccde121eb082479b4be5a1ea435c5f290f91ec2060c78550f9830a612287aced31d7e068c0c58d0b17ca3aba86ed0d71da63afc0d18d0aa1af435c69281971a39435e0ce93d0868b0d141a38421003d432625892488573195c56a82b915dd148629084f8a18b1afc2d786c2a17f14d43b186ed0f193d1e1848b0a96f3168c0b281af028e59aca3b8bb7118a2de415e4e179ea6385c1358f46a16751f435f4f958a1e4e149404f4588f25e9a00ec00b003a03fa75cc4eb0baa4444b4391929c93004400280fe9c53388cb7f4e25a3361d2a709c2791b01380e30786a521ad264e71489931c1d09be7018e131c2a09bc7a24e1384ea09a47094e039d7238947014e23800e388a718cd9d1f2909ee724827b04ee09e4707427b9c6209ec7694ffd82125dba7ead4871a613eb6275910e9f2b25a428a4f29a9a227f276ac22f019202f46a24e858ace4c8206ec01101ba4c0a73ed06305da0cd2729c5b51826394a4ecc30d13b139ce03289589cdf047c08294fa8217042c1768e869ca7042496790690bf9393e5488a8b25362a22719c4530d4537fe2de8c1297db005c7944b499cf239bc134826d04d63a1472781451bfd042e085832b1d0d144e289850328d52c962b890b2963b14dcb2e48079ca639f41348e7289973eb476a84cb04ee09d47ea90d51c65132e7d68ed504d23e52085c243045e0cd40f282f1164a132c53e810b17da201a085c10b25c1201ebad8edf11ca09dc13a8ffd21aa38e2265c4cb100e2c72265c4cb100e)))) (q (q (ReplayFast.packedGroup 6 0x2f4419252558a4a2c3457495dd24ee04a404c925715ea2b6c3f383bb06964bea644d1ad1619194692a865100260c6c3b085450a625fdc4a28c889deb0bcca364c8985e645e43c786ff0c7a474cadb46518026194455c43918b960e42328d25509ca004c328925509ca004c2a2831b0d0a08e458982ff061e4a441258a8f191205a4ab18ef4a5874d244124651961a57748d6852508ea2c4c57a8ae902521d6429e98528c7f194431f52b786962b6a92ad2b70026149458384cd24a94ade0098ab8930f19241798159048a50fca22945f0106261c2b7800502fe46ea955c4490132321a913c2fb099a489a948c15909150c767eb831d1f6d4a26266961ca50f03e4bcb525585fe489e11b961ca22b5ce4586448b85f6122a63fc4572589097696a863d23a5094636995990fc9004e128825d0025229654e96c515351ac601b97190141097618d84810d6209749bc866b28521c842a288a52b6925ee16782c314fd1ac6a14801f30e21c8445e8c5f0032002c0a3814b0d6231fc356897a8027004c12843ed930e08021f0c3e107da145249cc1fb222a07fa009c9390902004a452d15118be464c00f84eb02125aac75c847b1149004e3909151063609749bc866f0cd619cc83196b109d6151486f92270026002c00e80750241489e62f86ad0d4a45448c9801f09d63ae423d82f5099244cc717837aa42700440829302a26707ecac081fe9273340449c5043827a4ee2680c5452d5631cc45e4939ad6231a439091512132340449c88bc9a030c6c00a800d124224a409e807500ce0b2468049399276247c17c893892f702840fe46b18d621a94bf4930e92730b248ab4901868e2402428d1332b9d094612889390e420c6c428825d0f52195c83182f709d62a8c077823712f65aa418f8ab7059e3eb454686d3219a22d42678ad892f72084411884d221604bc04c8ae729a641245798ea915b1214639084eb0e9e1704a7886eb0da63ba418d893f12824f8c0948c7f21be08dc32b93cd15e61074b628ae72092469c56c842b099e5edc88f885101ca20ecb00936a9273120412884eb0e42151418d893904ba418c3d4921329de14c475997f7061e437cb5592631f5a410c373911113d6186c30786192a7a38c415e96a121d211fc4bd81b5035e048462781fca4270904390831b1272418c24082f5061e437c93196a5057a5a847b750e9a8725b2a759cf9d0a621bc43c44e6182d23bf249cd4f10dd61c84275874f1dd231a449c49c595ba41245754939863631fc32b82410b8224e44a6894f2e724f3441389c515ed31fe39087af26f23acc18749398b8213ac17d893898ab0bdc36995e4938b10fc91349398482195c1928827138a4894350842b087e26bc8d3892d279a2b82128c93904a12c6e8c6937892731334292929084a309445824627a79a02c2245d2891042208c40a910b226249f2128c4eb0e42151418d8481091608dc09e825102125aac639976b259e4564874847f01b60af42de82f52d5a398a128c31b2d4e08dc2928ab515422c24077893904a1189616482c31635122e18d8525027a122c92a9158891708dc6348ab50c4a122c5844625956a08dc18d813d049639841648a8a89170be419288211046056440a910b22624a1a190c4eb219a06cc0d796cb190231fc1348c54855f05a415742518dca0bfc16183212426208441186290c4e1894404880320ca09fc1408489300a122c1288035055e05b4433529f81de0b0c37283291dda208a948c87b2539494e92292532d513b360548ecca51f194c249528785f249f277cc2bb049a0becb9c8ef92eb94a0ebe7917a938b18a44118827226248945ab89c50d353b6611c86291db149f6bae9753255949ee17f8ab2a4eb1194b3c440d95fa103457f4ea981525eda4d5c44713551036754840d2f92208c88592752f522b8a93ac2412f92498457784e529a5498633192612d8a2b8a930c52f0152198c4108827109a1f4c91297b70196118456a524982d20abc92e4ea995f63aa443e851f0132490e43a923da216506a5bbd5a9038d10364b98ac48197198c21f80a90d3e10340658623256d223e4478b768803475c2005237825214a404c8c4b026932b68969743119932362858c8d195a07b40f583fca45f0afc69881b503623dd24b9c97313f5488e36992f2a43b04ec19a51f791ae48948fb52158e520aea8d5c5c92c79226601c889900e944ee03994049fa752c40fd4123820e048a7cbc8d922fe5b22619cfd311a525ce4b994d1025244ec571852915f61124930854e92e704a44b9913b15c63e5c09d93572e3a10ac22f80b1160214a43ac8ad515de14f41dd80a918653e5e57d913b15c60264b648875221634ec5804d51a50604da4b9cafd22762b8c6a8879512e62c04a688afb23565b226a8cafd1aa2534489d8ae3089624d449b8b0325960a9c55982f705e248542758c69248e27349bd8a9f0d9a1b9c12793cd08de3e5a90ad13b15c62acc11d8afb0a522bfc4738a8922ca55ba6a8d13b15fa2b8c4b98b00931b0424396830d30164404aa68d51066e263419a5207800a5eba8fec2ed2a6547e639086119f3a18424b7c09912dd47de330964aa3e3111caad51dfa4ae50243f04f9588b2411c5238f94934b4c6c33380a9134947768d19237264946fe2d7874ea05f0c1c817519d853607fc072923c9003) (ReplayFast.packedGroup 6 0x4c10a88db0027050c0098b1486831d6c17e80ef0a4a45ec3f08815024a442c411914d0f320c8c250826d1169095e22e83c5270a56ba128d23f053108c637f8c0e842b0bf412b414382860f34118821530e214fc292847504a203bc1a0927729de117c2208fad0da604a43ad82fd22f622d43f0849f0942133c426914d103e2b4456990d1080e1e7a220d27702525fcc5578e5b15590d061288481068261c425a80ef30e2110457580990f6a4fd456e44b581de2aec3db8aae84a361c4240891d12322a6c04c825124ee53bc2988a99091610ac22f84cf153a4f1c369939284a314942408aa704a22a541a0d8352d4a0d02128d13909561b4c9a58a7c842b08c41e6814300260c6c1288fad0da608548e6912a842b09447d686d30e4a454418d84f90c1a042410a84b48c1b14945458a7d02521d6c17e80ef2f4513e639284eb0bde59b43a686cb2aca3daa128d1c304a213e48ab82cf05922a5227ccaa12fe62ad225ac52515422b5c07782cf099e50421a0c4eb0baa042439289d084a3094453f925514f9094618d938926961b4c09e939501ca44ac5508717156a0b0caf94231879a050c00982312eae61c49fa8251306a3eb493186d30b820d045488aeb283a2b721a0c5251102232c430834105fa08f4ae94341950a13e45414251b0e2149418d8313238609447dc82c9155e04a411e80992be90946c3893f50a4a0d045488aeb15ba04a49a59257099e0d2c1284341b0e204a416c8a7f150a3e34a7942d9b04a4d2c38886d3224d08c61a087252f3a004c1a083cd05b20c6c18a81090e4a0aec126823117a10b660a183cd06820c6c00987ff06060a84133853f0a4a11d4487891315222a2c094875b099a5ef4815913d23820b6443986d90dc61c644078815103e18342b24341879a050c1a0975724dd0d0600991c3079a1db41a09099047a12ac7cc8ab486830c6c0098313238604f473d83cd04ce13ac0a18525030217bc0ac8e8d1ca2161c0a987f310260b64a7984b506811ef636997a4879b050c00983cd0f7a61c49fa812915522bb472d8ade9ed704f48ac47bd8f7a1c945548b0b025203bc26697c5223d1ef6366831b06262aa47b58abc879b050cbab801302860f34c3893f515da2b7c094809924ae1ef43f38a930fa645da3ffc1090e4a13ac2f7966d239e1ffa1e6c0130a4a2c5c585902b10ea44c48b086d31f5a004c81588752262442c439881523862af48ab927d059205641e64b21a33653723ffc13d22b51ef6c388aed27ea2b7c1a584cf088a13ac2ea895712a617bc9a5921b0da6459c9e38af908be4caa38bc3011569199626185ef230640c2312c62516420b3c5a64257846e1d6c094853f0a4a11d477897c917a260ccafa87171042208c33286670132025440f910b0f7a45ec3ff80e904ad39ce2248e72a2ef08f462e5141860645da29cd1e50a71440e11b98189caf1334ae78435886a21fa62ec44500ce25623dbc6e5013247ec09747b59cae04ba255c75522810db617e8eba82071ed43db810306da12aa5a7c2371f3112d626384b5257e44e20a1c0130636050c881854109c62d3c18a8c5d16222a8c92a91a1156d36be1148dae969f050c88180132e8e317411c84e30a820c6c18a8b4f23431c940848fad24c60aec15f86e71b3a559498081b50241440e881801323ce468497f5103a3ce2c12778d7c922064832640cc812ac63bc297fd82f17ad479e7ff801316163d1c8f352c3a6020af294fc537275948be2dc83b6842b093410a5079953a04a422b925715352d3e8e18aa9064a20844118815221661545a74bd182521d6c17e8bd0969f2d3c094924498bb0c6c9338313238627861798fd68c170bcc62e448ba0f22a6a0a1c48b161e122c009852508ea1d640948b110a7e0bf411b81428683234c8859376828760cc19295f52ba6208441180990db220548a6881f2262050c97c83410c16278438c85888917004c2458ef9ae8e2c5a646cc8d245e132417b836725860c92245cf9100260c6c18a848b0e4a042477c448b86360c5412091c3253e2af4245815925fd3b0e2978ec2a47f48fc14b5301899216f4ba0529f957a4a7c55452ff84962a4c1648f54a5fb1d643b997cb11994bee12092f78602610294fc241253d4bce17e8974a5c32a441648abaa2830b248a0526f961249bc55d50bd8e9642f43a752dd8a4a1b94b5793faa52308e418180d32c2a0c9292ac0ef24a70b0cba45227930a304a7c8c66106061d54c2140d38cc20c0cc2140138026489c27280d30d0a46b496e933708564952069d29101de004c069922709ca092429292dd266e2c34094917b04821f844268f912b22195c9298ae91cb648ec56d845b0839494e27294d320922bd420e97b715b53e46009812925223e449298ab8a5bb4a44077801301a61204959833b16254a46069801315491f5655c8af515d20b0c17f823701520c7c3ea9230a4b303bca09523b813248ec81c488785fe25d2328c7610f5214c4aca86a724b1034e00980d30ca21cb48e582f70ec208dc1928823221604a492b8ef515d1183630682e681a7004c91384e50a4a194411b81290e5a0424150826716260bec4a189470eb2574c192848b0dc61b64410882302b2205488591312eba0b9c8bd8775049a034c12b860901ca0af43ff8121110e16a46095227802614949138b0697a3)) (q (ReplayFast.packedGroup 6 0xdb49d58b0e86db0d041b686d3072e2c444408e8d11990e5e37b86e9072d0db61a0872506362d8ca7880e5162259b4126836c86830d047d686f30dd21bdc77c83978e4a042483b854118e65aac735852d08f2138c12487a925b6498c92593cd0cfa0e64b65896305790d06392810920ee1504296847909c60d04369833b01ca314c090906120a60e5c4e9807509c61504a69871886830d045b143d78a5642721c5cadf09e22be2190c2af0572004c296979506422adc551893f12820b0c1c593ab22a90e2e2969795128224fc3909063049253c447e82f70f521ba432b93cd15e608dc054831f2d8a2084573884d20925edc56c43218716247c490832127562aea190c3211f222af21c5c3210a5a5e541c5986d07ae1bcc9d5814d028e09c448c43d7a5f62c5a1c5c3210a5a5e5427183d70da63e3455482c30a5614b440795a11ba644ac4108823104a13dc279884d221644c4776883b026a1dc407280930c46314c878834907162b7a1ebc52b0a5a15045b193e101ca0d24120880f0f6a44ac5548353058644e4ad0882110462094426910b226220ec3cf812f246a13d404987750c460e2e1c58c7f15f10e2e22883692626102405b868707150c862969795224d0b26411913685730abc00982b9059253bc93185c108562bf4120832116060c0c192842f104d0c869338a9f1f5a1b9c37892630a8231ccb5581090e4a14c4271937b0ec244744f5865722222bbc30c860f2d8a54f45718e3120920af419090bc85930ae40098ab315fa090483f92f716050ae600982af05722bf4580852b0592150463996ab0ef23154a7842c99f222c0a15cc2af00262acc57e8b0105724bec58142b98f2a2bf4295893709c6454c120880f05ee0c9457194d324c22bba157c2af07ae0ae43798fad234a039437991b926961104164897b088e254cba4891e888f4f6c1a193b4859311048d280e515522a5453e83010e360b24b1542b9855e0f5c0098afb02fa147c22387252eae2a7c15c8b0327123cd45444447aeae2bec0be8ab3153e0b0c15c8b030602274215cc935126e4decb69884905710f5e157801307ae5a8c57d817d0a3e26ac57e43d7855e004c1eb84470c4a11048d280e50f6e2aa474c8abc8c4b11048d280e5156a2a849298b0a888f0f5c3128afb15662c0c18084468c4b0f5c96682f715f6111e0be851f15662bf454f844722d65d621ebcc7907ad10be912916d0d410f5e8dc83d718d2444a1ebd1b915f50abe00982af07ae10bc18d813d2b8910be217831b027a34045ab8b01169e2c0a217c31b027a2d5c57d43d7855e0f5c28f842f17762c3a217c31b027a45640728c4b25590f5e009911f15f50d060728340855f004c7cb82af07ad0c8e36990a0855f1894217851f055e1dcc1918aba8ee7147c1578773154e2c5c161830124a65d644e880e510522bac878917f110a2b723b9c51f055e13ac3b982c32d3a470cbac89d110522bb48bf88852dc62b7c57c85ed06a6315a3b9caa9060236c489e947315361b4c269918515310abeb5891bd20c619ac33782f712020aba312cafb127a2444b5891bd20c60bdc31243d79f2e004c86890290a3e0f5c8aa877325e62af23b9c51f12ea48b418082c315510f5e814851f09d61c841248887156e248455d891f12ea508c229824107ae0bdc439887510f22abc3d8884d226248941ac86570d4217043a686d30dd21dcc9e684f31d9a2ac2443d0290a3e3a644438aa2a0530c6c09e8aa1156a0b0c73f4f97863604f4009915716ae46045808ab315f640a47cb94f2a30346645815177b05a05f28abc31b027a004c8688b5789d61bec07e982730d2046c9ca8b569e1b137437b85e10e8d2a0e89c8a9892232a8455a8b092d3a2c2a200d09f09310c9e21693128647100455e42af864e25ec1918821105220248bf929d09a62a0c78686e90dee15fc48f82af12212a0e55682af15050c9e54a832714f9189626e8ab5151624ec312922902d2208440482a9049a5fb48c5515595462c44587969d156d44e656f969d15590f5e28f83d6a2572bb4557969d1535449e18d8fce86b703ec1ad511f960a2c24295875904720bec1a095d31db20394369968d15c9303e37d9107181d10be0be851f15662a7c8c091bd20c619cc17b842f15dd434657e902924f608e4192882922fe2c048f88afaa05305f457d49e3ac1e278a7ccd7c12e71236e3e988da9de3147c18182371de21284b0e481d8da60cec135881c9f1b14ac89c47b586021ed41924db1ad9236c4c15887506920394898975509312d3e1818b4e9d1b20ac8a04e5b85f23fecb0a97589b63026481496c8981f1bec07e9869304e4dac4d6874897a31b4c8c44b57935a1d324e8d1552d9125ae0be80990a3e490cb6448db904e5aa227ac47909ea0ee46d88514915f19fc0549592901f02644c095da8fff4a3c4dc47b785fa147c3ad97a122f51ed64109845104510063aa851f05fa478cbd0984d0802234a3cfc503024e586238cc4dd08f21c9426493d524960dea217d759085e45aa38bc0f72a210f5e223854f10ea442c41f913107ad1c4610d8f368c1b086c78a43d796ae1b4c314877507ae48d41a4896a89f3194ca0a44b5a1e222bc8c2444189ba1bcc923440781ca1b4cb4643418a564a0a0a1cae92fce2bd2009c0130682050a1e6d14d25f1085629792748287) (q (ReplayFast.packedGroup 6 0x10ac234846115da190c55744698a56004c23482cb157a2ab438987550b8e135c65f442f8a56004c40792db085610bc824849f07b22a0a24fc2cb05a22a52208c38d25b610ac26c8109082203f462981210742274ca69852d242e1b4c07e8c53069214ac009849f1f222b7a24fc5c71d3a231c87d838a88d314ac23444118a560e34407849f2092104224fc52b00262bb454d875505a21b746e94411871a004c29592db0856104416886dd08d30f646e9875515bd10467c88aa887b3004c29684d9179d0e367cc838d0762090407e8c53069214b490b86d300262aec38a82cb08222b748788aeb0a52112c04c82ff2d7641f44118827093e20fc3e997eb07b240e4ac78af688230b2c38a82410da6135c45643b18026090429684d915762a9c38a82cb236a13cc4128aeb108a46dc56e90f106a6461423081152bda0ec21c6cf9909b211e45d58367082203f46299373069226cc032801315ba0e3493f973888233e64009824108f213645d583670a5a2a9c16891b509e62084412882715d621343e9922508222b74230836f0197032c57b44118a5a13641c3c5c708a20e1a1c6c5c709ae0e32073c4f315d9004e0738013047a2bfa0e5c4e5235a10320b5c0990a5212ac18f414381522bd2073c1cb08d2039c0b595ad028505ae0e5846909ea05aa0e5c1cb0a7211a420845398ec20bcc8e4416b847a05ac17d8b730a52026411b8ebc89eb08f458692fb1629104629c816b01ce08f420895ad0faa2a92208c62501ce14b426c823d161a2a9416184f2850b0a141438b6286db02a420841cb8c4a11a427a823d161a039c11e8ae906da5774bf7823725b62bd40e5842b2fd513d611e869b162511a623480e709b208f4644436d81ce14b411e8b13162a0db4c0f8f8c88d308f4312824101ce136429684691042209c42687d3244a534c57a80a90cc6032c23084f48d3714ac4078ae88c4b05ac11e8ab88a7308f457444f595ea2b6c0e58437081d13ce04c844b0a525684255c8231052442c3f49347025d05ae11e801302d62bfa208c667060608dc8a085393032208425284f3082105ae255823d162613d40b5960f01cd13d627a97f101cd13d6255823d162608f4574852b046e026409484f4895708f40098aff01ce136434d84ab21e2189462985310aae534c1ef86f701bb136423c85310a821d843968bab2b2214542dc80dd025b04b41bd469b81ce12ac29884d91e4e314c08485572abe0482312c0e70956314c1a484d90c4a43c48d6823706060c944108825229a20ec11e8b0d15b65afc22884a1094a59141c446258d3608dc1818625064a208c885823d01a63b1c574469b81ce12ac08484d90a6249dcb96812089571a6c255810901ce136423c85412092534c37b87610e5a4a3cb65980e8def08f458a44ab8d3612ac072862501ce1364298855708f208f458a87611756564420b841d24762ba234dc4ab01ca08f49488b0c8c4b08f458644f585f657d2255c10901ce1364ad691ad003e12ac0a1c23d162a08f40a140e7847a039c58344418cce3aa2096c00f0259039e00980e712d50fe659c925681cf0fe411e80e70252137c28f844101fa2c4cc168ae9231243c43698adb22c2417444243f9863604f4073928d2b89039e312831b027a137c27a95b7098e4a1427a831b0c4a039cadb823d23721d8439394bb0e56137c28f8aa522f61f94402894515720fe48d4462589be039c11e84f51976251416c44f5863604f417d95e889571cb4a8582d8888308f455c8e9915490fe63698892872f150c397963a86e710f433383f886db2a94b4e8b1286830f0c878835308c603dc1b9432787760c9a16cc72d25aa19bc33587610573192490141cb95ea0da456d40e7847a039c0e58bd5047a3bc45ef41cba06a039c15c416d8ec25644396810909be02cc23c92c1279a03ae37687fe81cf08f458680e702121cb4075823d0a3e0bec009840d05b208e4414961d22fe134c2a78adb087654e457a416b90460b62075c23d160d039e11e82fb0026103426f8341237214d4779823d05f6275c4ea8b5f16f6389c16197591cb63fec07380eb04722084411882701ca1d743af8809102a200c912918705520b84369816d02d608740e5827d0f7216342c3869a86830bec1a08237064a20a48bf8979047a2d7c5ec913516f50d0611e82fb0026103426f80fd1de608f45ec852b0eb208e476c95d317a22f22190c4d315b50b6611e9114857308f45ea974717b50abe3908f0d0df61ba41b6423d80260abc2a084e305720c8423c852d25b6303c8e8845f068208f4392810924c643a415e85d52426220a11ec3970f2a0d0437986d325b610ac29691d1181e61c421782d908820c047c692e115ba2a44033823d2ff511062948aad157629fc03390fb047a4edc4ac42d9b0e2303c1a086f3072e1e54217852925b6117c18182d92fce2bda217d12b15d50d069a58340872f4b6c22f842b0a5a4744607987109c60e5c204caed15be1f3457c439784924de4355937c86db1c8412495948683138c77d91ef0e910c86190987127ea138c9c38ae3013214a45448ad5047a317491e87ce86430c84181987115c614a455983412fce2a24577845f05b2412c9874341860261c457184ab047a412c58091d12eae2b5454f88db18b90c8618d8b0323023f3a15cc2af05720c841a0893f1282) (ReplayFast.packedGroup 6 0xab4550417182b20bcc3248245040650fc041815905fe0ac40b89201052d0fe69e4820285ff056417f8f3887b30bec21a8672871705640e041cd8ebe0734173428189be14d414042ffa37649c2165c5250a522b8a164c45f1915072e2328c8a82d7105c33e40e7978a3b0a065c4f50195037692e8abc8197032c07384e5266e10ac3b0812905fe0b248fa959105ee08dc32b816b01ba08f42068525019614c4afa832505e63bd404c88270f1e072c573416b8196039c3b082c92b22195c09482ff046e47d417b80dd047a103429284e5266e10ac0b58aa32f9257d44138099244a2a6c35090490bfd0b2618d830f05f60b2c06580e709ca4cdc3b0831b061e1eb48f582fb02520bfc0b58aa30592379488580a920f10bfe06587610a621504bfb84e5266e05ac06e92772bba46b41c582ff0e5a0424999950b0ca10e2e54e848b07f22a6a17fc0cb063613948d695dd0ec214c40b5830f0f5a195cba8823711490b2e4f080ca8397188ca5140e78196039c179816d86360c54c1840e782d62aa2065c4f502da072c17f81290a4a004c26880dd0a8208dc17d97c92bea20844118825104e0264426910b108a1f4c91284e515d645ec1c5852f01ce03940658abb02121cb4adc8065059656cc56e85c708a213c4646845715ed0b2e18d8a9104960b542e4834f1eb6120c9288f56819714bc11b871505961cfc92e91b70b822a4456e96bd08c2032a1c5d5dd235a2bdc1c58aea876310fc8a442ff85fe05b21c5c0a924610d3e16a922b2ce90c0631b83f685ff004c29286db25f9072e58b84e502da149400981cb1622203c5769049234e534c56f842b0b8e0e2a0e5c0130db6149426887e31036232c049809910c22bb424284650c964c620b6c23d01ba072c06e923715c505ae0b58013117e05b427280dd047a2b8c2069277266e2b54215845f0f9a2bba0b6c01305a2099c06e823d06361c2417a816d0dc23ed20b6c26701ba004c57180990c86206c580416b8026037411e88bf0395039e8d68b0e81bb004cc1c80e7060246e426c852d002604a406e927715462aa41209049153614a42798099093e5824afa40dd8a5a0c048dc80e709b211e4009816b0d0a2aa448c891d15321d842ab83d9093e2eacac8816d01ba16e433e83c108d905ae073830123720c6c5548919123a05ac55140e7802656ac07342818cf220844128809108a0a020b5c3b12d05039e00982d106021364296847902d656842798821104a2024426884505fe412407387610502155cad38aaf08562b845d5959106ce195c9f742ff82d61364296801305a213cc1ec95a1104220244128845109a0c0423c8ad115be0a04556855729a62eac06e842b15a60d9c9c1428180260b4417c8e5b20660394997933c82d714b40b595a7060205ac824927706fa004c16884d90a5a11e4240854115e62b9c5888529013210cc884941b26821f943f386d3100a211cacf8349092a039408790d511260a0455b834f0e5a0604961416b80260b4418091b909b214b411e816b2b5a534c4a08ae715b22c4449f852901321d8481d941b02da26e43f087e522162adcb0586d310122014422882305f20aa413e873d2d52059c0a78a8d045e07020b5c30109b214b420e82ff0aae10ac0b5840907631d841d8416b883a05aa17fc46d191505ae00f801305a20c048dc84d90a5a0c6c17f830f05f6155c215823702d62bb44969630883b0c0426c8479235a1074588876117560374b389590883b0c0426c91ad23720bfe55b831b05fe2c44b05830f0162525c20e8dd487b311441ec4141830e05023eac64325650d161a2948e84630bcc11847cf8b06307a326c5370c991ef63928c748f73009c5b247b787aa3132368c71f0da10a2e145954a8f6b61c49fa40298052273a3d8c5872d991e7e4b98a3486b7137c1ad479b80865f8a1e2c45d078919ce43e8012847b1ccc11e466f8cde19ac339801f0afd1e569bd866b0cde5b4c00f91108ee75bdc4e0477189d25e123aec5671fcd1c66391932c8def1304839469b89a61e6a33cd74f002510b6216942a8c871ccc65746258b562f32156c2f905590c0618090c08a7333b467f80bd19b513d6c1c80128603004cc1c830089571ef490b43018602278c58b44698102577a217d0f1052646121c6d4a903f10c061c6830125b610acbf795dd09b246b457b8add0f9a2baa1d8d7ef2bba13648d6852d0a8211e45d595910cde0dec002800f2ac25bfcae3438d86025774bf784d9235a14b41c6921701fa1b4cb96961f0762001400382f7015a14ac40d95d30186104605c8cfc8763577400f97ef09b246b429689672c3e002c400438d86025fbc96d8013063611e426c838d093e10acaee91ad0a5a02c41d88a95153608dc17f816a87630c04bf792db00260c6c23c84d9071a127c8d687330dba0ec407281151dda34946ec8823017a46d21d8c52d18a62d8c6ed87df0d96264a1c6c2492bba150439681092b220bd4b6580b10d5e1e82180c30113c62c3a180c52d00260e34208842f0762485c369824116fe2c5c55d82cb060260f483e8af709ae569c56e442f88220e3408492db0856004c29684d9162e10bc90b80fd0da6314c09083490742274c56e94d31d3a19e457b442fa5b610ac009852d09b22a9c16884f307b22712208c38d25b614b4208842f242e1b4c2958013101e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x151c0628fe50d6e1abc7f885cf080611aa2e7c6031fd616ac2c18d2d02d6173c7ee87df1dba3f3448a94c30fda1fdc28d886910d619a46cf85d08b9f180c2d5858300460f541c196b7134620bc41a886710d2225c44686690c56174c2e787130a3a06a436a942c946b06447db49e380f6075c79b49e18a8e11cc4ebc0c51fc9275610b8ff093a70f4c1e88fef2fb23f724e8c6b31fd510162028a60939f088c7f849c585223cda4e0c2211e6d26ce1e983d51fca26ae1d08fdc930308847eb497d83123faa4bdc24b065e5dec085496b9fba00a47f249639e6e06dc0d882011e2a3adc4a9c21b1bc125063068de0927f08ec5644937a0ca148249ac41b20e124861e38e86923f028404190f4922338bc97548f984223c52472ca2d147e0c1c511470785f61c1a443c5312a79206633088868e03082c79b416b82d623944f989fd0e022062478c0a915852396743813b13f9200606380c101922002380d5dd13f202c438048db93ee27d41a589fa917f27fc50085c713e922b657492b715fd22961e38de09127088c6f0488794ea198c532488194b60d2c526484995da2c0c1a58ade8c2b2f8478a42ad840a082410582ac8c23185430f90e3039d05ae424816b0c21216e87585148e0f0c2451f461193e627fcba38a0482d72124308876110b6139429893370f1e32d43839591175616e40b547079e621c1a42dd16910933ca4308c611110227f4a7189ff13ee280c4fd885b1091220630889fd0276538c4ff89f714065b644fd88499092280242dc13b2ade5c744c691e90a02273492d911d186217e47db83391e2a0eac08581911a59212631486db1fde55047f94611909227f44f989ff13ee280c3148fef0c222804120844b1fca3ab42e389f508b6214e4dd89f8909327cc40cca0505fa20620b5c60f02d5211e56e834b1601184639084e30c2120a62938dc8903b2b043148acc90330c547eb480595da0bf456048019bc225f46c247ff8c3e42c224dcfb71dba5dec0ce8be11a590a461058ff0851f0a44147849a8fcf467c55d47e5802614a42958b8e89ef2fc456041378a4a3f24431885d0fd6231c09b84f72b110bfe295862901320bfa3e6c013103623c40098ac48f5b467c1838c328ebf0da43aa902e8e7f004c04c8ac08e7b2614bdd46e5a2ca3a1a370c2c71f6d19e607284968ce73d1c8b2466780262b3a328cbe5213117fe11991648117022c7a244f585a63eda1c6c38d2d3111a623c846889e761449d544098b8e4e9a1cccf471fad0e1e1048de086af19843338b9486ab024c89742e59e2a083c10282111bc23cdc132d47d1fe108f611e82e506aa0e1c27582f1196a32e449d8aa1127a2c2c13281090e4a5a8c9318fad0f7a13249258afb0dce4a04077903728da38dc7f78ae50ea23f741a583cf15ae0e647f24355847a0b941c38aa116162c1c1aa84f315f50d5629a8b0b04ca2c1c38982f115423d1c094875b241a234c46a910b23ae211409282e7049a07242ff8b0508122b5c1aa835704764594a1084f5151517fe1788649048e3edc0ff826b2c6916ce166924889eb0594a1995c2870f08f417283d8869f2064aeb42e580260b94a688a97124a2b3c49193ab158a1494077838722f63eb43f086d3229a2cf445a42e5a9a2004c54b8acf15961c4c094875b0612483446988d511ae442c8eb9065108a214c1729233158a0d3c5648409157e004c92b904915810d3ea6892772b5a0d3a279c713241a216c919440989ae46dc2e3826d0e6d0bfe22589811aa108f611e82ff02120f645508b0916163d1c295875508122c1c275872509e64b3c8f68b0524d2234c8eb9131024a43ec12686d3057a604c3a644f38e4a0424279976f1f72093475d827907ad13ce094852b065a464c40e8fb687b3004c56342ff85fe1194762844101ca2a9c1ec8aa488cb004c54b42ff85fe3b14072844108ca13cc58987130eb60c243cc88d320ca48cc82591e889e70c2496e841c890b5e245744465962e0f6458a4441827647b4a0143d9a552107217fc10909ca150400982f5159a2b3c18a830919561024565976f0e4a093415f84cb07ae4c040d792be847b0bfc55a823d16150bfe1c3813b06320f6418482ff08822ae454a86cd066e0cd411781e511c9110609d83d905fe0c2418c9123154e2a949a986cd066e2a6c7d082472016582a17fc30905fe10d655d9123154d0bfe17f94e317b90f6658b8abd155214ac18281292e6a1b7437283d916291076a71897288131b7417f43d9a28a25ca1c3c01315562b3c8918a96869f2afc2208ac285ff14ac8ed42d98e5e2fa2156cff11b723782140c6d30db6485c206401387b2004a065c13d23e5004e00998390195099655a823da2462a82065c28101962c2c065831b027a004c156823d01960bec11b831b027a4a3457d852505b21d8409497c92bea208c049809922162b94179917b04ca2c7473180e504961bfcad995ef06c640fa16ccb0911f2574a156c2fb06362ad418790fe85030a040658b0b1542032c0948013298a2bec23c84df17560d9c168872d0a8a24f449d810905420c6c09e823d05f608dc19288211046209440a910b2262495c572853322862c2416c8b05055a50841c38ad6855b2c1423c831b1516092c1a785c90da6399cc2c85b321c90a0600980cb055a2ad4550946705022bea156cab51612) (ReplayFast.packedGroup 6 0x76c79b8609027e3fac34a90af2d6904fe01381db1e6e00a47b78d2d027e3fc47b780271a5a02f418e8de0827f0fac7ee858b07965c5c44a908f04225ad478a8feb0b6a06bc0ed8f3704122aca013cd2d1ede00a401381871ede3b740cc83cb07de0fd47f28fdd070225c2013cd2d1ede061c01483cb1ede3fbc76e858d1a5a009c0cc896d0fee1efc09f8fe50d2e18bc300860928ba3cda09fc13f1a5905ae5ef8f36827f00a41e58f6f1fde3b742c68027033225b43fb87bf2e2e3fc43fa883507d63f74b5a8feb0b5e04fc0fd893505ad04fe34286ab0c5e180c7f8402980520f4c0f482b51fca0ea41be8edd005204fc1e981ef1b0a00b44f1816b16be1f1c3f883d11fba26b42b2cfeb0b0e2f54a5043d18b220f4457743a9805204fc1e981ef1b0a05acbec89d31fba2904226837f13a2295215ac13f02d6151c1e980290d6a11cc1d481d71e6e25047f882b511250f4e7b787c5027e0f4c0148f6f02d6151c0ee8b3887a73dbc3e28edd1ede04fc014816b0a8e2f6c6c283d306fa0eac7f585870f610f4e0b5813f00522f6c6c28f6f15061a9c7f880b91bc2082c1e7c9db1e6d04fe69683cf1fca04fc0628d84827f04fc0f78028879f34b409f802903de26046c2413f9a5a3dbc09f81878186361209fcf6f005205ac3e28afb1a5900a67f780291b0a04fc7f283d3079e061c2b281b7141a05ac227845315fe29547ee9369213e303c1238fb714ae0b54518456580523fbc6c2813f1fca0f4c100816b089e02ec229843d1482378452a8a4f01120f140e7418780523614556813f879e00a46c28fef02d6151c0c38bcf1fd604fc76e81b700763e3c7ee83d5141a15941be8b008acb01d402a83899e2a0cfe0c98fb6827f05ac2a383cf030e2f3c7f580291b0a3fbc09f837d13660e845808fdc827f151c5e78feb085611cc34286af1fe22f542d58603027e160c0329327290a530cb7e87ed0fee134c7ee87bf10d652e401e92f110de174443b8ff310761b541c4833f0ac919a61cf87de830f00a46c28d2d167a34b43348feb030e173e0d48fb6830f173c1be8fef005236143348feb0b060f3c0b5854713ce3fc45bf888910621edc7ee839d0d0e061c48f8a1303a206acbbf491f9fd63fbc2c1837d16fe2224436886f284a0f3c0b58247048a2824507887b2dc5173e1e780291b0a3fbc0b585470b9e11ca334c1871a5a0f3c0148d851fde05ac0dc86b721b6278478a839f1fba0f5451a8a0c830f00a46c28d2d079e3fbc0b581870b9e27820c3c3cf005236147f7837d0cd2061c7ee482f841e3782400c6ab10d10f3e7b783cf0f8b20047f243cf879e34b47b780291b0a3fbc0b5854704063e3c7ee8ad5134611ca1e7c82f005300a47f7816b0a8e07540f38f371dba0a8475b803712c6028435880850c1a3f943e283cf1fd6062430a8be8879f3f940b589ad07363f7421183cf087a293a3e2c449141918365ec860c8543079c76e81d51e6e151c6968b73004e3f9454f89150fea1f141508de1009e088c7f886af08e60df403442a183ce3b7448a87f710d616340ea8f37296a279c7ee8ff116f608742398f1506fa436c5bf8fea805300a475b8de1006e247c7b740299ede00a40ed804105423cda4c1c3871db60a4218ec98317bd0a461488f6e85432f7405040299a5a3fbc7b78edd033224543fb886b0fea20d40b5854703f6020c050803f008638dc7ee80291fca0a847f8831d1fd61a54b828cc1017a3c5405a8de0863b32f416bc0bd1bc10a866968199122a1fdc43587f310261f742c68211042e3c546f082a11fd65c145bf42a18332009c85b82a11f6e09d416b970b063a430c7cd4be9939e37825efc2051e292f6e5ed8f6e97bb01fc1c34bdb8a8e078c79b820b1fe21a9ca32838695f73dbc2a380bd1bc22bec7f8820b03c63cda5eccbcf1fd62f560cf8fb68c1b075479b858d179e3fac306837d07423f744a081551fe21fdc4358b7e8c1b00dc0ea8f3708e60914a8180751bc201543064bcf8d6e0eac2394bbb9ede076c79b8bbb070d2f3601b8c1a97930f3c4b84bb588922ed25ddcf6f03b63cdc1028f15016a0a4254fcedd153e34b25bfc687191d2dee34286b70d5e3fac7f88383191d2dce76e8d2d153e163469689150fee1efc224845303aa18ae315862e96cb08241028de11e2a06b476d4b5f8892026a59ec0b71bc119a669686691dba34b41be816b0a8e2cf47f2839f1fd63f3405b8de113ce3fc43439484967b03146964b399e6e2ce46f08afb05212ce6107820b1e2a22347f84b039ede36140638fe495ab0df44d9858b0f6e20d40638aef0172225c7f2807b1bc22b5479b4b018f6e20d444b858b02d6151c57787cf00f23fc44f38de095ff162c577807b15fb074479b47b18f62066c3fb886b017253846f08ff115f71a9ca3242b5996a32e410e8f15044206c48518c211fae0ad42de494193ce2f844a04aef805e42441a64ad587562da47f587cf1fe12ace8518de0955b275c696498182d6151c05b8de113ce075c7438ff11e6e0f1c4c04a9f833a3eda0c3cedd1a5a0f544b88fcd030e3c54544c0b721b63782543cedd02aa065c7db4a839b0a3dbc0b58547018e11cc7f249a39ede05ac2a3846b2de600ec02994af037601d2446c1ad150d21a62d781bb254920be6c2866981863dba315c6091e6d173e3428d2d02d6)) (q (ReplayFast.packedGroup 6 0x33d21fac1c10b7654921e7c04100920ffa02cc0ad00b242aa1d4c4b90a1a1ea21c4d369073e4b6a1b0cce3018e34c20d2c07509d6015a02cc0590159068e0d28d2b03463ec20d2c1a7034a3482172c37d08d9054e1bf8bc8827f1634a598914806b0df41b04029819202f46ee4027846e28e2011c027004607a401a802709363b740118035004e00a41e5813f1a5a054c79b81ef1b0a00b417287c70fe240940aa85871fba3fac0de83a5217104fe013813f1e2a054c79b821b07ea37820a9c02303ae009a09fcedd00ca00d40118027005216ec35483bf02a6533c0bd81b31fd6075c09f8f3682a7008c01a802907de463c6c283a91bc1008e01a802700463fac1c483cf02a515963179093218d106e79b821f1fad0e261c48029004e00d47f780231fd6160c1e583cf1a5a2f840db803b1e2a16b420d8fe50d26074479b8609043618bc6f0889500a6222c03a837d0ba5106e5f08f1523d615921e7c029004e00d47f780231fd600046c289d7079e3c540138389083615966f0821b15f9106e8f58034879f00a401380351fde008c7f580011b0a0e240d58edb16790e260118feb006a009c76e83891f9a062430a43898052009c01a8fef00463fac0008d85005a0f2c99387f50f920b9404d8f3700ef01dc34041539a5a2f841c440018002079c76e400183aa3cdc30483cb00f234b45f08f1503122f8478a85ad03aa3cdc304858304363784029948908363f94349862f112222543fc87f1111625b40a985d100021b840b740798b060f2c3dc87f50fee20d43df96b50c5e3f7434983eb1fc9008e01a802700521ab42d783cf1e2a15940118079144e28d42c240798046009c24d8034804700a40138035079e3c542b28d850b5e1ab47f780791dba289c0e88f370046161669683d1074a0fea011c0290796008c2c287c7218d16161be908f0f6e03147ee839f1fc901e60148027006a0f3c78a85651b0a16bc3568fef079600b499387f50f920b9404d8f3700f241c46f0841b16763f941fd80c524a234b22b2c1d51e6e254c0ea8f3707eb3a1c1e383d384323f5a1e7c0350b5e009c3568029196a32e40d98c2302f6018402f8fe30ad22f1433e872d077e533c98084eb2e3503c62d58d2d07960fbc1fa8fe51fba5c1434685851aba5ad201ac027006a07a407843a9816e34b21a8c2e52892528209fc02907961ee43fa87c9106a0b94b5a813e81e303c476e413f9fba0fd46c240f1806a3fc40138029079607bc0eb8d851e6e0b943e387f104465dfc6f090db0ac900d67f88fef004e00d47f580f1027e34b41a1803b036e32d465c81d100aa3cdc1118de1214601d4606810909d216f209fc0f11fe200a41e587cf112e1f2409f434383a25dfa09fc02700520f2c0e88f3703ce361403d8023013503c67f8802907961f3c44b87c9112a1fc40138edd0f7234b40788f37044637841728d85027e5df2172c02d218d04fe0d880532912591ca8140f18d0e180c76e802700520f2c0ea8d8517aa530a01acff1004e03c40138ff1006a34b463b8f1513b60d0a01acff1006a3614172813f1e290b960138229044e37844908fd6827f2a2401340359fe2009c01a80f19e6e5dfc068d0db112500d60ea80279ede03c40688035004e07745b28f3681e33b747b782e51fd6066c09f8fe5006a00a41e580f081a33dbc7f8870101a2077401a40d1827e3f9401a8f6f00520f2c76e80d11fd6066c078c0c71b0a0fd45b88fdc81a33dbc0788de101a21762078cf6f1fe223e40788026868708a46f0413f8686009c7b7813f006a0d0c7b7820b03ba3cda1a1c03500520fbc6c283e91fba00bc0138f6f07962a1c3fa87c90172026c6f0807b079d03c60da9722806b3dbc1e98fe506a23dbc01a80270b223fbc7f883d306861b0c7b78feb0d2a009c01a802901e223e40298ff100760f2c1d443d39ede00d401383d3027f3fc4446813f1e290f4e7f78029004e00d41a183d31b0a18047b788f9007601540d680748c03009c7b78ad513550f4e1e583d31ede16464468f150ac308140ed8f3687a73fac7b78ff111f200ec7f78f6f00aa0ea60d6807506fa18940d28fb6868700d40a38027005216640dd83a903fe0f4c2d783d10c360fec1a192512e1e15fc37484dd1c490f4e1d48035004e5bbc0dd8599007600a465a8cb907a61afc1fd9251074a17e42fe875d02225ec21e9cf6f004e00d40dd803b07560f4c78a882f080b014c03a43d38756419a1e8c3ab10010ea67b78035004e076c79b81bb18022f7a1a8c0c71b0900d676e82e5006a3fbc8b88f6f1fd6066c7f286970b1a00a41e58ff12e2a18942d5889506fa0dfc3f8888b1fba25b42e88fb7006253341718e3685cb3dbc06882e481e33fc47f280291bc2597c2024035806a080a068d813004d00d67f78f6f1dba16340138029079632cc65b83eb1fba00d416b8feb0d2a066c4b683510fe61fdc24087dd0f7e21ac2b086330c5e17443b685230c0a181c39986db2b123fcc46088cb0e12207c43082671f92034407842d79dba00d47f78f6f0b1a0b5c78a818312da1fdc3df97171fe204fe09f831d96d220ba16bc055036a2f32013c0271a5a3dbc0cc802907de061a013cd2d1ede009c0c342b5841e51f46f040279ede34b4013819981923f92013c0271fdd04fe1028f36804f00a41f58fdd0b16009c6968f6f0796) (q (ReplayFast.packedGroup 6 0x1a1c02f40d180a2000486d8c771bc234b40ea829080bf07546c28099298500067f78cb9196a014402f8685000203447b786951fd604fe0d7822681a3000402f86851e6e3fbc65c8cb500a208bc0d580d11fe22f8476d8d2d044e37847f5813f0b9e042c10f9164827f06ac12540d183561a1465c8cb50d0e089c7f5400183f600041219168800308bc7f78051027e0344085820122ca27047f885bb02d605ec7f58001240d01e676e807900a104fe02f868504950346068849b1fe1034679b8fef00be014434380d11fd5017e028813f00be06ac0d68f6f1a5a0b6c6f0805b030d017e09f805f048607ea09fc13f1e6e01444c18f6e827f04fc028821117c23b6c6968de103ce0a4605b8d848423014479b805f027e091c7f88211197232d47db82271fd606a46968c0d063a304a113c59904430cfc618413f83f63cdc76e805f04423fc424d805f1e6e3fbc76e82211fe201445f082471a5a182459f813f078e0802110c05100f2084611780b5821608848b240799f6e06740cf821080bf3cdc028805f00f206ac0d68f6f1a5a0b6c0ff8de1052202d40cc407980be3fbc79b86090046004c0288edd040207ec0d981b1048a3fac6968ba100f20a8202fcf3700a2017c7b782271db60e1a113c05f138a3dba108cfeb180234b202fc22700a20e9c2dd8be11db605ec0bc8de100c2017c7db8d2d0046004c65c8cb508ba2cbc108840488bb34b435780bf1fc90e9e1d38f36880b06a47f543a79fe23a1c1108223114a3f5a113cfef1e6e18240288edd040207ec11385bb17c205ec696849b0809089e79b8fef1dba07ec100858d0c120144113862f07963edc1d3824a880b04fc1e59206878f0f2c15043a78046004c7f78051240e2fd47f586b9033e18341508b2c844f3fc444a87f10446378486d824b1fd61ae422e87b91a59068e0d18f691ea606a468b40298052089c68b416f82de340a1a1ce49273d0cfe2da8bf500c221ba18ec03b00aa41bc03a42118b323f8a0b5c1b321b61ab4a738c2317ea04340308617240e05ac396830d0f565ddc28683a70e7a5c6a0b5cbc50cfe414485240519e2a01447b7821100a205ac7b742199e2a08bc10c86e480a345a4121805085b743d47b7418b8d56062a16bc353210d0a9628a808d0d0109963d4862123a5089e36a8f668037006c34042258ec251b20c5c5af126905be6a980b71b4101460288fef1e2a3dbc0b78feb031e062c112803b044e36140ff8b03041e37845b484051fe20df44d98624844f3dbc2b082259ede07ec108c20f042209946f0418b9ede063c2d6818b04223fc42b082a4831734b47f78f6f0d2a08940cc416f80a23c547b7818b1a5a05bc11381ff13b620ba113c1db2aea43e20b7c18b1a5a3fbc7b7816f1dba080c1138fe507561e6c3588fdd07960b5a113c22706fa0e945e48fdc8317062c7b782db0ac2061a16dcf6f03f6084405e8ff1019237842d789351fc90ad60ed8186854b0ad40ff4227aa0620ba0c5cf6f03161b0c35d8227054a2eec18e81fe854b3dbc18e81fa844f1a140c58feb0d8616b47b7818f044a34b40c385611edd08966968fef0b063dbc76e87b90fee080c05e886b1bc2174cbc3970483173dbc0c58d2d041e37844ed957503fd062e1088ff10d5606620b7c18b1f6d054e01d954282831d0c3a292b9034901460b7833f1e2a05040b780510e660cfc011801302a6361478a8fef1dba4c9c3f9881312f63f5c7db82a505b505be34280510e660cfc0a98d851e2a3fbc0b78edd06863fac2d685830ba222244368583004602640e8862a82df1a14399802300261f147f582470d6e17b45968fe5089e2c9a028c33f078e014478a8141845e074479b824b1126042a028cf15067e054c6c28fef1dba080499387ed0ff21fd441a83c700a234b44bd8fd7044a276c6f040519dba163478a805112f63f5c7db8227054a3fc40a0816f044a16a47f58de10bee24d42cb896a878f3fbc0a98d85067e18cc76e80230eae225c1a1803b0046004c78a8fb7299a36a40e88f9b048e3cdc151821b1d0e2c7c6f083c7056d225e6c28d2d018a3f940e886af2efd1d5e0098247166118ce342802300264c9c2c687f7048e1efc5968b3101322ca4a6186330eae1db488d920f0da62cccbed8b18867f3c5419f977b045e074479b8e870496224e10c9164867f5dec78a8343067e3faa1a1c6ad06852246446878e8f2714043c9488d8a024d12445c6291e21054e0ea815287a72cbc0098a1282a7054c78a8f3703ce25ec1e9415383aa079cbbf86ad0d5e3fbc78a8f371dba3fac7f281890002054c10d8fdd296a3782437c05f1fc520c6238953f08e520065f09643181918662cc90a48c2f18642dd8edb184605ec186872d00c21eac28786171e6518662d7867f0cf62f1430c931721491f762288bb28f8f3cb412f47b78f6e1f1c7d881851dad1f3e3e78fdb070a349a3e7c37f070234aa3e3c7b70326062476547c58b5a161c2e8948329411176a81845d2e191ede7878eab033e3c123d8c61b269d1d76866845d003e466a36ac0bf1b851ad608c81130991009e11d80268c2b1ba487945ab846e18521b0c5ab06c118561198a088c0b08cc11b8b2e8c0315c4bc645fb8a8a06fca028e2d214d17664bf87488b5703240618d828b2316bc2cc85fa8b0b51f430d861f2fc100a60148d290182) (ReplayFast.packedGroup 6 0xa842a3832504790e9e2a0872524c63eb408493d5075650e48358d9d189e05146048c0704d22ff2192c2f30542004c56782a10a8e0c9411e4383a32256ec3614325804a0a84192838302ce1f941b68013159a203c564438382ce0db43f280131556004c3da833f088a059c1c184f70fd223648cf436d80262b02192c02509c61c943a7874b050e0a4c08495b9057a06d49134313867e14841ab42a1940a0c4c01282a120ae4482189c313004a0a84147836d064a1d6c4f7969b13e10c967d683a70da61bcc18189ff04820c9419f8357126e208a1d3d4ef0a82498c7d6872502120e7c1d594390f0641ac6278cc519a20f5460c436d85e60a865028313051e009450189f313fe112c12082910c522324150922526b2498a189c9f3051e00940b3836d08be4b6c1898a6d0f6a2934440844520024f049b4919126224d2c771900d1a62068450c431386da0a3c012845f0f6a4b6c01284e302ce0c4a1c2c4450866290a189c9f511b6111417e90011fee5ff498895b906250a762088cea851f059c4fb4025804a538c2a3829d051e280214ec38504790a3e01294d1070a1c244b9829d051d0e161768024863b026421584d126ae117c3ea8847278e2bda147c025051e0ad62a382ed04790a3e012813b12e653441768709143d00960128acb004a084e0098a00804b084c0128ace82d70454b96415181321f84421812f2b06567a012c025042605ac0a84285952e5b841ab415189ca0544939416b85e60096109816b218200940a8c547047a415a012c16b25b614b4240821309ca059c147828501fa314c4b3955f09ca56e41338313056a34bc71c8edf1f423ee40ce802502a2434c079416b82ce084c4f9831d01321f340b5431d971e2b8c40288c28427004c5028213063a46e41c2431d84261c4c2968167045a117429384ab05e9084e0098a0504260bcc1c2421382ce08b41ab94f5042508b600989f682d71c4c1d38a3c82cf05ac009978909ca534c561816b002614bcbc484e5235a534c2ab842b063a103c1d89049067e059c491801f061e1de20b3c9230e42007c2728fad02121de4478893f05ee198cbdb88570fae1fec066822d00ca059ca7c43b182d6004c1d897891595103e0b5801309ca46b4bc48ac8863b05ac00984e529a65e2456197890a5e0ec40b58013209213948d694d30aae10ac2078acb067e248c567865f063a13cc1ab84cf0ac22aac40b84f9152d15860098fad18f21b4c45a8a96863b2b3c19f8acd05ea0c745558fad0e4a0424af3440f80262b221b4c109057905ae1d884e529a6007c2978557085646b4bc490490a820cfc50089f311be27fc4fc824106d20db4390856118d21d84966937b1d664a3c17b8657061e437c0549263081e447442b816b0ff60f041168e312bf51586297978909ca0ec450091ad13fe534c4f9836d0482237c00f8a0305ea5e541ab94f10ef2148c3698ece86db27e41b68a048763158400984e5235a5e245649049067e534c1d88ac28ac31394a6991ad2f12412419f89ff076227e224dcba7002629ca22ec2131599106e271874e880b470c15a43ef8e2626921e3c75b05cd0e9e09491de870f29242178a68870b004c50295ab13dd0e0e296979486c3265c00988f286af2b1400989fa867f2afc00989f4863b1d7c56142818e660a0216dc35730b90ad6567830715550ab60098cad13ed0a9600989fe8543004c460914d29e627c2148c6291051086645186a2842b0f0c04e8214842f24cc5ac42138026280a0d3c0c1018e33620ccc0c51a8104e611182291a1903c60788d4b018a37a2078c0bf016e363205ac0b51ad202fc69f40b5816e03146dd405fa2d2000602f824700be08bc10c800101e2075c79b81391db6436c0f48ff11f9a02d209cc00100be075c79b8de1139e03c410c80010c1e38d410b841a81e3090c02fc05f1fe20ab4078405f80be3dbc69680010d4e0662078cd2d1bc202f47b7405f9ede34b402f8feb034e0864000821302723fc434780f11fca0e141058f3703ba078c76e94851b0903c60008219042604e47f88f6f1a5a017c7f581a7018636140789787052213a49ad413982720cca109cf6f1bc227547b78de10432000430785bb0426082433d82a11fad017e10c82a51fe2017c156cf6f00024204380405f9fe2017c6f042a59ede00041998e03061a24441568f3685433cdc186891084330a8400081d704323cda150c2a11e2a3dbc000820521023cda150cf150f42378400081d70e2104e630785bb0cf60c3409c40d18f9e0342148c3ef08e509761cd9372844f17e4273816a842f16ec85a8c2284232e940098a708357548c8b341878a8a1e94152416ba2223892068cfdf1a520e0c7ec40b981a202e40b540d181a2350a0b5cdc301763d9a068cd710182360a05cc0c70172377203cc3611a2e35c40628f6680a3166cb9440238c9e0972000c0510002008c0e88f6f00f206b415a8d2c80f301440008e3500a2008c0008ff100f23784851856f2dc901e60e8805f842e3dba011c0230002080c041868100463dbc10180511fe2085c02d8de080473b7402f8001004607546c28051036234b4a3e8b3c8047090c02881b31fd63fbc7f886870c0606c469681810002008c0098245174207546c294c3290a0f2c1be89e080bf01440008e3500023b747f780231fe2180c03c80d11fd6)))) (q (q (ReplayFast.packedGroup 6 0x418caa89379065a0cac860907525de53c43a78ee9059625cc27e842b0da65b9c2e0911d0e1a15dc33e845b082e4294264811102360194b7781f710722b640a88a9883ef2a6c5738151847609ba088c1052aa204447cf85fa825f049c1788127003e053c0b394e309ca04ec165855f028605440fb8b0d162618a404c8129085625cc23a87d5025e0f7422d8ada83ef054409394e302861c24012813b131a25cc00f814f0132085c0fb8ab728ce2a8a10bd6e1154d07de36d86291b3207dc81041518286049c09d94e302ce1c2457582171d45050e1768126825f2c4c1508af4824f0094097812720c60c3c0978167004a053c00f8143024e138c12487211d6653bc65d96ab1f5a119437389eb08da1cfc1d3412789ca053c2a081430a620094097824902ce007c99b815108d2004c5658ac90e7e049c561845b20760cfc2e38d94824f053c009812f15960a140b38025003e09240a1853109ca4cdc0a8812715560b1c39f828f0a8211a421593412dce093c6bf412788f2139499b842b0a62004c2a095911756195c1b384170b7211b433e839320da314c09380e5158214a409987e1109a4b4c5614285829e04bc232415180262b2c39f828482870bd4097c2f309ca007c0a78013004a059c097973f23f253c477486d315922b0439f881d0896050c87b833f07ba0d5a0a1c923124a2b2439090cd0bb62a048b38b1b047e19d412580b111e2373209bc013159504be00f814f0026059c09b840d15922b0429491b9025d04de0a7801f0026059c56482f300262b04292812f901e117200fc14f004a059caee82a9003e0bc40a894e3027625cc9ab813701621c243ea812f115a050cbfe8de6826f007c0a794e312e6059c01295dd055204ec9ab971d08561344178864305220b840778151013204dc18e42e1953a122ca2b4291803e053ca718973004a0aa4124955102ce2a6ca338aae825f2a94077812e82a30a4400f412f81621c243ea81431b35007e0a78025055204bc00f95dd00262b2c56191bd2d62195c54082332d89007e09782a9004a577400f814f0026059c1b082e0825f00940a78167025e0db41ab97ef2bba004c561833f02a221344788326825f0aa40a7816708ca03bc91988630fd61cfc09742e1971a55b417a42a985da059c0a7801305e61f9401295dd051e1174561873f08660b841ab80fd05510b8609483bb0a7a11d41d891fe8553314c1a4905b10961fac69d429182760a42147c325029d085e57186db042d09fe28892e484fb159ca21414f804a053c13e82f1051e0924aa8816704fe2804271872120c64de4196832b21824bbc77494f10e9e1c34b73911d1d2e15dc33e981d13e227bc4ff88db049e08ec7a5427f804a053c13e828f04922804271872120c64de419692ef0d561d3a13ec167004a0a3c0a7827d04920c4c64585410a625fdc50084e30e42418c9bc8eb313de0c3c01391eb21be5aac9318fad0dce27ac23690cd074e0eaca1c824b17ce02dc612427d851e0bd20a7c2a905e20a3c0128249055255440b3814f04fa1c5413f82c71406503420e427f851e27ba13ec9f70e6628ac50d8ab70dba2e743148a07048608ec7c3949b1f15053e0b3828f004a0aa44fb95dd01620be44f7824f058e091caee8733140627e429386dd0eb20eec219830501520f6c4fa9313109e200c8eb9065226209fc13e82e10a421ddc072814f039225cc31189a703f90be6124955113e10aa64f98167004a0a3c17a83850a621ccc4fb8c8b08560c7c24f89ef13fe0aa44fc95a7207627d42e38fc6855309041948821109a205440483bb13e20be4127903305520b84253821b08150c7e645842b0a6209248fa9591004e0bdc32b89ef05a20c7c4108827244a511c4fc95a70e6627fc45f86a0870b27cc4fb8c8b24ee57741c289f91e6202c418792e50d5e08dc6e24385870a09248fa959113de0bdc32b82d113f20eec11b80a90f810f6e23397ef0e1237aa189d5dd003e237cab68a008523009483a973f25de14043559378851f0bcc0b3831309c6009414892ef2e7e1c8483a85010f521aac8fc865721823a5c28b828f140627fc31483db11b640121edc62925de10ac2e0981d075617cc4fc89ed077608fc34e889f1142213441f946107b602dc683431386260a44860828f13f6280c50089ff2bf227d4c0e885286270a44860828f004a059caee935713f6280c50089f913ea236c26889e9085a216442f884d107a0c9c05b9604856b39641028e6c85230bcc82b802505225cfc2e084e3051e280c47088df254227fc22582411d590a4682b8a03051e00940b3831b14020a44280852d06ae134436d95e31196231c4668861108a20ac1898fc92b1603944f8872d2b661eac4f682f724310a465008291055a27fa148d5dd23a227e405889f5046e02a46e887d1048a27b2012c29100490a863ac9820804b28140128291856a0a82012c40f004a0a8420892ef218210ac4b984ab051e133c4fa8b370da6148442e88c7052227fa255c0250822103c0b389f709561d5473a89f513f23fa4c0b89f0881f1044207802525de138c2a385610479103e01284cf0eaa0a3c20892ef303a10ac207829111825dc44fc440f881e27fa2b0d79b05261d243a583ab26c5133e012841109574484501441182760a82207c7b500490ec63ac97aa864b004c0b38ac08543) (ReplayFast.packedGroup 6 0x1c45bb836c895705340a38250894f05140a9811a886b10d458b43138bfa2fd42da85f721ce414400792070ad20c4a24ec51f093a502c250d2591549127e0729044893b49645544355812e147c1aa854c87171b4c9ae838a86db03e41b6449ba20a4b9ca7444658cca43321c8c067072110be330914e885b4334332934a86e702a41b9430189d61e54923429188c614cc1a9918505221ba4180441d8da619e48bd4411829a051c14c440f9fa6080a205c549089a172cb0943ffa98e39da1fcc2cd1cfd0f7604b829518cd0f6e3438f7887b315c47428340879b19c43368faa878f147c26680a7a4da4a72034c23b12de0dac05380a50f8601a206ac0e901a90ef63ef83f8877708ecb2743b184b648521d3c0970ad2058c322945e871351b4a5287650bad0e1ea668fb6870b08cc7b0436d82be0a7a1aac3550fc50dae2248958829f1d640a7931c86ab0d5436980e5049a0a6a189c1cf06250d9e69d87590eea024c88c4355825234ec3ac877506aa0ba2012c51d004905ae26f816a85b71a1416d4365836220021a3c5dd0bb10a461a3829086af007c7f5428f851e452a1a0c0971e590ca604b94fa864f557c738412b803e3eda06ac12b01a90c9604b823c821b0e243ef4063821a018a18fc0972ad10c7600f921c8627025c3d342fd803e552217cc71f0c290bd604b86408537025c14d429f812e0a7a14cc09705310a5e04b829685e7025c17a42ed8ec61b42170c097189d0b2e00f9178855b025ca9142a984ce3d8a150d1171cdd0a4e04b88b085230d6c1a04251812e0942147c9b71f290a1e23f9212850b0a1c71842819ca630c213fc4bf1ddd09be391924a8007000c9b2425580065362129c01f1fad08d622884f0842f0f544194211803e3dba0e6c97f2785055604b86532a763bd20a8c23b1c65033e229823b019d053e469910b23ae44c43aa809702525d7487d8dc905ce0934369862303924672067c6a10d3e170431181c7019e080a093d38f07fd025e179800280fb1d8413f400380060bb422e400385da007c00189fd003e0f62015d1930e92178438c400d8cce2812001c02b001a000c0a7801302a229e2015c2ed001a053c51f812900062eb43ac802b09be03f4c16911b17a22e42015cbad25362e7a001c14f001a000c009802b181e29b2015c013005628b472b402b802639ac0938a6c8007053c176800d147e04a40018b9f304e60b45c84003801a0bb40a7802b147e000c5b6899d13421a1409492ab099a15348b180e90db201f2001c129133a268428e853b0e4a39ac5cf8475099a4aac13785c10bde17b459a8b87110a113c033887310ea21dc64383b1221620ec04a809702663c4c846838f01d2181c1b58002829f2d3c1768155001a053c17681550a3a00340e68a2311ca271ca39844f089213345178a31085e1e7a0e6ce6b024e1e7a0aac2ed02aa4a54565415585da007c09e8b5706ae1334815854d10e603948a69159233e2aaa0a7ca3b0e0e4c52081c1791f2503ce8cf931f1571035612980d4805700ac176801f01a72b1c00989fc80570034176802b01a62ebc0098a7a81a70bb4015849b00560bb45ad875b01a628f2015c10301e600ac28e82ed029e0844a5f8873229a4f7410841038056040c079814f9f5a1b4c143966922c63ff446084a105ee0f32093c4cd024d040e079875501a60bb407992951476085c9ff8b9a81e703cc0068a75001a03cc00982ed175103ce015800d01e6004c0818e6b1ffe29b2093c2551f59040e3ac801314f213544bb8aed22361b4c36d97db14d903ce01580f31cd613ac176802b0e4a003451f8b9f0e961b4c95840f3801a0bb4081402b801a00ac0798127156e467c46c917f00260c6c2b68211181e40ac53341278056003407982fd17d503ce0098a7500261474516897480570bb40068acf04ce2aac56489f30a3a467c46991311b920c1c09491d7078e182446c917f2216402c3d687590a7651cc4e38135026640ac24e843b00f600ac07987d90fb60ef2081cbad147e13544bb8b91025213543ac81f7253645dc2998280801b0034093810282871be49f5400d82861c84081831b003e13ac0a796b10019053e08180130286280c17d851d00260c6c4ff82ad304e08e494483568287040c009814310f6053cb648a5682070bb40aa801f051e13acb588721001b464c8a882932086002c00688bc80fb133423a830502521d6428e853b253a458c439887510ee073437188150762442c89885630e3a0b9c03e88dd0eea040c8164155851e0554396801f050a3daa0aac45d02aa007c09e9003061e092c7988e65046a18120aac30f051e06040a1801f04ce04f40ac8b571e6239ec72882dd10221fbc65281552c4a355474483651d1d0a3e0a18aca850b0a4c8c9426f89d61d3412ac6d322c5085e00f8ba30a3a137c07e880f12f22e3443a9401231107de28e8850839b0c14094875910e621d440a91312eba07348b0877504aa16220b3c43b0cc6263a0a1c14302ce049e009812682cf0bb40a1801f158d050e176845d0286054643d95d882870bb439995d910ea44c4885851d22c227cc0a1873f1a75053e00f8a6f20563c041c341438da65f6c47a412f81ca03f49548972824f007c4fe411181ca03f43b78972804b5964aec401f824e0bc40938025025e1c84271801f029e059c2a081430492)) (q (ReplayFast.packedGroup 6 0xc0409480690006013c17a8973099a251458a8ae919461924123940f0da61bbc07287fd0cde2b6c96a86bb0d7e13a426383ab02410376266851f253a21cc8a6830901e503560348973099a147c94e887520ca000c0278301259612ac58a8129099a147c94e887308ea14ec4a48ae906e61d6c6518af5103e1b4c1dc87fd04ae2b6a034c003009e04a428f8973099a4a7443a910b0c8e025c8a5850f0a6e41943c586d3285e0d249c6404f809e25cc266851f253a21d483280dd01d248cc5518973099a147c94e887520ca03a49198003054e0bdc965887f0fae21dc422910b10e62024180891b122e52ac54a8129047616cc46e82f116ce126c54d806902020352074c9730602128206ec973099a147c94e887520ca013c18080dd161a48cc55140dd92e6013c18084cd0a3e4a7443a906510e645342509233074d029e58a915d15710256266844f235e1734953404f8a3e25cc266929d10ea41942558879244a025c1808003009e22cc44e86d30f16188c3298ae7125e025422983bb0045013e0728301000625cc28f804f161a502c58892cb16ce2adc57380a5151a58cc0ac86d306521ff4082936715b102960c082cd02d25fe4785404f809e114c4b980e901da039428f84cd253a21fc3eb80970602000c2a380a5078e029c965823b01ba055412181591ef60ca4239810526cd055611d851f14fe2a14489890f0e2a126c03440dd8476114c28f929d10f2489443b884503024abc92e85c92ff24aec5578f1d045225ba053c4530a3e4a7443f87d710ee211404b854712aa2544576823b06d60194053837d09d201a4adc80dc814f2124239956a814b025c0018973099a147c11280a7070a08ec1ba8a93048605640aa404f92e603a407680e5099a147c94e887f0fae099c18080030026250c4a3852925960a9c5b38ae9047602641b5896f00ca013c052811b0f660cbc4088d7d1ec2481c16e97df030205da04ac51f10ea419426684870b1e0d2419e86d3221621cc8a684750a7604a4098940f012602549c08ae915ce2bb449586d70eb615e440f865926450dd6229851f253a21e491292af06ea195cb238ade8a53147c4b984cd253a21cc8a6830124d22c52180c97324b20c02293ca95297a2aa2180c973099a147c94e830110e9148627594190e4a3eb408493870242489c15e888307bb00447904301a0ca000c1ee82f109d65d5c4b9891d12323ae491083010eca1b4cbb1946d285e0c64a0c848a8a2f464cbcc878a87bb25cc92c800307ba4dec32b8973099a147c92d8c690b822a8c229823b094b584c94e43dd894a000c28f8527063225cc266929d113a21cc369914d2326145c38f8521012e0d041ee83328a4f12940018973099a147c072851786324a74439914d0a2e1486554919f1529145e04b86f505de493414f44a5800625cc266851f25964a74439914d18f22a8c1d3d2691551000e4b9925900050e8e58b837315ed0e3e1198e60870b02c44578af886eb113c28f929d10fe1f5c43b883b00ce172c62e837508160e3c9b68aec86eb08fc9f8400380062a9c0018973099a147c94e8875226221cc8a687e30da61f548ca8aa9233e3eb454a425581ca5e7a128d54f0e0a2edca934167812e0a7c46881fa819b033419796b2819b04243928ffd057e03340a8d0d51f590336084922726d5000e28f8973099a4a7443a9065095621dc41d8873229a151c066894f0006091c0a88b1302ce2aec3f38b1723aa0e9c1aa909902b20f641288255231a59546c48117022a1c9c2fd4355859a0e120b3cb1312e6133428f929d048e21cc8a691fd27ba2c5a0a8c94f012e13ac45e9535162e0bdc3f3875b270e5064931879915222b742e084a5089e5922001c0cd12e6133428f929d10ea419443c922510ee21142a38b0f02ce2c4c1aa8abb24ba42640ac825102b20f6412195250b82000c0a88d890c4615dc8924355821225cc266851f253a21cc8a680cd161e059c1aa830d07621cb44ec8c6d1626114c43c922506ea090c54892af0cae55321bacb0f04762c4c22984cd0a3e4a7443a910b03be04a446e894f12964194255809710f248941ba889d090e503c09886d70dbe2bac04983a30512080c311863f29d21a7c2d4865b10cd0e8e3698c371c2a0a7c39a813f1c350dd611d84cd0a3e4a7443a9065095603945898129129e025c9558aeb06ea3db4aa78e85176e18fca2f4375812e32147a981df0da61cd418f9509053e3da498083a30f750d561748b0e82cf114c4a7851f12e6133494e887520ca12ac43c922510fe1f5c439914d0a8e0d543f38b17139a496c2e0823b0d42059c32b8af726f22c6cacb850f06ea177456e84292132019c8b7435592e6133428f929d10e645345ba82e9a4d22c5a066c0cd12e6133428f929d10ea44c48858873102a1482066c51712e6133428f929d10fe1f5c43b883b10ea44c48858873102a04a42a687590fc64a6c07286d309062c3418f829b08a60d54547824d045e0e44bae82e915b6087c18284e9019a591455c45178a3e25cc266929d10ea44c428b93512329145e4b984cd0a3e4a7443a9131221621cc40a85170a43091c1aa45178a2e147c4b984cd253a21d4898975e8a2f025c4b984cd0a3e4a74439914d0a2e0c24a399265156d145e18c94ad157913c61868e7c878f0f1c4b944cf961e152456e436d82be) (q (ReplayFast.packedGroup 6 0x2d5c4f7405781d2042c02b8a15004a2d0400f82fd1cc608ec5a2405781d2042c02b833705ee0c340888547025d04460888025025d04465088a17262a2862074c057023e0bf42728ec501ca03a418e830d02222c4c58682ff0909044653b8a7914e208cc934866111ae489462c823514ad03a602b811f1d8a0bf418e82f7061a04444b980e92f8e2c5c0f08b0e81d30c7418682f71d8a03a453d816114e503a617b80e52bfe03a2088d0c1023d03a63ac801f05020444bc480e8850313d451041e1a3563f442258add256a2baa0b0d1ab1fa2112caf58a4a823f047c5008025160d047e02b8161023e009418683251d0d047e50189fd061a0bdc084851d140a367c98f8453089210f422788d313fe27dc4fc89f52262091c325830109d20f14828967d023e5b94ba589ee82c307840b080251e8e0c9474041e182c2280c4fe9295140905864c68056829f135428e81e080af0d9c00f8057064504be54889ed152614ac0a7405786ce0a0402b8b1305fa2c3455c84e5003e15041ad91e902d25e2427e8ae92ac602643148d6103de3c4202bc28106ce139417e801f0a820fe455d8ab70b9208fc7db82d3152a04bc9ca811b2a1e0a8402b816100ea4ad4557912d089618a4a7242818502280211ad2b50ab2292411a8a6285030d9c17e89f113fe0b342e489f102d23f1c1408f0a86cf42641b38025156a0d9c0128b07059a0d9c1b582f704665d6c7db436b859a00940c78fb886cf27c45008355048e0c821adc01f0671053e0a7823c867b27fc501833d14090d664f88233059a05a46418c80867b172433091dc8647042c19c4321940627f428e89ff13e2239c4fe43079bb236dc0c28dac86035cc4ab3905085f343bca3142f59612000c50142358b9608d2174c181156a07260b481c885cf009411e418f860a2ad20c1cf6f00023c540c1818f1dba5bbc7f542dda2fe5b5a156c2f10c920a443ca96f885372d9c3b0854505e211e429a84df08d254f4308838c85230064005814702965564050864b03f50a0e18389f084af08fc4ff422986123dc20f0c453094907261198efd10e2308c6108f251f12088c6e841778892114c52a4155808e0ef2080c4e12a0d03b61f4915e81d3296c53a862914f5035650289f1257a280a04ac419138500ae08485450e5a4c044ec402581da0094015809509aa513c4f28a9a804b1d64094802b012a135494b80252bb21534369862310e621d40728815221634ec04980e901aa04a4c1695d910ee211443a91312216135428f8ae7155e49741b38a8481d3025404b84d50a9a039494b86d30056000c26f8ed101d256e206ac24701a902560948095005660b457440e9935a0e1a06ec0fd09be56e408484790a8a3814396830d13b2414c1d885bd02f63834416829f0e0603a204ac02b000611e426e80dd21ee0924831872126f2554432b810115d625344a78abb154e496c4e686cd012a0be488e93cd161e262457b96db1522433434d8adc8203037401587590252000c87b824926f2418c17b95510e42137423c919524b61b4c88e87e31312230440a884d05ce07240808901273a02548a886ad125a24c4663892682031f8c465917f05ee0f5c4bc960a81e7435444183dd0241037606e80ed825200acc168aea81bb04a400184dd005660b457680dd01da2abc8918c0f153503b6a0c910f1e122b4206ec129305a2d6c57340d585060a6a034ce4b04d63932027c23b1cbd00ae06a802b154e253c4a68129000614cc28f84df009e2c4c26a887d10ea21dc885884522f604d4072809321e2376c24a91890ad60d2436993b301ba2aec325965327a60e8a027c00301aa00ac1ad84df129e253428f854706b2013c58780690baa10d4148938724c62b740b28a910b82221422784d300ce21dc41d8247249e5b4422c8af6809f035401580030a3e114c4bc887310ea21dc8a6910b107645ec07281e121e20d2456e84d307222a4412182e911d6418a015c00309be14cc28f84b5009e13542698adb1252249c076887512f2153c56c842b087a175456982f90c6e00ac96286d32bc103b68859131255a101c3f140d581da000c07e853309be12541a490f1242e1b4c06a9827012e2c4c56e887d089e21dc9d185c10b9a091c3258a9102b203cca1340ed800603f429984df21e2485c369982701d903ce0fd809d07d61a0435e40ed809e4a5c19040d58a3e035400198270a66485c36980fd21e2137c24a834901bb2c4c5878add01ba133a06ac0030a66137cc13921701fa1b4c87880d481d31514156830d0e5a2eac4ec95b920a616fc8d8837a81bb114c2e393a310ed035602787e3177e262c4654095855e4652034d0f7049246f4aa8835b232a496cb5895430d5a1942027d16306461532001c97300d20c0404a84cd0a3e4a7443b884510ea4194001804f094212749198a9529560bc43248b672df22a6c36988b3285e1cdc94c80e50692122c2e0947b14f90256034897300060c04965849c80d302540348973099a147c94e8877108a21d48328003009e328c37786d3048e192417a84ab2ec60c6433792d52a5e1aea04ac0d50a3e25cc266929d10ea4194255800326664b2c0278069012e21fc3eb8877107621144ab8ca30c925d8c12386d3199a227412c810901ca05c45498233012a2b7c1c4906b1ce62bb206ad21100d325cc18080d501ba) (ReplayFast.packedGroup 6 0x28120a1c3410ae215f4113411184761c4c26a845306165574088944109da48e4277851f0a3627d43cb85c113da27dc61689f882833bfc00a4123976a048a09dd5190832189a097c2b32601048e3ee8bbd088a2f1a08fd1f724d10446229842e809f56fc14e80bd01863532012cf0b1a2206747574015802a013c5018025161103a62b885dd0e465da2071c7ff039d013e00a804e81bb50d48be847681ab1774b4b40cd80d6048a02ac0f701c5005600f97670029013e02a8025019a013c00a8b751e8e0b9c0ac811f01ca03a2027c015009e056402a8025031e0444072811e809f015401280cd002a090c02785ef068e54942f782432d6203740f986bb0cae2ad455088171615013e02a8025019a005412180dd009e009406a823c809f0054066824300aa00943668ab515422c14127804e81bb08f492d83391f6e000436681b5022a06ec7cd8f1513260a8c5a640cd80aa033400a81591d820bdc08f80e501b9047e75d833b049a1b4c14c40dd852e037414f4111831e0564074c31f052e0376369824d07ad033602a82e720f601540128ab5060a14ac5838aa1156a1b747dd40578b7616e435a81c480ab005412180cd00ae037404b815901d217bc9a5814318d6070437d86eb00aa25cc088926325d504469a586d3048617bc0e082910d761b04311864b0c7210ac3ae811111fe2614a9641118a464fb443a9065226250bc986888081d327f402b8111140903764fe812f002a03349a586d300ae1194502875503ee134c4fa4057819a00544d480dd238a5ac44fe8759140227c428e815904861354aec871510ea21dc02b9131108a03f40b3831f052e430c1c540dd819a0054b58812e819b03344fe89ff08a6556c439914d023d03364fe80cd061a0054074812f061a440408480e90486025c06e83b112e60944500930701ca0c7a074cec120c503360668a0513fa27fc07489f0819b00540668721219a27f44ff88e111be27d428e84530476152443c922524b627342e085dd0d42195c58d40cd802a27f44ff89f1140208ec38a8305139627bc04b815900ae137c07e91650541015e4b9852302b2090c4b983d90db654942e081610525005602b813b028200540664141802a27b206ac097065a418a00ac057002a0cb4198809701aa418c1739063140a27bc0b1814113e20a0c1628fb882c7418c50282570451050627581091ffa3eb4a0c80f281ab005404b801f01aa0b9c097c9fd140627bca278a0081ab015c00a8331012e007c83d80d5004a0ba206ac057002a0cb404b82490f5612cc83d833106b2050200ac05702760052015c72309ce590200ac02b00ae005406a8b75025d058607289bc8057005402b802b045e19cc06a802b13b2590c5f0805e8057005402b802b025f3d1c2ff402b802a035402b8c6d135200ac06e825b12e60944583823316121b6c7b6402b98da3674015811909d217f40d14015804a0052053c0a71619035600a8057004a063c2ff401580ae04ec00a4061830a342a00ac06101aa005409787252a6a506462f82f70b8227f450189f509a6019c2278f030f464702097c9fd1406044694a8a00802b015c00a806101aa0424088832f025e13ac392976f24c63eb43de82bf23662fd486a9044825f27f44ff8a0108a60cf2088c23302221c942758109192e32549318fad0f7a09bc96184c921aa09742fc411186660bdc500875b263a23648bf89fd2bb2280a06ac01514090186030813b00ad018600a806109d6035412385d502f20e3c4f840d5940a27f44f88a0301d227fa030ca0113fa135406a401580ae04ec0978b7513b231b41869783135208cc500811120f6590caa8836504b63b6c11585bb0a1a1da400a80610cfa15fc28c831302c6282c0a7cee51f8e067469a411196ea31b44d4811101ba096c4b98251029e1b6c17a414f96ea324c01584e914163e02088c30d04925ae432b8a0313fa04444ff412f80ae04ec0978247052224040a784eb117a5ffc0c1414f82820d544f84141839228a2097c0570a8a04bc8ca925b186208cc0a0832f029d05067b08be5192a5f7c68e8113007605020a7c9cd24b6465439084eb21fa5c94831850d0ed216bc852867d2582043c47081aa825f0c84500411fa4d22812088c5c9029d042e1858b0a81d3114c28e89c680af015c085835b13da03360128a8a80af015c0668441019a007c02b8335063241d427e8541003e13acab1833505ee4bbc280935305fa3ba4923925b26f247e488e85f90cae47acc0e979b028a04445758abb15ee2c3c05480e92cc5044608880a9060d04465588ae115e605a444540e9af6610c2066c11100ae03a42788025047a08cc066411180ae03a439284f1021204448f689fd140608cc04b851d13fe27bc502830908a619843ac926927d2102c46c897313ea45fca9c854b17a627e2088c9fd00ae03a4aa484f10e4a13ac08840cd83be03346229159259e00e4392810909d64c0496181a50ee20a244af4111940627fc502926908a6234c46b9131244a59a491191a281d303a47438025064a3a1c04b805709d6491c73e925b094e0cac5f240e99406044402b80e9048e0c6419b40e9940a0c24074411180ae13ac9238e7d2ffe044404b832b094e3e4a088c05709d65ffc95189f081d31d544fe89ff13e21474229913f0e36233c46a84a3099a20344538973058a))))) (q (q (q (ReplayFast.packedGroup 6 0x47ca0aac109237215c43978173057a0554ab280ca82ab023c397810902e60af42b891b920ee05540db956526e505562b384df08f204241cb808f048a055439790770b721504a1b8173057a0b642ba85730ae215bc8dc8535038605841318017062a073c3b0826482c311b40b5908a82ab137c329846d266d050e540801313d90506b748f8920361a64809408f811e1cbc08484df237214d423c81410b7a16ec0b985b501320aac0a1874d1952335c6318ccb04ee326a0a1c7830d7608320a0c08f0e5e042415f857123720af4ab291f3065a04d600f80ca811f023c29a81350a0e1e3a09dcc41188e083c60e4135811e15bca2f847909be042439785bd0ae246e429a809905b20af409a9565021211e426f872f09920de496380030aea15cc05e8535092a587c1f2972701c214543b08314826b137c08484790b7a1cbc15e808f0ae215bc8dc81ff02634b440e74127824e3dd47be86891efd049e09386930d1a3e12093c3db1eed049680486910d2e405a088c68f0d32403a047c4df08f204241cb80bd237214d43248653011e02640ee817302224b1ca1b961f2cee11b44b24111992e31f41028c70811f194c05e810909be14d423c808f03c60494be981112b35049604786530c9202f408484df0a6a11e43bd812501024b1c811961e824b078c64b8c7d29ce082c669408f8ca607e404786530212137c29a8479092e5f4c0aa8111a58e141c3c6408f817a14d43bd8cb909be11e40848397011e1cbc2ba8573258e132428a961f06f2023490240bd8a6a042405e410b8a0e14d43c740f384ee3a8a05ec4df017903760588df6819f22a415e40bd81f656f204ac2051e15015e29997d280571c8c8df401b815227e200ac53526a9000e00194d10029000e02b80030e4a0054b51801b09d631e40848fad005650649c485210baa03cc72494068057015c00a84eb0f7a498cb55810905e2025400e946d019e13ac08496ab24c61ef400e8fad0dce31e4178802b27aa40dc05e878e819f11cc0918fe4817b13f42758725021213ec264926325164b0cbdd9565073641aa00ec50d0a0e50dc9404003802a015c05e82470486000c37a82ef24be1044327863d03d2050a001c01d028202f419782470036005402b82f1019e1bcc0018398819f091c04a801500ae0bc43c5851703d2037448c401d817a090c123801b002a015c17886530f165b9c329878b0de651b404a80cf0216051c00e410b89d61bc437987650a1e141c28686530a6e4a048cd802b04de1d3c23884c5020e04142d784292e4e545409340cf812a1e2c37886f30a1e14dc1fb83fd213e4e440159281003b00744c98918817b006c00a82f106320cca00dc01500ae050417892cb054e1d845b3937b0e420cbcbce86cd2326317c4e682ad05da4474067810b0f0202f4239846f219a27ac00d9132817b4dec09d8761223a1c84bce89af13d641c489981fb219a21a45d88d311ef602f46f6410b8ec20bc43c785c3206d033e00c800b01425562001c00302ee29444f88a05095227fa053c10504c1015e00a94d100ad02962288f7a81474a04a4c409989be427ca5495432fa5015e04c80a3160e04a400a80572596050417880030a3e14d458a83730eb60c2457a97a1305a459409a8ae90476024c32996531619028e04c801500ae4b2c17880a51e8e029c38980a3048e19241489763199a1e2c369893d263e08f446988d523720964832884512e605c429284d11516122439b873b0466064c2e680e50b823bf456b904504561aea051c7130a7e00549658f4702122c14971823b0cc23f44094875b047a234c46b88d915ae46e488587d312e611d429288410772028c572844b241609544ac40a382822c1411d893b012a005432980a3019e414422a841516c2024cb93849f0261033e058867f1bca0cbc6e740a3814602a48288af0814f005402b92cb013202947a382f113be277411e80a70c925d8c666825902e22d0c11986e4814f005402b92cb05e23d1c5eb823b0dc9029602b801525960bc4001851f10fa14d48dc887310ea20548a6910b014a5d8ca2c82f70ea64c74554917b024a09ac7db40a5802a147c965940b10fa21dc41d884510ea442c00184df0a3e2c44229812922f660b40728aed21e2102456f4099802a015c9658a0113fa005417884d5014a091c32497630f160bdc3698a050e2650f439b85c10d761b0c32b842b01321e72052c4d5140a27fcb28926881330b7446c405780ae0054a688b07156a029c04c810b063208f47dc8ec1059a2a2a04cc141002a534455a82f1054e1d845b380a5065e2b9454586e101322a844c38159160a08ec2258d7d1ef6481c89d8472814f015c794801480af005402b80cf0006147c0b180a710fa05844398ab724d62af2067c057002a04440b189fe80af050400a82f10a8a0a9c3b08b67065e015c0a08015054e0cbc5b3876105e228044f889f709aa5b2443b8845019e27bc4d893b312e61b4c8e340cf93ee5b2443c922510fe1f5c43b884513e202944f6871509aa238446f8761130e05641b689ff019e103c32b802282c70c64bb14057800611e429a91b909be42fc059878f0b860a6c234863d2ab2474c2bf8023223a015a0b0c161161a226c58841618a3e114c0b089c7162905864bc8877108a21d488591b90a3e1354293841d2765044650089f10222) (ReplayFast.packedGroup 6 0x46e76a81a681d316bc15540d78ec24a3a069c181049502f600182f30de21bcc04b80d72dce029c36982ef01d207940a2815302ca02f40028bf3061e3cc40698f491eaa09ac70c40d381ee0bbc06981771a46063478340d3803e046c09d84cd01a504ee45a82ee82370bbc00f888f058a093cb6e818d1a3d03a604b80d72dce03a207bc2ef13da06140099147165503a6001830f1e623ee447182ee81af029c00182f30dce1bcc0f992630e4a025c8ac95651c922fd41b440ad828a054c09040a7812e07cc05380ad01ae498c13097032f1502b60f982ef023604148ad80db0472046c0f9810522b603dc06c90412daa005c27580cd048a029c01c80970b4606b40a880ad04fe5a7c07486c702760a1a13fc12d0f0a4e2413f86ba82a300e40968183050619b435d411b83e613ac0668245014e025c096800302a2071c038811a82a307cc27580cd012e04b4001815b02370084179812d088e388c9cb40d7814e07cc01c80d703ca168cbee811b121a0aca08dc097025a000c17986f30f0a38a413f8c5e81af07cc11c82ee814f07cc06b809702a21d148ad9117014d035e0f9809705de046c0c186f301ad046e177809702365bbc4c940d781ae08e61ff8e7e81af056cb7780ff01ae41020f9c01f03db000c09e41a383461a4434b901e834740443459012833306640d18f5d1e9e09ac70e41a3834607b41358e1f0d0e386a0f6cf5b0d0e3d7a0d1cf510d0e3d320ccc1990d161a547208fa504d63f120cccfc3033209ac71f868f1c8906667d1868f1f5105c64c982ee807300e4324818282d7030405d8ce082cf02fc16c40c99a8a03240cc406985de007c09e806882c3059c72e4039830607cc0f682ef012e007c00187830efe194c31e827b04e205d46ce956522fa1ca40848309099200e4c2c89b925820e4c0b0817080730bbc3c1827b012e09c4ab2857122fa1ca48c983090212367406d817502d6388c07f803921ba068c96083c92dfe1e1a0d1c5f5038e0f4c11c81a316610c2613d811701e505f60178003215a120c41b87cb0136004c0be8b98860b150cae6417182e23f02180c4052b610bfe224844b1609061600f8a8a824b0614009812485fb03dc01042f5803e04f2177c003012e0ba654b82e7802627ba16ec20b0f550b6676a8d45016e35d2093c58b219504960928a5f086e2912092c44d0876290a048c12701221a5409242338ade0f0411942c183761b0a15fc71f0e46083c0e58790857313ac0b4912926bd05460a8917c8567000c152c2a515910abebc98556855b0a043a642ab8c360722059c725048e0afa00ec0b3003900560598014814702cc05142a781665c9a151c0b307990a860598b1a853b02cc590429b81660aba011c0b300450a4e0598faa850702cc75c42818166466a13fc0b304fd09de05989ea84d302cca964265816649e212ec0b3253d096605993e284af02ccad7425581661bda128c0b30ee509360599536848f02cc46242438166314211ac0b30ef108ce059933e845b02cca494229816617aa113c0b32799083e0599280841b02cc888420b8166474a0fbc0b32319078605989be83bb02cc31d41cb816640da0e4c0b30afd008605980208357067c0c48d5e829f053c0d5819f034234920d5d2411da50696138917d04f5068e5938b2b2c7e2ca20c8c2c505a62daa0c7c22d158106165c28b83172610dc5d04069830a5c2403441859bf637f41348df88307000c1794179a04e09c20bac175195105de0bb8a09058a288a0bbc2cf0586281a0bacc6304ee335a0b8cee304ee40520b5cebf1ec209dc7c540f39cfe03cc72a416989d61d320b3c8ed1d21058e6ce885a80c316ec3544025804a256c0c8806082c3058c0b08433087a2f1a0b1c43f0896114c5e04161979611245e1415580262412096c12d0006248a096c01311bd0446280947e821702cc0a5865c81d74354ab286cf0f210146059878b00a214c42719732819f14c4ad340bd89d64dfa059c003124a004c4704091845e044409240558e5a0424a858054811f2e240098a5280fb2d4c1698b2c80ab381400080550ec214d423c84df17561cb42a292d5011e41b433a807d050e04b203ec7610e5a381426f800125961eac17b96a3012201f48dc80b313e627f44f78a0105a2393a059c7610a6a1cb496a8e0508f2137c5d5800125960154047860f0f121b4c33a96a3012201f405991b900262b1c54b8ac315962a0428f843b09aa58e2059c72d1c0a137c00092cb012204f4a10408f8cfa0dbc04740918ec214d400f878f217e02cc9eb92d4811f137c05980eb0afd01f670280010e5a0424a85805500fa004c9658ac880fb3814000872d0212542c4ff80558ec24b2c03e866b05710006001800108f2137c08492c7072e151418a80b1184e30ac5f188f08003023c26f8571017a46e429a815500020154ab282632c3e0f74964813d0396092a02ac08f09be11e408483970e5e15d42b980bd019e289416085050a1205d405880550042042c0f581d30121042e0aa808f0002042439780cf0496192423c84df072e042c51240cf80021cbc08484df08f20af464885bc80030554047872f0ae202f408484df2372000419781612762033c9dc4001a9a20554084872f017a0afc83382f100010586197956527710556047872f0ae204248dc817305b20af40aa832f2aca)) (q (ReplayFast.packedGroup 6 0xa545cc429788f2599212cc259052e000c14dc01f027a0bbc86a8238852f0bbc001801f052d04a609489f2852f04f407940fb81f60bf212cc2ef04f605c600181710b2a025c365825f026a1c2a09bc13714750206040825903f904ee09d8a3b058e288a14ac2ef02522b14815905f248909de177801f027a201a139c0910565098e0108259811a4212000c6fd0dda00040e441a383463e1c7c486891ef508de13d82ee845b13ac06a42158da60c7a105d46d0ca622320fbc53109c6007c06a80510dce028a0d7d0492526115c96d939083570bdcb5c8f30824b04941c08ad88323183c1054187ae0e0a5c164413f8d9208b4000870a81d336540d58d5a81131c9420d405986f25432015c02b059e0b441618b228057064459882c7163d009e001821509c604b4013824b00b243f4a788721049600ac18795b924c60424b50980e80b31c843b3876904861d3a015c1bd0e9d009ea78812d042a138c00f802b004e13f4280852f26f2016437586f9044e45c439085450e9e1ec409f823703fd0166013850126f200aca78801f00b20224aa19133000e1a02044c4e30e4201640c580270a5a00ac11a850126f20a7427e8215003e151407481ff20e202240c3418badde1d3a0c3c1510aa614e2044c41f01122642074c4e30e421d3c02c81af004e14bc02c8041014201fc00f81db21f1016601580270a0209cc9bc40278056007c01391710056007c01381fb0406020c9bc8769039d009e27187210e9e53c42d1826309c6155c0158003025a0854390801f0a8a096407485dd035e0a840fb818703fe0104040818b00b209dc0098027300509de478893f1ba1062ea6980a0830f1ec4209818681d303a4a7885a3025a138c2ab802b046a0854390801f16fa24e42b882a1217a1ec40c5905481d353c409685a30dd6007c27180030056155c131829501d2072412c8545053503a62b7876905420f4407481ff008209540904263805608d4a78812d042a007c1d4973f0b2a11ecb60826302b201bc30c4273803e45c211ac01f110d00ae01584e30e423e74a78812d042a534c8fc86e704ed00ae01584e30e423e74001812d0a8a1d3c11a827303ee0a6e86f943684e7138c390874f042a4de488e8c9c8057138ca78812d075200ac71542638c36183c0fd4237a92243e210ac2152bba000c47880b1003e378210ac31b042a17b48e88501182243f210ac6c52bba1c84271801f046e08542718263261e14049bc86ad26f9098e35b937c846f1b14390852d11fa3a0c096829a842b004c5b782371eca02c46e180a9042a293a10bc61b0d7501be10b806f063a427a037c21708f24da425b84ad00de06e40db83b508c2079402f406f84c611e410b9369028e32d40f8803900de39a40e2406f8a1611fc27e83a100de0a9c1fe4263842e06b4024972f063a4c2a10bc31d062e09ccb77826303b231ec7048d3906fa085a131c2732dde11f423c84b9095a098c2d18e0684c709cc01d826300e6167a131c50d09fa1e4469c8003095a09ccb77847909721d1c190847f08fa098c17342739a720c9210bc03900060bbc23e847f05e6098c3b68319064609cc3048216864b12ec835427397f230541398c06864730f4667827319410c666618c3b04e6327a173c31905cd0c865a88cd4863b025c65a4319987232c41398c98862f07c465a43139da63bac39a8ee4861b03f4c32429f853e11dc16440e788ae514c84580e6861737046de868d1b750c26abc81c285b30b9c50e42c980060ba2132c56f0aee099213fc649048a612a10ac013063609fc10a42338ad208ca059d78301650ab609682ac82770b4409d411b8856046a0b5c0bf02d508b6096822c81d3052c07442ab829a1b2c0e441038302040a14ec5b70c010a1e40c82b282db007c0b6427f86962972132c265049f083c3c742159702004c52141a7813e09fa02ec45f00ba059e297818c80bb000c02e816708be4b6c562405d8006059c0d3805d0f6a2b2a02ec00302ce2b0400195dd001a069c240800300ba059c22f95dd13e62b2c39f8abf09ee1114931831715560c2c7fa93991b0d069e00182c908ba1b6c001816713e61cfc40d405d8006117c02e86ad030a063404484ff2fc9017622f95dd003e01740d380892a2a103c7018286834f117c0d3824f0845069e262805d003e069c20780070406518c25894ca834f117caee8e030309017602e859903b6059c22f95dd0a8e052c0d3829d00765bbc10a82ab20aa1642155d04f07ba0d1214ec1db08be054210ac45f0296138c0c2861b0539069e2f881bb02b208f40d34151819234c40a88214834f28c451780c92dbd059e0b3805d88be0224055805d034d0a1ebf2824f89fe06320d3d32b2dc90636272855682cf0c6caee800d05f6093c1b781a700260c6c22f818d02ce4b6c0c286572f02234c8328a03031e27ec4f4833e82cf0bec0b38212842b05ac679418da7ee0854340416788be061432b824f06de063426181a72bba4b6cc38801306364e242d5800d0706004c0b38a59149629ac2228f72831b093c1b7831b08be57740ea82450c3e0bec18a84250d025c640c6427f82b6080a127c45f0c3e108a0d3c45f2bba4cdc0c284b10ce216120b3c755220503260b380c8831b3fdc69780c51b150616213842509624fe20bbc65307f5054608d8ed51a6104ee00982c31451) (q (ReplayFast.packedGroup 6 0x279c0628e94807f087472c90db1d360684343862c806f00ac007801f03e207cc0c181eb00721db472e8d091caa39b4ae48e9f122a16343fb87bf041240f44e48da50d2a1a2c34b83cb1d363a8465e8e948067220c4c9402b8056045403482ef01e601a4001829b005700ac0018c4280570bbc034827b007200ac0f5800f00663cbc6538ed31ec23f2c30481830efa01ec0cd803f1f8d00ce01c806905de00cc77382751c8d00ce001807d05e601a4707802b03d631840078eb505de09ec4c98969007200dc3b687850efa0a1404080a107960f841f28e3d1dc200cc2c58127112a423c1a6837f1dca00fe01f817080fb01a4177827b005607ac00782751c42384461f81970c12060c3be807b8b1a0bbc034899304f600e401581eb006e1db43c28285010202841e583e50c625c4c150406983e200ae015800f012e35bc03d81e5007635f41028d67035a550c6cc8069015901ee0158d8105de356c13a8d4f00d304546ab402f801e00ba015c02b05de01a44c98115047101a60f980690056029a034c02b05de09ec08a80f2805f00e40fe402b820601ec04b8069213e00ecaa1809303ca5bbc00f802b022a00bc01f807d012a046407b80cb09321a541ea8f8b02fa388207bc2ef203a09e4721407d820600bc304802b00f600ec04b806902ca160484f809303ca000c03e8094805f024c0f2803b0056045404b80692a8600e4177902101ee391a015c10303ca025cb77803b007201a484f81650b0200ac7368e9f1d363a4c3048695005e0f542b2402b8206079401d809700d20594015856718260ad2015c069012607940018097022a00ac04a4103801e025c01d80692a863d0c0f2809305de397408a8e1101ef09e404a40698126079400782ef012a03dc63d8f2518fa397408a8e1104f209ac7a18f2b0d9625a40348103018e3cea034c115007e04640398129176e01a41454129807e04645db85330929040e04b8f8f07420f9c1ef87bb0a2a00fc3be949481ef079407b81f31cd903de10281ad03e6396203ec03b012e550c03e8115019600bc1ea90950c5d032e177900704f238ea04ac00f012e3d84797803903fa00ec04a81650ace08146098f0a812b06b404a40ad85de384c6a740698a6a5cb2007c069007e000c5658069011a025c007823d0a3e060c001812903b20bbc00f94c510fa0a5443a910b0266039424b80cb2dce0c02046c00313e501a6007803f0539003e007813503b2074c034895f026d01a6007813503b2074c0e0400f811a159c097856b026a060c0818761012e38b4340800f25a2388c0bf822b0e5a01a415d408d826a060c081861b0ec2151404b80f70c3e1a04007808d1e8a388c056822b00d24baa056c14303b205d405680970306040c340861f0ec215140468f451c46186c07b813500d204da0bac13503b2074c4af41438306040c34087610a8a00fc0ec803903a6025c3c28297010104de001814280d307640e9800303820ac40344135807e076412c412f8206186c0c18039025a0b9cb61410383061d84ac887a90e5600fc0ec803903a6000c12c81030d760114a9283d2808b011480d90190d163e0a07bc097025a092416e40ad85de025c0d24045ae023e1c34386951f1100ae056803f015a004c0158135008901f6056804509be0bbc07b840104f501161778013026e01f4169804481ef004c0158109015a0bbc07280f704e205d403e8479033a2cc40798115025e00920cec01305a62a0203ec2ef003e004c09b82d300fa3bdc59540f7815a0bbc009909f0c3a060cc2c8289026e3e9c169826d01ed02b60098fb7040e00ac08482c9033a02b47f982791c6e18747f58387166206a469681151d0d02b6056814509be2edc6eb419d9f6e0b2476e8275033a38da103c2070a8e45a2103ccb519723edc009823d004e1c845a98a8b058a2ad47d6810909d602b4980977a833b3b740ce8fb6805700ac5a58b19059a2d520cec0131d0e0454696819d150107de329878a831715c42b5820f163905e600f808927fa07da091c21703fd035606a820c81df007c298824e817b08dc14f40a785de4354700404581de2caa01fc0bd007e3eb4275809705de464c3a491070e3e011430e8178808b0bbc04b81212dde097c3b5403f89d60bbc01f80a70e92441c09081bb04f500fe053803f05de025c7d691930e921c7c0dc8178807f08b404b812d007e12e425f81830316081c3a186f3041a071c02280ff01b208cc8188122840f060c116812d0e9217a410782070a0600e43c44207812e1d242f9812d007e1c7c11681830bd2097410789b91c46090c9a5818b26c612e4178812d003e081c23983168317060c01f871f012e1c94813822d05de01cc03881230e9206ec1384123897e12e404b812d003e1d0c3798785041a1e0c07f80d920da08cc35d847304e500fe0c190cd09d61d2c1719389045a025c09693db0f0a08343c1877d1c46048ca6082e1007e095406c818b20820bc4103c2070466408a0c5d463022a48241e0896107ed048e275874b0f06025c3c290cd05c64f6c9c4801f063201c40c588552cde03fc001812301b609da18cd0cd09d61d2c17187830f0a4e2400f88552cde0c5e0918fd485fb242448142e78dda1bf40e442c7aaae445a144c2892c510b0e07d84df01990a869748894853b004c1778a052b56280214ac01f0f3e) (ReplayFast.packedGroup 6 0xec02e8156829b17bc0dd9083030d048e22f818c81a35efc11e86c525b656ec0a6408988be1b1404493a5047a4b6cadd80d08173157c2ae84b117f5022605c864503ea022205cc6390c8a02e422f84e52e3a155c08a84ff017a061c9c282aa81731914362845f25b61d04aee8541028e07a4360867104d211f4b8e80b921361ad438f87291d92048a044c45f25b61b143a086490c7207bc36086712e3a1ac40fe811507ea095c0e481870112096ca4e415389ce2d72091c1f1042501be23c806f0f75009601286492eae048c01c82c902a605eca0c81a482f7192401c975702a609ca077c5310412073a012c003024613ac32480390de61bc4bab812d0baa04dc07793bf028a39240bd802484e7192401c86f32eae0f7444c864900725d5c136c033059106960d296e713250696b8181150349048e09686490bde0a0c1228122828713fc287814284cf01cc11e42138426099a135d2b50479099e0018aca84cb412411e425d877e09669d7823c84af071c08a80bc8497000c1254217842e09565f0814e849f08ec04b4239800608e2126c0030621092637a8051825a014211ec003067d08e61258096846f019c017413d800604f20a6c14d005e0e0401f40c3815a0844061802e8463004c530413d827a00da0a5c14702960042115c20f02a90896001830e80b309f402c80fa809b015c05386870099062e121828102d1045e08b9677021e16f2007c00f0315034600780d0843f003c4484123801e048a0c3c00f030d082e007820a842f003c3db41a7801e069a014c00f005108260078264840f003c2894205801e487a101c00f057d0806007967a83ff003cac241fd801e0a42075c00f01d50146007805083f7003caac41f9801e51ba00ac00f0029028e00780a283ef003c20740ed801e03b20f9c00f054507c6007838680f3003c03c40b9801e02e20b7c00f02dd07ae007822483cb003c49c41e1801e44ca0eec00f05510766007829283a7003c70b41c1801e375a0d7c00f099506a6007953c834b003c5a441a1801e07fa0cec00f1999066e0078fe0832f003cb7a4183801e080a0bfc00f2c6d05f6007960c82eb003c5a34173801e291a0b8c00f28bd058600793fc82af003c0fc4155801e1e320a6c00f1fb9052600787908287003c3c74135801e3772099c00f1bbd04be00782008253003c0fd4127801e3ec2092c00f1ecd04660078d828207003c67140f7801e34a207ac00f1f5d039e0078e7881b7003c6a140d3801e33d2059c00f1b8502b60078d84814f003c7f54095801e3782018c00f1f6d007e007820f03ba487a008c00f0ca6029c00881fb00060f2c3b68095003e202c71b80571dba05344e48031051e02b204ac00f0a6e194c3c780a70022080404f809d07963cdc007876d01961e2c1008e3700ae3b742c689c9006222543f8821f12da055c6f082672e0e30d4b738f15016602549fe813e8197003c7eb40ad912a1fc4069896c814f003c112805b80060c52026c00f1fe1007e0078f368023003c329878b001e029c3298201002204b4001801f013e07ec02680ff0496000c09e809d0585013600786530402027c00880a7025a0a9c001801f027a027429b86f50dfe1bbc146973105c60134066806b0962093402d9089038616ec051405b801e194c0018201027a02b4418805b027a0c3c0b040ad8e1e039a026c00f014e194c001804c814f007c0079637000604f4329878b062a435416f4063801e07da026c24b03f5007e00780030d8a194c11a82a5002208040fd853704960c5402680b10cfe02b400f810f022a139403180eb02060ba400982db18c9018e3b187650a1a194c11a86c50a82027c04e80630c1608c437a81e120921cc41844063829a362415390970986018a00fc00f015a1d8c3b28653046a000c18a820103f61b141258011013e027429b855d07d6007c0a690d51b120a9c0f085a7212e06f49b1401f801e194c1008537002215741f580ad0eca027c07b80a7025a03fc000801e814f003c329823500061b1495a81fb0496029c30540ad801e194c100809d013e0fb2026c00f00061b1412581810ca608d418a809d2dfe027c22b83bf252602b4b678b25178a04540658b1d308e42ec17190d51d4a099c1be904d080a02ac5f78c5b009a305a065c00f0eca06bc0f087c7053250d41744011801e194c10080cb002206bc3c54011801e032c00186c50ca608d40088201013a02bc33f82a501b603d4081801305b623c46fb4103801e19fc1438c6505b103de32982350006003cbeb40cb801e089406540e79e620c3c6828e8b024a3a22065c0db0195017e007805e8197003c001813d062a0b7a056d2b50d8a039a053c1090dea092c15280a7057a1cbc12b80ad056e0bdc0658013133e3f444ca40cb92163f4447740ad82aa266a053c14902e6095a04bc00f1edd0256007897d1db9024e0078f148103003caee8003016237844788013003501f601692ec80f70df417140698b2a0aaa02bc00f1fdd00fe0078fe48073003c3c54037801e3a1a017c00f1a5900ae26f948d04a9007e02b80fe801f000c17a8183006e355c0158d09001e02dc6d2400f8eda00ac68480371aae003c0f280c31cd9003e01c8e9f005634240078e5d006e355c0178e55007e3a8400f83cb139222543f8932703023b6cb0d401f8056342401b8d57003e)))) (q (q (ReplayFast.packedGroup 6 0xacc08186890d1a046c05d816b19ce339412581d70366021410d8cdc82370acc3468689023633cc67c8cf70496075c0d98085043a33ba081cce9017633ea069c1030176034a042ccdf017633c2019c03304d20212030c245193a0184870428583da05449b981e08507113c0bd427f88a200fa022c0450d760aca13cc04106a109de36182b280773034084803a8123024435e82b2824703340914275810e048a112c4e50a6202241658235004619dc20b82251c562eaa139c6c5056502e626f80b884c7192c15942578b4207d20bfc17f056508f612282b2846f01540c681e0846702040c38494838b0784a8281c483fb12f4917403b835a00ea0c5c12d031504fe09f93ba8297194c0fe401f8296007a10fc537043d08a62bd8232835713f40d542098ca62d82102c6530409080e1be847083ef0df41ae41f586fa0d8a0f9c37d06bd07a61be85fc83c30ed411e41cb875a08f20e2c3af047906a622a823c83430e7c11e419f874208f20c3c353047905e61ca823c82d30e4c11e41018bbe08f2067c5e30479032e2ed823c817b179c11e40a9874a08f2045c39d0479020626d823c80ff0dc411e405589ce08f2009c257002623da011c0230351010609e804100b6004c14280ca808301040098055005202f202ac0410152020403f404181520404013821301320d5c045872d0212139402080cf004e015413d86850a820ea4abc85930b2e05a2067c36f08b62574960404189ca022c084872d0082015413d8027019e19dc34290870bea05a6949815580ae18a40c740cf804e084c05380998b92026202ac68501161cb401381eb059608d4311864f25aa04242728055266e10340b280cf060a08f423e815482cb02a40804155844e09dc3698443307d051e2e380a6822f17cc11e410b825a05e2054c0a9080602c404a40cd88ce08f204cc165026d022e11282730195021e230823c810b362cb3f8de480f3083c0e5814880e71a5c3448f5e80bb08dc159402b80ba4da43ef802b2372136c090810503ba0b22036c1a1021614e2015c06d03da00aa036c06d045e00ac9b491b900921694753809900de051c2a08073022e0052039c05d0ea200e40fa806d045e19a403c406d8056043c9b487510092169475387df09b6051c036801d02a901b63a880490b4a3a9c0a3806d040605a2036c06d03d200e2036d10d042500ae9b491b90092169475380990fbe136c066814726d203ec3a891b90092169475380990fbe017483484c1005601b40a481e90a72021c045406da6c6433c10981470eca1d8c11497d080574da43ef805d20d2051c07d91b90092169475380992842079ca5a80850056544c3b28763051a000c114817d038a55fc13a8da280bb00f402e85a526d21f7c75391b900e6026202ec9ad007a07843a885a125e23a9c8548073074204dc0c3806d0c924b6c02e819f1dc5061e8d291b9027e07e40c3406d83ee04b403681f303da476423c84c100560414131812e83e701cc93b824a83c326b401c863d0c9e192466497d9092e137c03983a1022a04dc0f0908b04260174189819f9f82067c80641e18de60ab20d5c50b00de0fda047c0250425017617f808f08a60172041c45b047901061b7845b008100ce0d58002804b00cc012828704f21bd4104853703e60784ac081370106518c86e41f3841214dc0198287025a17bc13f86c303e610b4235420984f204b43788209050500ce01282790dea0b2437981d503ce00445f694c100650a1e0968635050509e63248038826b13a411e4119844a1eba06dc0bf018a036a07bc0f7023204d211bc287002609e208cc0bf016e0462118c3b3047905ee0bd801314bd07f61078492834b118c11e4195814e00bc0ca809282bf143407140218042057c194419183d20fea0c6c36f04790616013821282cb17042e396bd04790546270823c82474b7c11e4101830a004c4fc40b981fa56e2044c2350596166c8e5819125c901fe11881a4807700ec7068dff0ace077c0b2405d94aa004c0fe405394ca004c0c640418a820aba014c053047a0104014808908be1b1402e84e106de5c4417c405386fa010401480890d8a014c358805d80ba04ba029c071048a07da020c05d08be4b6c0148089025e117c36280412732010c1b781008083567411e8029011201fc09440298052010411e805300ff091411b81368053014c014845f011201d60a890b30341014e09184ff08be014c211837700e9014e029807580760104044845f00ea06ec0db86c2808300a436281230a5a4da427f808908be0dbc270934d2fea0eb435680b880531b14091852d26d213fc014934d1d6e5672014c45f0d8a00a404486b103ce0b02014c6c50082117c05081e700fe00a2001c00317fd0a3600196208277000c09d41ab800606aa145c00318910a2600182d8831f000c0c7428580062fda047c003011d0036001800c84f7000c22e427980060b6a13bc00306c109d600188f084e7000c79842698006144212dc0031771095e001899883fb000c5c541c9800628ca0d2c003172906360018b96830b000c561417b80062e4a0abc003146d05360018a2281a3000c51f40bd80062b2205cd47d03410226091808901721a9422f80d081730224352845f0a6202e496d8157022a06ec0a680bc82af117c04486a5030a1b1475b84ff08420ddcbdf86b300ea) (ReplayFast.packedGroup 6 0x400e8017017e06e4104801107820f0c0e740178566000432980170b5e068a00bc0410512007402282b3047601640e9815d0002194c0d581a7002a14dc096814b041e007ca3b80ff1c4603645bc9209027619f400b4059803a01140ae801505660004096805908a204040a5801f176d0166159823b00020492022c653056608ec0008183014a027429b8653032e165400e812d0202035200fc5370ca60b9c16b9334803b0054329824b03ca0bac00e809d039d0076000865302ee427c0c140179f7a01cc7df8f58802b005400b801d0de246940008653025a0d0c0a191a50a6e194c10483f7013e0a9c0fa810504ce4daa00ec041051204b4007928f0eca090c15c818b02ba09c200ac015002f0004329812d040a00e43b2879302221bcc378820d013e530403d815305020414078401580820a240008653025a469410280390eca1e4c08886f12b02083404e809f02a60a044c9806903ea03c2000c041003a018c3698289000204dc00a801703b6011200ac6c5002a00941698212802f005c00f8041000204dc144821305a60acc11f80630da6007421586532b4a22dc91292af0cae01ac22b81a900b207a4064406b840a1d8c2868063003a194c0708491111a075404b401f802e018c00e85370de6388c10382050a1a141c0714017802e01044c98288802b1b140d28459004a023c1098739069e22e4474817a800300043298015048a060c04e8537003a081c102817502bd005602080010512018c00e80170a6e194c10382050a1a141c4c9801500f6223404e80e2802b010400b80010512007c4c982050ec61434031801d025a06a407081870dfa123c0818014803f018c378801705da007a02cc5370ca6080c03d93e6800300740ed820b0082056c00e81db00c6168c0e88289002e10ac329805900d607d48d2848d042601b436282b30b8e030c02091a503a20a2409696ef0332049c30d8001027501b6369806d008206b40f682c70276039a036c0410426135cadc813b00da1cec39c94550b8e05fa036c041117222ec8bf882b0aa2055cba78ab480d7021c045819f03da4ea408e810500d9016603185a3092201ec04580c680ab04d426f81f4803b194c01c8011003a5604022d09f0415007600885a3003a04b406f8011002e0bb42d1801f845a007a00ec4df0ca600e402086530a6e031423c80550022005c09685a30dda550c3798289010202741f581e7092a03ec03581070ca604b4102801f0a0e00742de8059008a16dc86c40818ca6081c10f871700f6077202ac0110a6e01540408187046661640a285a30dda007c081c26701d701fc080823081bf09f406ac20f0409031e102812d0eca1d8c06a870a80ab004429b8653040a00e40a187630b460f3c00f870b045a550a00bc5370ca604b40318017040a03ac4418765001208cc0638011176e550c02a80d4818f018c44180df040a1d946ce853703f2005c0d281a90d96194c09680c701c21c940ec80f180fe617a070c2050a0e07ac3298143040e14dc385827d0b2a05cc32683b70193075402240c7802e04d2034c12d01be091c1304017802e018c06485370ca604b4102850d0eca03acb73888301be038424a8069004a2edc06340698566080c1cb820d00d2051c10940e1840a018c44180092dce1d9409685a1000207d200bc06309d612bc2568537040e07e41148883002e03c42d180e081e304fc10240d1808207241f780d0811f172c2e6808f056503860e780108193194c01c86c50566021c2a085370ca604b406484d909e61bf4075888318a6038406f83df1e8a084c00e81468193021c06485a103ea002444140c98a6e194c0648bb703f2087c08595808193150429b80c707821d940b140c78d9604c400840c5a952523409740c1898a044c0f040bf83aa079c00840b582a206340e240a180520aca00cc019001602840fd40b38d0a092a054c4ff0a1e0522042c2b3010a02cc12581ef03aa02a405a81b302661a246df821d1b6902a61598085016607540f7824b017e02a406080c50d121a341118f3c818b34dc3498d32818306cc09c8d150436343a059c2b30476021405980bf0152346c3448d1903c6088c68940b3856608ec05940b5810a0acc05a86910d121a346e581ef1bdd02d604282b31be21a643498dcf03de37ca054c085018202a405a8f890566092c0d881ef03aa03143498f1b04363cfa062cf1f04363d0205ac28b01823e22054c0c1010a10ac15986890d1a02a40f180b503de03140da8dae818b078c06240b583c6092c05a80c584463c8a05ac1e3180236ba054c0a90496024460082fc815302a404881b505f902a60d881bd03aa3c6410d8f3c810b0acc228844b016a021406280c10176031c344868d015236441458d78815302a41258d77180630142c98221120d02a60c080c91aee02a40dd8d7312e23562064c1b103ae06f46b1821b1ad5031e05d80c1056635ec12581b1037a35946c986930436365c0eb8d6c818b10ac1598041016a021422580c51a96031c6e7824b036e06040de8dab1be21a4c2c38df306a2075c18540c585661a246fa82b30d1a1a442158451016a021422580c504963742062c181018a372c05481bb1b8e25c46d340c5856606c40eb81bd061608746d940b5856610ac06280bf019203c412586890d1a35246a381d7036602d410e8d3c810b)) (q (ReplayFast.packedGroup 6 0x2b8a019c44b002d00be34f8016805b172c00b402b8b8e005a014c6a3002d007e00b80150896063a00ec1610dce032c0514017827a02840b24015803a015400b802b003e08f400a803d026e00b412a801d00aa005c0158015007a00a407480bb060d00b600b826300aa00740158015025e51f400fc017003a098c01e8032802f00f400e8017005a02cc00f402d8302005c00e802f005a0972017c02f0162005c02a801d008a03da017c181002e099c016c45100aa00f400e83cb003e21946c7900d002a075c2e28ee304f23cea00bc01d005e013c00e802f007a403402a8d8f079600540598ee3030200b42c3807d04f21fd479d87c900ee005a017c03d003a00bc228803f04ce02ca02ac01d007a015402e826304ed017611d809700ab00740b38055047a04dc0f781e7007a007410b803280ab007413f80b304ce017a001c00300b6094a01ec03d00aa00fe00e805f007e14bc2288274807b00f40de824f00a900f602a8137047e00f404b405981ee036c069405584e604f2027c23b1ef5007600e813c809b02c400d8003049a010ca6b8de2805700ac15940498d0a1952023c68505c90116342808480871a1402e40418d0a3ac201ec685051500ee342949a806f1a14aa040358d0a0942019c6b9056500ae325802a802b00540c8402f812e029c34c803e80570fec00a818280533b8c78b81892019003610982d50bca003200fc6c1003d00060008029019a06840cf8015005604dc12590d6805700a40008083019a021c0d08169033e022c00a802b0426070c058801b005e131c084810725d6046402e8df6805f00dc090402b8a82009c02e867f0162006c0018de3185e093412d8c6e805300040cf805e800304f400a800101da00cc0148015000203b42ce803503ee00240238b632c2209b2000c02b056600a42158349045e0004311859d0ca600d40fb8047234a2d8c10986d3006100060178029046a08bc01582b308560d2401d800108ae13e402e82131f66171c45193a30da6018a01dc02902e600d2017c047005208d4117802b056610ac1a4802f0002115c27c82130b8e092c02e8fb3114608549d1402f802a010c097800718160054021812f000e00a4298854103ee11e40ce80e2805700a429886c50c9205cc01a81f7000e002c26c80ef018900a600a802b05661b14014802f0066191401a8005000e010c01e803a805f00ac15986c5002a091435b813700ce00bc01e814e805f00d40f985a10a5a1364860802f022a461a01dc0af009d00ce0c18129008652c2018c5c71d3a0862015c01d005600c40178033006a00140038043015a02dc055809480671a142b385690b3a165c02683570cf6171c0c240318aaa154c4d683270b4207c4020402b802a0074015803d1ce200d429685a1242e03cc164402b84f600740aa859d006a00140038043015605ba00ec45702c9005600a805f002a07b40184015803a16940248055002a00ac84f806f0a821b1429782b30076009c022818704ce09ac0438117046e07840608285098603fc01980d92d3e07f436483e30335011600e852f0b4a012402a8557003a169402481f5002a00ac01d909f0592015422b83eb008a1244374939f039a23ec09581dd0382041412f872520ed011629791e10ab60454bea80c28077007436282b30a820054015827b05921694024805500de084c36e803b03ea171c02c91e125ea043c022901c80b30acc10985c70b4a00ac9e18eb106ad0116a1b8eb08077099400ec13d021a04f400a909f0b4a012401a8055003a1d4401d80418e92084a01dc015213e16940248055006a04f400e80378ea207c200ec267059256e409084c70e9e0074095402b800200aa018c015213e06dc8cb800e802b00dc0f6803102b204dc9b480fd3046084c96d803b1f1e0b5416680b9002900ee9b4852d0b4a012401a810d02460acc2e48fc680671d340bc84c8806304f42d2804902b21b141598137006207d42e5982703d20d5a018c2750b4a012402a815903be01bc27f850107ce0fcc1f88533026e07d40208045006200cc35681e1098a130c980819480671ae40bc8421016200ca018c1590a661694024813700aa01bc928803b0126029c0c98030808b0f9c1f983f10a6601048b9807480830acc0ac8137047e08e2012c12d0145007e0a082b2803b010409d401b8082006a00bc04101350056020814c80230104536400f80820232000c6530002003c0a18208801f0004008800f0ca602fc862400f800214dc329812d002a003c94780790eca1e4c08885a5017e05c200ac0110d8a0b2400085370ca604b400a801d02ee082496285a100f60f0415582e704ae012400b8e0a803b005400886c5004a14dc0ff82c90002194c05f8213003a024400f866d002e034416880f4803f194c00080bf003a024404f80150a6e00440ff812d05ce095c8238682803b04b42ca80d4802f10e41414015802204b400a80cf01a9005600885370002005405f8200802b004400092d8802300043298017003a02440318015003e00440f590ec802b194c0008017003a02442dc82b3002a084c11d8fed0a6e09f40c38233091e072a00fc6530002005c00e8091025a007c29b800f01ae2f1403c401f825a168c06a401d802e005410982b3000214dc32980bf04124b141e080a9003a09f433e819a803b05dc6148186802f) (q (ReplayFast.packedGroup 5 0x195c168802f2a3e45d2000c13d002a09ec298800d09ca0564002801900020b2c11a933700461bbc37f863d044e00d40238266800300140068159002a09ec8dc813d049200040278007038e06fc2da801f003a01042b4864f02e1001e0068267000a0024369831f022a016c0be4005827a005413d8249042646e403d800d000a0c7c16580e5001601941338063000d002e00a827b000a04f41658249042646e400082fb00b6002c2b585712666005c00e808700823fe2005c01504f604f4002800d05f6092410980010016193c01c400b8596016c0ac812d237214c4272803f00f203ac0158ff9036616c4ab98340800b003409e801504f609240ac91b9000201ec36986ef0dfe00140048267003a010c02e801b01b9002609e801504f6092410991b900f601b4003c073002100162729337000a099c023812d0449001611a86230a6200142ba9059008201ac00e8012800b028c011867700c1000609e801504f614c403d8033001a1394027800b00e2056c0028027059608d40448023266e084c311863d05ee195c000802f115620ac8ba82d105921bbc02581ef0069001617d800d02b604f400282c900b606ba002c0090016001c00284e5250e03e40848020802b04f40b6807b008a1db409e80270426015c00a82c900760b44bb6401580f6011402b813d004e084c3b68033001a1394027821103de009429697c30e06005418686d300be184c1a480010062096413380b100b100960228057004e084c3b6803703e2170403a401d810601f2006c01d001a04f4013808506060204027805b1ee1007e021805d003602c46e7400d803e003403b827a803f04f400e8027001a09ec0198081026e013c034805300ea04940168082803b003400f827a801b007409b82fb027a084c0279219104a211403786d30596003200fc1370426015409e804f003e0bec90c8825104e2114912806f00521b4c36e86db008a0b24be1803c803b04f409b824929de0b2400082cf025a14c42728049003a019c692401d804a007405e80cb045500960128230809304b4890853109ca15040898051194e09bc37886e701450096864807f0de21b9c0124017809a005a018c031002d005600b80150091011e00b8015008d021e04c80168033005400c4085802a2bb2021c043002d01060208016810302cc00b407d802a02d203dc015031d01de08f801680eb3ab400b4073ae9a005a037d675002d01b696b801680d726d400b403b802e005401d4037802a00dc00b4035806a005a034c9bb002d018ea7f801680bf005c00a94da80bb535c00b40558b92005a027c241002d01163148016807f0054854403d802a) (ReplayFast.packedGroup 1 0xf0002000c09e400180020b24096813d002a09ec298807b0066013c01382350112008c109862305ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34375 : (runProg 6 (evenMask 217) (s34375,get4 s34375 0) p34375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  intro h8 h15 h16 h23 h29 h30 h64 h72 h76 h78 h79 h86 h87 h92 h93 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34375 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,(R (R Z7822 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R u86 Z1146 86),(R (R (R Z5070 u15 15) u78 78) u79 79),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1995,Z6052,Z1995,Z1995⟩,⟨Z2681,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z225 65),Z3765,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1333 u30 30),(R (R Z5198 u15 15) u79 79),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2155,(R Z6454 u92 92),Z2155,Z2155⟩,⟨(R Z2838 u87 87),(R (R Z7362 u16 16) u30 30),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u43 Z528 43),(R Z4174 u78 78),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1579,(R (R Z5301 u15 15) u79 79),Z1579,Z1579⟩,⟨(R u109 Z2316 109),(R (R Z6769 u16 16) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2991,(R Z7513 u30 30),Z2991,Z2991⟩⟩,⟨⟨Z989,Z4474,Z989,Z989⟩,⟨Z1850,Z5754,Z1850,Z1850⟩,⟨Z2522,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2522,Z2522⟩,⟨Z3201,Z7680,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R (R Z7851 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u23 Z1163 23),(R Z5126 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2043,Z6116,Z2043,Z2043⟩,⟨Z2731,(R (R Z7237 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3827,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1360,(R (R Z5242 u15 15) u79 79),Z1360,Z1360⟩,⟨(R u43 Z2213 43),Z6518,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2865 u64 64),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),(R (R Z4208 u15 15) u79 79),(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5358,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 Z2334 45),(R (R Z6839 u30 30) u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3031 107),(R Z7569 u30 30),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z1005,Z4587,Z1005,Z1005⟩,⟨Z1876,Z5779,Z1876,Z1876⟩,⟨(R u113 Z2556 113),(R (R Z7059 u16 16) u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3248,(R (R Z7711 u64 64) u128 128),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3670,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u8 Z1221 8),(R Z5157 u78 78),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2060,(R Z6240 u16 16),Z2060,Z2060⟩,⟨Z2771,Z7284,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z363 8),Z3873,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1412,(R (R Z5269 u15 15) u79 79),Z1412,Z1412⟩,⟨(R u107 Z2237 107),(R (R Z6628 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2891 u128 128),(R Z7434 u92 92),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4240 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5409,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6889,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3078 u64 64),Z7627,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z1037 u92 92),Z4640,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u109 Z1924 109),Z5818,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2628,Z7104,Z2628,Z2628⟩,⟨Z3337,(R (R (R Z7758 u64 64) u92 92) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1304,(R Z5174 u78 78),Z1304,Z1304⟩,⟨Z2086,(R (R Z6346 u64 64) u128 128),Z2086,Z2086⟩,⟨(R u23 Z2796 23),(R (R Z7333 u16 16) u92 92),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4124 u15 15) u78 78) u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u29 Z1487 29) u30 30),(R (R Z5285 u15 15) u79 79),(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u107 Z2273 107),Z6719,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2962,(R (R Z7473 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u86 Z926 86),Z4296,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1780,Z5647,Z1780,Z1780⟩,⟨(R u49 Z2490 49),(R Z6950 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 Z3134 109),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u86 Z1130 86),Z4712,(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1973,Z5956,Z1973,Z1973⟩,⟨Z2665,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2665,Z2665⟩,⟨Z3451,(R Z7783 u30 30),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7833,(R u65 Z21 65)⟩,⟨(R u23 Z1151 23),(R Z5078 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2017,(R Z6062 u92 92),Z2017,Z2017⟩,⟨(R u49 Z2688 49),(R Z7193 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,(R (R Z5202 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2178,Z6462,Z2178,Z2178⟩,⟨Z2843,(R Z7370 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z4184 u78 78),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u29 (R u23 Z1587 23) 29),(R (R Z5305 u15 15) u79 79),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u109 Z2321 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2995,(R Z7526 u92 92),Z2995,Z2995⟩⟩,⟨⟨Z993,Z4484,Z993,Z993⟩,⟨Z1859,Z5763,Z1859,Z1859⟩,⟨(R u49 Z2527 49),Z7011,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3205 u128 128),(R (R Z7686 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1167 23),(R Z5135 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2048,(R Z6136 u30 30),Z2048,Z2048⟩,⟨Z2748,(R (R Z7247 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z3831,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1381,(R (R Z5246 u15 15) u79 79),Z1381,Z1381⟩,⟨(R u43 Z2224 43),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2870,(R Z7401 u92 92),Z2870,Z2870⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4220 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5374,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2338 45),(R Z6850 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u107 Z3041 107),Z7583,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1009,Z4598,Z1009,Z1009⟩,⟨Z1881,Z5785,Z1881,Z1881⟩,⟨Z2575,(R Z7073 u30 30),Z2575,Z2575⟩,⟨(R Z3258 u128 128),Z7727,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1245,(R Z5162 u78 78),Z1245,Z1245⟩,⟨(R u8 Z2064 8),(R Z6264 u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u86 Z2775 86),(R (R Z7292 u64 64) u128 128),(R u86 Z2775 86),(R u86 Z2775 86)⟩⟩,⟨⟨(R u8 Z372 8),Z3877,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1418,(R (R Z5273 u15 15) u79 79),Z1418,Z1418⟩,⟨(R u107 Z2241 107),(R (R Z6669 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2924 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4244 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1731,Z5415,Z1731,Z1731⟩,⟨(R Z2456 u64 64),Z6897,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7635,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z1042,Z4676,Z1042,Z1042⟩,⟨Z1939,Z5829,Z1939,Z1939⟩,⟨Z2646,Z7112,Z2646,Z2646⟩,⟨Z3378,(R Z7763 u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3735,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1309,(R Z5180 u78 78),Z1309,Z1309⟩,⟨Z2096,(R Z6364 u92 92),Z2096,Z2096⟩,⟨Z2808,(R Z7339 u16 16),Z2808,Z2808⟩⟩,⟨⟨Z466,(R Z4140 u78 78),Z466,Z466⟩,⟨(R (R u29 Z1491 29) u30 30),(R (R Z5289 u15 15) u79 79),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6728,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2975,(R (R Z7487 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u23 Z941 23),Z4312,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u43 Z1789 43),Z5667,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2507 113),Z6965,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 Z3145 109),(R Z7655 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u86 Z1134 86),Z4728,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1981,Z5984,Z1981,Z1981⟩,⟨Z2669,Z7160,Z2669,Z2669⟩,⟨Z3456,(R Z7788 u30 30),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,(R (R Z7839 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u23 Z1155 23),(R Z5083 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2022,Z6085,Z2022,Z2022⟩,⟨(R u113 Z2712 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z244,Z3810,Z244,Z244⟩,⟨Z1351,(R (R Z5206 u15 15) u79 79),Z1351,Z1351⟩,⟨Z2201,Z6484,Z2201,Z2201⟩,⟨Z2850,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4190 u15 15) u79 79),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5309 u15 15) u79 79),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u109 Z2326 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2999,(R Z7535 u30 30),Z2999,Z2999⟩⟩,⟨⟨Z997,Z4506,Z997,Z997⟩,⟨Z1863,Z5767,Z1863,Z1863⟩,⟨(R u49 Z2532 49),Z7027,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3209,(R Z7695 u92 92),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1206 23),(R Z5149 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2052,Z6160,Z2052,Z2052⟩,⟨(R Z2759 u22 22),(R (R (R Z7256 u64 64) u92 92) u128 128),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z3859,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1397,(R (R Z5251 u15 15) u79 79),Z1397,Z1397⟩,⟨(R u107 Z2228 107),(R Z6594 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2878,Z7412,Z2878,Z2878⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4226 u15 15) u79 79),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1665,Z5379,Z1665,Z1665⟩,⟨(R u109 Z2358 109),(R (R Z6873 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3047,(R Z7597 u30 30),Z3047,Z3047⟩⟩,⟨⟨Z1021,Z4612,Z1021,Z1021⟩,⟨Z1886,Z5789,Z1886,Z1886⟩,⟨(R u113 Z2603 113),(R Z7086 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3263,(R (R Z7736 u30 30) u92 92),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3683,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1258,(R Z5166 u78 78),Z1258,Z1258⟩,⟨(R u8 Z2068 8),Z6296,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u86 Z2779 86),(R Z7299 u16 16),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨(R u1 Z411 1),Z3881,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1426,(R (R Z5277 u15 15) u79 79),Z1426,Z1426⟩,⟨(R u43 Z2245 43),(R (R Z6698 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2942,(R Z7451 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z904 u22 22),(R (R Z4249 u15 15) u79 79),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1756,Z5611,Z1756,Z1756⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6920 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7640,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u86 Z1122 86),Z4692,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1956,Z5860,Z1956,Z1956⟩,⟨Z2650,(R (R Z7117 u64 64) u128 128),Z2650,Z2650⟩,⟨Z3394,(R Z7772 u30 30),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3756,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1316,(R Z5187 u78 78),Z1316,Z1316⟩,⟨(R Z2100 u72 72),(R (R Z6400 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2819,(R Z7345 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R Z480 u12 12),(R Z4156 u78 78),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u86 Z1560 86),(R (R Z5293 u15 15) u79 79),(R u86 Z1560 86),(R u86 Z1560 86)⟩,⟨(R u45 Z2301 45),Z6735,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2983,(R Z7502 u92 92),Z2983,Z2983⟩⟩,⟨⟨Z970,Z4440,Z970,Z970⟩,⟨(R u107 Z1818 107),Z5681,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2512 113),(R Z6973 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7666 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u86 Z1138 86),(R (R (R Z5061 u15 15) u78 78) u79 79),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1986,Z6000,Z1986,Z1986⟩,⟨Z2673,Z7164,Z2673,Z2673⟩,⟨Z3491,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3593,(R (R Z7845 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u23 Z1159 23),(R Z5087 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2029,(R (R Z6098 u64 64) u128 128),Z2029,Z2029⟩,⟨(R u113 Z2719 113),Z7230,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3817,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R Z1355 u92 92),(R (R Z5238 u15 15) u79 79),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2205,(R Z6498 u30 30),Z2205,Z2205⟩,⟨Z2859,(R Z7389 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4202 u15 15) u79 79),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),Z5342,(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,⟨(R u45 Z2330 45),Z6825,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u43 Z3016 43),Z7557,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z1001,Z4562,Z1001,Z1001⟩,⟨Z1869,Z5774,Z1869,Z1869⟩,⟨(R u113 Z2552 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3234 u64 64),(R Z7702 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3653,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1210 23),(R Z5153 u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u8 Z2056 8),(R Z6198 u30 30),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u86 Z2764 86),(R (R Z7271 u64 64) u128 128),(R u86 Z2764 86),(R u86 Z2764 86)⟩⟩,⟨⟨(R u8 Z356 8),Z3863,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1408 u92 92),(R (R Z5255 u15 15) u79 79),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2233 107),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2887 u128 128),(R Z7424 u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4233 u15 15) u79 79),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5402,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R Z2381 u78 78),(R (R Z6883 u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3074 u64 64),(R (R Z7611 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z1028,Z4626,Z1028,Z1028⟩,⟨Z1890,Z5802,Z1890,Z1890⟩,⟨(R u113 Z2613 113),(R Z7098 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3325,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1283,(R Z5170 u78 78),Z1283,Z1283⟩,⟨Z2078,(R Z6312 u92 92),Z2078,Z2078⟩,⟨Z2789,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z437 65),Z3885,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1437 u12 12),(R (R Z5281 u15 15) u79 79),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u107 Z2269 107),Z6713,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2952,(R Z7458 u30 30),Z2952,Z2952⟩⟩,⟨⟨(R u86 Z920 86),Z4262,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1774,Z5629,Z1774,Z1774⟩,⟨Z2483,Z6934,Z2483,Z2483⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7646 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u86 Z1126 86),Z4700,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1965,Z5866,Z1965,Z1965⟩,⟨Z2661,(R (R (R Z7136 u64 64) u92 92) u128 128),Z2661,Z2661⟩,⟨Z3405,(R Z7776 u30 30),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3761,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1323,(R Z5191 u78 78),Z1323,Z1323⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6440,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2834,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2834,Z2834⟩⟩,⟨⟨(R u76 Z499 76),(R Z4166 u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1573 29),(R (R Z5297 u15 15) u79 79),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 Z2312 45),Z6744,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2987,Z7508,Z2987,Z2987⟩⟩,⟨⟨(R Z984 u87 87),Z4456,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u107 Z1830 107),Z5697,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2516 113),Z6978,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7675,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u86 Z1142 86),(R (R (R Z5066 u15 15) u78 78) u79 79),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1991,Z6034,Z1991,Z1991⟩,⟨Z2677,(R Z7173 u16 16),Z2677,Z2677⟩,⟨Z3498,(R (R Z7811 u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R (R Z7826 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u86 Z1147 86),(R (R (R Z5071 u15 15) u78 78) u79 79),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z1996,Z6054,Z1996,Z1996⟩,⟨(R u49 Z2682 49),Z7190,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3769,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1338,(R (R Z5199 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2175,(R Z6456 u92 92),Z2175,Z2175⟩,⟨(R Z2839 u87 87),(R (R Z7367 u16 16) u30 30),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4176 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u23 Z1581 23),(R (R Z5302 u15 15) u79 79),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2317 109),(R (R Z6770 u16 16) u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2992,Z7517,Z2992,Z2992⟩⟩,⟨⟨Z990,Z4476,Z990,Z990⟩,⟨Z1853,Z5756,Z1853,Z1853⟩,⟨(R u49 Z2523 49),(R Z7003 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3202,(R (R Z7681 u64 64) u128 128),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1164 23),(R Z5128 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2044,Z6120,Z2044,Z2044⟩,⟨Z2734,(R Z7238 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z300,Z3828,Z300,Z300⟩,⟨Z1362,(R (R Z5243 u15 15) u79 79),Z1362,Z1362⟩,⟨(R u43 Z2214 43),(R Z6540 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2866 u64 64),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R (R Z4214 u15 15) u79 79),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5360,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2335 45),(R Z6840 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3033 107),Z7573,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z1006,Z4589,Z1006,Z1006⟩,⟨Z1877,Z5780,Z1877,Z1877⟩,⟨(R u113 Z2557 113),(R Z7060 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3250,Z7723,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3671,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1238 86),(R Z5158 u78 78),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2061,(R Z6244 u16 16),Z2061,Z2061⟩,⟨Z2772,(R (R Z7286 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u8 Z365 8),Z3874,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1414,(R (R Z5270 u15 15) u79 79),Z1414,Z1414⟩,⟨(R u107 Z2238 107),Z6646,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2892 u128 128),Z7436,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4241 u15 15) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5411,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6892 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3080,(R (R Z7632 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R Z1039 u92 92),Z4644,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z1925 109),Z5819,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2634,(R Z7109 u30 30),Z2634,Z2634⟩,⟨Z3352,(R Z7759 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3715,Z139,Z139⟩,⟨(R Z1305 u93 93),(R Z5175 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2087,(R (R Z6348 u64 64) u128 128),Z2087,Z2087⟩,⟨(R u23 Z2797 23),(R (R Z7334 u16 16) u30 30),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z455,(R Z4126 u78 78),Z455,Z455⟩,⟨(R (R u29 Z1488 29) u30 30),(R (R Z5286 u15 15) u79 79),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u107 Z2274 107),(R Z6722 u30 30),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2963,(R (R Z7478 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R u86 Z927 86),Z4304,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1781,Z5648,Z1781,Z1781⟩,⟨(R u49 Z2495 49),Z6954,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 Z3137 109),(R Z7652 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u86 Z1131 86),Z4716,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1975,Z5960,Z1975,Z1975⟩,⟨Z2666,Z7149,Z2666,Z2666⟩,⟨Z3452,(R Z7784 u30 30),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,Z7834,(R u65 Z22 65)⟩,⟨(R u23 Z1152 23),(R Z5079 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2018,Z6070,Z2018,Z2018⟩,⟨(R u49 Z2693 49),Z7196,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3795,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1342,(R (R Z5203 u15 15) u79 79),Z1342,Z1342⟩,⟨Z2180,Z6464,Z2180,Z2180⟩,⟨Z2844,(R Z7371 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u107 Z554 107),(R Z4186 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u23 Z1590 23),(R (R Z5306 u15 15) u79 79),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2322 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2996,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2996,Z2996⟩⟩,⟨⟨Z994,Z4490,Z994,Z994⟩,⟨Z1860,Z5764,Z1860,Z1860⟩,⟨(R u49 Z2528 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3206 u128 128),(R (R Z7687 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z1168 23),(R Z5136 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2049,Z6140,Z2049,Z2049⟩,⟨Z2755,(R (R Z7248 u30 30) u92 92),Z2755,Z2755⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3832,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1382,(R (R Z5248 u15 15) u79 79),Z1382,Z1382⟩,⟨(R u43 Z2225 43),(R Z6570 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2872,(R Z7402 u30 30),Z2872,Z2872⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4221 u15 15) u79 79),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1653,Z5376,Z1653,Z1653⟩,⟨(R u45 Z2339 45),(R Z6851 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u107 Z3042 107),(R (R Z7587 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1016,Z4600,Z1016,Z1016⟩,⟨Z1882,Z5786,Z1882,Z1882⟩,⟨(R u49 Z2576 49),Z7079,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3260 u128 128),(R (R Z7732 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3679,Z87,Z87⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5163 u78 78),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u8 Z2065 8),(R Z6280 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u86 Z2776 86),(R Z7296 u16 16),(R u86 Z2776 86),(R u86 Z2776 86)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3878,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1420,(R (R Z5274 u15 15) u79 79),Z1420,Z1420⟩,⟨Z2242,(R (R Z6688 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u113 Z2928 113),(R (R Z7444 u30 30) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4245 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1742,Z5588,Z1742,Z1742⟩,⟨(R Z2457 u16 16),Z6898,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7636,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u29 (R u23 Z1056 23) 29),Z4680,(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z1943,Z5843,Z1943,Z1943⟩,⟨Z2647,Z7113,Z2647,Z2647⟩,⟨Z3380,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3738,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1310,(R Z5181 u78 78),Z1310,Z1310⟩,⟨(R Z2097 u72 72),(R Z6368 u30 30),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2815,(R Z7340 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z476,(R Z4142 u78 78),Z476,Z476⟩,⟨(R u29 Z1492 29),(R (R Z5290 u15 15) u79 79),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R Z6730 u64 64) u128 128),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2976,(R (R Z7488 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u23 Z953 23),Z4422,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u43 Z1793 43),Z5669,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2508 113),Z6966,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3153 u93 93),(R Z7657 u30 30),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u86 Z1135 86),Z4732,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1982,(R Z5992 u92 92),Z1982,Z1982⟩,⟨Z2670,Z7161,Z2670,Z2670⟩,⟨Z3458,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,(R (R Z7841 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u23 Z1156 23),(R Z5084 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2025,Z6092,Z2025,Z2025⟩,⟨(R u113 Z2713 113),Z7227,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z247,Z3811,Z247,Z247⟩,⟨Z1352,(R (R Z5207 u15 15) u79 79),Z1352,Z1352⟩,⟨Z2202,Z6486,Z2202,Z2202⟩,⟨Z2852,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4191 u15 15) u79 79),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1621 u79 79) u93 93),(R (R Z5310 u15 15) u79 79),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u109 Z2327 109),Z6806,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 Z3005 43),(R Z7536 u30 30),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z998,Z4508,Z998,Z998⟩,⟨Z1864,Z5769,Z1864,Z1864⟩,⟨(R u113 Z2549 113),Z7028,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3210 u128 128),(R (R (R Z7696 u64 64) u92 92) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 (R u8 Z1207 8) 23),(R Z5150 u78 78),(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨(R u8 Z2053 8),(R (R Z6165 u64 64) u128 128),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2760 u22 22),(R Z7257 u30 30),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z3860,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1401,(R (R Z5252 u15 15) u79 79),Z1401,Z1401⟩,⟨(R u107 Z2229 107),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2879,(R Z7414 u30 30),Z2879,Z2879⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4228 u15 15) u79 79),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5380,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u109 Z2360 109),Z6875,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3052,(R Z7600 u30 30),Z3052,Z3052⟩⟩,⟨⟨Z1022,Z4616,Z1022,Z1022⟩,⟨Z1887,Z5791,Z1887,Z1887⟩,⟨(R u113 Z2604 113),Z7090,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3319,(R (R Z7738 u30 30) u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1266 29),(R Z5167 u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u8 Z2069 8),Z6300,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u86 Z2780 86),(R Z7301 u16 16),(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1428,(R (R Z5278 u15 15) u79 79),Z1428,Z1428⟩,⟨(R u43 Z2247 43),(R (R Z6708 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2946,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z905 u22 22),(R (R Z4250 u15 15) u79 79),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1768,Z5612,Z1768,Z1768⟩,⟨Z2476,(R (R Z6923 u16 16) u30 30),Z2476,Z2476⟩,⟨Z3105,(R (R Z7643 u30 30) u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u86 Z1123 86),Z4696,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1959,Z5862,Z1959,Z1959⟩,⟨Z2651,(R Z7119 u30 30),Z2651,Z2651⟩,⟨Z3395,(R Z7773 u30 30),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3758,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1317,(R Z5188 u78 78),Z1317,Z1317⟩,⟨(R Z2101 u72 72),Z6404,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2821,(R Z7347 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R Z483 u12 12),(R Z4158 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u86 Z1563 86),(R (R Z5294 u15 15) u79 79),(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨(R u45 Z2309 45),Z6736,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2984,(R Z7503 u30 30),Z2984,Z2984⟩⟩,⟨⟨Z971,Z4450,Z971,Z971⟩,⟨(R u107 Z1819 107),Z5684,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2513 113),Z6975,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7667,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u86 Z1139 86),(R (R (R Z5063 u15 15) u78 78) u79 79),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1987,Z6012,Z1987,Z1987⟩,⟨Z2674,Z7167,Z2674,Z2674⟩,⟨Z3493,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3595,(R (R Z7847 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u23 Z1160 23),(R Z5115 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2032,(R (R Z6100 u64 64) u128 128),Z2032,Z2032⟩,⟨(R u113 Z2720 113),Z7233,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3818,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1356 u92 92),(R (R Z5239 u15 15) u79 79),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2206,Z6501,Z2206,Z2206⟩,⟨(R Z2862 u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R (R Z4203 u15 15) u79 79),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨Z1625,Z5347,Z1625,Z1625⟩,⟨(R u45 Z2331 45),Z6826,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u43 Z3018 43),Z7558,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z1002,Z4578,Z1002,Z1002⟩,⟨Z1873,Z5776,Z1873,Z1873⟩,⟨(R u113 Z2553 113),Z7051,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3235 u64 64),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3654,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 (R u8 Z1211 8) 23),(R Z5154 u78 78),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨Z2057,Z6206,Z2057,Z2057⟩,⟨Z2768,(R (R Z7277 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u8 Z357 8),Z3864,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1409 u92 92),(R (R Z5256 u15 15) u79 79),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2234 107),Z6612,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2888 u128 128),(R Z7425 u30 30),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u76 Z822 76),(R (R Z4234 u15 15) u79 79),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1678,Z5405,Z1678,Z1678⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6885 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3075 u64 64),(R (R Z7622 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1031,Z4628,Z1031,Z1031⟩,⟨(R u45 Z1892 45),Z5804,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2614 113),Z7101,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3326,(R Z7748 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1284,(R Z5171 u78 78),Z1284,Z1284⟩,⟨Z2080,Z6318,Z2080,Z2080⟩,⟨(R u23 Z2791 23),(R (R Z7323 u16 16) u30 30),(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1438 u12 12),(R (R Z5282 u15 15) u79 79),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u107 Z2270 107),(R Z6715 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2958,(R Z7459 u30 30),Z2958,Z2958⟩⟩,⟨⟨(R u86 Z921 86),Z4266,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1775,Z5632,Z1775,Z1775⟩,⟨(R Z2484 u128 128),(R (R Z6945 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7647 u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u86 Z1127 86),Z4704,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1967,Z5867,Z1967,Z1967⟩,⟨Z2662,(R Z7137 u30 30),Z2662,Z2662⟩,⟨Z3415,(R Z7777 u30 30),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3762,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1327,(R Z5192 u78 78),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6446 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2835 u87 87),(R (R Z7354 u16 16) u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4168 u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 (R u23 Z1574 23) 29),(R (R Z5298 u15 15) u79 79),(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u109 Z2313 109),Z6745,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2988,Z7509,Z2988,Z2988⟩⟩,⟨⟨(R Z985 u87 87),Z4458,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1833,Z5699,Z1833,Z1833⟩,⟨(R u113 Z2517 113),Z6979,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3189,(R (R Z7677 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R u86 Z1143 86),(R (R (R Z5067 u15 15) u78 78) u79 79),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1992,(R Z6037 u16 16),Z1992,Z1992⟩,⟨Z2678,(R Z7177 u16 16),Z2678,Z2678⟩,⟨Z3543,(R (R Z7816 u64 64) u128 128),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R (R Z7829 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u23 Z1149 23),(R (R (R Z5072 u15 15) u78 78) u79 79),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2006,Z6056,Z2006,Z2006⟩,⟨(R u49 Z2686 49),Z7191,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3773,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1339,(R (R Z5200 u15 15) u79 79),Z1339,Z1339⟩,⟨Z2176,(R Z6458 u30 30),Z2176,Z2176⟩,⟨Z2840,(R (R Z7368 u16 16) u30 30),Z2840,Z2840⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4178 u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u29 (R u23 Z1583 23) 29),(R (R Z5303 u15 15) u79 79),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u109 Z2319 109),(R Z6771 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2993,(R (R Z7522 u30 30) u92 92),Z2993,Z2993⟩⟩,⟨⟨Z991,Z4480,Z991,Z991⟩,⟨Z1856,Z5757,Z1856,Z1856⟩,⟨(R u49 Z2525 49),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3203,Z7682,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z1165 23),(R Z5129 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2046,Z6122,Z2046,Z2046⟩,⟨Z2736,Z7242,Z2736,Z2736⟩⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z3829,(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨Z1365,(R (R Z5244 u15 15) u79 79),Z1365,Z1365⟩,⟨(R u43 Z2222 43),(R Z6552 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2867,Z7399,Z2867,Z2867⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R (R Z4216 u15 15) u79 79),(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5362,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2336 45),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u107 Z3035 107),(R (R Z7577 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1007,Z4592,Z1007,Z1007⟩,⟨Z1879,Z5783,Z1879,Z1879⟩,⟨(R u113 Z2558 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3252,Z7724,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1240 86),(R Z5160 u78 78),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u8 Z2062 8),(R Z6246 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u86 Z2773 86),Z7287,(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨(R u8 Z366 8),Z3875,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1415,(R (R Z5271 u15 15) u79 79),Z1415,Z1415⟩,⟨(R u107 Z2239 107),(R (R Z6650 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u49 Z2902 49),Z7438,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4242 u15 15) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5412,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6895,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3092,(R Z7633 u92 92),Z3092,Z3092⟩⟩,⟨⟨(R Z1040 u92 92),Z4648,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u109 Z1930 109),Z5825,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2640,Z7110,Z2640,Z2640⟩,⟨Z3357,(R Z7760 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,⟨(R Z1306 u93 93),(R Z5177 u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2089,Z6352,Z2089,Z2089⟩,⟨(R u23 Z2802 23),(R Z7335 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z459,(R Z4128 u78 78),Z459,Z459⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R Z5287 u15 15) u79 79),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6726,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2965,(R (R Z7482 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z933,Z4306,Z933,Z933⟩,⟨Z1782,Z5663,Z1782,Z1782⟩,⟨(R u49 Z2505 49),Z6956,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3139 109),(R Z7653 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u86 Z1132 86),Z4720,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1976,Z5972,Z1976,Z1976⟩,⟨Z2667,(R (R Z7151 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3454,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R (R Z7836 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u23 Z1153 23),(R Z5080 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2020,Z6072,Z2020,Z2020⟩,⟨(R u49 Z2700 49),Z7200,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3799,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1343,(R (R Z5204 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2195,Z6470,Z2195,Z2195⟩,⟨Z2846,(R Z7372 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z558 107),(R Z4188 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1605,(R (R Z5307 u15 15) u79 79),Z1605,Z1605⟩,⟨(R u109 Z2323 109),Z6793,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2997,(R Z7531 u30 30),Z2997,Z2997⟩⟩,⟨⟨Z995,Z4492,Z995,Z995⟩,⟨Z1861,Z5765,Z1861,Z1861⟩,⟨(R u49 Z2529 49),Z7024,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3207 u128 128),(R Z7689 u92 92),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1173 23),(R Z5137 u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2050,Z6148,Z2050,Z2050⟩,⟨(R Z2756 u22 22),(R Z7251 u92 92),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3854,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1383,(R (R Z5249 u15 15) u79 79),Z1383,Z1383⟩,⟨(R u107 Z2226 107),(R Z6578 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2873,Z7406,Z2873,Z2873⟩⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),(R (R Z4222 u15 15) u79 79),(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,⟨Z1654,Z5377,Z1654,Z1654⟩,⟨(R u109 Z2356 109),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u107 Z3044 107),(R (R Z7588 u30 30) u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1018,Z4604,Z1018,Z1018⟩,⟨Z1884,Z5787,Z1884,Z1884⟩,⟨(R u49 Z2579 49),(R (R Z7081 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3261 u128 128),(R (R Z7733 u30 30) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z88,Z88⟩,⟨Z1254,(R Z5164 u78 78),Z1254,Z1254⟩,⟨Z2066,(R Z6284 u16 16),Z2066,Z2066⟩,⟨Z2777,(R (R Z7297 u16 16) u92 92),Z2777,Z2777⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3879,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1422,(R (R Z5275 u15 15) u79 79),Z1422,Z1422⟩,⟨(R u43 Z2243 43),Z6692,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2934 113),(R Z7447 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4246 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,Z5593,Z1754,Z1754⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6900 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3102 u92 92),Z7638,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),Z4684,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1947,Z5857,Z1947,Z1947⟩,⟨Z2648,Z7114,Z2648,Z2648⟩,⟨Z3392,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3739,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1311,(R Z5182 u78 78),Z1311,Z1311⟩,⟨(R Z2098 u72 72),Z6372,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2816,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z477,(R Z4144 u78 78),Z477,Z477⟩,⟨(R u86 Z1556 86),(R (R Z5291 u15 15) u79 79),(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R u45 Z2299 45),(R Z6732 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2978,Z7489,Z2978,Z2978⟩⟩,⟨⟨(R u23 Z954 23),Z4424,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u43 Z1804 43),Z5671,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2509 113),Z6968,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3158,(R Z7658 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R u86 Z1136 86),(R (R (R Z5057 u15 15) u78 78) u79 79),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1984,(R Z5996 u30 30),Z1984,Z1984⟩,⟨Z2671,(R (R Z7162 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3488,(R Z7791 u30 30),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R (R Z7842 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u23 Z1157 23),(R Z5085 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2026,Z6094,Z2026,Z2026⟩,⟨(R u113 Z2714 113),(R Z7228 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3813,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1353,(R (R Z5235 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2203,(R (R Z6490 u64 64) u128 128),Z2203,Z2203⟩,⟨Z2853,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4192 u15 15) u79 79),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R Z5311 u15 15) u79 79),(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,⟨(R u109 Z2328 109),Z6815,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u43 Z3009 43),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z999,Z4554,Z999,Z999⟩,⟨Z1866,Z5770,Z1866,Z1866⟩,⟨(R u113 Z2550 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3211,(R Z7697 u30 30),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1208 23),(R Z5151 u78 78),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2054,(R (R Z6168 u64 64) u128 128),Z2054,Z2054⟩,⟨Z2762,(R Z7263 u30 30),Z2762,Z2762⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3861,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1403,(R (R Z5253 u15 15) u79 79),Z1403,Z1403⟩,⟨(R u107 Z2230 107),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2882,(R (R Z7422 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4230 u15 15) u79 79),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5381,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u109 Z2361 109),(R (R Z6877 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3067,(R Z7602 u30 30),Z3067,Z3067⟩⟩,⟨⟨Z1025,Z4620,Z1025,Z1025⟩,⟨Z1888,Z5792,Z1888,Z1888⟩,⟨(R u113 Z2605 113),Z7091,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3321,(R (R Z7739 u30 30) u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1267 29),(R Z5168 u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2076,Z6302,Z2076,Z2076⟩,⟨Z2781,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨Z429,Z3883,Z429,Z429⟩,⟨Z1431,(R (R Z5279 u15 15) u79 79),Z1431,Z1431⟩,⟨(R u43 Z2248 43),(R (R Z6710 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2947,(R Z7453 u30 30),Z2947,Z2947⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z4251 u15 15) u79 79),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1771,Z5614,Z1771,Z1771⟩,⟨Z2479,(R Z6924 u16 16),Z2479,Z2479⟩,⟨(R u45 Z3108 45),(R Z7644 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u86 Z1124 86),Z4697,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1962,Z5863,Z1962,Z1962⟩,⟨Z2659,Z7120,Z2659,Z2659⟩,⟨Z3397,(R Z7774 u30 30),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3759,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1321,(R Z5189 u78 78),Z1321,Z1321⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6420,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2827,(R Z7351 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u76 Z488 76),(R Z4160 u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5295 u15 15) u79 79),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 Z2310 45),(R Z6739 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2985,Z7504,Z2985,Z2985⟩⟩,⟨⟨Z982,Z4452,Z982,Z982⟩,⟨(R u107 Z1827 107),Z5687,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2514 113),Z6976,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7673,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u86 Z1140 86),(R (R (R Z5064 u15 15) u78 78) u79 79),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1988,Z6020,Z1988,Z1988⟩,⟨Z2675,(R (R Z7169 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3495,Z7797,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R (R Z7848 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u23 Z1161 23),(R Z5117 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2038,(R Z6108 u16 16),Z2038,Z2038⟩,⟨(R u113 Z2725 113),Z7234,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u86 Z283 86),Z3823,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R Z1357 u92 92),(R (R Z5240 u15 15) u79 79),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2210 43),Z6504,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2863,(R Z7392 u16 16),Z2863,Z2863⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z4204 u15 15) u79 79),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1630,Z5349,Z1630,Z1630⟩,⟨(R u45 Z2332 45),(R (R Z6828 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u43 Z3019 43),(R (R Z7560 u64 64) u128 128),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z1003,Z4585,Z1003,Z1003⟩,⟨Z1874,Z5777,Z1874,Z1874⟩,⟨(R u113 Z2554 113),(R Z7056 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3236 u64 64),Z7707,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3656,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u8 Z1218 8),(R Z5155 u78 78),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2058 8),Z6218,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u86 Z2769 86),(R (R Z7282 u64 64) u128 128),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨(R u8 Z359 8),Z3866,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1410 u92 92),(R (R Z5257 u15 15) u79 79),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2235 107),Z6616,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2889,Z7429,Z2889,Z2889⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u79 79),(R (R Z4236 u15 15) u79 79),(R (R (R Z827 u72 72) u78 78) u79 79),(R (R (R Z827 u72 72) u78 78) u79 79)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5407,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6887,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3076,Z7623,Z3076,Z3076⟩⟩,⟨⟨Z1034,Z4632,Z1034,Z1034⟩,⟨Z1913,Z5807,Z1913,Z1913⟩,⟨(R u113 Z2616 113),Z7102,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3327,(R Z7755 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1301 u93 93),(R Z5172 u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2081,Z6320,Z2081,Z2081⟩,⟨Z2792,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z443 65),Z3962,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1439 u12 12),(R (R Z5283 u15 15) u79 79),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u107 Z2271 107),Z6717,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2959,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u86 Z922 86),Z4268,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1778,Z5639,Z1778,Z1778⟩,⟨(R Z2485 u128 128),Z6947,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7648 u92 92),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u86 Z1128 86),Z4706,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1969,Z5869,Z1969,Z1969⟩,⟨Z2663,(R Z7139 u30 30),Z2663,Z2663⟩,⟨Z3417,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3763,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1329 u30 30),(R (R Z5195 u15 15) u79 79),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6448 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2836 u87 87),(R (R Z7356 u16 16) u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4170 u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1576 29),(R (R Z5299 u15 15) u79 79),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2314 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2989,(R (R Z7511 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z986,Z4460,Z986,Z986⟩,⟨Z1837,Z5705,Z1837,Z1837⟩,⟨(R u113 Z2518 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3191,Z7678,Z3191,Z3191⟩⟩,⟨⟨(R u86 Z1144 86),(R (R (R Z5068 u15 15) u78 78) u79 79),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1993,Z6042,Z1993,Z1993⟩,⟨Z2679,(R (R Z7178 u16 16) u92 92),Z2679,Z2679⟩,⟨Z3560,(R (R Z7817 u64 64) u128 128),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R (R Z7832 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u23 Z1150 23),(R Z5076 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2012,Z6058,Z2012,Z2012⟩,⟨(R u49 Z2687 49),(R Z7192 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3774,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1340,(R (R Z5201 u15 15) u79 79),Z1340,Z1340⟩,⟨Z2177,(R Z6460 u30 30),Z2177,Z2177⟩,⟨Z2841,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z4180 u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u29 Z1585 29),(R (R Z5304 u15 15) u79 79),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 Z2320 109),(R Z6775 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2994,(R Z7523 u92 92),Z2994,Z2994⟩⟩,⟨⟨Z992,Z4482,Z992,Z992⟩,⟨Z1858,Z5760,Z1858,Z1858⟩,⟨(R u49 Z2526 49),Z7010,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3204,(R (R Z7684 u64 64) u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1166 23),(R Z5133 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2047,Z6124,Z2047,Z2047⟩,⟨Z2745,Z7246,Z2745,Z2745⟩⟩,⟨⟨(R u23 (R u8 Z306 8) 23),Z3830,(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨Z1371,(R (R Z5245 u15 15) u79 79),Z1371,Z1371⟩,⟨(R u43 Z2223 43),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2869,Z7400,Z2869,Z2869⟩⟩,⟨⟨Z618,(R (R Z4218 u15 15) u79 79),Z618,Z618⟩,⟨(R (R Z1650 u16 16) u64 64),Z5373,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2337 45),(R Z6849 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3037 107),(R Z7579 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1008,Z4596,Z1008,Z1008⟩,⟨Z1880,Z5784,Z1880,Z1880⟩,⟨Z2574,Z7070,Z2574,Z2574⟩,⟨Z3255,(R (R Z7726 u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1242 86),(R Z5161 u78 78),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨Z2063,(R Z6248 u16 16),Z2063,Z2063⟩,⟨Z2774,(R (R Z7289 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u8 Z369 8),Z3876,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1417,(R (R Z5272 u15 15) u79 79),Z1417,Z1417⟩,⟨(R u107 Z2240 107),Z6664,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2921 113),Z7442,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4243 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5414,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2435,Z6896,Z2435,Z2435⟩,⟨(R Z3099 u128 128),(R Z7634 u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z1041 u92 92),Z4656,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 Z1931 109),Z5828,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2645,Z7111,Z2645,Z2645⟩,⟨Z3375,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3733,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1307,(R Z5179 u78 78),Z1307,Z1307⟩,⟨Z2092,Z6356,Z2092,Z2092⟩,⟨(R u23 Z2807 23),(R Z7338 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z465,(R Z4138 u78 78),Z465,Z465⟩,⟨(R (R u29 Z1490 29) u30 30),(R (R Z5288 u15 15) u79 79),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u107 Z2276 107),Z6727,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2973,(R (R Z7485 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z936,Z4308,Z936,Z936⟩,⟨Z1784,Z5666,Z1784,Z1784⟩,⟨(R u113 Z2506 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 Z3143 109),(R Z7654 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u86 Z1133 86),Z4724,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1980,Z5982,Z1980,Z1980⟩,⟨Z2668,Z7156,Z2668,Z2668⟩,⟨Z3455,(R Z7787 u30 30),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,Z7837,(R u65 Z24 65)⟩,⟨(R u23 Z1154 23),(R Z5081 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2021,Z6077,Z2021,Z2021⟩,⟨(R u113 Z2708 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3800,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1350,(R (R Z5205 u15 15) u79 79),Z1350,Z1350⟩,⟨Z2197,Z6476,Z2197,Z2197⟩,⟨Z2847,(R Z7373 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4189 u15 15) u79 79),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R Z5308 u15 15) u79 79),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R u109 Z2325 109),Z6803,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2998,(R Z7534 u30 30),Z2998,Z2998⟩⟩,⟨⟨Z996,Z4496,Z996,Z996⟩,⟨Z1862,Z5766,Z1862,Z1862⟩,⟨(R u49 Z2530 49),(R (R Z7026 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3208 u128 128),(R Z7691 u92 92),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1201,(R Z5148 u78 78),Z1201,Z1201⟩,⟨Z2051,Z6158,Z2051,Z2051⟩,⟨(R Z2757 u22 22),(R Z7255 u92 92),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3858,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1385,(R (R Z5250 u15 15) u79 79),Z1385,Z1385⟩,⟨(R u107 Z2227 107),(R Z6592 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2876,(R (R Z7410 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4224 u15 15) u79 79),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1659,Z5378,Z1659,Z1659⟩,⟨(R u109 Z2357 109),(R (R Z6862 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u107 Z3045 107),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1019,Z4608,Z1019,Z1019⟩,⟨Z1885,Z5788,Z1885,Z1885⟩,⟨(R u113 Z2602 113),Z7083,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z3262 u128 128),(R (R Z7735 u30 30) u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),(R Z5165 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2067 8),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u86 Z2778 86),(R (R Z7298 u16 16) u30 30),(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3880,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1424,(R (R Z5276 u15 15) u79 79),Z1424,Z1424⟩,⟨(R u43 Z2244 43),Z6694,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2937 113),(R Z7448 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z883,(R (R Z4248 u15 15) u79 79),Z883,Z883⟩,⟨Z1755,Z5597,Z1755,Z1755⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6916 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7639,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z4688,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1955,Z5858,Z1955,Z1955⟩,⟨Z2649,Z7115,Z2649,Z2649⟩,⟨Z3393,(R Z7771 u30 30),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z177,Z3741,Z177,Z177⟩,⟨Z1315,(R Z5184 u78 78),Z1315,Z1315⟩,⟨(R Z2099 u72 72),Z6388,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2818,(R (R Z7344 u16 16) u30 30),Z2818,Z2818⟩⟩,⟨⟨Z478,(R Z4154 u78 78),Z478,Z478⟩,⟨Z1558,(R (R Z5292 u15 15) u79 79),Z1558,Z1558⟩,⟨(R u45 Z2300 45),Z6734,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2979,(R Z7492 u30 30),Z2979,Z2979⟩⟩,⟨⟨Z960,Z4438,Z960,Z960⟩,⟨(R u107 Z1815 107),Z5674,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2511 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3179 u64 64),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u86 Z1137 86),(R (R (R Z5060 u15 15) u78 78) u79 79),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1985,Z5998,Z1985,Z1985⟩,⟨Z2672,Z7163,Z2672,Z2672⟩,⟨Z3489,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3591,Z7843,(R u65 Z28 65)⟩,⟨(R u23 Z1158 23),(R Z5086 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2028,(R (R Z6097 u64 64) u128 128),Z2028,Z2028⟩,⟨(R u113 Z2718 113),(R Z7229 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3816,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R Z1354 u92 92),(R (R Z5237 u15 15) u79 79),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2204,(R (R Z6492 u64 64) u128 128),Z2204,Z2204⟩,⟨Z2856,(R Z7388 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4201 u15 15) u79 79),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R (R Z1623 u79 79) u87 87),(R (R Z5312 u15 15) u79 79),(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨Z2329,(R Z6820 u30 30),Z2329,Z2329⟩,⟨(R u43 Z3011 43),(R (R Z7556 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z1000,Z4558,Z1000,Z1000⟩,⟨Z1867,Z5773,Z1867,Z1867⟩,⟨(R u113 Z2551 113),Z7031,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3232 u64 64),(R Z7699 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 (R u8 Z1209 8) 23),(R Z5152 u78 78),(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨Z2055,Z6186,Z2055,Z2055⟩,⟨Z2763,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u8 Z354 8),Z3862,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1407 u92 92),(R (R Z5254 u15 15) u79 79),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2232 107),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2885,Z7423,Z2885,Z2885⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4232 u15 15) u79 79),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5399,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u109 Z2363 109),Z6878,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3073 u64 64),(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1027,Z4624,Z1027,Z1027⟩,⟨Z1889,Z5798,Z1889,Z1889⟩,⟨(R u113 Z2612 113),(R (R Z7094 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3322,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1278,(R Z5169 u78 78),Z1278,Z1278⟩,⟨Z2077,Z6304,Z2077,Z2077⟩,⟨Z2787,(R (R Z7311 u16 16) u30 30),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z3884,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1434 u12 12),(R (R Z5280 u15 15) u79 79),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u43 Z2250 43),(R (R Z6712 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2949,(R Z7456 u30 30),Z2949,Z2949⟩⟩,⟨⟨(R Z908 u22 22),(R (R Z4252 u15 15) u79 79),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1772,Z5615,Z1772,Z1772⟩,⟨(R Z2482 u128 128),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u45 Z3113 45),(R Z7645 u92 92),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u86 Z1125 86),Z4699,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1964,Z5865,Z1964,Z1964⟩,⟨Z2660,(R (R Z7128 u30 30) u92 92),Z2660,Z2660⟩,⟨Z3399,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z194,Z3760,Z194,Z194⟩,⟨Z1322,(R Z5190 u78 78),Z1322,Z1322⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6428,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2830,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u76 Z489 76),(R Z4162 u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1572,(R (R Z5296 u15 15) u79 79),Z1572,Z1572⟩,⟨(R u45 Z2311 45),Z6743,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2986,Z7507,Z2986,Z2986⟩⟩,⟨⟨(R Z983 u87 87),Z4454,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u107 Z1828 107),Z5693,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2515 113),Z6977,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3183 u30 30),Z7674,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u86 Z1141 86),(R (R (R Z5065 u15 15) u78 78) u79 79),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1990,Z6032,Z1990,Z1990⟩,⟨Z2676,(R (R Z7171 u64 64) u128 128),Z2676,Z2676⟩,⟨Z3496,(R (R Z7807 u64 64) u128 128),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,(R (R Z7850 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u23 Z1162 23),(R Z5125 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2041,Z6112,Z2041,Z2041⟩,⟨(R u113 Z2726 113),Z7235,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u86 Z292 86),Z3826,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R Z1359 u92 92),(R (R Z5241 u15 15) u79 79),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2212 43),Z6506,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2864 u64 64),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R (R Z4206 u15 15) u79 79),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5353,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 Z2333 45),(R Z6829 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u107 Z3028 107),Z7561,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z1004,Z4586,Z1004,Z1004⟩,⟨Z1875,Z5778,Z1875,Z1875⟩,⟨(R u113 Z2555 113),(R Z7057 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3237,Z7710,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1220 8),(R Z5156 u78 78),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2059 8),(R (R Z6230 u64 64) u128 128),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u86 Z2770 86),Z7283,(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R u8 Z360 8),Z3868,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1411 u92 92),(R (R Z5268 u15 15) u79 79),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2236 107),Z6620,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2890 u128 128),(R (R Z7433 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4238 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5408,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6888,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3077 u64 64),Z7624,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z1036 u92 92),Z4636,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u109 Z1918 109),Z5811,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2617 113),Z7103,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3328,(R Z7756 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3712,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1302 u93 93),(R Z5173 u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2083,Z6332,Z2083,Z2083⟩,⟨Z2795,(R Z7332 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4122 u15 15) u78 78) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1477 29),(R (R Z5284 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6718,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2960,(R (R Z7467 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨Z923,Z4284,Z923,Z923⟩,⟨Z1779,Z5644,Z1779,Z1779⟩,⟨(R Z2486 u128 128),(R Z6949 u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7649 u92 92),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u86 Z1129 86),Z4708,(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1970,Z5870,Z1970,Z1970⟩,⟨Z2664,(R Z7142 u30 30),Z2664,Z2664⟩,⟨Z3418,(R Z7782 u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3764,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1330 u30 30),(R (R Z5196 u15 15) u79 79),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6450,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2837 u87 87),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4172 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u23 Z1577 23),(R (R Z5300 u15 15) u79 79),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2315 109),(R Z6767 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2990,(R Z7512 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R Z988 u87 87),Z4468,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1849,Z5707,Z1849,Z1849⟩,⟨(R u113 Z2521 113),(R Z6982 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3193,Z7679,Z3193,Z3193⟩⟩,⟨⟨(R u86 Z1145 86),(R (R (R Z5069 u15 15) u78 78) u79 79),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1994,Z6048,Z1994,Z1994⟩,⟨Z2680,(R (R Z7179 u16 16) u30 30),Z2680,Z2680⟩,⟨Z3561,Z7818,Z3561,Z3561⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34375 ok34375)
