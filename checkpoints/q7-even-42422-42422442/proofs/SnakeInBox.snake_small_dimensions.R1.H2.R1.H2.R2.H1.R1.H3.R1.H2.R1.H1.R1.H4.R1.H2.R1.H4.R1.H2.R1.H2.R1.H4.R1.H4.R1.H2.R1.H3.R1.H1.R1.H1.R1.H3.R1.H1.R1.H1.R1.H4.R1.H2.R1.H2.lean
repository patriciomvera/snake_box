import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s26977 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087719478) (lf 57349) (lf 57349)) (node (lf 128104447385737) (lf 9298059832039456702516) (lf 128104447385737) (lf 128104447385737)) (node (lf 1712209) (lf 12752126014) (lf 1712209) (lf 1712209)) (lf 132507192074449)) (node (node (lf 80396297311661228071944203) (lf 98966247473176) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 29140480991253) (lf 8855446067257749012544) (lf 29140480991253) (lf 29140480991253)) (lf 5973286937) (lf 139104127525053)) (node (node (lf 2080579607) (lf 864791188308672540) (lf 2080579607) (lf 2080579607)) (node (lf 68723570810909) (lf 1044923084010487822) (lf 68723570810909) (lf 68723570810909)) (lf 1013431976714764448) (lf 3326245)) (node (node (lf 8191210140627843104918) (lf 139648580960286) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503843527) (lf 11812470900) (lf 15503843527) (lf 15503843527)) (lf 8855486620552901755048) (lf 3228009))) (node (node (node (lf 872488965) (lf 15033983072) (lf 872488965) (lf 872488965)) (node (lf 15906250923) (lf 9298059833138968330294) (lf 15906250923) (lf 15906250923)) (node (lf 132506252353743) (lf 15570108472) (lf 132506252353743) (lf 132506252353743)) (lf 8389566565)) (node (node (lf 253967) (lf 131951596797976) (lf 253967) (lf 253967)) (node (lf 103915996995733) (lf 14161281080) (lf 103915996995733) (lf 103915996995733)) (lf 614427) (lf 1148555360443678942)) (node (node (lf 12282159239) (lf 927847081589604380) (lf 12282159239) (lf 12282159239)) (node (lf 69823216672799) (lf 130851414065166) (lf 69823216672799) (lf 69823216672799)) (lf 1990819) (lf 3178809)) (node (node (lf 417827) (lf 9372026940224896368670) (lf 417827) (lf 417827)) (node (lf 128106595147913) (lf 13154648132) (lf 128106595147913) (lf 128106595147913)) (lf 13429788193594314408036) (lf 3252619))) (node (node (node (lf 2617319431) (lf 1135030259721961539) (lf 2617319431) (lf 2617319431)) (node (lf 4228210727) (lf 123158724870216) (lf 4228210727) (lf 4228210727)) (node (lf 102762974726248130400632852) (lf 13959594064) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114783975)) (node (node (lf 149538950201356) (lf 9298113859841822457880) (lf 149538950201356) (lf 149538950201356)) (node (lf 105015642841239) (lf 15571083368) (lf 105015642841239) (lf 105015642841239)) (lf 2056347) (lf 3178761)) (node (node (lf 720660063086346376) (lf 1135030259721961500) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 175926223028280) (lf 846758097833099284) (lf 175926223028280) (lf 175926223028280)) (lf 1062977070777794724) (lf 3424585)) (node (node (lf 3691323431) (lf 138549740404776) (lf 3691323431) (lf 3691323431)) (node (lf 1925323) (lf 103365099356196) (lf 1925323) (lf 1925323)) (lf 1941733) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 86871619387416) (lf 40134926082057) (lf 40134926082057)) (node (lf 131954281685160) (lf 138554572243056) (lf 131954281685160) (lf 131954281685160)) (lf 2023641) (lf 8523833459)) (node (node (lf 46732801187861) (lf 1134993975837704220) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655849) (lf 103363220307976) (lf 3825655849) (lf 3825655849)) (lf 778319) (lf 3522841)) (node (node (lf 33537050976269) (lf 7822230222052832739358) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 90170691846180) (lf 1663171) (lf 1663171)) (lf 62129454227529) (lf 3408215)) (node (node (lf 57727112241161) (lf 100067638165556) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 7010609518202224869418) (lf 1695823) (lf 1695823)) (lf 9372026984762366017742) (lf 10603487262)))) (node (node (node (node (lf 1204357) (lf 12885426211) (lf 1204357) (lf 1204357)) (node (lf 8560081976655523119240) (lf 109963377180726) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62128917192783) (lf 15839133804) (lf 62128917192783) (lf 62128917192783)) (lf 1085498367919587536)) (node (node (lf 11476787339) (lf 9297969744653746339864) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286613) (lf 9372081002112122585152) (lf 33538930286613) (lf 33538930286613)) (lf 14564368537) (lf 1139548160517701820)) (node (node (lf 3691175955) (lf 1008906378532012060) (lf 3691175955) (lf 3691175955)) (node (lf 16980123837) (lf 11812323342) (lf 16980123837) (lf 16980123837)) (lf 1892581) (lf 3162411)) (node (node (lf 106113677910169) (lf 8855301933377975222302) (lf 106113677910169) (lf 106113677910169)) (node (lf 1646665) (lf 97867273240626) (lf 1646665) (lf 1646665)) (lf 7449976939) (lf 3309933))) (node (node (node (lf 4630618117) (lf 16912449571) (lf 4630618117) (lf 4630618117)) (node (lf 11879620749) (lf 9371954895824997842998) (lf 11879620749) (lf 11879620749)) (node (lf 132506252353737) (lf 8781505966376422457404) (lf 132506252353737) (lf 132506252353737)) (lf 7852433461)) (node (node (lf 113810124955787) (lf 7600923333064909127704) (lf 113810124955787) (lf 113810124955787)) (node (lf 103366241173652) (lf 14161412152) (lf 103366241173652) (lf 103366241173652)) (lf 1810643) (lf 9408965512754617893054)) (node (node (lf 31337759285257) (lf 1135012667535654940) (lf 31337759285257) (lf 31337759285257)) (node (lf 140200686117023) (lf 846764700808478740) (lf 140200686117023) (lf 140200686117023)) (lf 7047258181) (lf 3408193)) (node (node (lf 1466531) (lf 8264952085320225423400) (lf 1466531) (lf 1466531)) (node (lf 128107132035209) (lf 15839002732) (lf 128107132035209) (lf 128107132035209)) (lf 139104396091627) (lf 3449251))) (node (node (node (lf 13355786375) (lf 756688302966538264) (lf 13355786375) (lf 13355786375)) (node (lf 7449600043) (lf 116562057658446) (lf 7449600043) (lf 7449600043)) (lf 972894631594852500) (lf 7986913385)) (node (node (lf 3422740499) (lf 9298239960631389061144) (lf 3422740499) (lf 3422740499)) (node (lf 855784546461073558) (lf 78074452492296) (lf 855784546461073558) (lf 855784546461073558)) (lf 8389402717) (lf 3326221)) (node (node (lf 972865490711134344) (lf 1144052852273938460) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106115691323553) (lf 846758101591228436) (lf 106115691323553) (lf 106115691323553)) (lf 6912794663) (lf 3359055)) (node (node (lf 127005875314855) (lf 8265006128515753967656) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027415749) (lf 11006804004) (lf 14027415749) (lf 14027415749)) (lf 8523751535) (lf 3506559))) (node (node (node (lf 110512261111943) (lf 9371657641756916432920) (lf 110512261111943) (lf 110512261111943)) (node (lf 100617462112403) (lf 8855337980866691924032) (lf 100617462112403) (lf 100617462112403)) (lf 1630359) (lf 16980599019)) (node (node (lf 117108257235091) (lf 900812289282998300) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638497305) (lf 9127755784) (lf 31339638497305) (lf 31339638497305)) (lf 1827023) (lf 3473693)) (node (node (lf 10478164998020038606860) (lf 100066161770526) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14295834821) (lf 855775199403425830) (lf 14295834821) (lf 14295834821)) (lf 62129453998121) (lf 3375457)) (node (node (lf 57728185999369) (lf 105565196386356) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929432590) (lf 103365904662584) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1144046262788341966) (lf 864780749256523806)))) (node (node (node (node (lf 1204359) (lf 13423108168) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 131953610063926) (lf 1400875) (lf 1400875)) (node (lf 6510223433) (lf 846774594265645106) (lf 6510223433) (lf 6510223433)) (lf 1085498367650955440)) (node (node (lf 1155085) (lf 8264961083723387158552) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 9372081006510169096264) (lf 64325255864341) (lf 64325255864341)) (lf 761931) (lf 14093884496544902529118)) (node (node (lf 10268893331) (lf 13422362652) (lf 10268893331) (lf 10268893331)) (node (lf 4362592311) (lf 7010609502809062080526) (lf 4362592311) (lf 4362592311)) (lf 1876131) (lf 3277107)) (node (node (lf 105563922088088) (lf 9298059819944828796958) (lf 105563922088088) (lf 105563922088088)) (node (lf 57729259970569) (lf 127554087092280) (lf 57729259970569) (lf 57729259970569)) (lf 15906726059) (lf 3441009))) (node (node (node (lf 10000343173) (lf 17046683683) (lf 10000343173) (lf 10000343173)) (node (lf 15906250893) (lf 113262583201856) (lf 15906250893) (lf 15906250893)) (node (lf 1745107) (lf 127555966140476) (lf 1745107) (lf 1745107)) (lf 1040503)) (node (node (lf 113259295359110) (lf 9298023787849274884120) (lf 113259295359110) (lf 113259295359110)) (node (lf 31339772796967) (lf 116012436029496) (lf 31339772796967) (lf 31339772796967)) (lf 1827019) (lf 3260675)) (node (node (lf 84628054252196339615170568) (lf 1135017065582231580) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1144019871287656606) (lf 90169885884436) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 7315693605) (lf 3522881)) (node (node (lf 10773348927598900822020) (lf 9297978760649094119464) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8560226109437932765320) (lf 801737501701455908) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104396091621) (lf 3187075))) (node (node (node (lf 13356032135) (lf 900803493189877784) (lf 13356032135) (lf 13356032135)) (node (lf 7449403407) (lf 139651802185806) (lf 7449403407) (lf 7449403407)) (lf 729111) (lf 1693418338862825528)) (node (node (lf 1220629) (lf 819741997224149020) (lf 1220629) (lf 1220629)) (node (lf 1107989974220062870) (lf 792723703497785352) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 8389369885) (lf 3522833)) (node (node (lf 1946378251) (lf 8264898036627138740254) (lf 1946378251) (lf 1946378251)) (node (lf 106115624304800) (lf 1044916485195890708) (lf 106115624304800) (lf 106115624304800)) (lf 15638257831) (lf 3539279)) (node (node (lf 1035920284480454790) (lf 9298086847040151207976) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15906513037) (lf 11812519974) (lf 15906513037) (lf 15906513037)) (lf 8523735119) (lf 10201096216))) (node (node (node (lf 756688309476966532) (lf 7084306412609045069848) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1089970077883973778) (lf 8265069192104676802624) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 6510288981) (lf 2072701)) (node (node (lf 117110136283269) (lf 1144006672784883740) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543145) (lf 90169349013516) (lf 4362543145) (lf 4362543145)) (lf 12986944728738600517712) (lf 3408159)) (node (node (lf 10551960982613777399830) (lf 9297978755151535980574) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 14295801989) (lf 11409817642) (lf 14295801989) (lf 14295801989)) (lf 132506789404841) (lf 3490145)) (node (node (lf 97318121824421) (lf 123157382692916) (lf 97318121824421) (lf 97318121824421)) (node (lf 131405666967695) (lf 11812110392) (lf 131405666967695) (lf 131405666967695)) (lf 62129722695761) (lf 12080021539)))) (node (node (node (node (lf 1597579) (lf 14228414548) (lf 1597579) (lf 1597579)) (node (lf 128654337392778) (lf 7822284278442500816950) (lf 128654337392778) (lf 128654337392778)) (node (lf 15101206735) (lf 13153894456) (lf 15101206735) (lf 15101206735)) (lf 16846315699)) (node (node (lf 1155211) (lf 109961363914776) (lf 1155211) (lf 1155211)) (node (lf 64324987297813) (lf 9298239993616737894484) (lf 64324987297813) (lf 64324987297813)) (lf 680011) (lf 115457101795695841518534718)) (node (node (lf 10671546515) (lf 16107044892) (lf 10671546515) (lf 10671546515)) (node (lf 8523358271) (lf 936826795603918862) (lf 8523358271) (lf 8523358271)) (lf 1892515) (lf 3522869)) (node (node (lf 123158188531864) (lf 9371873817837565493278) (lf 123158188531864) (lf 123158188531864)) (node (lf 99135754527527676485877768) (lf 855787294031331388) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16846250155) (lf 3539313))) (node (node (node (lf 11074183301) (lf 1008916274136809539) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877965000868) (lf 138551351017536) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1744981) (lf 936853183882985534) (lf 1744981) (lf 1744981)) (lf 8523800679)) (node (node (lf 5435940877) (lf 9371846792941266337816) (lf 5435940877) (lf 5435940877)) (node (lf 93696104730989123407855638) (lf 14966816828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2056403) (lf 3350935)) (node (node (lf 84122774184073) (lf 1135020364117164060) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356260921) (lf 96766955814932) (lf 35738356260921) (lf 35738356260921)) (lf 15638241477) (lf 3260741)) (node (node (lf 12148056197) (lf 113260972589096) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 11812503588) (lf 1663051) (lf 1663051)) (lf 16980517101) (lf 3441021))) (node (node (node (lf 4899020807) (lf 1134990677302804504) (lf 4899020807) (lf 4899020807)) (node (lf 12953460905) (lf 139652204838996) (lf 12953460905) (lf 12953460905)) (lf 974871) (lf 2056315)) (node (node (lf 29139004497941) (lf 927828389891653660) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655861) (lf 855780695350951944) (lf 3825655861) (lf 3825655861)) (lf 1810645) (lf 3408153)) (node (node (lf 10671579275) (lf 98966650126366) (lf 10671579275) (lf 10671579275)) (node (lf 565315) (lf 90170691354660) (lf 565315) (lf 565315)) (lf 15503777959) (lf 3473749)) (node (node (lf 22542605918217) (lf 9371954888128416448552) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062963874826322060) (lf 104464745218086) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 132507192058063) (lf 1335324))) (node (node (node (lf 900812294652502148) (lf 8855193843688383250456) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 31339638579237) (lf 8265096213702441074752) (lf 31339638579237) (lf 31339638579237)) (lf 6510288969) (lf 14020088513050675216444)) (node (node (lf 954862087049461892) (lf 1080962874132037660) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548349) (lf 103363488743436) (lf 1548349) (lf 1548349)) (lf 1585320401457315920) (lf 3522847)) (node (node (lf 105014166282391) (lf 116558836432926) (lf 105014166282391) (lf 105014166282391)) (node (lf 6912794631) (lf 104465417109566) (lf 6912794631) (lf 6912794631)) (lf 128108474212521) (lf 3228003)) (node (node (lf 128104984289447) (lf 7822284277342989189172) (lf 128104984289447) (lf 128104984289447)) (node (lf 8191291231262545068174) (lf 1044938479454978108) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1657386792527921232) (lf 1008905279020367907))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864791194952532022) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289417) (lf 8265069185507607035956) (lf 128104984289417) (lf 128104984289417)) (node (lf 53331750412361) (lf 1044949474571255888) (lf 53331750412361) (lf 53331750412361)) (lf 132507192074417)) (node (node (lf 9597722763) (lf 7084360455804573614104) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412517) (lf 9371954901322555981888) (lf 64324987412517) (lf 64324987412517)) (lf 729113) (lf 139105000063196)) (node (node (lf 1677910023) (lf 900819985864507420) (lf 1677910023) (lf 1677910023)) (node (lf 1423205656265465908) (lf 10738581518) (lf 1423205656265465908) (lf 1423205656265465908)) (lf 1013431976714698912) (lf 3162407)) (node (node (lf 8191210140627843104910) (lf 7600923336363444011038) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13893165191) (lf 1441952) (lf 13893165191) (lf 13893165191)) (lf 1080992019110232232) (lf 3342697))) (node (node (node (lf 2483101701) (lf 16107044899) (lf 2483101701) (lf 2483101701)) (node (lf 12684976293) (lf 9371846809433940754486) (lf 12684976293) (lf 12684976293)) (node (lf 15101206729) (lf 15972810808) (lf 15101206729) (lf 15101206729)) (lf 8389566549)) (node (node (lf 5301854223) (lf 138548666662936) (lf 5301854223) (lf 5301854223)) (node (lf 99517816152213) (lf 116011228725310) (lf 99517816152213) (lf 99517816152213)) (lf 1007643) (lf 1148555360443547838)) (node (node (lf 1253401) (lf 954868679756480540) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 9530408974) (lf 8523341855) (lf 8523341855)) (lf 8929278100447367282850) (lf 3178813)) (node (node (lf 1351843) (lf 9372080983420424912926) (lf 1351843) (lf 1351843)) (node (lf 128107132035269) (lf 114359947657296) (lf 128107132035269) (lf 128107132035269)) (lf 1639371844329750628) (lf 3375481))) (node (node (node (lf 4764852231) (lf 1144046259834699888) (lf 4764852231) (lf 4764852231)) (node (lf 2886000655) (lf 131954818023496) (lf 2886000655) (lf 2886000655)) (node (lf 990910679573217476) (lf 15972860014) (lf 990910679573217476) (lf 990910679573217476)) (lf 17114783927)) (node (node (lf 149538950201352) (lf 8855446045267516456984) (lf 149538950201352) (lf 149538950201352)) (node (lf 135802505322675) (lf 1826932) (lf 135802505322675) (lf 135802505322675)) (lf 9224371956932425629850) (lf 3391755)) (node (node (lf 7969714099905612644488) (lf 1144037459110920220) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 175926223011896) (lf 1062930883168108564) (lf 175926223011896) (lf 175926223011896)) (lf 1892455) (lf 3457353)) (node (node (lf 6912663591) (lf 139649252048936) (lf 6912663591) (lf 6912663591)) (node (lf 1663115) (lf 114360215797796) (lf 1663115) (lf 1663115)) (lf 2072813) (lf 3408255))) (node (node (node (lf 79791760605869319544422404) (lf 7084261376612771282968) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1466419) (lf 139654083887216) (lf 1466419) (lf 1466419)) (lf 1777815) (lf 8523833451)) (node (node (lf 83417800140907063963435012) (lf 1144001175226662940) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825655833) (lf 114358336749576) (lf 3825655833) (lf 3825655833)) (lf 1040479) (lf 3375389)) (node (node (lf 10478020865789331144716) (lf 8855247890182446678046) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1613893) (lf 11007164452) (lf 1613893) (lf 1613893)) (lf 7047258153) (lf 3424599)) (node (node (lf 31338833158153) (lf 7822239241346715402292) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929465414) (lf 103365502009386) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1144046262788374758) (lf 10940039198)))) (node (node (node (node (lf 1335429) (lf 12886237248) (lf 1335429) (lf 1335429)) (node (lf 1044928033423917192) (lf 113261912113206) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6510223439) (lf 15973351534) (lf 6510223439) (lf 6510223439)) (lf 1085498367919587504)) (node (node (lf 13624270987) (lf 9371756720948718764056) (lf 13624270987) (lf 13624270987)) (node (lf 64325524332597) (lf 9298086864632337252424) (lf 64325524332597) (lf 64325524332597)) (lf 15101272265) (lf 1139548160517701820)) (node (node (lf 2080563207) (lf 1135007169977434140) (lf 2080563207) (lf 2080563207)) (node (lf 16980091061) (lf 936826793187803150) (lf 16980091061) (lf 16980091061)) (lf 1925349) (lf 3359023)) (node (node (lf 123705863954585) (lf 9298023791147809767454) (lf 123705863954585) (lf 123705863954585)) (node (lf 40136939708425) (lf 103364830920760) (lf 40136939708425) (lf 40136939708425)) (lf 7315742763) (lf 3342701))) (node (node (node (lf 4630683653) (lf 16912769148) (lf 4630683653) (lf 4630683653)) (node (lf 15906250917) (lf 9298239977124063477814) (lf 15906250917) (lf 15906250917)) (node (lf 1080987069898670280) (lf 104466221613116) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 68727329169461)) (node (node (lf 113810124955783) (lf 7822284261949826400280) (lf 113810124955783) (lf 113810124955783)) (node (lf 103366241058964) (lf 14966718520) (lf 103366241058964) (lf 103366241058964)) (lf 1810635) (lf 3162371)) (node (node (lf 10330428896601853558792) (lf 1144019866924613660) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 140200551833759) (lf 87970863284244) (lf 140200551833759) (lf 140200551833759)) (lf 7047258149) (lf 3440961)) (node (node (lf 1351717) (lf 9371756729744811786280) (lf 1351717) (lf 1351717)) (node (lf 128107668906121) (lf 15973220462) (lf 128107668906121) (lf 128107668906121)) (lf 16175177963) (lf 3473785))) (node (node (node (lf 11208351879) (lf 819738698689249304) (lf 11208351879) (lf 11208351879)) (node (lf 7449436175) (lf 123159127523406) (lf 7449436175) (lf 7449436175)) (lf 990909030104334484) (lf 7986815033)) (node (node (lf 10403094675) (lf 9372026936926361485336) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161190) (lf 96767761776648) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 6510321693) (lf 3375377)) (node (node (lf 972865490711117960) (lf 6641584558137745408030) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115557105825) (lf 103364025614356) (lf 106115557105825) (lf 106115557105825)) (lf 16040927463) (lf 3440975)) (node (node (lf 127005875298439) (lf 8855301938875533361192) (lf 127005875298439) (lf 127005875298439)) (node (lf 14832771269) (lf 96768163774502) (lf 14832771269) (lf 14832771269)) (lf 7584211023) (lf 3539327))) (node (node (node (lf 92919001325701) (lf 6641584554839210524696) (lf 92919001325701) (lf 92919001325701)) (node (lf 133602945179827) (lf 9298059838636526469184) (lf 133602945179827) (lf 133602945179827)) (lf 2023575) (lf 17114816755)) (node (node (lf 99516071190661) (lf 1008898681950502940) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639465) (lf 81373255860236) (lf 3825639465) (lf 3825639465)) (lf 2089183) (lf 3490077)) (node (node (lf 10478164998020038557708) (lf 7084369466302363254814) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 15369576645) (lf 1044926383753330726) (lf 15369576645) (lf 15369576645)) (lf 7047028777) (lf 3408225)) (node (node (lf 10920724715757726105608) (lf 109963242962996) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 100949364644899552838074382) (lf 104465416306744) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1144045712696983758) (lf 954852741804097566)))) (node (node (node (node (lf 1335431) (lf 13423370312) (lf 1335431) (lf 1335431)) (node (lf 7181000715) (lf 138550679928886) (lf 7181000715) (lf 7181000715)) (node (lf 7583965257) (lf 11946328114) (lf 7583965257) (lf 7583965257)) (lf 1085497268139327664)) (node (node (lf 1946263563) (lf 9297978751853001097240) (lf 1946263563) (lf 1946263563)) (node (lf 33538661720085) (lf 8855392031758801862734) (lf 33538661720085) (lf 33538661720085)) (lf 1007709) (lf 14093884496544902398014)) (node (node (lf 10671562903) (lf 13825064988) (lf 10671562903) (lf 10671562903)) (node (lf 35738356211743) (lf 103363622961166) (lf 35738356211743) (lf 35738356211743)) (lf 1925351) (lf 3309875)) (node (node (lf 123156108132504) (lf 9371846796239801221150) (lf 123156108132504) (lf 123156108132504)) (node (lf 99135754527527676485877828) (lf 130852622024760) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16846282987) (lf 3457393))) (node (node (node (lf 11074084997) (lf 17046986878) (lf 11074084997) (lf 11074084997)) (node (lf 12684927117) (lf 116561118134336) (lf 12684927117) (lf 12684927117)) (node (lf 1728707) (lf 129754989428796) (lf 1728707) (lf 1728707)) (lf 974951)) (node (node (lf 113260302033034) (lf 9371810764144247308312) (lf 113260302033034) (lf 113260302033034)) (node (lf 34638441930791) (lf 127557509644344) (lf 34638441930791) (lf 34638441930791)) (lf 2056415) (lf 3285391)) (node (node (lf 10330573028832560988168) (lf 1144024264971190300) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 139650863194270) (lf 765693304271880212) (lf 139650863194270) (lf 139650863194270)) (lf 7852564549) (lf 3547567)) (node (node (lf 12148088997) (lf 9371765736944066543656) (lf 12148088997) (lf 12148088997)) (node (lf 8560262138234951729288) (lf 96768029556772) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16175177957) (lf 3375485))) (node (node (node (lf 7305658333200028598407) (lf 927825091356753944) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449600015) (lf 123159530176596) (lf 7449600015) (lf 7449600015)) (lf 778263) (lf 1693418338862694456)) (node (node (lf 15944596496403) (lf 10603446300) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653868811560468630) (lf 792724803009429512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305045) (lf 3178773)) (node (node (lf 2080595987) (lf 8855193846986918133790) (lf 2080595987) (lf 2080595987)) (node (lf 869299194305052832) (lf 130851816718356) (lf 869299194305052832) (lf 869299194305052832)) (lf 16040911047) (lf 3375445)) (node (node (lf 1035927981061849222) (lf 8855392010868080934952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906414733) (lf 11140530214) (lf 15906414733) (lf 15906414733)) (lf 140203907735787) (lf 13087473688))) (node (node (node (lf 900803497552822404) (lf 7379454317788934766616) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1089971177395601554) (lf 8855365002464456196160) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 5973385289) (lf 68727329366077)) (node (node (lf 810731505810817156) (lf 12080021532) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543129) (lf 11812306956) (lf 4362543129) (lf 4362543129)) (lf 12986944728738600517712) (lf 3440927)) (node (node (lf 10551960982613777399822) (lf 105563719991326) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670170696942895236) (lf 97868347342898) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 128108608430249) (lf 3514795)) (node (node (lf 92919941079177) (lf 131953475846196) (lf 92919941079177) (lf 92919941079177)) (node (lf 113813078204559) (lf 1441848) (lf 113813078204559) (lf 113813078204559)) (lf 1657386792662171752) (lf 12080930868)))) (node (node (node (node (lf 1335443) (lf 14227767363) (lf 1335443) (lf 1335443)) (node (lf 11879669925) (lf 8265006136212335362102) (lf 11879669925) (lf 11879669925)) (node (lf 16174948559) (lf 1071971067906097208) (lf 16174948559) (lf 16174948559)) (lf 1126035163082014898)) (node (node (lf 1155205) (lf 113259898847256) (lf 1155205) (lf 1155205)) (node (lf 93091568025198314593337364) (lf 9372026969911710318676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1007699) (lf 140204578889967)) (node (node (lf 12282159251) (lf 16912449564) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956063) (lf 114358739402766) (lf 69823350956063) (lf 69823350956063)) (lf 1990891) (lf 3359031)) (node (node (lf 303139) (lf 9371900839435329765406) (lf 303139) (lf 303139)) (node (lf 99135754527527676485861384) (lf 103364831379516) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15772246187) (lf 3391859))) (node (node (node (lf 13221666949) (lf 1008919572671742019) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280492531852) (lf 139650862661696) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 64327135043605) (lf 130855037943876) (lf 64327135043605) (lf 64327135043605)) (lf 8523800631)) (node (node (lf 5435940873) (lf 8855364980474223640600) (lf 5435940873) (lf 5435940873)) (node (lf 93696104703966975552176150) (lf 950373883335802942) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1728667) (lf 3482023)) (node (node (lf 88520954912905) (lf 1144027563506122780) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441187619047702584) (lf 846773496901500948) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15638241445) (lf 3293509)) (node (node (lf 15369412773) (lf 116559507521576) (lf 15369412773) (lf 15369412773)) (node (lf 7181295691) (lf 97867541135396) (lf 7181295691) (lf 7181295691)) (lf 1974509) (lf 3473789))) (node (node (node (lf 2751668233) (lf 1143997876691763224) (lf 2751668233) (lf 2751668233)) (node (lf 16174686377) (lf 131956428636256) (lf 16174686377) (lf 16174686377)) (lf 103367511432038938879508502) (lf 8523849851)) (node (node (lf 46731190542357) (lf 954849988058529820) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558553) (lf 1044931879700856840) (lf 35737953558553) (lf 35737953558553)) (lf 16980353237) (lf 3424537)) (node (node (lf 86871821664394) (lf 7084360459103108497438) (lf 86871821664394) (lf 86871821664394)) (node (lf 581699) (lf 846766900637040676) (lf 581699) (lf 581699)) (lf 1908841) (lf 3490133)) (node (node (lf 57727112241189) (lf 9298239969427482083368) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472298791052) (lf 96768432209962) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 140203907735759) (lf 1597468))) (node (node (node (lf 1138699) (lf 9297915701458217795608) (lf 1138699) (lf 1138699)) (node (lf 31339638579221) (lf 8855392024062220468288) (lf 31339638579221) (lf 31339638579221)) (lf 794713) (lf 14020088513050138345532)) (node (node (lf 954862087250813060) (lf 1135006070465789980) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35738221977629) (lf 81373390077966) (lf 35738221977629) (lf 35738221977629)) (lf 123709622460577) (lf 3178789)) (node (node (lf 105014166282383) (lf 123155906297886) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893181639) (lf 114361021759568) (lf 13893181639) (lf 13893181639)) (lf 132506789159081) (lf 3260771)) (node (node (lf 128104447402121) (lf 8265006135112823734324) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125297806) (lf 103365905121340) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192107241) (lf 1008905279020490804))))) (node (node (node (node (node (lf 1106053) (lf 1135007169977434147) (lf 1106053) (lf 1106053)) (node (lf 792726454291169416) (lf 9372080995515052818484) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 62127843434569) (lf 127555160932456) (lf 62127843434569) (lf 62127843434569)) (lf 132507191877809)) (node (node (lf 11476770955) (lf 7379508360984463310872) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412501) (lf 9298239982621621616704) (lf 64324987412501) (lf 64324987412501)) (lf 15101272277) (lf 139105000063164)) (node (node (lf 3691192343) (lf 927841584031383580) (lf 3691192343) (lf 3691192343)) (node (lf 12953559221) (lf 96766553161742) (lf 12953559221) (lf 12953559221)) (lf 1013431976446263456) (lf 3424553)) (node (node (lf 8191210140627843072142) (lf 7822284265248361283614) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503777927) (lf 97867272749106) (lf 15503777927) (lf 15503777927)) (lf 1080992018976014504) (lf 3178861))) (node (node (node (lf 4630585349) (lf 16107462768) (lf 4630585349) (lf 4630585349)) (node (lf 11476967565) (lf 9298086854736732602422) (lf 11476967565) (lf 11476967565)) (node (lf 16174948553) (lf 950328) (lf 16174948553) (lf 16174948553)) (lf 8389566517)) (node (node (lf 647183) (lf 139648178307096) (lf 647183) (lf 647183)) (node (lf 846776247694688404) (lf 116012436684880) (lf 846776247694688404) (lf 846776247694688404)) (lf 104576584825608356753915930) (lf 1148555359906676926)) (node (node (lf 31337759301653) (lf 1008911876090232860) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115691372703) (lf 738678309751390228) (lf 106115691372703) (lf 106115691372703)) (lf 7315726437) (lf 3350935)) (node (node (lf 1368227) (lf 98967321215016) (lf 1368227) (lf 1368227)) (node (lf 128106595131529) (lf 1071984265401319528) (lf 128106595131529) (lf 128106595131529)) (lf 1639378441399517284) (lf 3408249))) (node (node (node (lf 9597689991) (lf 1144052852273938467) (lf 9597689991) (lf 9597689991)) (node (lf 7449436199) (lf 138551887888456) (lf 7449436199) (lf 7449436199)) (lf 8117540287063797563540) (lf 16577781943)) (node (node (lf 149538950184968) (lf 9298167903037351002136) (lf 149538950184968) (lf 149538950184968)) (node (lf 105015642742935) (lf 792711608869699592) (lf 105015642742935) (lf 105015642742935)) (lf 1810525) (lf 3244301)) (node (node (lf 972865490711134356) (lf 1135039055815114780) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 106115691421873) (lf 81371645542420) (lf 106115691421873) (lf 106115691421873)) (lf 7449944167) (lf 3490121)) (node (node (lf 88859811120682653817520134) (lf 7379562412976084877352) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772278987) (lf 127554355527716) (lf 15772278987) (lf 15772278987)) (lf 1957999) (lf 3441023))) (node (node (node (lf 92919001325703) (lf 8264852997332330070040) (lf 92919001325703) (lf 92919001325703)) (node (lf 11289650596080848748562) (lf 139654889193596) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 1728711) (lf 17114833147)) (node (node (lf 83418980840614172431630340) (lf 819747494782369820) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 127552476479496) (lf 35737953542169) (lf 35737953542169)) (lf 778271) (lf 3391773)) (node (node (lf 10478164980977407000588) (lf 9297969747952281223198) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953940559313576148996) (lf 96768164626470) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7584161865) (lf 3359067)) (node (node (lf 57728185999397) (lf 8264961099116549947444) (lf 57728185999397) (lf 57728185999397)) (node (lf 100948774286038799349235726) (lf 11409457194) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1080995317913796814) (lf 10603749406)))) (node (node (node (node (lf 1597573) (lf 12885450816) (lf 1597573) (lf 1597573)) (node (lf 1044931881915957384) (lf 116560447045686) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7583965263) (lf 1441908) (lf 7583965263) (lf 7583965263)) (lf 8892402629997261095088)) (node (node (lf 11476885643) (lf 100065759117336) (lf 11476885643) (lf 11476885643)) (node (lf 31339638464533) (lf 9298239987019668127816) (lf 31339638464533) (lf 31339638464533)) (lf 15101272217) (lf 139104060407996)) (node (node (lf 3691241495) (lf 1144014369366392860) (lf 3691241495) (lf 3691241495)) (node (lf 138551351550132) (lf 78073110659086) (lf 138551351550132) (lf 138551351550132)) (lf 1990885) (lf 3457327)) (node (node (lf 123708011454623) (lf 9371810767442782191646) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874309) (lf 104464342564920) (lf 57729796874309) (lf 57729796874309)) (lf 7449960523) (lf 3285391))) (node (node (node (lf 4630814725) (lf 16912449603) (lf 4630814725) (lf 4630814725)) (node (lf 12685025421) (lf 9372080996614564446262) (lf 12685025421) (lf 12685025421)) (node (lf 696403) (lf 107764756545596) (lf 696403) (lf 696403)) (lf 112434676543674628493180980)) (node (node (lf 86871016292486) (lf 8265006119719660945432) (lf 86871016292486) (lf 86871016292486)) (node (lf 1499191) (lf 116012436815952) (lf 1499191) (lf 1499191)) (lf 2056413) (lf 3227907)) (node (node (lf 10330573011789929414664) (lf 927851479636181020) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105565935550622) (lf 10738630676) (lf 105565935550622) (lf 105565935550622)) (lf 7852630117) (lf 3473729)) (node (node (lf 10773348927599102173218) (lf 100066832859176) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8560262142083443769540) (lf 1310836) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16980484331) (lf 3506553))) (node (node (node (lf 13355835527) (lf 10200776728) (lf 13355835527) (lf 13355835527)) (node (lf 4228177935) (lf 131955220676686) (lf 4228177935) (lf 4228177935)) (lf 729159) (lf 7852597305)) (node (node (lf 12013707411) (lf 9372080980121890029592) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161174) (lf 87970057486344) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 8389369941) (lf 3440913)) (node (node (lf 1269787) (lf 92369580261406) (lf 1269787) (lf 1269787)) (node (lf 869299194305052832) (lf 107762072190996) (lf 869299194305052832) (lf 869299194305052832)) (lf 16577798375) (lf 3457359)) (node (node (lf 819747502366670982) (lf 9298023796645367906344) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15906513093) (lf 846773498109460518) (lf 15906513093) (lf 15906513093)) (lf 69826438291535) (lf 10200834072))) (node (node (node (lf 110511187370117) (lf 6715371531134182948888) (lf 110511187370117) (lf 110511187370117)) (node (lf 133602945163411) (lf 9371846814931498893376) (lf 133602945163411) (lf 133602945163411)) (lf 9076798002143725928598) (lf 17114816747)) (node (node (lf 117108257235077) (lf 1080956277062172700) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825639449) (lf 87970325921804) (lf 3825639449) (lf 3825639449)) (lf 1826975) (lf 3522845)) (node (node (lf 1302559) (lf 7822239229252087496734) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 11141382182) (lf 125908377215173) (lf 125908377215173)) (lf 108807456308923179341512744) (lf 3440993)) (node (node (lf 10920940896786378440712) (lf 113261777895476) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 131405666967751) (lf 127555160834104) (lf 131405666967751) (lf 131405666967751)) (lf 1974385) (lf 954870333990141982)))) (node (node (node (node (lf 1597575) (lf 13826023502) (lf 1597575) (lf 1597575)) (node (lf 1342130965958639626) (lf 139650191573046) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 7584096337) (lf 12616958008) (lf 7584096337) (lf 7584096337)) (lf 7852679219)) (node (node (lf 1946263557) (lf 9371765728147973521432) (lf 1946263557) (lf 1946263557)) (node (lf 64325524299813) (lf 9371900865823608832078) (lf 64325524299813) (lf 64325524299813)) (lf 761883) (lf 14093884496544365527102)) (node (node (lf 10268893319) (lf 14227767324) (lf 10268893319) (lf 10268893319)) (node (lf 69823350956087) (lf 8781505941087655018510) (lf 69823350956087) (lf 69823350956087)) (lf 1990887) (lf 3326259)) (node (node (lf 1008911880453079192) (lf 7822347315643144585246) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135164195684672269221896) (lf 10738368568) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040943819) (lf 3482023))) (node (node (node (lf 13221568645) (lf 17046683715) (lf 13221568645) (lf 13221568645)) (node (lf 15906349197) (lf 123158187999296) (lf 15906349197) (lf 15906349197)) (node (lf 1990867) (lf 130854501072956) (lf 1990867) (lf 1990867)) (lf 974903)) (node (node (lf 113260302033030) (lf 7600959361861928157208) (lf 113260302033030) (lf 113260302033030)) (node (lf 93694038668630720082395158) (lf 1826872) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1826971) (lf 3293443)) (node (node (lf 10330573028832560971784) (lf 1008919572671741980) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 139650796011678) (lf 93468420816916) (lf 139650796011678) (lf 139650796011678)) (lf 6778560549) (lf 3178821)) (node (node (lf 11342749829) (lf 105564391079976) (lf 11342749829) (lf 11342749829)) (node (lf 8560262142083443769480) (lf 855780697230000164) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16175177957) (lf 3391869))) (node (node (node (lf 1122313) (lf 1008889885857382424) (lf 1122313) (lf 1122313)) (node (lf 1360147564766511142) (lf 131955623329876) (lf 1360147564766511142) (lf 1360147564766511142)) (lf 974919) (lf 1693418338057388088)) (node (node (lf 46731190509587) (lf 864777994168942620) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558581) (lf 96766150508552) (lf 35737953558581) (lf 35737953558581)) (lf 1843421) (lf 3277077)) (node (node (lf 2080595979) (lf 9297915704756752678942) (lf 2080595979) (lf 2080595979)) (node (lf 106115624206496) (lf 9933062164) (lf 106115624206496) (lf 106115624206496)) (lf 16040911015) (lf 3391829)) (node (node (lf 1384489) (lf 8855446054063609479208) (lf 1384489) (lf 1384489)) (node (lf 1062970472298791108) (lf 7010609516003201613862) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 132507192090831) (lf 1134996726496591896))) (node (node (node (lf 900812293645844612) (lf 7600815246673852039192) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1482805) (lf 9298086860234290741312) (lf 1482805) (lf 1482805)) (lf 729173) (lf 14020088513050675347548)) (node (node (lf 954846693886673028) (lf 900818886352863260) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825541145) (lf 97865930522636) (lf 3825541145) (lf 3825541145)) (lf 1585320401457348696) (lf 3473695)) (node (node (lf 10551960982613777367054) (lf 109961766567966) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630279) (lf 11812470840) (lf 1630279) (lf 1630279)) (lf 132506789388489) (lf 3539297)) (node (node (lf 128104447402149) (lf 138550545711156) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405532684431) (lf 855787295105073212) (lf 131405532684431) (lf 131405532684431)) (lf 1657386792662171728) (lf 12080144436)))) (node (node (node (node (lf 1597587) (lf 14228676692) (lf 1597587) (lf 1597587)) (node (lf 12685025451) (lf 9298023804341949300790) (lf 12685025451) (lf 12685025451)) (node (lf 123709085573321) (lf 13959299128) (lf 123709085573321) (lf 123709085573321)) (lf 8389566579)) (node (node (lf 1171471) (lf 116558433779736) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 9372026976508780085344) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 679963) (lf 140204578889919)) (node (node (lf 10671546503) (lf 17046683676) (lf 10671546503) (lf 10671546503)) (node (lf 4228309023) (lf 127552879132686) (lf 4228309023) (lf 4228309023)) (lf 1925315) (lf 3424567)) (node (node (lf 319523) (lf 9371954882630858309662) (lf 319523) (lf 319523)) (node (lf 110514274869385) (lf 12617777212) (lf 110514274869385) (lf 110514274869385)) (lf 9224444023324234301610) (lf 3424627))) (node (node (node (lf 13221798021) (lf 1135020366734786638) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877562298508) (lf 113263120072776) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 102762974726248130400632900) (lf 13154287684) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114783987)) (node (node (lf 5435924489) (lf 9371873814539030609944) (lf 5435924489) (lf 5435924489)) (node (lf 93696104730989123407757334) (lf 14161526846) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 2056395) (lf 3514795)) (node (node (lf 119307280490633) (lf 1080980466318344220) (lf 119307280490633) (lf 119307280490633)) (node (lf 1441187619047702584) (lf 11812372500) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906676933) (lf 3342661)) (node (node (lf 8412526037914533249156) (lf 123156577386536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302214667) (lf 1071946878650089508) (lf 5302214667) (lf 5302214667)) (lf 16980484325) (lf 3506557))) (node (node (node (lf 4899151881) (lf 6198817661073102192664) (lf 4899151881) (lf 4899151881)) (node (lf 16174817457) (lf 138553498501216) (lf 16174817457) (lf 16174817457)) (lf 1777875) (lf 8389615731)) (node (node (lf 46732801155093) (lf 1008893184392282140) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543159) (lf 9127264264) (lf 4362543159) (lf 4362543159)) (lf 2072797) (lf 3473689)) (node (node (lf 33537051025429) (lf 7379508364282998194206) (lf 33537051025429) (lf 33537051025429)) (node (lf 1614019) (lf 882795697656070180) (lf 1614019) (lf 1614019)) (lf 7584161895) (lf 3539285)) (node (node (lf 31338833174537) (lf 9372026945722454507560) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062970471896088716) (lf 11812552746) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 140203773485263) (lf 123158389325852))) (node (node (node (lf 1006739467) (lf 9371702677753190219800) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864371) (lf 9298113881832055013440) (lf 64325255864371) (lf 64325255864371)) (lf 6510288921) (lf 14020088509751603462204)) (node (node (lf 1237015) (lf 1144013269854748700) (lf 1237015) (lf 1237015)) (node (lf 68723839311925) (lf 96767761825806) (lf 68723839311925) (lf 68723839311925)) (lf 1013431976714764496) (lf 3227941)) (node (node (lf 105014032031887) (lf 131951999451166) (lf 105014032031887) (lf 105014032031887)) (node (lf 15503794375) (lf 127555161292904) (lf 15503794375) (lf 15503794375)) (lf 1080992019110461640) (lf 3309923)) (node (node (lf 97318121808009) (lf 9298023803242437673012) (lf 97318121808009) (lf 97318121808009)) (node (lf 8781650092566125265038) (lf 12617908284) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507192107217) (lf 12214255651))))) (node (node (node (node (node (lf 1138821) (lf 1144014371850010678) (lf 1138821) (lf 1138821)) (node (lf 1044931881915957412) (lf 105565330604086) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5436465225) (lf 15570698344) (lf 5436465225) (lf 5436465225)) (lf 132506789224625)) (node (node (lf 10403045515) (lf 8855247886883911794712) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286629) (lf 9372026958916594040896) (lf 33538930286629) (lf 33538930286629)) (lf 14564368585) (lf 139104999932092)) (node (node (lf 2080563219) (lf 954863182198259740) (lf 2080563219) (lf 2080563219)) (node (lf 139101174472885) (lf 846773496498847758) (lf 139101174472885) (lf 139101174472885)) (lf 106994141370981130044981282) (lf 3457321)) (node (node (lf 8191210140077751713934) (lf 8265006123018195828766) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486430125394151096454) (lf 846774597218435122) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1925227) (lf 3244397))) (node (node (node (lf 2483134469) (lf 16107724912) (lf 2483134469) (lf 2483134469)) (node (lf 12685025445) (lf 9298167919530025418806) (lf 12685025445) (lf 12685025445)) (node (lf 16175079633) (lf 8560145037491505184828) (lf 16175079633) (lf 16175079633)) (lf 7852564565)) (node (node (lf 5301854223) (lf 7379562404179991855128) (lf 5301854223) (lf 5301854223)) (node (lf 103366241173668) (lf 1728672) (lf 103366241173668) (lf 103366241173668)) (lf 1827037) (lf 1148553160883421374)) (node (node (lf 31337759301641) (lf 1080969471201902620) (lf 31337759301641) (lf 31337759301641)) (node (lf 140200686117047) (lf 87970862792724) (lf 140200686117047) (lf 140200686117047)) (lf 7852597349) (lf 3375425)) (node (node (lf 1400995) (lf 7084360464600666636328) (lf 1400995) (lf 1400995)) (node (lf 128107668971721) (lf 15570567272) (lf 128107668971721) (lf 128107668971721)) (lf 1639378441600868452) (lf 3424633))) (node (node (node (lf 11208302727) (lf 711652306021744664) (lf 11208302727) (lf 11208302727)) (node (lf 4228210703) (lf 139651399532616) (lf 4228210703) (lf 4228210703)) (lf 990910679573217428) (lf 1144050111280365750)) (node (node (lf 3422724115) (lf 9371954879332323426328) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322663) (lf 7674485120582419595272) (lf 135802505322663) (lf 135802505322663)) (lf 6510321749) (lf 3293453)) (node (node (lf 972861642219094152) (lf 1144046255204073500) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691421857) (lf 9932570644) (lf 106115691421857) (lf 106115691421857)) (lf 7047274535) (lf 3539273)) (node (node (lf 100616656707719) (lf 7822284270745919422504) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893197963) (lf 130852890460196) (lf 13893197963) (lf 13893197963)) (lf 69826572574799) (lf 3473791))) (node (node (node (lf 110511187370119) (lf 8855148807692109463576) (lf 110511187370119) (lf 110511187370119)) (node (lf 11289920812058490978322) (lf 8265042170506912530496) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 2023623) (lf 16980599027)) (node (node (lf 99516071190675) (lf 11274616860) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543157) (lf 129751499767816) (lf 4362543157) (lf 4362543157)) (lf 1843423) (lf 3440925)) (node (node (lf 10478164998020038606868) (lf 9371756724247253647390) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11953940565910645915652) (lf 91270202982438) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7584161833) (lf 3318163)) (node (node (lf 57727112224777) (lf 9297978767246163886132) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465358) (lf 97868346490930) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1144046262788374734) (lf 13087522846)))) (node (node (node (node (lf 1138823) (lf 13087801408) (lf 1138823) (lf 1138823)) (node (lf 1044931881915941000) (lf 123157516910646) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 62128917192777) (lf 11945836594) (lf 62128917192777) (lf 62128917192777)) (lf 1085498367919390896)) (node (node (lf 7453250302387237781643) (lf 7084369463003828371480) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 9372026963314640552008) (lf 64325255864357) (lf 64325255864357)) (lf 14564270233) (lf 2089087)) (node (node (lf 3691175943) (lf 12885426204) (lf 3691175943) (lf 3691175943)) (node (lf 1564735) (lf 9529917454) (lf 1564735) (lf 1564735)) (lf 1876163) (lf 3162419)) (node (node (lf 123708011454617) (lf 7822320294045380313118) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535120437257) (lf 114359947362360) (lf 44535120437257) (lf 44535120437257)) (lf 16040960235) (lf 3375473))) (node (node (node (lf 9463472261) (lf 16913031292) (lf 9463472261) (lf 9463472261)) (node (lf 15906349233) (lf 109964048269376) (lf 15906349233) (lf 15906349233)) (node (lf 942163) (lf 114361826410556) (lf 942163) (lf 942163)) (lf 2023543)) (node (node (lf 927828394254614662) (lf 8855301930079440338968) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638441930803) (lf 14161412212) (lf 34638441930803) (lf 34638441930803)) (lf 1810587) (lf 3252619)) (node (node (lf 10330573028832560988180) (lf 1080973869248479260) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 139650863194294) (lf 792723704303091732) (lf 139650863194294) (lf 139650863194294)) (lf 7315693637) (lf 3506497)) (node (node (lf 10773348921001831055364) (lf 8264961092519480180776) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7969930299079227113608) (lf 792724804888477732) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1941739) (lf 3539321))) (node (node (node (lf 11208417415) (lf 864774695634042904) (lf 11208417415) (lf 11208417415)) (node (lf 7449600039) (lf 138552290541646) (lf 7449600039) (lf 7449600039)) (lf 974937) (lf 1693418338862825560)) (node (node (lf 7748434236364146507923) (lf 756691601501437980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 10738532360) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6241820701) (lf 3457297)) (node (node (lf 2080612379) (lf 7822176178857304195102) (lf 2080612379) (lf 2080612379)) (node (lf 106115624304816) (lf 114359142055956) (lf 106115624304816) (lf 106115624304816)) (lf 15638257863) (lf 3490127)) (node (node (lf 1035927981128999074) (lf 9371846801737359360040) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 14027366541) (lf 1044931881714122790) (lf 14027366541) (lf 14027366541)) (lf 8523735143) (lf 10939990040))) (node (node (node (lf 110512261243017) (lf 92369177608216) (lf 110512261243017) (lf 110512261243017)) (node (lf 819754100241744018) (lf 7822347334334842257472) (lf 819754100241744018) (lf 819754100241744018)) (lf 1777753) (lf 1144052860663513322)) (node (node (lf 117110136316053) (lf 1134999473395925020) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953443865) (lf 10738565132) (lf 35737953443865) (lf 35737953443865)) (lf 1843297) (lf 3359007)) (node (node (lf 10551960965571011592206) (lf 8264961087021922041886) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15369674949) (lf 96768433061930) (lf 15369674949) (lf 15369674949)) (lf 132506789404873) (lf 3473761)) (node (node (lf 10920940896786378424328) (lf 116560312827956) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 114912858267791) (lf 130853695766584) (lf 114912858267791) (lf 114912858267791)) (lf 62129856946281) (lf 13087604776)))) (node (node (node (node (lf 1204363) (lf 14227767331) (lf 1204363) (lf 1204363)) (node (lf 15771984011) (lf 7600923349557583544374) (lf 15771984011) (lf 15771984011)) (node (lf 14027448521) (lf 12751192120) (lf 14027448521) (lf 14027448521)) (lf 111830139851395719213236274)) (node (node (lf 1206980094170578948) (lf 105563317338136) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 64325524299797) (lf 9298239990318203011150) (lf 64325524299797) (lf 64325524299797)) (lf 778267) (lf 14093884494345342271550)) (node (node (lf 12282175639) (lf 15033171996) (lf 12282175639) (lf 12282175639)) (node (lf 4362592287) (lf 8781587005880947834894) (lf 4362592287) (lf 4362592287)) (lf 1892547) (lf 3506485)) (node (node (lf 123158188531870) (lf 9298086841542593069086) (lf 123158188531870) (lf 123158188531870)) (node (lf 99135754527523827993837576) (lf 1310776) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16040943787) (lf 3506545))) (node (node (node (lf 13221601413) (lf 17047249022) (lf 13221601413) (lf 13221601413)) (node (lf 846773498378748044) (lf 131954281152576) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1728659) (lf 12617416764) (lf 1728659) (lf 1728659)) (lf 8523800691)) (node (node (lf 1006739465) (lf 8855337958876459368472) (lf 1006739465) (lf 1006739465)) (node (lf 93696104730989123407855654) (lf 14161510460) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1728715) (lf 3326211)) (node (node (lf 88520954929301) (lf 1080977167783411740) (lf 88520954929301) (lf 88520954929301)) (node (lf 1581121) (lf 801737500627714068) (lf 1581121) (lf 1581121)) (lf 15906709733) (lf 3227973)) (node (node (lf 15369314469) (lf 109962437656616) (lf 15369314469) (lf 15369314469)) (node (lf 8560262142083443753096) (lf 1044931881579905060) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16980517101) (lf 3416479))) (node (node (node (lf 1677795335) (lf 1080947480969052184) (lf 1677795335) (lf 1677795335)) (node (lf 1360147564766478350) (lf 138552693194836) (lf 1360147564766478350) (lf 1360147564766478350)) (lf 581655) (lf 1693417238545760312)) (node (node (lf 15944596496389) (lf 900806791724777500) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339772813337) (lf 846773496096194568) (lf 31339772813337) (lf 31339772813337)) (lf 16980386013) (lf 3375385)) (node (node (lf 10671579283) (lf 9371702681051725103134) (lf 10671579283) (lf 10671579283)) (node (lf 106115489988768) (lf 747687708834709540) (lf 106115489988768) (lf 106115489988768)) (lf 16577781927) (lf 3424597)) (node (node (lf 31338833174565) (lf 9298167911833444024360) (lf 31338833174565) (lf 31338833174565)) (node (lf 990906280788394124) (lf 103365233573926) (lf 990906280788394124) (lf 990906280788394124)) (lf 140203907735783) (lf 1135014318682636312))) (node (node (node (lf 900812294652502150) (lf 8264898033328603856920) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 33538930286643) (lf 9371873836529263165504) (lf 33538930286643) (lf 33538930286643)) (lf 5973385241) (lf 14020088513050675347516)) (node (node (lf 954862087250813074) (lf 1008905279020367900) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 94298575369917379513745432) (lf 9395699724) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 1585320401457348688) (lf 3490079)) (node (node (lf 88521357615247) (lf 113260301500446) (lf 88521357615247) (lf 88521357615247)) (node (lf 5302198343) (lf 103365905481788) (lf 5302198343) (lf 5302198343)) (lf 132506789388457) (lf 3162467)) (node (node (lf 97318121824393) (lf 139650057355316) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092566125297862) (lf 882808892869345340) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1657386792662138960) (lf 13087703092)))) (node (node (node (node (lf 7158066364012550996100) (lf 15033720928) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879669901) (lf 9371810780636921724982) (lf 11879669901) (lf 11879669901)) (node (lf 132505178595529) (lf 127551134302264) (lf 132505178595529) (lf 132505178595529)) (lf 68727329415253)) (node (node (lf 122891) (lf 123155503644696) (lf 122891) (lf 122891)) (node (lf 103915996995749) (lf 116010289053710) (lf 103915996995749) (lf 103915996995749)) (lf 1007691) (lf 140204578824383)) (node (node (lf 12282224791) (lf 900825483422728220) (lf 12282224791) (lf 12282224791)) (node (lf 8523341879) (lf 129751902421006) (lf 8523341879) (lf 8523341879)) (lf 1990851) (lf 3506487)) (node (node (lf 352291) (lf 9298239963929923944478) (lf 352291) (lf 352291)) (node (lf 128107132035271) (lf 12751994942) (lf 128107132035271) (lf 128107132035271)) (lf 1941613) (lf 3342709))) (node (node (node (lf 1006706695) (lf 1135030259721961507) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877964951692) (lf 116561655005256) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 102762089264516544363790356) (lf 127557308317776) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880247)) (node (node (lf 149534520999944) (lf 8855392002071987912728) (lf 149534520999944) (lf 149534520999944)) (node (lf 105015642841255) (lf 14966833214) (lf 105015642841255) (lf 105015642841255)) (lf 1663131) (lf 3547567)) (node (node (lf 119307817394313) (lf 1080987063388209180) (lf 119307817394313) (lf 119307817394313)) (node (lf 175926223028284) (lf 6936777493816350752788) (lf 175926223028284) (lf 175926223028284)) (lf 15369543845) (lf 3408201)) (node (node (lf 1368103) (lf 131952670539816) (lf 1368103) (lf 1368103)) (node (lf 1695947) (lf 11006312484) (lf 1695947) (lf 1695947)) (lf 16980484325) (lf 3359103))) (node (node (node (lf 4899282953) (lf 6715326495137909162008) (lf 4899282953) (lf 4899282953)) (node (lf 132504104607913) (lf 139653010145376) (lf 132504104607913) (lf 132504104607913)) (lf 1777863) (lf 8389615723)) (node (node (lf 46731190509573) (lf 1080950779503951900) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339772715033) (lf 7674692286165279014920) (lf 31339772715033) (lf 31339772715033)) (lf 794719) (lf 3490073)) (node (node (lf 33537051025421) (lf 7600869293167915466782) (lf 33537051025421) (lf 33537051025421)) (node (lf 1630403) (lf 1044925284241702948) (lf 1630403) (lf 1630403)) (lf 7584161893) (lf 3359063)) (node (node (lf 57728185999399) (lf 9372080988917983051816) (lf 57728185999399) (lf 57728185999399)) (node (lf 1062970472298741900) (lf 11408965674) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 140203773452495) (lf 131954482479132))) (node (node (node (lf 2885787659) (lf 6715425574329711493144) (lf 2885787659) (lf 2885787659)) (node (lf 64325524299827) (lf 9371900858127027437632) (lf 64325524299827) (lf 64325524299827)) (lf 729161) (lf 139105067180221)) (node (node (lf 1677910035) (lf 12214255644) (lf 1677910035) (lf 1677910035)) (node (lf 68723839311901) (lf 87970460139534) (lf 68723839311901) (lf 68723839311901)) (lf 8302034753247350751392) (lf 3309861)) (node (node (lf 8191075032088930599054) (lf 138549069316126) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13490512007) (lf 130853696176238) (lf 13490512007) (lf 13490512007)) (lf 1080992019110461608) (lf 3342691)) (node (node (lf 128104984289445) (lf 9371810779537410097204) (lf 128104984289445) (lf 128104984289445)) (node (lf 8781650092016033906830) (lf 1062953977476120638) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192107185) (lf 12215148598))))))
set_option maxRecDepth 524288 in
private def p26977 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x196c6ba4755899a1d526d8c0e1099e18a467442cb8f6e1e92164c2c908d60b2a6d7c6eb0ee61ef23aac65b0c6210b423a86230ea936b66b5864e98ab31540b84dab8c8636126d4c1171b4f12240a24d8589d636126d2c42d1b47188c2204d5f88f6137c2658d5f09e9368626884830c4634926cfc1711b3b334c1a04d9b89ce365a6ccc3f10165365e24685009a3b334419f44a7895e129c68e475588821d543ad87b70ee61e943e187bd0c9e1a442f786749b2b31c43d24d938c52194a67bc63119ed339626f847b0992339238dc7c10e3536463d286529b1f343c3d1475f8f821d7c22d4d8d8c7a19042914d8b9a2a0d02683c4a31a0d111e24484469b13139c214848b09f91cc639987309b0f1f1c3a6c7950e99361633286a29b070174099468789b61a1a6c0c311067935f60a784e51af935fe06d812e9a9b13941908d4c9afb132c27a87690f821bbc6bdc31d189535e631286529aef11ec26584f49aeb1a4c68884f481930adc15e80c904cd35ce07784469ae311fc6b7c5650ca935b627183231a0113c623c840f09e135ae22a83989ad3135421384fc9acf036418081669acb01740964d6389da0c946b180450309358e27683251a3e06bc0ab801e9a9b196c6a68c4a9ac311e420884f29abf1da43e087bf0b921a5a6aec4cb1a09356e2e485f6996b10c465a4d599a0a04043ba81710df31ccc37c4b5b97162e6c1478b5a9aaf13043434d558f521c726a9c4cb08fa34140978d518eda353e3d486da9a9b052c6834cd599aa05c26a5c7270e5e1f043b986ef0ee205c424a84f499a333443df4d498bb60fda6a3c4eb0652060426086a29a4334843774d4587e217926a1c66d0cd6148a689c4350cd6186a37bc6f71a260cfa6a0c43109b2111a69fc431088d34f61b484429a770efc1eb4d3996fe2dbc1228b649a6f1cbc66f81729a6b10c42214d338ee61dc2137c0cd04dd34c60b38d2f8dca1b62664c14f020233240b8407998ae04ba03bc077000a01e2696c4d70d0d34ae16d83408bf7152c29b85fa9a53139405081749a4f17142fb4d2581b633a62168ce89a47174c2eb852299db138c6764d218f821da268fc4ed064a347608f818099db13d43b487c10dde1efc6764d1b8ee61bac0b34cf188ee10b46784d19989a345e19e8d158ee2344e3b9872e99e733cc3aa4d118ed2343e3e087be9a1b1374685c5b70d113426271863b062a1a4a683c4e30c760c843494d0588fa13d2681c6930f7e1f04393833c9a03172434a4cff86f60ed2635cc6b0cf133f63db87b499f71d6c3b987bd0cf11cfe3aa87b70e7d1d5e3d4875699f310b4238844118e6313267bc4e30cb6332c3498cf58f6a33ce3db87c299e311040978cef8eaa1edc36c4ced82e211643494ceb8eaa1edc3784ce988821d5c3d486e702cd339e2a586a099cb19e427a8c6b98d61ed2671c1170289338605180c299bf1dcc37b46e58f6e1b9266ec4d70a01336e02a80c299b3194c66bc7710ee61eb22dfc3130b7e335619e8cd38dde33463e08726999f045c666c6430599332e32d86789993059c37787c10dc5323e2738c8e835f05640c0402d805a06ba663c4d906d21112662c2f3090604ca661c5590aae11b2660c5970bc532fe32186a2997b1eb465dc7730dbd32a62a88ca8997315440fc8c988d77117c23086ba996f19943434cb589a6111a1b3c35906cd1cee3b3873a996714fc37d4cb18b1616921bfc37f003d32be03f8096995b06a4289851b03a600441394cab8352003c00b81d30a2a09ca3cfc48708d917ee2fd85808d731ae43cf47818f421e02654c04b03a5329e26e8686994b0c9c2f14ca38a36178a355c6ab000532863d087868a670d64299843b06cd1c3e24384468dc31ec438746bf8d7e1b82346c5070f0a1ec43bb46858d0a12b43464c9f80a211b264ec54b0b01326e2a5857e9933012c0e8478b839a073c007851304311c0e35c878a8a7f1ec4381403d834600f429f81bc992f1e142d1477f8a0e1ae43bf4c9586be01341fa8553070d324e09082d08e23031c13246b38d661c42384c35d007a14fc1b943df8f621c221ecc3df09560f62363c7670d8d32463d087368ef31e1c37ec7a10df91abe35787790a0d323e269848509fd32363658c8b8f821bba644c54b0af902d629c857c816702cc00780b4990f0834102853b0af9164604485910431321631886550d7b0d043d387a90e551aee27384fb0d4212f41fb41318f561eb435d86bd0e861b7c1cc8457026116163ca87428b07161428485829907139c218848508d932062738419077e0fe21fec4e907f931fe2cb85e498fb31e42f04c7b98a6061c1dbc159003d0ec61db845f076131e62ca8593098531de247814698eb123c0a44c738ed631c63db875498df132c0b284f318db1b94635c7b70ed531a61e383fe8e9f1af43a74c6781de051a229c45908a61a4a632c4e906f60efc20b83f887fb0dec1fe4c6386f6139c20e83f898c3139c21184d509f9317e1df83d498bb18641384c5b95a62b540ef8ada8bd3165c10c45e78bd2144c2f34c598266315e37787c10dad3156349814b8dee1dcc3e441418296118c0a04c538232055c0c345bf89ca053c62745ad8b5a16fc2914c5189060b8c3294c4f8626312a626c4df08e2131c27a4c4b821a05c2624c4df082a11f427c4c4788fa13c2622c19b035d) (q (ReplayFast.packedGroup 6 0x31ea3c6c4df18dd1e2e31d8e028f07131c67c477d85ba37a23bdc4d11acd1dde20f8d488a6b137c6b0402d8a6a00b23b9c4df1aed1cce0d3878a8e23068438844f98912319a0b9c4e502e5099e26f84f884cb06841334215834209920cfc19f04290d961ac8364835b066c0d641b1833606c21f2c4e107c911062168440887b10b421e44f789be13da349c4e30d2505be272816e82eb13940ba469589c61a52348c4e30d211a66271869887d713841f543e989c20fa21f1c4e107c50f9e27083e68e331ccc38c46eb8ee61baa3a2c7730e891ab63d086ac8d9f1e5436747078f2a1c1a30bc7a90c2d116e3d4845a8e0b1ea438247658f521e9a3b1c7b70ec502063db8080894b1f04252470b8f821c2a392c7250f051cf6392873c8dab1e3436a47618f621d82355c7b10d55185e3ce86168ec71e6c30b45078ef6141a3b0c7770a0d1b0e3be8506894b1d94252445b8ec6116a35bc76108b50206361808080071adc00146b18d62000a356c6ad00053a0e2a381c5833a0712278c4df09e13a06086817189ca05c273fc47d09e7137c2794d3d890e136469e4e7d8226060234bc4e30d2d314631a8c50989f1394627436d89b60db2673c4eb19cd06be27681ae84df06a41374cdd89d63372299c02b0a6532a60d28ca89933069464c4591834e1642634c4e918d131760d48c5c8bd3069c2f441bd834606f21b9c35d06e5186e21a861a819f10dc06741d3834a074a281c4e70a051406273850089ff139c27f44fd89ce13f20e8c1a503a1073e0d281ce839b06940e6444b8862112a222c43108891126218844887f313a41fc450589ce14121c3c35f070d08660d3821887f713a41fd43f789d20fda1ffc4e907fd1aa627586a88d4313ac35046a589d61a92138c1a904e109ce0d48272830b13b40c2417f89da05fa0c0c4ed0301060e27681828d4713ac35146a789d61a9a650c48b1941344e1938daa997318f46894c61834a32e2629c48b18c1050e2768c52822304440a14e7b812203120c3c4ed030d0df61be846c9cf305bc25083e4988f041423e84df026635446234e77877e0f6a73acd8f0ca539ce01780709ce3132436d4e6f8656129a736c5150afd3956264865b0c623952735c10505790db6218836c99cf19046734e698cca32fa1cbc56b072d16a62d48d8c9ccf13a41bd846c9ccb0c7c6ba4d69823e0b326aec3b901220f6a650c4e709aa108c27f473799421cda6a6c14f1a9934163ad87bc8ee3139c6b447438a76160236fc117028d1b6e26f8d050ee21db43b987a90f5a1b6c71c444389be35721cbc43100c2120c17a86df08b2115409986dd0f2a1d0c1cb83630885398e3ca84550e860e626d1c48309a2368a71cc48305ea01842b58e388ddf1f043778d7a89eb137c27a4e61829e35ea72ac47b1ca9397e17086350ca53976698812a8dbf10c424182f50ad6397432a84570f561eb43ca87730e861b7c1cb812b06c603442224e5d89060bd4030856b1cb704cc65e86549cb3062c0a24e578c62196c26883010c4a395616586789ca71e943274e5181de36a2727c4e5020205c2726c40f0bed392e66883409c93034469f4e478cd2199c2914dcf8b3e373a722c4af09821a2a3a0c7a90e81390e6a8812a9c8312040994e3f8cca3792376c7330dd938f602d812a9c77058405f4e399c4204ca71bc311068138d626b8d888f7f1f0427187bf0d2538ce2738cdc9c63335c32a4e2f8b6e1a12680c4e31a0133b667684511c5b113c62a4e1d80be3872715c2e11c5318d432a4e2783822d926b9c4891ae532fe276832b197d10fe216843e9c4b37dc1a14e23899e036c6784d9f89ca367a710c4590ca9387e37287288e3b1bcc3d4871d1bad38766f780c30e821ea43664e1b85f2059a70cc3770731385e3a486ca9c2b17e43d387a90f2133a62678ce89c2703846744e1181c2059a3b3c2f91a191ad600187670d693566265814f09ca3562707c101025d111e21884db088d383602d81329c1703440b34c4b89ca0c846254d7b89ca35ea6a4c37b1a9138262c286dc8eb71dcc3ad46d18e661b42703cd4f0d99381602680b08e931f043a44dff806201c26fec4e30c6237fa09acdfd0bed04ae09a84510255380e18f8dd69c03135c6cbc4e70316365a6ffc5c90bee1a5c6fecd0f0f1d37ee38d87269bf3128c24981669bef04bc6facd4f0e5537ce228844f057937c6216847501c218a426784409a7b10c469e4cc78862331a6f7c56b08fe017c1bb8407073137b63ba8deb8e620d0a6f4c3150679379e26f8d771a2a36ca3c9c7950f25379626e85b70d05378e26e86829bab137c6ea436d86da110a387c43109b61c3a6f0c3190681377e39383409aff11dc6bf4ddd84a22c226b9c43109b635ca62dcbcf03d2316a6edc2f10681376602a83b49baf070415e43fd883e0ff26eacd8b1aed374e12b87c70e1b1e543864dd1820a0aec0f081329b9f13743454dcd81b6059a66ac4e519a9372e2188d729b930be43dac6310cb60c6468142cb8ca60b2c3da4d3789ca028469b833e9b8f134406c8d671a5e04ba62ac4e318a9371624184d1085a036c31184411b8736543294d0389c6340a6e0c65b1b7d368e21680db1b4536fe180862519c936f62b283989b77136c3454db9877e130a6dbc47b189a18a466c4db581d6007a6d9c2e705f60cf26bac4df0992) (ReplayFast.packedGroup 6 0x8fa805c32312d140262b28dfca00f0c7418f8980a00b16e411c4079820201e472750039b1e195278fc05d1e3d344624984f4874f1a5c68884f2873f0e9c1cf846c8a9f153c2a6846ca003131c2204fd39fa613ca7ffc4ed09d60cd27fec105025d3fee6a884f49a0b34146654e758cb639d43494ff98ca6335c2794ff78c6218d444a4ff58c6218d45144ff389061d946a7865508b204ba7c4c4831f113ede2668fb69fe310842814fef892a124c62a4fed84b208fa7f5c4750c46133479047178eb61c5a7f4c4270a053f9e24585009fcb18a431288c09fc7188c4f34fe186f6107c1da4fdf882a13da3c6c47b0f1931b6265877318da3d6a7eec06f022e31d27c4c4c90c4a3e2427a4fdb85ae371a7ecc6a30b521a127d9c0d91f653f5e2db8c5e9f1f04347c74fd5860e38ba7e9c7bf0ed131ce6398df09fa30bd471e40fb89ba16dc1ea40f781f6002407b4fcf81b61e9a79fcf3f07d13f3631186529f6f04143158fb69f970dac2d983d49f9315440e94ceb82e233ac2204fc799fa19e27e2cc5718953f0e06c82d70f4d000e04983650e7a000a7e0c069003d3efe29b86849f7b19946534fb981b63ee27ddc6ef0ed13ee61718d909f6f0b5c6784fb585da36da7d9c2d7025d383617a8e0c9a0f341c3b44fb18e361b5a7d7c41b07f53eb60808d289f570d842614f258c4a3c927d4c25f069d384e7098cd718993e9e02f80c29f4b03f41664fa38eea3e8636880c29f3f0c8c6944f9d8bb60fda7cdcc8b1f331da429a4f979a4231327cac14b0d2d3b3e3118ece9f2702840614e658c7639927c8c05d0aca3b5a7c7c31d1a513e3602d81ec9f03188c7c04f8b8c62194a2b9c5730af2148a7c4ccd718a13e1e18e8c169f0b15e41b583ac9f07016c7bf82f50f5a32ec0994f818cb618c433a864f0bde1a427bfc2f50ace195a79ac0a31e6a0f9a7bec0a302dd3dee3b68d4f0ed21c6c082812f0266034402a82a9041a098c0df82ba9ef30c9c6a186a2988f016c6234f778bbe17742914f7582b202a40bf4c4b829e312a7b9c14f02e13dc61c3846c9edf03845a54d959b2a193a35bccfd0d6d3db631580e106022d2279dcf3b02dd3dae05081729ed3015475c4f679eb63d9663684f49ec734cc27a4f6185b2194a7afc11702913d761bd83f69d3f1b9467e8e9e9eb7053c0b34f599a6613da2d8c5db0d4116a62d885a89eaf11ac0a24ead9d5a11027aac3730a7a0f6a7a9c04b03a53d462b58e2a9e9f02941f24f0d9e1a1a2a62fc41b18bd325e3b08c969b5b017c2b58dac9e9b3484279468d8d1a16927a5c45f08d2051a7a4c63b1d413d1e04e8d2707fd3ae63a087651d713a461bb8e909e8b18d46db4f438b8a1a9a7a0c46b02913cfe3a6876e9e7b044c0a44f3b88ae0f9279cc5c71e6f0fa41f384571e6b12840b74cc9890a3322799c047040d3cc624584290a093cbe1b18d349e5b119c1ff4f2b8202053c7834f29820a0b8c6bf4f2786560602792c2ed0ca53c8e2db842507aa12f43454f219b861102765c05d1d953b7e76f87c69e3f0404051812d1e3b353c3e04f1b88d6060278cc37701461f0478bc74107313c563a083949e27133406e862b08813c4608f864306560b32766c48108960d8c1cd8ecd07293c3e22b81329e1b12f41ee4f0b806a01ca784c64306561aa2783c0a102dd3c1602280729e07196c77bc6311ded3c060398eff802203ca77ece4709853bee176812f1df311643294ef78b8e1a4277ac035005e0f62779c3d5006e0dca778c4d709f93bbe677812a9ddb0f042914ee78e92343c7734eeb9be218a46e14ee98c7e09ac30d4ee787c63b9624f86909a0f322c6878d0718953b862418ee09dc713546c44ee185da395a76fc74d07cd3b7632d8edb8c621a4276cc0a1064605d40a586929daf3afc65e8e289dab00c40394ed3802e03ca768c02f07ad1f06379874b0f813b3e75f8cbd18a13b3622b864d02653b2e2b2839b07320d8c22b812d01a2112a764c59f0be93b1e31886929d8b174434b4e2985c638a2761c37b07f13b061e183d69d7f041417181329d7b18c46ba4ebb86ee0f9275cc6231d6f15946d6411b8242046a75ac3231ab13ace080814f02dd3ac62638623189a31cc21e467f8cfe130a757c4cb09ea053c3b48c8b02dd3ab6638876b09e93aae26386291d153aa61f48d870d293a9e3b584f28e9f1d3c3cb4ea586ee36f2751c6311d43196c3494e9f9bf219e274ec47d04cd3a6e3dc8678871731c422d838b087d3a662e28e97877e0fda74ac37707d13a4e26b85029d23172c1f44d9188ee188c266844119e231c422c8d909d1f12841f24e8d898e188c745c4f318e61102744c119019d3a1e39f83949d0b31e42f246c38d6a1b0a73fc5c90d2d39e632186a29c43353c3b284831c4235fa649c1c7192537a66f4864e9c3b134c24284fc9acf359c1b1844a9c27188c6284e0399ae099a6f4c455072537462b286569aef1da41334d678e821d942b2839308aa19526b1c5db1ac319943504d53854607d41674d4b8dca1dea6a4c4cb1cfd34962e4831f0d2d33e626a84fc9993134c2804c4785be311a63dc031006a1112637c121009211b208dc11b003d319e16f8dd08f83138473c47b7880e38723d8c4cf1c251ea608f8d628f4f137c6a947a189be352a3cec4e519911e6e2678d2482631204098479589da))) (q (q (ReplayFast.packedGroup 6 0x11c0e950fb8c52110287cc4830266195402a855b041943de2518172910b0b9c1798884a1eb0bf419e8cd50e52128c879ccfd21e30bf43128678a1df0c647258ea2a1db18c42e490bb863242ea7e0c48b083a33fa6cec0a1062e36740ba4e159c2a19526fdc3411bf60ae272dc63106360d046cf872709461efa01ac573091610741bd83ad076a00d47e04a7d89060bcc32a49fd8906396a2b8c5710aee350a4fcc9fd0c4a188c4fc49fd93fa18a453e5079836608127abc35f086611b25d7d0790ad62eba088c48901d204426c9c4611ead2fee08a805297ef06a40d282ce96772fdc5fd843b16751ace022802f00e9195e23a8d928a0f1acc28346518ca2113c32b50eb80de0502874c48b083a13fa271c4e31a1e1d7c24d8ec6a0e7159c2b28872a0d7190c83950698c6a41a2678c62b19e13ece0828fb29c1b120c7064f7f89063dfa6b7c4791add3b5e2418ed69e4713747914eab88f63aaa6e8c4791ba134de18b8d36a0170c148374d258c763492745c4c71d153d6e805868f200d3ac62388eb09c53120c7144ebf89063afa30bc4cb1eb510be21786168ec710bc3b1506789aa419a793c11320d53c4e08f8f268eef11dc789419b89d61dda016c19b00591d5627187548f3712143cd5065891a419278dc18d1e350db6243836ca1cf320c70e83ef192a154c21485e4a1cb045c5d845bf85ba16fa871c5c7207e1a52870c4f1081e1dbc86fc7930bf143760c78cc8a1b7190431e8d431a461a923cfc4310f3d4366201837707c50b2e31882cb1995435e03784f8a1ab01740614b7996f20ce45ba471788e21c5a869c7c319fa332a868c48509a634d2867c30506ad43361ae90cb891234d209cc13908d933ae2678ceaa19313ac219835f218f190c86340fb88360d741b080fa979f16e45dbc30b0d092b465688adb176e07645e750c7822e11b2675c0e1029e33aa862c11f05a1430e0d98259041d430617990409f6b18c47da479b89a6111233ec4770f3519de33b84930cf93a3623d8e8c99db053c6764ec589ee34840b949cd8df21f2c76249c7938e188c4e650bf80aa031285ec04700e142ee1a08cd10d2d1e863d08340957f0cdc27584ed06662afa85ccded189942de30a82649cb7040472d50b58e021c0c2d050b38aaa073a858c04b039942be2c485a2a15b0afc15350ab808e0742854c0470399429e02390a58aa2074284dc32313852afe84d8abe99db196c67650a386660b32850c1f7008e427e2aa81d0a13b139c2768196a13713ac2768319062e26020e2c0410389426627484eb0bcd425e27584ed066542564a69095138516be2d78522a12b0c844d65093829e132c0b25091929a028c4dc42b78aaa326215ac2b708b20ad2847c02318894236028804b07f1422e2988c1d21131de42d14d458b1e15542fe8d44983b009c6224bc38b9610241f34bb1891a063c0a2427b851a09ec5d84b4f969e2f0c1468c1ca10f17641c083f6a10b13641df841b0b660dbc1ea4efd89ba3bf2841c3a50a7200d41b9508181de350283fc479080613ca043c0cb010e007a83ec47904cd3b9e23c8377080617441338ee70ed13f4e23c840f1fa5411623d904504cd41ee3c9876ea08b41143b7453d8a7a1a1283cc92f0ace23a25d7c8ed0aca23a2568cad103ce076c5694ad1975e2b4283bc3f90bc909ce15580cd04e541d6002801101e941ce3ff88011b1941c60bb8087015941be12c834e9d1711c4745506d8da21dd2835c189030141a6170905aa0cf106427e5065831e38ca14ec62905393efe7df857ea0c70c247de4f4d9e9a05ba753c4750f611c663728ea6853b37c4070875d0e320a72830c1c117a5417e035905d80ca007a5d7c1e1175d416e23d85671c6213d282cc1c116cd1bbe0a78f5b0dde1b8a7a9c01701f136c623a8db082d715547a9416382c612540b5454d8a9a191a82bc6251145415623d84f4a0a70f9c24884f2a0a315ec7f0504f815602a400f504d813a03f40bf504b88fa104402e82671aa23afa824c5170a3a1792823c00b01e634fa7f7c1d30c8215543544d07821a18d423d83211fde341c27a4e499a9e3922701c47b081e380c6b7419d833a068415d50458f2617d2821c6f50e9a1bcc27290428737120c2b2805d026638241cd504381460ddc22d849989320f92820c483025d3e462418f909c93120c724503f893e0f8a724ce49025d3e5624284d31a6a3e5469f503d9a7e34d40668f95807603ca625c3211f2a312a08ec143023a061c3ca84bf07060fe208ec469023a0fe41e3801e998f121c663503b9b1a1a9a81cc083016140de25e83d4a06b02242f4503388c611a41d9503187aa12f46f24f979f2e3a02817cc5119ae110a816c63b1ae904660ab8119030140ae31587829d5b131c7564e8982ae3a2266cccd909e940a62e18688800702540015027820a1e9a812c239204708fc04282189dd711d47754cf181ba33c2810c7cb0d2d407e25e86a4a03b0284060501b80ba04aa80cc6350c62243254ac5cb15293c6e78d8501202f11842318d46a02b164411b4f1b895e12b41948f1b20270ca43514dc38c46370a7f4c4d51fd140463118baca01f036c5964fb7829e393a78fc48300ba3afa6e1cdc30879337e06e8fb68e3f337c38f4cf1899a33c267dc3771e3d1c5e266862319f6110214dc4410e2e0a6a806c2370b22) (ReplayFast.packedGroup 6 0x188c72f4a2b8aca2142483c33f1c3e05a239fc101021a224a021c73f00851ae66888ec687373d541eb4043920e010c5cb82dd073645cc246890b029e0c5c6278a2b014205cc37a87931942135451084ff0aca104c20c85f70b9628921cdcb9705e60bc44838043123629940a780430736190c451848d1ca2045c6718f5f2192295c5fb89c101a203ac073805500ca11d4267801f01420c5c0b986f10dea1b9463886cf02ca10fc061809106c6100426a8ec086270c4c0868d9e8c5b1c5435c862c920f010c4838a5c9a530ccc5cf4907920e33a63b98769191633860a78cbd862e3daa5d1ccbd02e5241e021891a8e7f1a3c18d8b9f066e05b41994043a32e010c39f8ba3232e0e6c674847b222a1dac63884c919c203440778da5120d33a623d91150eea1cc48b84ce188f644543ba86d119c20bc40a0805511ca43ac8c3890299c3338423d91150eda1d9448386231df23672670c47b222a1da46458489028a03f418b8d289747465c39f839b1ca211ec88a87750da21dac63884c9172e0bc448a88e71b4a3f740688911028201548c3473f9cc61cfa021c043122d1cfe8cb884c8dd303447f945bf975a2e9c3268b9680873fa42df8ba302460e6c13a86e9008623fc24681171232328426a891109fe159420984190e7e244a374c5bf199224522dfc5bf1746123462745bf85fe16fc0a78ba3091a0e6c65084d509fe100420c86e908ea188c67480d119c6284423a862305fe053c67480d10b7e2824505856506ee028c39f80fd02823da43e046e9891a135427f841908020bfc2df86e921022832374ce511ebe338c02a80d123021ba43678ce11491313e26a842709fd010e31184cd08ea10b4272863505ba0c4c086915b1b863fac3d183590056322c38d875f189e05d40ce804297473fa45d15197829e0bfc69b518981662c0a5d1ce631992227431188a1194246245d18898a313228465084010832226444d8565231146562e5874e9747104c5d146f78dee05c235dc6bb0bb6108425584ad07ee119c350519388f644528c0c14f05fe46028c8c4cd1b491cfe266837708fe05140a480d100aa369439f8398a31b1194261439ba31a0e6c4fa518d873646344f8847b222a1dd43988317067e463e17f88f2a31b0e6c6648bad2317188c4f751898142172c1bb874ea30f10447c951859a2a44528c1c41909fd33561b790d0873733541cd8a5d062e379c48d4f159e2a1db28c0c4d102cd445626484f49ff31324546c47b1ff10e6e66a8a8d09aa366c1cd50f385f6246a1cdcca105ce291423f8565073643cc32888a314ae1eb406e9114a1e718a452b439b85ce32845228c8f08020e6c4514a8da1e63354546474f8bee1d3c1f4439b82020e6a879c4d51b352a3665084d50a061004213841911922a3454b810121e5335618b8cd4a2ff37ac3d750f581ba364245dc7310eb922d62068413116922de45b8407117533c60808cf099ab0bf431282e7067a1cac3b28ef921ea125466a4ef988a23be28bed17922c145c616e9170a2f7387c1a151798aca11fc3b28f2f08aa35c28bbc14f1a6d45d60a7831702e121fe16e82e705e621fa8b9c2dd05e6224a8b8c313068138562b286351c2945be4db856714854146037905086fb19141be49af85e20b744d74c7b98f6051a1cec4eb022e190c3cf839d18ed37a623f8de8a2db045c8b5c06f18ed08de0488236a2d3122c20e84fc9bd310f43ac8c710b0a1e946f451678ace194235ec6bd0ca5459622c816ea2c7159471451618e560d0a65ac4851969457e245837b083a0eba1bfc35f06fd37661ba855b1bb13cbe3a08f2f072545763958340a1e7017405183771e3a3312105c55b04153fc687987a49cc70bcc0808d9c997b323406049fd93fa398c36e46bb8bb610847f886bb09f91ac632186a087370e6c1b190d082ab120c02e8565026632f432841538af61832071c65b1475010e021815302aa1ac436a80e2a2b718d416e86528a6f14dc2be51598c4619e28abc3231d4545563a483ea98a318d424187270e561c6c3b28d4f05723144142812ea2a71994685515183a60e042aa83fea29f145c28f86471ead453628785170af9452e2a7857ca2930814654820e8a23144428c81a5034615f4103514785c22792790c4751e41451618e8a28a2870114056514185a20b2431f8270a27f0bb417189e69f7f339c7df513d9c0e030a80ac1b3202a3fb289dc05b13f944e61d48582a26f034489ac1b3055509ce13982a6a267142c286866ea263033413840699e6601a4107512f82023b62896c1cd039e013c66150df8f46343c6924ed780b6159c76b4d8f9b1e35c23ddd0df0f753fb60d98feca2571e4c36e4da588ea3692894c25d06ad449e2308463059944960228070a247159444c4e79864e39e2890c65b1385447e10390fd041d447632186a6a23718948804fe1815a01147f051198b3e08fa88bc32314bd445665d8e0e8a93322c7c7450785720af413285490a0d444e17186351aaa0ae413182a8a2230e0c1ff46898cca1a22811c2390cd2408a887c4e906f61e7a799cf33041d443602e8a089fcb3f94444510b8c4618944f7510984ba0d3a883c327069d16ae2d585229e673ccc0395105864e0d42881c5db0cca1a842d48688a20311ec27a876d0eca353c77d4f618c6a3d8266cc63119b143fe1718e0ea1fb)) (q (ReplayFast.packedGroup 6 0x18c48fc4ebd88f63af27b1cf63067d3c5618591529cdf0b746c04e0585ba38da27fc18b091a3c547ac43ef8316123408f84e70c860cac7898e6f1eb206bc25d84ff08da0fbc702521f85e643b28b9c63b062a4692840c05103a13c56043818080cf04540338c7498230414171812e96f318c41798d02965711e41bb8f14965342045bc917317150a5e14b8b2917360a445c54297852e2c9c1458b2a852f0a2414b8b94969314e41b9438f871e0d921cfc607073e160a59fc117091e0df20cfc58b033d06c63bc81b0964b053c38e46d596fe2bf41288b64805700ac59286d485270a4c59f828316910a4e14c82930502304290ec00f000e01c290dc11f2176486626081869ffb0b6c7fe4d838902360a1bfc48f06fe007c03383aea42f011481c4eef831e366a3bbc0dd1dde1dda90ac31b08a6377a36ac0e50daa0d9a824c011002e02c20b5c16b0aaa02cc82485e70bca32fc2858d42a427032c0ad4f4d829e11ec2658f4c9ff318947fc471988f6132c38c8616a42311ec7574ec5829e3b12907d06d0181335e23d856509e2335c3274bd983822f62043c149028a01140188086a41b27940e089a88d0310dc21880f88cff1a0433f4d938a3e003413880f91b260b32905c089043148262058f36a40f01140399205800e02c21ccc45108ae0e62093c48108ae049c1cc4dcb8912372a3dfc65b0636053c17f86f7067e11643df52038e92343c6c3520189060bcc3294b5d81a232d21fdc32506a10fde1fb83fb070602b2592cb61164a10ec5ae4f7199863dc2696c6651a5947fe06c879ca1ef319404e90f6a3fb136c3328682a3f72d54612828d179147e618c8e7ea1ab104c86a51f38822435285dc6430d51361e1f483e708aa3b9234cc5d12175099e20587510ed247cc13343eb82ea05cc22b84590942128c1f58d870d313d66089818b03092a061c8836494d33d646924a6794d2299c2098a80a3a337b47ef51c782920d3402381f703a146ce0c4811718ea01b43d45047899613d2821c0d102523b323a8c7491916471a226c6f523661d3422683e884cf13dc13384910ea13cde26484f69d1f028c64587491d1e0c3c35385c51e6d40062389000995b11c48e84cab857e32ac65682189c930b8c7244f4781763d1a00dc01b208d3e0e2418f829b5b11fc6d64eb988e63ae277dc4831df53f6e20390429d9f11d47674f79820a3f6a796c6431ef1184679686a68c1718441e6860a8b3b0f042ce51f78ed2114e1918452a1ef03040488ec898ab043462a4453991643dc229475188a21d4287bc0a121ed47ce24a84f68ea3028c3a883e69e6b028c20591f309ee0c3c3b486a919161d242e28f34a3eb104483e51f3881613dc74787688b6716cc30947bf8f7e1c9a229cd0f19160c8c2298f9ea3e31da427b4d219f1e348427b51ef86c20d741ee51ed8cb619ea871c69708aa438a8f5c65b0d2947a616f878aa2230efc88851e780b6479a623c415188d315631d8c549eb33d643e451e785be04ca747c7491916028c0ba817308ae3a3a8f2c10102e9478e23e9114a31b13a41df841b231a3a5a87dc47b21f51e8618b87a0a06701bc81951e185ce0bcc4454c1998320e44610456f8aea15ba819c48f2066051a2b7c56f0a453eae2198faaa3bf176c7d7516785e2459a8eeca4722da270a8edc41504cd42fe04890be94d3104420a8a68a3b3154c2f250a3822e428a8ebc4c9199547560338c76a3a718a47b050fb898e43ea39cc2f311191b5636a8738a3a3131c21e51cf8cb21a2a6bcc2e71af147361df841b07b5472e2bd83ac9f5f0efc7d74db989d236e279dc40b01461d2464584a3093e3cea1b8c371088946fe7c78a149e73028c79c4d6788f615948cf840f0eda1ba46b34f35a37e3cd28e4c62f0d453cd62058f34a38f028c79b51c585ea416a8e1c2530bed3ade02e8eb69d930efc20b91b907b6171476451c18142172c79b51bf88ae0fa28dec0a121a946ee311864ea3730efc20b8f5ca36f3e3c44645498a921da28dac643064e1a9a8d9c6f519161d343b490529f3b0efc20d8f9ca3630efc0cd50e188363a5a7b3c4cb1ecd3c562018f1520fd3eee7dd84f2a12715948704f6589963d948494d959b2a11028d7c38108d931ce6398c4ca35b15ac17586549e8311847a04e2b8ace38aa6ebc63505c2375a8d5c6651a1946a606d84408017002c00d80f2a1b7436c35151a7898e037431491009107469c43882eb1105469e17682f5134d46966819181a3020cf285ac2e713e1339e85a81ac8a6f339c29b8682a3470b741798890991f100464751a1881e11fc26d8d66a33f103c1334d53841a354c1024e4d8aca39327b1cf630e5d21ae17382f105e621aa8cecacf16c607645b646b988f61ae28cdce0b1a7d1ae6393872f1a1e34cc35c51998352069416951818e521b946fc507ba0f617da8baccdd08c236128b9c33916ed45c604e8c64a1d7159c2fb508196f22e627f5c31706813f3608091749ed311ec7dd91149eab0c8c0b94f5185c2159c31a8e2b0f461c6c6ebc10d063a375a760c6251ec11c76086831d0e3a35ea3a8c7510df205ba697cd2f1c1d387e31a8e02947b28f42078403149928f651e84091485370e6e187ac99e73a8c67991909b8734cc8c94c59820231640b74da5808a007a6cfc4751f991eee3dd86769b3b11fc7a84d1188ea) (ReplayFast.packedGroup 6 0x2b260398ac882e7053c0b94d87881a361a8f8c161018134ae90191f087d70fac41b444d862234aa1f5c0a70ba20c8c22683eaa5d7028c58152e981b61f6a86ac0a521a94b9e1878f729eab029c7aa52e581b63ff296fc0db25bd4ab618f92ac9a97352c3b552e38202053c7be4d1785fe0b6c1888d16a5c31714933528580b6030a3a8c4cb029e102c051844d0ea24a1282dc2f520b54b7e2e38b529f57135c2738faaa5bb024492d52db890e136c1ae8d348307006400a8182a5a74b4c96cc3291e4d4b5e2e291b483070ca40588182a5a7347c9694e538c46394a96ac48f218d4b4e089914ea5a310942dd9240a59f13bc0ca521b8656486a729c67919fa394a8e5c35d06be122c21491caa59b0d741b084d5084e16ec1ea52cb823e06640c252c98656486665f811f24312b2602e8ac8a58f0bbc1a152c586ba4342961c3191d8d4b068fc814b1979497623d80d124b94afe23d925ca57b134c8664fab9e3619947d54fed860a3fb294cc48925314aee267832319d51ec6276811f1ead11ce239862b0f6133b61918cec9e5b11ec7964779897212cc23645a18b1214c42d08779211d4ae690784f2a0db41b48f952b78b9629da95ac48305da371a697cd2f02c53c660808f188b5716d42d5505b8996416c22c87a6a5672fac1208bcaa56303bc66351bb88e615948dd520581f200149024da781de369a957c30f1d793a8688a844f1d414ab623e902ca1bf437c7154fc9840a3f241074c8783a6321a7e1c1051f854aae83f83771e7d438e082805d09020b6c8ae81329bbf0c548718dde8a6f199429b517b85f645ea93cc2fb1a6d40fe1bb84050b8e40fc76d47ad80ba15942098d710f561eb42c28cbb24f148e606c84cf2471469631882e723494aa62468770a54f052c92952a588264a7a951c5e718154a8617a8adca53f0c6480451a585f6469294ece0d225744ac875529b831a332294cc0ef08910c4e16e83129afb11ec6be529781423aba949c40d25254a562fa86610cc61a32871cd0f0e92171c20690e2a5270c6c2e38d8701460faa948c4190a054a3e68e8694a51b0bcc93a45058b923b72210c4210a093a1e26784811d0e497a7edcfdb08b612747be4d6589023592945c32b22393c76051840706ee040478e8d82a51313547774f198902017478c4feb820a3faa7ebc1a50346081a6e6c4cf1b993dc664f8f7096d713747eb4b5796d607945ab51e9820a47a27ddc5150c8a09c41664f0180623c02796c4cb029e3eea2d9c327223a175c79645758aea16ca943c32705a1385e02e8377014a101c0618e1707d14a160b7876908a213ca720c0611c814a0e64a8186a50311f47d951e788fa3e7e08291e68e3f04148f4871f1f3d49fe0e790b30aae1a9a235c1cf216619046b04183830a060c23584c120253eae00c801d02b63eaa87dc41f1eb9414e06e90fa8d9711f402d840b014a030c36586cf0e921dbc829513d884e38726e3c14f0202371a03cc14f00f142de0c88cc8996f136c65b4feb80ba360c052913c98fb130c3328c7c8897136422547258e4a15b2540c0251501031e06390b6974310ec5d049fd8202120c1798565082601744fe8d8299a732f46698feaa4fb017417984130aca0d0493dc72b0e82353c93cc3991b0531460828c50a4ef0e44662527581b63642939c18b199139260828e489b0f1be43e586f50e9a028c2e38d869adb494c0a58d6ca4e30c24685526f9e261304784526d88263e4c05086cb0d9a322c3a0839902e949ae32182d0a4d3114c3658f92a4cf0ddc20383e89d5317447545265a0da3e9a931c6311dc943666aa8df29dd31ae41a04e7588ea188c3188e748def053c37b833f08b21c9c3948d0f0dca37e434946678cce3ba2772d07f0ba21da43a48d0f1dca4362930c2dd0622375292fc0db087d49763118eaca237134406c911aa353133c8d44e9b8eae128c74d517b81b20b9492e917b02c5497605e83431beb37d4095501f8f5e1cc417283428e6b0bfc1a14611a03e18421b3c0930d561cd41b34f0799163c1a92dc4cf01b6059292cc18d1c65495e2038eba9d9b029406141279d9a0344095812d0c9a049a92ac06b028d494e0508f549bdb1dcc1788deca4a3483c27b44a9895211b2927ccbd191a40727f7c1b31fdd493604e80be9cb704041798e5aa497024405f515d9a9e4572924c45122293c3626e85c31e19491e1f885e6a137426c4a644ff822613fa1d0c46d07420522164c1a9034a0b22540c529150149160a780a318b1490e3188696a48313641b483d4a47f30d45f1923d848a2f5a91dc06f18e9390e72184f4a47318a41768f209a2f345c2215237816e04b2189c14f06251ede3db89c0a46b10d41385195814a4652045c08b016148ce18b831112d148c62c18c04a18f13ac86349618c4618944b051d988da31e48ec46578c62195a89dc56705ea44ea8ffc6b9067d33ae23b8101029e03848ff8079051633aa917cc151782075c5eb522d986e19346184fbf8cca3efa7f7c2592186081c0238feea4570c9c3218ccf18ba1a8a2eac5d51eb938462678e10a45310343a84cb382f602ca0e2c023038a32cc62252278a62307276fc5d1014a3b7c3484d7588fa35d238ec2e10e39460e26a9182a44b0ca40c481131e4e06146a38461010d488e2a585e30a1615fa910c3092211340632d8d00a2a7)))) (q (q (q (ReplayFast.packedGroup 6 0x62c0c04fab89a212b4372919a9b3712b46cd4f6f862e25fa7abc665066e0c3487982e718293d3634f8c2a9e730adc88e4f2f836e170411c4ccd823e3332792c66514b92f866298a44962309441228b1124162f82791c43724693bce20c83bf1de639da772c0f71edd06c629881b10b453b160bd8196801f15540e8800f0bd13ade0f990aa9d5b17b413043af8a720eba6c5cd8b189917fe2ff858f0bc936960fb90a6886700bc219843701063692736c1e5211535b60a7865b1ad938e6284850b0bc5006600a8019015933fe247806f19fd32ce0bd8349196606440cb8e23891a419a70dc565082630fa6dbc62318810fce274846507e6130a6cac7651a9e38e2685c183032d340606680f499f702748f94ceb899e33aa0b5c1a502d5331624190fe8f3f11c43cf4c1189063042658c16d259d0d76240835c993f045c9354c7d88ee497a1c7c52f071d0a162988cb0818f0a140634c5b88ee46a22eac3c50ba9010e338804281f703ec006450788ae141a628c47f1e5d310e23f8eb686b30414889400386b2000a61dc40d238130662068f3897db11d46ca4b0185b23142034c00500d1138e31884e295b711fc8d648b789063c9245ac8b5116d0e76077839c95ab11d48e9488388f2467a435c86b11052b2626b8d0a83a73ffc0e9804f193d205693285348fef06d410747ef8a6231121b8c4d906e107860f08c5b179607863f78ad503c22fb23f7c1df03ba2b6a3c6c531211d1d7e08f91408dd3147c138438787120e1a323c98b0c4626122f0c50d1cd914762658ec488970c6468043eb899e025406f816486bb101c67d418389ae140c778815b891a0642038c6311eaa052c976400d83060034038882102da205400c8015015e0d740c880a3091a1dc46298827102645342b28b1c80e300340c184ef02da065c1ae400d8306205400688210fb6028c20587511e9a17140868801236a0faa006c15b00e2060c0b6881500320054057800d21ba41940c7881d202220ba006c8130146003400a8ac90fa5056e0c1816d102a006400a882702b603442f08813229a11fc20285650a3a02bc0518cfb08962c0228ec8270bc2204c2b28815080a453428e45e18fb6314c410847b0306411c3b487491916205441384092381056e4138183102a056c410847b08121f6c0a790470ed2322c3a487511e723df42e28837021a46d4400451d885630fa1aec18302da205400c8015015e4baa0adc7db06ba1e6c40e815b105e188c5aa8bad01b6112e0c787d282b7006400e818302da056c1ae879b103a139c413881506c210cc28b84d720ca3eac63e87d325be20da0c1c18310424b3440a87e70896060c41086e9106e4b1440e800d003a03d41ae851d0a2e209c2f085c70c8d1d2e31180db16a91ba63ed87d306ba3c6c40782f30dd220bc93a90d110391ba63ed87d309da0d8421984d7258a199465f881d0986200426780db029a3ca436c86e51c3634b2323cc43239630ea225c7e7030620841d9c4d51b2d0c1e3a587c5207d060e3f384ed102a0d741b0851f0a2e11ec1d98307022606243af86e91026123c7ab92d3095e05343ed84cb030620dc3238325030a051404e80d108161e3427980910ed20f5c90184250895060e183818903051d7e0c4811309da18bc3188f57202e20da374c3070312044c40a8019002a02c43ed818509960ca47728836860f0c1c3e988130dd2412c40046e9902a0c1c40984030fa61f6c6a487690e921d7c31886e88ebf1f4c40a83071026100c3ed8d490ed21d242658ee50dd31fbc41b46498c6a04143af450f86ba003400e80f308910c1e23d88150fa60c1c374850f0c9220723cfc0db1d59143e417851d0a1e121c3ed8443205e1da44008d0f0f6241ac21488368dd31f4c37492db10391ba623d8649a5d23ab2183c7d31a7a2074974881d189a1db46a78623105e18a43fb83070fa611ec60888010dd2355c192811f0032005432446e9864a047c00c8015095e192605881868897171c41343b38fce11ec40a835d06be203c32487d305e6112c60c8055198a13d43b6879f103a121c1d984490ab61ba23cfc80f0fa62054225879f08f60bcc66284f50eda353c3b48d0f0c4620bc3ed8d7f1e5211644008e69101e4bb441b479f88f60bcc66284f50eda1d94276835f22b6480477c88010c5e047c3cf881d1c461f6a662c4cb0fb530663ed82f308f60d742658e4301a2036c40e84870891112e409880f0fa6112c3ed87d3198a156c179835d1831112e17987db080641f43b6835d1c423fcc40e80d108953316201907d0eda353c3b2874105e611ec662812b1df2036c40e84d9024d19263f38815101e4bbc41b87db0ee61da43a4843306be192416e8801218e123c40987ef902a006400a80b1014a4b8490d46498fb61dcc3b68765022611ec27686490ca619443178f57091e204c2b2856b104e1fbc12d8bf08c93205440792ef106e1f6c3b9876d0eca044c23d84ed0c92195431786351eae2004244881d0c4639a4417464986ba192479187f70c4a36dc417881d09b6432a791c7730eda1d941ae851f253220746cf882f06163c8c3f781b31cd209ca791c35d0ace15ac4138f2310254bbe3ed86310ee61da468792ed8ba20c6434b51cb88762d4a798c2ff0c4619da214c5d11db901c6245835d001a0d7c00a8f31239610a41d7818f00e1) (ReplayFast.packedGroup 6 0xc0426892b5029e2d4444b4b0d825e02bc26884c1097a19642568b0d173227c423d8c1f25b22564823876b0eea31c467e86d1185227bc3119001087a19e433a816106c6167c1ea8401203930a626092d912b2053c23d90470ed2322c62e866b095a40448988c2898bb0c3c1938e8113c130a623d84c125b22564823814f0ed2322c6678c279af6278260fcb0d025e2e644f8847b015e12b444084430ed61db463887411a9e368c4f78c1f12b22a5c24389eb081e3b2a54bc66b095a34fc7249131152e278260fcb0d015e2e644f8888108861db46a787691916053c4408e4f061e04040b68be19102064c7068b8d13492e66057812f095a3c6c777895911022e643a5c88101ee1d2c4f74b99890a423c70e80d10846419c4f5835d13d92c3609780af09a2130432c84ad0602184458692d91dde25ec312814f0cf21ef4375875b1be2294c5a8ce0b20212c36308830109a2196431286790f7a1ee43758cbb0eb61d946f88b0d1622036477d4b11913e3c6c4304b0d8602134425692b5029e227c44e8e0b211d184632c8dbe8513034480840af825e18445888b9911e6213448b8be1123202bc54688fe815f309c479812f162218444268b99122e2f8448c862509824b64469866b0cb212e43218327022e333c62e91310022005c1448911091e399c8b68913015e239c05182eb16190a2631284c90aca13c460f8b510ed60a247e34c2791e604bc5888611109a2e6448b8be1123218943ed87d90cd62a3447f8327193e333c2a891311a8614ec8fd4a8d8c4a132431a82d9082a2a325f0c4c125b2234c5ea88ff236a17142ed826712252f5623d86251b863d82545ca8b23692e665888611095a3bbc4264b8d84b20d52308c8f30c222c445c68f1b122d2e363088917025e2e3448a88d305da33c25c6c8d305da120c09786251c3a1004256908f01a212f470786d70dba1afc64585850f5e2e648f2809d171a028c621891318c624425ccc4ad211e03441768b110906383c35f87af0db233f436b8c8b020204bc3128e1d0cb20c3c050816f092a109c48c8f7f0cf2239c17c906e971b246405186bb12252c460bc890e8c2305e4487861111e52a5e1938ccc8c2304bc17686250c22132432c84ad232633948808f890eda0be406888ff0eca34fc1938487122239c46e888e71f522462501d1b50bb61e9e19386430982047c6b4818720923172308c8f3234e245209bc2ed01ba18a45a2412f8cca246c260812f026e4b6458841378cca04dc0bc812f147219942568eef14b904de332813712fd0b5e29c8d34826f04bc501866b0cca12b458882d7026e190c08b82cd2262404423d90470ed631c46f88a56826f1994509831d0cca04da29ac7690ee50b5e332830f064e04de0a78a1308f63a046458769208d04be0978a97026e280c176866501b21e9c080897e825f19945888a5d152e280c09b80d9025e19948da897f1426053c08082d70a6a0c3c66286d7191605bc7be809d0c22293a54bc1790cca28e409b8f1b02f2280c0978f250cca28e4221876d1a9e4a048da8a12826f1994451412f8cca04bc451869f16222a5c5018665026e2a2c509866514062a5c34f8b1109823c9c09b897f05b20c745c64a8b993e48ac6678355019a1a6e8508140826f199452e869f09823c9c33281370d36038452b469b8cca295c33285c5173218a47458a4f0bb62a2a09bc69b0d3e19ac2569011202e04dc34d85c50cca2e6452785db221e2f544b8899f13220b6470f4bd595163cb45094b998ea225fa588c1790cca28e254bc1790cca28e40978665095a3bbc451412f8cca04bc52e817914723c6c4bf8a03107b04040a780d908d23c1c36b453580f212045f0446985da4102097ca030a6a04bc3328a4f014a20f2097c69f0cca130409780fd0202061c4bf412f88d21a7c33284c1097a04bc0c380a112fd11a623e869f0cca130425e812f030e3abc4bf412f88fa036423483f9080235243b68d4f025d14d604e866b0cca12b441e85db07e22a2c6a48775105e20ac3688f770182024429a4a8b882a298241ec5c50cd6199425e84ad001a2c4420084110816105454b8a8b107a3f2c6914b1188fa03643328d490ed21db452787491a9e0fa422b812f85da04ba501c66513e914d62e08e7683a741b40e94009801201d20e9c4cb0a6905e63328f5713ea439c8898f57231e199419b830d03a6366c8a08179065a2e647ab918f0cca0cdc186911321ce366c8a0819702f313440e98f4d0cda130432c811302f230a40c38b1117aa0cfc6548729184e33f460a869d8c9a19e20bcc1d3229a2e7434e8f4d097a05ec0bc8b1308be02941ff8a02a29b1a745ce8179067e11bc8c24d9ba1ce444c7ab918f0cca0cdc18681d3066e366c0c5832d1855439e8898f57231e199419b830d10fe30520e9c31113c105e625c84eb18563d340bc817b03a6439a889c4c122263c4c19586431eae463c3358659095a45340c59017202227c48c58ce4a29b13048898f13066e0664889832b1eae463c3328337061a12b4835908f231630da8a0cf5711e5444e7ab918f11e643fe8bb8958a1cf30d4589825117ad074e66181d2a197189487887bd0f7232ec3b28efaa11f121469f506ba23a047c26081870c8619b487380f69eaf3d5c3328337061a189417e8c36a02f045c89882cca023122469f4fff8226)) (q (ReplayFast.packedGroup 6 0x245468b8a32981f227448a8a0d08861db46a78765181e38a475f855b00aa430a609c2e317e5303e50691e713752f9e31a82e321f128661e7823e93c72f9c4f18915113a283422184dd1466170c1858a190d12296250cc7691a1e473c68449e3922a2f9c44e84430eda353c4f1928113dd278e22187750e6228644f182e505f60d0a5f3cbbb141a245444e84430ed2343c8318a591faa349452a4bbf882a29a25ddca0d122a22747e189ee970f295c48a889d223627ba2b0c41523ee13da1b3c2ff06861cb4367872b1a9e01745c38d83025603141ca856101fe040c06b836697673f1475f4b9b829e49e23d4c18b091a3d7c3d4803121c92e5668482db1c952e2676e82f30f961cc439a4b8780ba49ec39a43f3882602848de8c8d1d650b1e1829024858b0b141638f70811713546dc404d809a119426183f301152e163ec882b05fe202a5b3cb5f13d12d8617e90f296bf463c4fa4b1195c22f040f38c308d032f7c1218b0e8c3711f472142838506303c5dd828f18250a0e5888bbf05063092290c10118b61d4c1a78c8b25cd09b6307854b0c2504f625e90871c8d04e6290863f003e09b430d40f9827a1a0409c40058022001407c48078592201a5acd11712f52d5e07080d911390236046817e969303dc8074b398312213259bc31f13c12cbe0a792528503322c929427b84f62cbc59c828117cd2cbe1468279166d09ee5d9827b165d001e0038f5296630d2c5f940f3827600c40794299a3f60a64147829116610a665a38299177d00de01b8b4893b70bb406c84831a5d274e0de834c92a714ec2bf45bf8f2643aa28ec327193d075e0eb8b5716cd075e28e8b9103ae2d7a28ec1db03be2d620dec259037a0c141a88b61065214745c2894d01422c0c26a9291016514760de830516c2097412c84ef06a20c9c194830f18be254c20a851d12aa3efc2df451d91ce028428e49539422254c47689db029e3e5c332868713a52e1612c89bc96c309644e1825d04b226fc12e82590b922eac71c8c9b0b7d152620a8fa318910d1620a920f18910a2e2a4919284ff190c08f82d124de0adc0c24159808a02cc05881591e4e487213eccc3215509de32d810d1db106f669a834504b2269401cc1bd007209fc13b8b8705162e2213bc27d04ee2e6a13fcb8b170a09fc5ca4b5b815231a214bc51519450a568fb8772850f189432d85c91db6134486941bd96b606f414a828b16b106f65ca828716c100e614b8039226214340de4d3584b20d4418489a5138218945d64d018232047c0c2875f1f763262678c0af1cf133364d6831f1385045608a91d4992f0294754452d8a5a325a662c7870b4532a616c8e5698c70c7c75e4c5f929a26b44de88e7029e3da262ed049240930a682f8140983f030c19f809d061e1e525f0c4d121820bfc6984bc9867e1c9c3978d0f1a663a825ccc3111bf50d666a7835901a2304239bc3191a3a3a8a2d2c52f06ca1cdc2d24b5185ba45fc32a4b1184f209f45e44b0d81ee34041534acb829e36c254bd233140e0c744b94a0389a23a7a1cac4810e82353c78783948f4f01141f8874a8eef17bc85743658a5e00a41b2474b811202c2377cb7b159602ec57e46eb8a56079c622461190ae172c429458189ba0f6a280c4d91ced127629d81ff0b01125e20790431acd0ebe1d7858288e719ac3368d23207510e60028efe87c707241684179800e3b4a097c1171ee20b4a057c12f015e05e432c850107c628dc4f48dbf146a4aa41f181790a0228dc32c80af13d204bc6df8a350d7628c427084ad1b1228bc1bb847f0602134444b80d9256a0bb44b9805d0eee39740958a33093a1b5c8478649140e0cac83543e38a0202bc097843907c611cc3088a5a88e714041f18439015e04bc2568f1b1dde25f495a88a087c71bac09780af08720c04268847301b2120c17692b50dde25ec1f18f791406283a1f1c473256a134418080d905da1bbc4bd832907c6176c35384671f390f8e23984d10602036417692b50dde25ec25e8a4b07c629043d38a0f19be4b4452943e38942127424b848300ba101c1bb812b0dae1d2432483e325ae283a377c483095a3c6c6c486bb12ea25dc02e84e1080e0ddc72e812b093a128436b86490e9225a496b83e288e70c0425686ef113e2c446c4814f113211cc89e889c8ddf189418084d1098212b496c8eef12f6053c3778ea714a51bbe26092d9095a3bbc4bd901101a203a491586ef141d00661af800d0032176c1ff46eb887202bc308812e8873140409780af09a2130425e8659095a27cc21c888125b23bbc4ac89f1029e1dcc3b4876b0eda322c67e874118ba1bac4f786231d62339433a836305f2167c62f8fa907aa27b44d284251bde27aa375c4c125b225642568eef13e2053c3b98769191631743b687650ed612248088fab01d20be49158fa913c2269469e8d9d13d510e628089f3015e130421c89ef227a27c422187690eda1d243758329152e118423184870d4e061c4f585c50bb6027493389ec8dd702bc28089f3087227bc89e89f108861db46a787691916048c4ac814f020231745f04439824602bc09784390e95140609780af09a205e432c84ad161a27a431283010cf21ef43dc86eb19761d6c3b28df114662d444b985011b7e28d2280c9e9095a121484780d10a02062c77d88968a0312b42804b5193d2) (ReplayFast.packedGroup 6 0xc1c01a8057042502062e5840d014a17d41f380c10b3e357202bca0d05fe0bcc1a1872b1a9e3afc02b80551822034c06b87651c5215742ad848322b6187431087270e3618d4082819d1f221ca45cc881b147e031c7e087130e2a292435a877f014a0544040421389a20c1c17f82f323a2294a040c3bd0126084c0404367a3720dec7c28f76860f11bc519403580c611bc01a8a33060e230490f8a98860f11bc01a8a3305fe196c18388bf06322de2183d21f113902a620983070e82300a01ac46f102e206c44e8a3314aa295c5298a5905e60bfc26a864306861c9c395872d0e921d946a786cf0f2635ec4dd8e19023e2d5c01a8367147e122c87b8a490b9602941f485f71bb2030a01ac81d1032104c2068a3f1492122c8dc8c651cce17740548437086a00d270cc46f1466064402189789af7159c706845914f9300e241805d1d4907ee1688ae303f607dc6014b578b660cac08f8643084613ec65f928b09824a0c3bc4a9b88aa3c5a54ac18f06a118fe31f82cc9517159c6fe469b822e190c1939287199e447454583550d360d42549c5e7175627be4f785d10b922a4a4f7ca951535274e12e8cf10c1f0c14883453d9f3e3ec48f443c184a617d209ec41b16d614f409e426d84da183c01b83bf078111be70784d51dde2454707889d13a6109c7f48cf9031a314c2378979147e01745ab8a0d13de295c5d9c3091c5d2d5e1718bb3248a296435d8a4893df383c4e98fe9031a25e444e8915029e314c51f805d084e33e423780a10296316452c82f51af60c9c7d489ba93a7227470784d514aa387c6508a3f090615944e98e930802106402e8a49174e386429b8741060e29624e9ce0f14aa387c44e891514ae38f450689d301ee27bc5ab82ed0c4a2d1271ecca11f2228fa4e9ca57194228fc52a8565090638f44bc8f1b064a296431885c91dba1f143b2865505ea0c144e94e3d994228fc1f98a549c3f383c48a889d031a25e41f98c53147d383e0318a529c17053c0a5d2530296455a6fdc3250699366e192834e9af70d1c3b884611ad31a8c18280ae806f184c1ea803707b511ce23990da9a4f0c1467847a9864a0b243d44d2397fa0d246154d218aca344e1bb919499d3263c607c41320111b4e20a8d208b6716cc78946c189963f7a34ec30b235517ae307826d07830f042f5469b85421a6a2e6c631238915d617a85671f1914b61958473197d13de12e90ce80c7018c48a444b8b9a14b2031c81b102e132c2ba806312f21b0451986d314aa105427b87690ed61dbc6878cfd0f264984506844b14b2303c52b82ff251632fc8e885c50cb21a742fb4c0f899613dc3ba8731191a27bc346c4dd0cca170c185868a8c73159451f46378656190c6498113030e1e5425d806b01d63d2c863444b8632172473f844b0d2a17dc2fa86370c72198c292868c8da71b04519806312f2207440c87730eea1cc43689261141a1b4c52c8e690656295c17f8ded191a26ec4f78ccf04d6303c67480c300aa06cc12d820f0ae315dc2b88d23217533a6208840b147e46c45244c0f813a02948ef8a488da71dcc3b48d0f0226207440c83190c623a8c97692431d8e295c52485c50cb2137420d8faf1d2e463422f8177010d1b060318979103a206426581890d82295423d841509e61da43b6876f1a1e1d943c986d3141a46cc51f85650ea22964693926e8ea315946ad46d388f60624089881d103234947158a5913760ca496c923b030a130451f80870aca118469386a88d83018c4bc81890226207440c86c1064a46cc68f81af030a28fc043846105a2012c058818902260c940c28d1f010e118416884bf0836421c64c841104be2dea360c81d10322834360922514b11b0623d831f0d82399452b46c18996137482a87691a1e3b1c32c927080c7018c6748a328ac31dcc607876881cb19646f240639036205c26581230ea229546978a0d0ac229646898a5708f6464c3b687750ede1d94368879301421054908925101861164083810b012a024c02a86ab0d821b4c03189ef01ca1c642fc855b0ace430c4dd40639ff218941758cd700c5029e0538e909a5f132c7308c8b0ed23f7a3a8c4cb1a5e35a452b8bbb14b20c9c88e85c50bb61d445244d699a2629648fb90549a6b3e6c9294d2f941a398464587691a0e464c52c8a57061246aa676c06b0409323617d82e7068531a620a90ea93c70ffc00645f98bf219cc3274153884a054a2bac91513c622742ba8a3305e61dcc3ba873118d21cd452b4c6998d228cc1798dd5063239a452c4c6994661dcc3b48c8b1f9a25e25c3c31914b115d644e89e3191a31a408f8b8719da29643218575250d345e7068459238915d622187690e9215d452a8d17013a15241a2805b012226ec18282592029345e19292188b67130465f45758c860c9408f881d10321a9c35185b30b8a176c2608a49030e029493382b7147e097c212857499db295c22187691a1e3b7475e85c50ba2094c52491b903a628fa651c3052211327e2e8840924052e1e6468b8685d30ba471e4c69913a25e46348a5908861dbc3c987691916040423e8eaf013a356497182531492477c6328a551c9a28fa646c89d13c6110c3b48d0f1a26296418484dd1c5e29542e48edb0cb240a2634ceb512f13126191879c981f322c65e4bbb899633b24f1c9e3177622746078a57141a))) (q (q (ReplayFast.packedGroup 6 0xcdc0c882f31c863a2c1a0830f1d26284c7c88e189d27121472e8cd5105620bc26984e70862190c748c11f190601360268a93129d013608f8643129e324c0e487951a8641c40264e8b89a6121421887270e561cb43a48e491d021b3c3c98a130aca190c08f8b57148a399c0408a4e9c870bcc2698485102e27d41a1917b0e5645e470ccd3d1489204617987350e563a042b2848509a6392417f8e8b078a0cdc0c884e70862386466a8e5d1a7a20444db8a091026190c195811f129e324c0e48f710f2a350c7214e8b85e6159c963872b1d032d747f94b898c620bfc26882f30e6a2e24394872b19fa1d948f685ef14f904d62b285c7026a3c0a5f0c2f30f690f161798625078a03642518e3717c21e9477c4e719c3a47f41e690d098d702946354e6385ae15f272ec0f106e131ae2e8831918b631ac947872708aa127c8aa4e5781224732727c3bd2552035a6fbc6650c290dfe2db842506fe4902695c3e1014a46224f1c4e90c8a46ba1e1c40b0ba234aa1bfc3c3198e0da421280e906fd15c617d8df686c3190c08f832b233215c21afc35f06c2278a31bd28b1336190c08b832b233210c424490c7219203bc0a3825700de325431b4e4b861616b46dd4e43a0e2022a4ccc9931a26266271ec0ed06e135060688d409c6f0bfc5014e1f9a7a291a70ccd3d13d5383e69e88989bef0b9406c844e97930c645e4413380b60bbc0994df59a7a29020a9c5bb02a53766257814d2335113e8c08d03067a11642278df685ab036416a4d8185f60bfc5024d7b877e39dc116803689330bbc02d8df51bc1057e0a6815f249a061a04dc3bf0116170c20c858108ca026c04c849907f10ee61dc83d49abb19644fe4d57895e355a68ec40b1e9d3416247905099ff2564392897e99d30bfc5324b29832e2ca2670ca9305a132e62d5823a8897101c75d92670776112a595c43b165531ae68e92ec8d5b0bbc6f0437981b62d2a087c6ad0d5e043c1bc845a98b70c6419f4c4b955244b45e54bc382c203125dbc63b18952e9632c8ca697330bec4fb4b878b861a125bfc2fb13e11bde18d86f696f316bc5b9c3d907b60dac7764b1789aa3bca580c4191d2d2a4e2368cc3210119f6267867c85b72a4c16d915c8cfb19f474d8c5a9533034415544419a0a110216ac2fb05a92a4e23b92e485ab0b548b945fd8cca1a8426b85fd0d050ff62ed83fc94b30be46534a558d76096c0598b088b5f17042d74a498122493a51fc4351ccd27f61858ca68aef14242bb911e93df03ac92a499b815e32fa4cac05d080e2b8a053c405014d263e20c8e7687cf096c1f3496d833216ca4a7c64306564312046c5e9206a0232460c17b1f5d22fe0cc8b9680330d8400c489d98d6445240ecc53132112ee17f897e84af044c275825705a10ac61588b7284af095c784921b0972330c64c42578656044c2aa82b703a2061c02884bb218d082e052840d04ae030c2fb81bf00aa082a40dc2ff14b9206617f8a60902f0cdc17d8b668fdb12ec0bf47eb98be275a392c0e120551c4e17d88808d6b036c23b82db1ffa353c3958d808c730be4696462d8ed2322c67088608c4302945e146158b86378a2eec7750e62177430a861d9cde223230ac2fb11462204309c5c3176d177644682ff1cdd15e617f88a28ae70bec17f89648a0f038444044e39b2e12bc7ff44998156007a06bc89d01ae0c1c731897887cf16d42bb86128387109c0c140c789060bcc18881050c6a438c1a08b990d7a1c9c395871b0eca353c15e8a7d1ffa3e7c0e1852707ce031a06bc89d077a0c1c24c82f30a0e035c7348a0d0622138a06bc2f301ae0d0c3978d330ee6294a283c4990d76141c7348e351492283421b8a3e8a0f126435d82f314ae292439a80a50e5a1b3c7718a3f00ba101c0614499913a0bcc5c3849909c737545294499893238d451f8b8705e6109c717877105f2117c19d87270e56343c6a78d8308b2296434c92431d32292224ccb8714ae035c179833d0e4e343c7518a58886f029415cc4e109063c7c20383770dae1d2424c864881a7110c3b68d4f0eca1da4687871b0c62120c18f810505c640bc9408e2918223b1c15c84e30c2a149c06986630a0d0f9e3928714878b134406c90ca877b00d452a42138b9602949334035806a0c1c707848d077a0f9c10983c50316460c0c58a92878b25b44cd82dd21d9084e18380351c1e0ef41f3848d042610dc3f687eb12da18d416e83111c0a1c9c395871b0eca06746b8894f131e107467f855b0af219542288b9904c632e42b98f77078a3d72109c307006a0ef470783e7076625b44ca82131c090f9e1898a0c877b00d4707848d060e11bc1de83e712f210de0c5918287cf0ef41f38117091a179c4f7843703162dfc1308fdd0292080c31c8ba4886f266c0598995063233a420680a508462c5a1f3c3ef12f1084e26a80a50b961c9c39687490d9e1e4c933821301010ef61de814f197a1be452c87cb22a50ef61de84d70cca45dc17c9028877b035c8bb42138846263a0cec1c11be638aa06bc2ff14ad00d601a8a5480af06447f34035913a015c18380350ce218d424182db020a38dc18887270e562c0435e871b0eca353c15c8a7d2182031c30a855f0c59015e44e8307006a035c5068e6900ad035e1838e0f08de0644650897913fa28fa02bd21f14b100d644e8a5514ae) (ReplayFast.packedGroup 6 0x20647158d7102bd03d601d818b02260fbc23a80f5142618d45a885650ace057e522923b138103d601d848d0ee2298201dc00b05b609ec08f864306560a4c17c88170af2036c179839102be06cc16682ab04d203d401d803122be29142b2841300ba2d5c0fd415f85e6036c17c85ed066e270413085671fa2016c71086dd0e561b9c36687910e0e376c0af857503de496c12781ab012244642f943918bda139c527840d0b96029414d8a45194213545ab83911382253c5858ab1183607240bb8e84872344ac7e842db84f6047c321832b23320a4c17c8817103220bc35d8473149e32fc28585b50376029425690251b12096c3db8a448527228c41480fe84f709ec2bc8293142509ee13d86b511450a6e2068d2085270c4416d427b9126201407f419f820605440cf864304f6045c267862305262fdc17f848d0ee225f414d90c909aa188c4a6839108320efc14e8975147e0d9a1c8c0b312ee10340528b19084634844ba419f84f60a4c17f862308ea067c4b442fb883234ea16ac30d186d0a763118565082637a41b183d50b3e1eea149c623052509ee946827b10c10a6e178917f22cd09ee13d8b5705364a3431188a118a622642098c4085370bfc31184cf08ea139c35d800d04f6047c3218cbf065616cc94584ad0972196425e84c10cd646642eb8d890cf2061c64a87bd08da1d6c27d843d06c616ac1ea427b85fe4a343118475111a067e31a82dd04f5040e6748a65020612340a88623033e0a4c4d08c5319f2419c4c984010aca2662149c18b1759067e0cf898084f745fc329419f891a062c627410382a2067c42288cd01ff0bcc06d84cf08ea38941a1845901fe040c394872b1e421b946388d4f1c42189c0b1838f02560e44001419fa51a22920a8c00b1c9d01365cd82e705f6002c02685ed006a0d0c45d8df0809b1354026848d0ee22212026c2e705f609d4005833701ee035c23a84cf01c218a46f8829d1b620a6c3ab84a302a2098c3dc90f1009a170c0d58b41168614c42d3878507be067c599821d04f5013613a80f7061a0a4a005c8870c620e740a792c105aa01340058d730789221e026839d02da0b540058d7313ee199452c90fe873b0b54026800b1ae6134c6cb895885ab2e6c629888705ce0bec1ce82d512e9221e24287710016134c442cd9712f915c62e385f70f1e1d24687903e85ab49cc005c2d50ae2487c005487f9c8e392a005c04d05aa002c738848305e632d406888851301002e005804d0b860c2c6dd84c11ce234f44438cd50ae24b14242843109ce047c4198a4710fe15942098d1314a1221e50a857105aa0bcc31a87ad148d15c616a857105e601340058cb501a244f469e8a4300ba04ac36b8d0f0616329c32c92c2910b0c5c03c4571809a44f47388a6285ab34f42b882d50def0c6460788988ae3013473888a4878b44f44f942d5a27a2282005cc53090a0cdc00581911c660132005c2d5227a013473483c505e6002c4f989eb073a1eb43188b988017121426983c501b20b54179811f009a39a4962843109ce34fc66a8615207a002c723864519860b4c18785711b661cac6a786f690ff0efc4f18efc878b0b540268e69227a0f1417391e1110a1c4e9528886878b44f438988a111320e7620983c485ab21fc89e804d090a419c5028df705aa2e641ce9160940b44f40268df714090e7624284d31c923a04508856514450b5616a89ed13c2377c4f942d58c620e7416a8a7d142215945044a0590fe3fdc38988a106861cac3b28d711131205602e805f10dd07662088814838b07640e24a01881a46524cbcb6116bd1dde292877684ff0cac13f49718c864a1a375c327199d008e01186ea871f133c63e4025804a0e3a491c46f124520762448e3c8bab107c2ea45d38bae174c2ed800d0a4500ae1b1802a824f11fc093401d803a364a1d0c48f074120462098c428f6b19947ec4649890619223d8c4071e3101360268cc88e6b33a48bb46f7a036291a2b9c2ff0e6d0e7617d901e826b0c64532404da27a01340c5839d026a267c40c9176873b01342698dcb1c3a108c026818b073a04d42b98e1d08021bdc17d8d81253e280237bc73516ba1bda39aca0515220b9c1e2457389a6372c70e840112ca15cc173881d078b134c242917c873b013409a839d078a134c6e543c5878a0c4c5cd89e6878b062c4b889650c6a0b74646872b0eca35c469e8990873b04d4026818b090a10c486383c501de1e6c7a5839d00aa25fc52285651ede49b21e2c81722ee01340c5813508621214863837509a6259464687270e561cb43a486cf0f260f144c8842306f602044cb43c589a612142b2841318a104d602684d31b9601340c582ff21fe1894646872916ba38da026c135114204d440c804d14c20bcc3da8a62826b01341e288a31c3a100424288a518a6419c44c813511350f1602683c5243e29921e2c2ff05e6387420084d3090a314c1a18b890e5645e4523404d902222844088a6105e6204419b819109a612141e2804d142239243958734809b121472e8cd509a6139c21886430656047c3d88c83233201321e2c3c513e5204640888a3102215e4721833703223a2c446863505ba0d0c39587651ae2383a745c7cf0fa6121472e8cd509a6139c218864306563a42721c88105ce189464687290e5638dc3b280d10ca2331c89148119022)) (q (ReplayFast.packedGroup 6 0x17141b183ff06ea0e4a041c20b053a0c4c18585b90cce1dcc3ba87310eda1d94265847b022613b4108809d106e20cc26e821713860bc46ed81d9061e291c247842504aa0b440eb862f0c8a4acc5e5865516e62f6c12781db044a020c2f48bbc84ab012c15b8c992372330c81c84b70b01075e24782d108ce18bc322865516e6156c11482ab076a04ec0eb4217861616e412d81b3204a40142cc8ca68423082c14e8313061616e43b987750e621da43858113065a20cc41b830b0b7219c42f681131bb6270c12d81b3204a40141538217042209a401d81bf057e071c12a8bff176a1e542d0806b15b100ee0d9803b20f10cb61878e45030d0c4e105829d062633a46f685ed04ea270c12d81b30b762ee46048531035a1c0438185a30b0e162c9058bdc862733a415687730ed61b94265847b022637b47b1830f026a201c0c384af029a12fc0b48167012203442dd83dd23de0d8c758806309120dc436f879500ca270a14ec7730eea1cc464689f68417498450a41fb88020ebc64d415f89b2372a02bc15f03f639a402b41fb806a057c08981fb00ae0cac4a7820b0c6e4a2c65f83bd0aaa12b425c84bd098219b42f2818707ea0fc496a84cf0016206c52e8a41053a296a105c0350656333c13582c9129e044c9458cbf0bae176c2e984c10376061c81a82b70096096c10542fba06a082a13dc4ad1b95082e0069039197107ee0af899b00ad057e02b800b141e057c0fd868d006a002c40d82dd06861cac3b287270e36044c18882dd0c6a002c52d8a5d033a35c46cf89bd1482435c1de41fb80162dfc4f8816585ba0d0c39587650c6a002c56a83bd14b635c46fa415f82ca0b740af41658016283a0afc15f179e057c0b280350016206c737872b0eca18d452e89bd1b3e367452992b11481057e005815f032b0b9c16e89e482bf002c507807100162dfc60a831102be059612d8bf282bf11ac60b8b9717e62f4c659821d0d0101c619b830d00162dfc60a40578016297a01dcced20b900d601d87730ed2343c01a83191d7a379c76388a31aba220201ac03b006a18b43b94035806a2294734803b0bba1dca01ac03500160cdc0b681950086053c2b088c4806b00d4452886100160cdc4b6403b8016227a01ac5790016227c3b987750e621872005c00b00ae18c40a792c10016015c318814f007600d40388a4d063605b426b85c308320efc4c78099197a0fdc37c85c5204100d601a82f90016015c18d814f00762b2432c809ba54e3b1a02bc03b02ca18e401a404d9c722c5a01ad1770017013402b809b02be17b4005803503f60b744ac82f1129a082c26784750c6225a418c91f9254a1f0c3e38975036631c4367870d0f2601bc8b6819f01a225dc21f836322bd082e02b809b03f60bcc43041fb82be43b402b415f80ae026c4be803b00ae026c0268bcf12b1026e01d8e01013503fe4f5923b1349026e105921f041603fc318868f0076135c02684e706321bdc24587d311021f3c87691f906160bc40fd87c710de047c367870d0f2606cc153819f04d2226c874837b083a057c04d81771901082e13d820b01fe002c06b8a4309160bcc23a863106321a646428341149a156c394837b083a0eb46388363071d0b6e202829284f703fc450420b8016035c13d82f301b6082c318803b00ba04ac36c86dd0d7e31c436787af071e29f41858363071a39ec78642938aca15c213dc38901fe1bdc450420b81fe18c4026820b05e61eb44f9420b81fe013438940ff81fe2f3c01d40ff8076002c06b804d1c5e0be407f405782ca00ec02b8e01091a3bc4200866509ae1dc44be81b11b561ac418785c504161e643988a59067d082e2fa859f0d0506c619b832d12d248cc16e8c1680af06c401d820b09ae0cdc6d58e69061e218402b897d24fa25d2105c1fb0076199426b8d2d0d0608bc5f940ff91021fc407f41b180760cdc0d886431cd217f40c141b18d7600ec71a84d7009a3c540d841fb85ba1ce20f7c0a524ad06c644089e113d610dc4f64165809a27dc309803a82bf12e425e866906fa178c7ae41038c6a0b7435e403b82ca0bc40af803b02061efc4e0804d020600ec3df81ef03660cdc0b6868f06660c6c0a78631258232f42298a610df21b8c12d87cb07d62ed476386630b7606c45ff416580764854081415f801600ec08187bf14ad054623a86230881040e0a88103076625fa0a8c10302a2002c06b803b02be15e490f8a6082bf0c643188165119247e46688c5a82a3057c081815105f200ec18c800b01ae11d402688a313ea036c1798499190a27042ad825b0366081c8568bea82cb036c179844e82bf040c2f688a3018e284a0a8c00b0526035a081c5730077040c01d815102ca053c005833702be07bc0fd820b22ee0be45c28819105e06cc18b8cbd19a61bd417986cf0e1a1e4c2bc84d5054e067c246811704d6293c4f78419077e0d9c522839b08262922105c16d014229520fdc14f13820bc466941ef829e205c69b41658e6a00ea0afc313029e05b42678475009a279c18b9177197a028437886f519161b9463886cf0e1a1e4c3938ddb136206cc52a8a1109aa057c0b2843f01220d8c0cf82fb1449067e2e5820a82bf0be489b4103a32e00ea07ac4131d7100ee0a88103033e25fc23a803b091a0fbc089818b01ea284c31a82dd06220d0439587650ee2) (ReplayFast.packedGroup 6 0x28ca0cec01d03f6067477081c6833b002c4ff8a89012b189406c8a030f4a1b6477d401d803a025410b822512f606240ce832506120d3412c8d00833b06747fa846f13e20324507419d8312044c244819d064a04647dd875f0612471a0cec9f11fea095452f82570312044c5078a5b14820c7c16c8d250f8a1d946aa819d247626f212bca0f14b60b646c78d2484ab0c240c49128844b007404a8194842f007444f8095812a41940058e0112e5084614d8a6c841706341a9409590c205941848094838f002c51c410989a2332a00ec109003a227c0ca897b03120c945c68d00833f12248668086803b067c0e381fb003a25620fdc00b13d1071e0fd801d130225fc26890e501a205440e3401d831e045c19287a9257a00720fdc00b12e6002c51c81b10316068418784a71b2d06c60058a3a833f22040b28861114a228c268818d0c4a332c3de875b1be2332423741098212283c52f8a5d13e2134418f8f490f8633f43128cca832b002c51a4109832a067c0d889811eb604240fd89648213042486e896083f706844bf41b1841606c40fd89e114220a1c50941fb83f62cdc4fa81090c46071a0fdc63103f5082e50a89f70c6a07ee06481c7a1ba11ba0d8c113091a063c777842121ba12bc0bf8c5d1761067e452819f111906863128108833f220482b88a3063e04220cac00b02ca25cc19784e2830f002c51b41658016225a09acee508dd04262688cf681930b647754095831a2e72042c64507c5020e1b6848706fa21fa01ac1b304b60822005c00b066e00d409182f3117d01c631a82dd0ca9015e2e290ba8077065c021403581062afc02b87730ede1e4c3ba87310ed2343c01d803500160cdc038897d22a638144c08969022e190c042830f0d4e0b442e28e4d12ea123c04a81971fb902562aa85c512fa253454990ab05e2159c875846503f62aca042c03b00e2015c3b987750e6225f43b48d0f22a6260419f84bb0cca0be401d8ca7097501c603880570076002c19b8085012a1a3c19983191d7a096c4bf830b1651025601d8981012a190c064830f1b0a021401d809500e200d4005897f066e096c0cb8e5112f2188c5c040c980e21a7401d80570ee61dd439884bb067d025601d81b0810b015c3b987750e6200ec3f387e3129a0bc46ed8ded1bc20c3c17c84bb0f6a2602038c0710107053c2b0805680e301c402b87730eea1cc464640718076256202cc1971b51015e02c805706361a3c01d800b066e065c19b8d2880b3002c02c82f910363ef452f4059a2ee015e005897b0077015c01d83190ee61da46878ec70cb2490c3ba87311d7a016431892ed23f2316c17c8ca70b8a0bc452788191382096c60088c11705016618c8dd48077015c01a800b00e2016404a83190cce020c1788275022613b4410881f137a0c2c0d9803b010a296c55e8c0f1482123c1be85ad0d09021633885ed0b72096c5ff8bb5204a14c42c38ce6807706cc40f8821019218c401d8a5b1cfe303c3e38a410d9e1c343c98fdd033e05ec6328a4a807706cc18585b904b608fc80280850075032607382691d1100ee0d9803b057e071c6da82a4812b002c52e881b0e6d020e038800b010643b45e78a5a80e3002c85a8631001601c418c89f116fe340c34c90ed1dd6128c2498a4b14b6294c48385b909b6395a041c00b21de297202cc00b00b2020c00583190d1e0cdc19790ed17d6096c52d4083810609d40058319135e025418589bd141e43b452d85b906821cac3b28d9d0e4e343c76386610cc6196492185c50e3618c434c85cf0f16070422881091df20ad4642852703420994345871509561dfc41c90fb1075025618c89af06821c9c6878ec70cc2198c9218ea30e561d9438d863113ae289c41f88410f1607042e780948107002c18c868f066e020c4f8832f141e2dfc0b2825b1801020e005819506320d0439587650192469432b80d1137a294c0418a0e81930c640ca83410e4e343c76386610cc6490c39587650e3618c43fd87f913ca26a42e7920d0f1602566f980c91df2321438a85270efd01b615b806d0f29020e3958765001636746638a4080b30b74507405780ae016401a80951cd2025419581130c860b443b9876f0f261dac67e84cb010618dc94580630b8a155465f84b90cb2130433681870bca0fd496a813505fe456209aca611c9a2912041c083012a04d419581130c860b440e48c93199e09ac8cc81b304b64a2c65f85db09820bec0c341358656044c32182d1037e1dcc3b58cfd0996095c244848f026a27044dd82ff22b2075e32c8cbe826b1dcc3b6870505e237b417f8a450ad6017c0f6409581061a3493087ff1002020c3b987750da21cc43b687650ed633f4265811314260bfc19f8ded061e26b40d98095141a4afc8ac80d10cb245ac5048135142247248dd413584b615dc23940958ffe2004089848901de13e44f7916b00aa01945048411183d020e0578cbf0ee61dd43989261191a278202cc057006a082c041829d0c26132c23d8ce91ec604d41878ded053a1dcc3b787930eea1b443b687410eca1dac67e86e5022620c441a8a63082a075c04e92b901860254049805509f2018c95f8eb122b23cc406a80d10a5e197c32e91dd00b246ec31986c283af1054265847b0226061c257814d097e05a40b3809101a2477484985650536167c2fb8a5107ba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x865fe83a91866013c618800115f20fd40d68bd717fa01ec010817d9626090c10d8be280432ff41d486051866013c618800115f2008403d8ab715723664923821b17c632bc3628c91150209046168c2b07920f2c0be869f098506b65fe83a91866013c618800115f201ec0f882b707fd01ee0278c3107522ff45e0807b1622076c196407b97fa0ea4619804f1862000457c8027244e1bfc3638405012e2f8c03d85e882a32b848508436800300041148bc08003087c5f1858b00fa2b848508bd703b642845eb821f17c6162c29282431626011481c83f1185e17c42d187850f0e14fc37e87ef035a00040a88e8280fb149401186ff0e021cec3818a810b4630b42f883cf185d013e1d48bfd0c06152c0278bd7076a01f41b2849d03ba08021b2c07d17fa0bfc1d4407d97fa0ea40278bd7076a2be42a58603186601f45e0849d04362f8c1b2820195c208041d283d886cb00841b286c5195d0d961c48c9106ca02f461683a3185d01f65fe83a9009e2f5c1da8af90a96180c6198027244e1bfc3638405012e2f8c03e8c7f16260fc42808c2f07b202f48418ae0876b087c5f183b5043e2f8c233cb9d19660eb61208c2a809f0ea42a58bfd0c062adc55c81f921660744027857f0a1638e42f28643077e0e7c84643a997fa0ea411583ac887302dc57043f780461bfc363873b080a2a0461683d387a62be21d6cbc1075230d45fe823104422be45f184050d8a1bf4125923f1626318421c43a9986a30cc5fe83a918620eb41fb8ae108a200cc0fe8ab71572086c0238be304962c4c64c912500ea42a408b848f19850fde1d68c350eee1e2436383f688a3086c91f43f797fa086c5f1822915f201fc0108096875b30d43bb87890d8e1e1c37e8bfd1782008c57083ad17c6092c589840515f20fdc91e4405804e32ba1fbc1f7008a40e48dc86b2875b17bc2c48bc117fa087c57c840521150ea661a8bfd08ce2ff461a83ad15c236945eb83a9040601143a591b900ea3bd43039138875b30d42288af9075a0fdc5eb43ad97fa09441278b13075a30aa1fbc3f717f9114661a8bfd08a2119e5f1923f068331841a04451843e2ff21d4c251162508061d48200889f48b460a4439986214ac2028c1c886f2f5c210c1df182908063008200880b079460a43ff816e2c4a1fbc0b718c22c4a100c54b04021d0a0eec1dd18290fd605e8c2e87c7092c61a43df84922f8a1eec84900ba23a21e2c261069248bc0de4025985a009461743b584862c4a1d7c3f118fd0eb66598b9c873b214402f8848805f00bc892439b921e247418a88fe86230c444874391921e0e3618c891c86230c4447f437989ae1a221b8c8a700be21c21b6c0a1014a260a1b3c56512210d4e6598b128683092c589432f928e172c49d432da1422f5a190c62312450c4e747872685ff30545e0922f03c6428457042fb8c62196c7294257946e28bc02e84130aca095a16ac62311550a3e246828e856b28cc3118a38851f044c72c4087975a021c5b141c39a462e720a8c2d9182904d619189cd1ea904266e98696810f0a3c5cb4079810e061200ec151003a042403c81c313e20b544fa8309056a04d216ac4d118920ad606880db196a11ba09ac12302da2d2c0bc8439015a04d20e1c9f702a3007441e8108826b02845894079803a042409a8151001627ec06c82ed064604040a7879d00f2124c7164151801627a409181512576035a0a8c12302da42da09ac109003a002c54189ff01b2040400582ed012a276c8208a8901221b5c26b8c8b0b86263c9718a7682130544084846f026a007456589f08213054409a801d113e27c4084830902da070c12c8b590569070e0e189bc8213297c0a78a5d09b2042215acd2316ed070e1758c1482a3065409ac01d02a2070c1849065056a0b5409a888085ab387424290650ee2108c20c889911420b6c44d42b58612419444581351c3a44f446590650846106445c829b11790a961908c54838706c40b2800b038627a2143c00b145d070e0e1848d050e18c40a7800b1b0e171c7be8c19245211443a687a30dc61f1c6298ef7145e37e42b28d710522193a14ec00b1461070e0b6800b038628da143c00b20ce28c2117c00b02cf314c5174151803a054414e82a5003a437411790e501a211bc2678166845f11bc1178acb13e908be0a7822f1a9a27820b3c14f050e059a152ce0b11450a7600e81512512229212acc8b22c905460fd81b102a20954005848d0ee22a14246906718a629d414d8a6a84ab002c12a89f905a90a1e22986e284ab134c0a7810989a2189408490110f7a034468d4151801605444584211842229da117c62b1c2236bc084422589aa08bc116898e834335b450841518646068200ec01d02a2095411289f1003a05441438254844b0c241438225090a49644ac422582460892143c30905da305212ac1fb003a09540ca426980ba016c4e241558f5a11640aa42658b921744539425585da03645a3812318a63c0456e800b00ba28ba0ceccd51dd9054600e819d02a209544f842578732359212ac01d033a054452e8ee114bd089623780f706f1054612a822512ca259c268825708de036c0a842579a7a12144ae913d12c602a4833895e844b095404a89a305da18c4112846f18a612144c887ad0ee2267a12ac18d02464a6c5a4846e844b18c491c42178016) (ReplayFast.packedGroup 6 0x265449d43a5926221644ca8938806f1dc422f84271c3a13546298037077e32040228f0507473c2c7684037806e01da1cfc00b123500de2dd825b0bd600da024c0491901049609286b686cb24ac32d892300fa1ecc68783911d450d4e071808900fa1ef43ad8da3112d0206367879301010d0623b80db02590cb62b284131bd10bfe47188d90526235a11ac3d5046a0f5a17dc9850016236a0b9d13f02e50b2e23f8dbc85672e043268b7c854303443aa417391120b64449416f829e05cc0b7830f1f4909962b282fa849b0a6c50b42498aca1ec211ec8fb05b2242a118c265256d08ae47d813710b104c6209856500ba04c46b84205840a07247314229a1a2083c10283a30aa202d2110c101029e133c06d8d311afd087e31a8e6a8437002c469420385420b320ffc00b123907e616e8e1483eb002c1c641f18016246205dc18b0175079632d86311fe235e20eecbe102f9076e00588fe838b11d431184cd0881070e1798dc882fb002c42640bd99ea01f205dc48d1e79022606b892280fb13348ac4047890a134c72440238c4619f2010c4cd0c4611d41654001801e2b84010800b0002011c0118c2f14ce02f41e983b08047011c6188bfd00022b841158bc100461bfc39d8a81079a30b2023cae117fa00040238c2f017a08c457c404795c2011c5898c6117ae00041108be3048a30d41f88088808f02ec000400f97fa09745fe807d0002070c1108be3001e0adc630822b186a2c440e2400f80022ff41108be316260f8c0e1807d0002163c007804702f902ee05d80b7185e0f4457c41c384b22ff20d6c10108fa3aba044c54b0bfd01f65fe8001044202245f140478aaa32948594033915a0b8c50d40258b523582000c001004a086c5fe402597fa2f0402380010066087c57c802503ee2b8481a83fe806700940fc8c31186630d42f7858903aa00cc0004047804a00040078001178230cc61a85890386011c61885ef0065011e012800118c236945898ae1043e01f2019c21f21162be2000c00117f9009e0fa8046800300040138c33004a07c401981e5186900ce0f885ed0bde011c618400197fa009c2f68c33004a00cc0fc81f718622b842f785f1186a30bc0008af9016e2c4c1f8816a806730cc01281db006606f411e8d2307be30d40d6832c83872f040e1802483b73ab4013403380660bfc61a403397c630cc01380250bde0d046184027804a00cc0ed802518662f8c2c5803317822ff40ea81f7004e2b82019cbfd03ba009401981e5a1420adc5708b13045201f605b8af8806700945f1807d03ba097461a81c515722adc60a8047186207a457090a9006642aa023c53b008d07765fe8be3178201f40ee8c3505fe01f45f18c331782077461a802521422b842c5802683bb00940e181c5837a092469141c3982a078c0f281c480fb00940e1807d03b707c45fe407d838630cc5f1858b004a2f0411e823903f207dc618807d15c1070e0e18bfc838b30c48538ae08387070c01281c50aaa428415b8b13182a2b84010800b03ba272c4a981da83bb2b8430280bb185d07160e28be283b707a461841c5986a2e74124824b06a630aa0e1cc3317c6162c010800b004a2f0411c81c321422b840138b110c0628da0e1cbe318662f0411c823d0a62162c01285a3186a1e1c37e824b162631841308c310c12076c0118ae082a32fe45f481e915ad011e2a8857e806700cc0238151167e01d20d6c1f918c2180c84c90b3214a04840ee81ad0c860c9c35184b9073d06b671c85e718ca3272012c02517f902265eb8241038500960448259004902262278bfd17ae00940ff820315c206b457c825b047a02dc58980bd185e022461a824f18563b145ce41ad876a2f5a056c6a10b3a3632044c54b075d00965fe81ad074a00945eb821b17c609841d481bc804b2f5c0d6836515f230cc5e0823d244e1bec29f86ff0e760e940128ae104c20f140de8c2b049e30d41268b130f4e01140449071015a3c9c020cef5224900965e0853117ae01041e28c2b182a093c1598c35038a3a0c126854318622c4c2bf83af0a7200921d2cc3306ca2be40d683ad17820e9422743ad8bda008400592270a621c0412e87031392422c2d38b9d0cbe19c467281991b7e271c0af89a68753090469141ad875a2f5c91783a9035a11421d6d22f17ae0e941d4c42118610e96301845086cb087c1b28bd717c608a41e283ac86cb087c91f860318660cb60008c30848f44442154201a14246d485441dd83ba155415b90b303a20c9c32180510d4612f42c9907683bb152c2f385e31c7216547618c9c83b71acc20f9216835b14ec64d4151806642f203dcf1d11bd013e580845f20cd00b662f88ee804f14c4844878c80432ff4010822b07522ff417f8bc100420ea45fe804f15c201ec5f1823115f2009c20286c50dfa3114016852b185a30c410183a50bf5013e5fe804f17ae01ec5f1824308ce2c4a03dc02104422ff2027cbc100aa0ea40108bfd0aaa17fc1df804f211a07440fc8c3104420fdc5f1404f80420ea41e88d4515f210e4589402187522ff40278c3100f600840a8417d97c6091c615407b80f62ff41d48c33009e30c4292802115c242840fe803317ae151c0be8c2f0be2086c5f1858b0486168c5898787008a1e0403a83890ad905f68508bd703fa05f430283f11b32491c130832902b1)) (q (ReplayFast.packedGroup 6 0x225a087d1930ed2322c730897280470c144878305021e008c0ce8a0680470c14087889705f2008c51981c588861db46a78c1101a23c7c6638a2e821f0c1417c810f140e057c15a81d719c9043e18282f9021d070e0898da6821f18d48c9876d0eca1dac67e8c710dca202440684c908f6137c0af82b5146633943c18677195a397c327842d0946197432f80d101be03542928363136a156c0b49033012628bc08791bb19890676006896c830732c4021417380ba2cac6b2416ba36228ba0acc2e117e504de14588fe82530ca496c8189022606146a3835509823d0412f86a50bb60562092c05d0822049a064c25f170502f624b81291ad6335a05ac635019102a62e28e168147100470e846e81030e74091805b07b901ee32d891a809b2cb45d08bac801b01ec026800b001a1234833928918a628c414d828680f7003424692890ee2061c026c00d091a419c3b88c531232244c14d8910806f24e40058a748043002c503400d89aa00dc006841920ce140c2308021068e35a2010c00d006e106470e846f0612013c2e284ef05f20c14026801d10b2008442d404d861203dc23782f9026e013447d88fd0043196c05e8edc801b0084006803709aa139c03d8431199212140c683470146013203dc081004200dc237807b015202bc07b8e79016a188c2838b54816b0c244448fe502e603845a240a9860a00da040c037010233241a38485086201ec78d800d09aa139c051c305015e006c35186410c7a423c0bc9213033a130a040c03700f60084184846f1e360be418280af01ee39e409b802312ca44fc110407b804200dc026c4ef05f20c1400e4021909a00dc184804d006e084401089131e36101c03d88df180616143d591631a4e234203dc377080e1384241810101463c743d887c10c963f6a010c037009a084462981c305f2008448989190aca02a43d888e28043120c0c68cc908de1334010893704ca24ea010c4e106ee0084054891c8043188c266842d0906251c31881c500420494665404d806e314c7f48771084e1214488891308de0c24203804d01ee36dc115404d868e328a01bc4d518a6139c01b80b500f6013c20c83bf20ce140c70e8d0b08ba117c2308c8102f605dc6c2867f009901ee03d800b112e01ec00580b50102061c51881678826300c3a386d121a90206117807b816a00dc629807b1242247c427892702d6101c601805d01521d1c49586bf1cd23afc480407b816a00dc26a8c530102064403d885710a6211c515929304922e9a03dc081016a00dc629818308020644719846105f20bcc0b39175061e07c493e807b126d07c617988d7125a0c4c1a1416785f207c41d28e5b05fd020605a8c5301023874200824d010202d401b82f918a638740458401090a135417981671cd245f449b8feb1421059e62981670115020605a8c530102100411a824d90ae21444298a2b1a2508d605a803718a60be411a8210810302d401b84d518a6020442b885110a622d45158c3f0526092629b885a810302d401b82f909aa314c040823585e6059c734831124fa0cec49b893d14221c9c2708377085a19220b3c1f102ce104c05483a4810324bc49682f306861c9c39687490101059e1798937127618c43d640b5806e135462987710b6e109c2428d7b006e109c3b8848509aa314c17c80b50112243c44b85b701b6059c3ae86ed02c602445178a3107b20d8c0f7c37700ba101c74341678b6e0e3c1b19030816b002c01b82f9016a214c6358e3f10b502d601b8e3f05f2002c3b88485122a314c179808b0016109c05a838d067902d602e82f3001616dc393872b1a1e1d946a78d830256116477c8a7d0876156c6f283950c12196420385c50d2224ea01bc4d518a600dc05a81670d7610641df8e1d011208d41b181ef099e092445788a711620b54196424981b60e3c3ac875d0b0a1afc12b41ef923e24a44938321099a0cb20b3c0b518a60be40f7816703223324044889702d6036c0118a7514d60d744c5416b923e213c4908927049223520b3c0b5112e00dc05a81ef02d6059c51b8f91049907be05a8c53084e38740448a3905b60be444b8da31b421d4c2508a2f14621d240f742db923e213c112c92100ba101c0528ae3240e2c6a0eeccbf143902d601b84d518a6077435d804f08320efc83385df0a06387422f8191190202ac11282350e1202d4785800b180e083c5d741dd83ba002c62982f905b6215c428829b10a50b6e179848305b601740f8841306861eb42b28a9b0e550b6e005821198a624420b5d28b259205ac4a741dd806e314c7f4842703223874005839f109a003400589150016022c02e8ecf0fb223fc296928b2592253c1f382b68117002c488403789aa139c01b804f0832419c281845d08be064464080ab20e2022c63c81dd052e19ba01bc03718a6077416d8211150d0b6e0ee803718a60d4c45788a705b622a21a9ca37145e02a451841dd806e109c51c82f91c3a0d4c1b2403789aa139c01b81dd009e1064833850308ba117c0c88c81015641c414b808b18f219ba1d2c00b1266216c49d894718060bcc6f5874683bb314c005803703860be400581dd1239070e4a28949126221640548938806f314c2138fe90ee238740c8845d08be00dc64080ab20e2022c89985bb162d00de01b84270016314c1d283a9038605f21d4c93310b6) (ReplayFast.packedGroup 6 0xc5468b89ad05c63044817829f050e305218ac329129e3ce496442078106081c18a41638366132c0b180911fda167c33d824d1bf1058e1268162840f096419483530366096420a8f370ede1e4c3ba86d10eda1d9419481c5047e095c446863508f6172c44d83590bf2156c10380691fde12f48a8435997ea094c583435383660714321811f05920b3413580850fa60cec28585af20490c5620a8f370ede1e4c04184cb062a21bc96b90ea868734f41de433b8a460cb66a190bb0b2e163c11c4321888611f4153c635054d0c6e0828be6862b2234834886e854f1db43b282e31c52156c153408389de020a118c5ed046109ee17690f4840307dc1004033a34600ca07dc0fb04f504f609e8d0c86270c545ca4273838a09ca10fc2e3043d0c360e2801c8617003454a4305838a37ea17fc00d22510bee23782fa85e3003471742db838a1a1a154c1c505510b560e2830c8557003469642a7838a3dea14fc1c506b10a4e0e29134838f071c1ab4023804644d213dc81d06fd09d60e282a6827b03ec09e40f9806203e2132c1c5055509460068c2a8273147c09c403984ea00e2124cd171361080e834887a8107080c124808304c9034e0e285c3204627f2041c4430eda353c0418a1101a6412c6088f2904a22a3a041c4ed064a047c164900b04f6277442184430eda353c26586db1fa2020c547427b8592199c22187750da21dac37287691a1e07143188827052626fc04281b304b216b413d82c704723fb434986910b36165c04885d104a6030452681d308023d745214293904e110c3b68d4f09961b6c7e88a430107036c041846e81a7110c3b6863b09be041423e87691a1e0c7c349849b08b60d6c41180d284cb2284124c2030492110c3b687651a9e099414984430eda353c26583252016345c4e14249914a18c414f824920160c3c6af429f8b920c943b9900b0ede1e4c634886e852728548b18c111e52094452340838862199c041428b882a08fa13dc6590946392c2d6846f25ba3fb2132c4430ed2343c2e48edb0cc6196425184430ede1e4c3b58c710dca19c40e28e4d082a41142cf8dbb08de0e3c2d2925a84a30344387846e8493172426584150d8229a43b785bf10d9080e101824914c109360e28a988493080c4508a6308fa092422187750da21db46a787691a1e0714192900b137e3af476e82f51fa2016c1298e3b182902fe00180be8493399450842038406228c0e284430eea1dbc368879304ca1054124900b04b206cc11f8257161209441258bd117ba32ac1534249849226c41268a2c84cb110c3b787930eda353c26583252016099468b89de84cb270420a85671ab50936221876f0f2610546ad87691a1e34942e4805b0d9615a42a48a2522e22882101c20308861da43b68d0f049a141413d8264850f19cc0b083c1068909ee0e2900b061e0d6450a426588861dbc3c9876d0e0a09944d98e13209611bc69e89ce84cb105402d854921d609442ba424d838a0c9410184430ed2343c282900b04ca000402a80770a920274052824c84cb105422187750da2270c82d805b1785080e10188a484af027466d9148847f17dc2fa855b0b3e083c85f823e849b319452842498996092422187691a1e349462389de84932efc4664235838a366a117c1c507f507b6005891483af0bcc08087a0838b0c2c011c1c50016008c48d41c580460c1451c4023860a008a01dce0b12f5008e011803a80f3044c03c8e7c824b286c00589088047008c09281ff004604940eb41c391c6002c4c64183866e060a092c1250386002c469831b1d79070e092830512e62eec487414d97762182092c02303da049417c8bc8824b196c17c830503860c14318814d0cb6132417c88971aea0c3c8c98ce50ed61db437287411a9e243c44b800d05f207140cc8a07094e047c0c08dd9090e0494517417398c622320a6c65b038e0be40b981c3029905ce17c846f08e2196c3118168829b00340cc84c90bda0be444b880d101228cc487879f01b6110c30f87690ed61db43a486e518e233f46a785bb1b9a058c1c791ed029a02441b183d9083610945188a2f02e6413422541f1930e002c46e41c7838e0c1401dc00d032a00ea0e3c30503e2071c0f8891a845734f423742218016237a0f8c1f1060a08460c3891883e307c4101c65b099241543b48d0f0b923b6a0f8c02303db07fc01181d7860a28ea0e8ce1f08dd070e23d816902be0ad20cecd3d145d05be0e1846e82d3132444e411d85be418201dc00d122d008e01d800d0046002c48b410f85c236742b5805f0f561c1c0f6403b860a008c0068a34804700ec011839e80770c140118a388057190c08984eb091e45b408a8a9303a212e42aa8f08804700ac01183050016003401d88d280570be48c987750e62008c0058e6f0056044c3b58cfd0fb61f6447f832b129e190c101834305e2239c8b6810f122a075c03e410f8656190c08984eb0862122413d90c71ee227bc7848c9507da0472015d1930eea1cc401182f900162134179834280470c1448782f9060a008c0ce810f0246464c3b687650ed633f463886e50ed2322c264847b001a09d44b98a07029e185c321811702d203440cb8da70282051405082b514660154247921102de339433b8cad01aa28bc22c8ef9053e197c297802b01ea39b4327419da3261da464589731e56))) (q (q (ReplayFast.packedGroup 6 0x44c0a48489028248ec0c081df000a001c7e48c870a260864013820d0a9634e2013c02705662dd20efc035039f0624867417f830200d40c4811309da05fc0de8aa703be2e5c18490a9039d05fe0bf8181006a0624089824703c109be0c0808d142107860a4814118ea12241378583000a07340f0417f830200d40c4811309da05fc8548273037a077e5cb8b6d154e077c1848ba684e7060401a818902fe091e8548055063505fe0c4811318ea160c0bf81bd172e073e56781e9174d05fe089818918ea160c0a084ef02fe0a8c0e781e183c226b45ba82b116c9073e85981cd2162091c377417f8282039c07581130292117c13a82730352145428d851f052e073c0bf920b1a710c261848582863702345088e27137d023601a818902261b0420a87751f4202745b286d5048602345b743098bc215341d042e983120d520bfc11302fd0aa627690b10fda44b20bfc17f17f60eda11fc1a9034609d2117c51504e5087e61486e9224d060601a81130312034a095c189045d034e1928185023208bc1aa8fbb0ebe096464c4035806a002c069812b01b2132c17691a70c36035c02e819c825700d40b240d3847e00d601a812b20c602bc069821f1cf2060210fc0d3006a04ac10f84430552034417442a9a0c60aa423780af09b20b3480942e98eda353c60889e0859b118469f42a988861db46a7879f1e523f8a10fc03519e204ae09580d308fa132c221876d1a9e0aa406c8fb3142a3ed4176846f0c3634f48864131863606fc10f412b82562ecc19280d3055204ac26580d908861db418481310592096408f8085059a0bb47f9861b0ab6015402e820f036e329c69e88131c8d0b6e723868a859b110c3b58c7120a611ba098c4430eda353c06c82e9138626fc7da82ed0c623fcc098846f1a7a45ba154c12b1766034c095803513ee110c3b787930ed2343c33889f3082a1fd43f882a8855f016c2a4412b855e299401a80d308861db46a789f501b23ed4176846f0256017470c42af81a600d4157911b13ed0abe88d84430eea1b443b48d0f08523af476e89ed0b8a094c8f991b913d505ce3b9876f0f261da468782ba81cb1dcc3b687650ed633f423d84cb1d62188c6cf864f0cea02ac15785450a5216243c3842f0d5d034e069906302e60394451820397aa2232072c0d3006a33c2069c2db11422294166888d02e6080c3b982d911461da468780d3061e039476340d3911a034c60b42db914a0b3444684cb177d0b360b98dc111460b34450832524410b360b98dc10ee61dbc3c987691a1e1f343e882bb882a0aa66ad85c90abe157494a8eda84c70c245c3423f806a07ea101c47b19510606221876d1a9e11f47d9911b142505ce01a888082a7110c3b586e50ef62982069c31f1149012e00589b4806b012c00580d3112e281c23e8443020a18d417187690eda409c7e7871b0eca353c06880d71c523afc2ad80550552098c15d8c67037e26d401a8a3722c60672069c1530096034c005889708861da468784ef023e06640058a3b038a355c0c0830f174a3b1a069c0d302e6054e025815282e7012c0058a3908861da468781c509de28ec75e8edd0b92094c51b8199173a2e0c0b9825b1369054e277896c81a7012c0b240838cca0b6a025c08302a6097c0d980d3059a020c0a9825f009608fc10142cd81060c94651424984d618fa0a9c083179e054c041825d009608dc1248ca3061e0c9419489df145a07048f386d70e36087a143cd4f23cd092646687d50fae0ca42394237838a142c0dd82078b6a40920a9c153179e020a0a9c04b040e0c940a98202840f328c04142038096228a0f5c2f505c626c20e9c329069d074617a8bf283570564446415388fa284c29e89c0825b07141a840aba3261db43b2876b19fa11ec26586230cea1ddc327404b8106071402580ab06523ea2055c12d0106012c12f84430ed21db468780ab03a20c8450a8edd0b8a094c0e98153141104b609680ab8106012c12f82348097020c02583291945012e02580ab08861da43b68d0f0e0a353c10181d1199a3b7417a8fd100b60344132824f035607aa101c9c323ce28520e8cebd053e2852025c0ab08861dac3b68c710096270c6ca8da303a1012e0558083064a110c3b48d0f0cb63b7476384290b8a093c12981d3009605cc4dc91b9136d05ce3ba86d10eda353c02d8e3b1fa1012e23e81c502d209745f48359179a193402590a517f104b60b988a48157020c8c987691a1e09744528ebd1dba10a42e2824f113616ec7d7841b237202ac30680771132429440a8ad28107020c194900b040604b4221876d1a9e081c50891e7137d080e450812d8106418c096820304b208dc451823f8642284a11bc3290d821dbc3c987750da206cc12c81c5046e0ca408f80850c860b3413582c90366096483181c50fae0cec145850b0b8a0b1c90d85911e5d080e09684150106418c2658207040635243b68d4f0492479c4e042038406224a103c315010504b60418329040e0a1c12c84151e6e1dac1a281b308fa1dbc3c987750da21db46a78c71038a095c11f85c504ca0d7c0688da306420ef43ff80f10b96282c1a9812d01fa44443ca4353a37244321a2c1b3082a3cdc3b787930eea1b440e28237882a08fc2e290bb243619b404e920b046e0d12143c207082a3cdc3b787930eda353c04181c50996) (ReplayFast.packedGroup 6 0x1dac63887750da210547c9901d018203260689190818301540e2826518ee06ec0dc8373167605848c8409f88de11c426584f5029e1db43b28769191600947b5830f2016426c531862301cd026623884cb23ee13d202bc4f50ed2322c22991be807f00944bf846f08e2132c27a876d0eca009401f92bf0c46034412e805712d2397c149894c80af11bc0128623257e1f843f28471099613d43b687650ed633f43b482ad0c1e032404c815d23ad00fe2378471099613d43b68765004a4afc31180d1007e25a472f8023129900fe2378025005611c426584f5257e035406f80d112fa188c06080c90eea1b443b687410eca002c02b8161007d015e193841508de11c426584f50ede1e4c3b58cfd0dca00940b1807d129a196402b90ea807f045c15684150fc21f9409180c524a2015401f809f18ee1aac4ba87211b5a0bdc6e840c188e2132c27a876d0eca1dac67e87691a1e00947c0897c805703042378471189a0384440846f08e2030462680e1114611bc626847101c21da464591b7038a11bc2388c4d01c213bc01281930056441445240e78ace028432784591d5d03863b68d4f0ed61b943b48c8b029e036c0808eb3246e496a060c46f08e2009426584f50ed631c4060919112fd032601289808183009406d886080cf019c0e68bd28157322c61340998c62343c238842d0996137c31192bf1dba3ac432d864f01aa151429484a5015616343c286e10ec208543b1406f861e35644528bbb114501b60128cfe80a731942c1403580de430a015c14d004b00d4015806d00a60014005880b101e28ec4f480af013228c42ed8f09140e2f5451c84db004a1a0a04cc005001600ac0ce8005001601b40158053147600d43b987690e920ddc04c80f914710266002800b13d236fc24f8d1c806b00ac0af8034805700140158099018239a40058a33140e02d44f440c18132014c002800b14fe31cc4ff409980da071401591ab013100ae0368053000a00d40058a3b146628e423d91930e4a4afc3b689e901a21d943a080c101d60ad4073880f1016044c4a780e100560322075c41102d50306002800b146200140058a3923261db43a0876514664afc068872513d211ec15a8053147601b401a80c101cf281c72f8023136903265178dad13690306407880b0226253c070802b136a37bc517406d800a002c036819d000a002c04c8a37006a01b4360876f0f261db43b28e4d0b8a4a2c50386351ade0b640af89e880db00140058a3701321b043b687650ed631c423d880f101600d45198df113d203040648a2f00da03ac073904f18c90326002800b013228dc06486650d821dac6388a331be227a40e284cb1b9e424a060c0c90ce200140058a3701321b043b58c7114661db43b2847b006a132c5188115071201b4068843f0d821dd436887690e92105431085cb014a0eec82285a501810456002800b146228dc071c29b145d0326002800b146e02643608a330ede1e4c3ba86d10eda1d9420a847b006a13bc51c8e8d01a201b451780e30aca3ae41df80551e9603247a391f080db28dc407880b022601b48b58a071c5626d2071c2b50856310204cc11500a700140058053013234f4519409980a6001400584cb20aa1dac638880b0d1e038c4078df113d202645188129038a46e426e8b6b0b6e17641b582da825300140058a37000a002c405868f01c619c4406880902e5026626580fe80cb0d8c8194053800a002c26590550ede1e4c3b687650c62202c34780e3101e00d4517812d1ae627a456d89b5028228dc09484db0862044c276881d077e42142db841b210e0f6c77e809902ae007c8278065070642340294141945e10443a8412d800a002c51784cb20aa1dbc3c9876b18e211ec405868f01c628cc6f889e9025a04a45198b6b06c61c24126843e8253001400584cb025104b62088751146d03962e483a681c7038c002800b1472464c3b48d0f1dba00d4002800b1b8227a407787750da23af4187847b101e122421881130996399407f82530b92281c5188a3704921b7c4f185ab00aa136420d924b1ced038e00284cb09be002c406880914720ad451980e319ca1e0c23d86312326370475e842d1d6205743b4876b0eda12946878cfd0eca3b7433a864f015616342a280e50a5e1e1437087610e221d8a094ca2f24c628c208ac005036103fe05283c281f316e48fe40e1865609240e281b304b6021411b833a81930b54000406d891e044c195864325160b4408a811322da01b40a3408d89e2103c2b4907a800b00140468129006902360029063030200d404680c908de038441287ff151a20aa070c18902264b642578329033e0612064c0e1016a3aac20a8a10811b023411f87f2811b00d40c48113000a0ca40c292d9095e418c0c084cb011a27844fa89f3232618d4834876d0eca067c07f91bb08dd023601a8189000a0ca40964005811a00140c0803503122e5c07c82d905d603244d640f993c20b8406489a4811b001401a818909ed01361708b96804f09741a64007942633cc50a400582fe096401a817f000a01ac03280550226062491d818109da14440ef8007011a09bc4f980b508de12248a7814501d2007c5318a431eea18c47738a4c800f077c01a811302fe062491d800500d6060427690fd0a12155c2ac80f9028a122423783730099001601a817f0312)) (q (ReplayFast.packedGroup 6 0xbe418640e184ee00040708a0e84ef013447f427385d6451a137c8d105c207045558c4a81c3053c12940c181c203043b4871b1a1e09bc4859157121909be80c810d05c2341c0dc82bc84db06f41ab425f91da23c46078ca111d1094e31a871c849b037430d42078a1606dc10341718202383462b8170829307040a4424b922e23fc5ea891a848f297c44f80df141d08fe000814c8473000452e415382a623aa04ac12d012a297210ac0011379082e23e91e71aa2476a04cc1d50131080e31881e988f6159c71891da83c3247448b88ff1a0e234a0efc4851cb906060068180834f382c43041a38346069c2dd8238839b213447f8cdf11e506e60e0890c8363213447f891911a618d489d419d909a247448c88d30c6244ea0c0c3250415025644f809513e1015e426891d00ae23ca0bfc4c9232641a43b6828710ad05ce42d847d1ff6479a0b5c84d123623fc23e91e71aa244520b1c91b11fe2f54479415f9236247447986251ca9006620a8018829305245e8415d863e24720abc89f14b63b5c50741539286250448480df10a90536096801c82931ccc85990b117ba302c1258b088283159c48c412d94ba0c044f841298b9224fa08ac14f256a052c4d5410b909221f442e8e0b10f5041e2418c5881f311bc07b8f6c81d7314c21385bb09aa09b2073c3cd1431038605e88ea81bf47a418f8d550f8a3a8a06ac90b129214f442c40578c62015a05ec8dd128202f44a18d550f8a455a064c8e311a2399447040c188f613d48c984950926242c1528948817f242449f8ed710a902f64848dd711b902ae2b38c0480df028420a8afd1b322dea036c84704ee216202bcdc3116d00ae1808094804f045c275864315261472008c0ef09121b7c08b843109d614746618eb704c9003e2858513065900060008011001e02bc03787730ed2322c73c80268003000426c800f002202bc037802b1cf2015c18087730c4a36fc5ea87690ed6280c79d8a0b01a20b342d84057829e02ac29a402b801e01bc0a78011000202f4180802b00ae02fc10140578022003c057806f0002136432183270d52015c80880d118d9015e2e2814f00da105436087190ede03443c98cc71c9a015a05ec0af0002136426589f30d821dd43b786d10f2602f436989e0817b105432183271e6a42ec4f685c5203a39340488ec913d5003e037800f052a2992007c06f029e003c0158301000202f445280bf8ee61894244876b1a82280a05ecbbb00dd003e0378011001d01be008800109b200944bf895906021dcc88d86250ed621841448a02804f3e3c50940118022057c00040118022009c04f88a2804f0044012897e802313bc0128011038a02f401387730ed21db46458d4f236e3564080830f1c1a3ea462f402789de00940c981c5220a01bc01340bd89de00940c980010022218405e8d3d12e902f6221876d1a9e071401284cb1e3e1b6c4b4894d04be44141a692af1301004600084d91b96004204cc56b22dd004600884ef004a064c0e38099013f11f40809296813313bc01281931142105436087690eea1dbc0de8c8b0e921b443c990eb014230ec2e28fa7113646e444c401189de00940c984cb10c2110c3b68d4f002209640e34093881e15946b3847b0179003e00789f680af015c4f5406d9142054c4f9405791322914015cd4b0885003e5dd89f48003003c237802b00ae418c0004057829e11c426584f50ed631c43b48df1050227da015c00f005500fe1708c16801f00045e7800120c6003a015c46f08e2132c27a876b18e237c40128958801f11bc0078471099613d43b58c710ed2322c0128df112b22cbc4fb400f838a00042378471099613d43b58c71007e003c7b2843f01220d8c786400f807e053c2378471099613d43b48c8b0002418c015803f038a10542378471099613d43ba86d109de3e4c80e805502c2003a01fc0250fc21f944be846f08e2132c27a876f0f261da468780010ce20aec8318980802325f468b894c80130044004402ba4a6298a00cd07b09e900062378c730001000e31a91ba800300042378471099613d43b48c8b000600647c789e08033000c000846f08e2132c27a876908a633c44fb4003800201b42374001800600fc265846f08e213d43b48c8b08a63e3c5328a13000209743074001800600fc2378471099613d40508eaf020e042c41688290ed61b940a783eb038a1dd436884ef0016298420a8f93203a015404986ab0e460c0c000400388de00fc0018471099613d40a7823f0ed2322c012802b00ae3dac12e8019061e08dc239402b804a11bc23884cb09ea1da4645803f029e000c3ba86d10eda1d9404c825d0c1e3dac41892bf0c463ac405080d101aa3abc22c810b1df20a4c32780bf2135000e2378471099613d401f87750da21db43b28769191600ac0508f8f1d5e28443fe84590216041c20a86231d6246ec327901d0abe000a015c03f005611bc23884cb09ea1dd4368876d0eca026404f80c104b2032441189bf257e188c75880a101aa3abc22c810b01be3be2064c46f04b211c426584f50ed61dd43688c7109de10540508f93203a0154064851d038a46d400082b702c22bea060c46f08e2132c27a87750da21db43b280c110464afc3118eb117e2028406880d51d5e0a4c22c810b137e037e32780bf8ac615ac0f480be8183045c265847109ea) (ReplayFast.packedGroup 6 0x140038189062a055a01dc0d117d9009e0468015007600fc003802704ba02340c9851d236a39e415b909f0aaa12e433680510bca4b54029806701322c72013c08d002a00ec046803f000e064c00a89d3017600442378a5d0c462abc0138a5b091e160c05540bb8dd604b47918027027e123c2c18150811b000400a403f811a005419a8001021e097c01f408d802a001c000804d011a283c1a4927f17b102360008159141d01364bd831d141d00560038015031e213402d818f05ea2b74629807680733cdc88a841508fa215a00ac015000e013401c8193064a442404688591282251417a8202811b023442a893f0252120c17a85671dba18c4801408d899221342e68918802b00e4003804d03260c9400a885b1292250c23e84c9222a1db46a7910910b6345c4a3404d802a023402640b9899224442298f98811b001c0c488d300db0c8c05d404d802a247201cc0150072001c0c6818f009a243448588d11096196c80c912e809b013431d806d01be1c7c470404d90b6238c0dc82df063a3e3c3798d4f1aaa37cc7cf403991fe005401c8153009a09740a4404d817a1324026890d1422212c2e486cb055e0234482809d18ca240a026c0b9009902f642c847d01a902e606f84c9177e215a026c949099205ca01cc0070312005405e847b01920304191891c802b001c01c89d3002a39e40c791b5095a171402f804d1231017e73c866d097a12e48da864309d625c415b909f0aaa2a4c02885e509f60fe2026c46301fa13f4026840121d501363cb8cbb1c1a213200ac039000e005418a8192802b00e428e86eb000e0c9c16489d3009a33c48da8e79040209ac15b909f0aaa12e4336801500a2179429192d500a606ec5d78bc51842078c572404d93a60134008846f00be188c48d405f955e009c2478baf2461013628e86eb03120c9c0578f232176009c2e282b708be04fc026805f0142238202fc0a111ba057c46f404d960a2b1454f82eb00be4b5447a4039800e00e4026825d02b223fa026c18f1e3606c201cc0070072064c03c804d121621644a0820b128901e612e81d2809b02fc8c984c902fe1db45088079109500e648d8007031200bc12e804d00720564484404d82b2234201cd1930ed21c6c6eb88fe805f245c48c84c920d223fa003c02f000e00e400681c5009a000443b89d7005626a2026c02f11cd00e6026802f037a0d34192832711ce0a0400089d913ae25446b6912913a900be02680b9001a0fec05c82ff007200bc003814b1146030c4bf414b829605bc061897d02de172417a85671726488c5c8416f90c235b4450414b914a2604061c10100b6028475986f30dea353c367834102de030a0a0c63105ea120c04a40b9807200bc02680b9064a001413b8350817300e401780b90002095205cc0390002297401c8001000e00bc5ac814112f602e40a78170817302e443241418002297a05ccd6d118500e6017804d000e00e400682ff07f6067204ac5670b92052a01cc03904ba02e417a8b74807302e4017804d012a245c02d80388173001c4264095823e034a017c007009a09fc193814101720004136802f038a0252017c00100b60bd4017806715fd09b60008327113e05060068350817301344e9827f0c8613ac003884d00b60bd4566921d22862bfc05c8141172102e603b8aa1075644e46378b8f1ce602e4576415f8ace0062026c15f001a013413642959e9235343e2829f129500be5c58acd224a00bc0188aed02c22c9a083c0a105ea041a144c8cd050f0b84143416b82d6232c6a6886682d70b8431a816b050f0704692831f21be43643e2416b964a21a20a5d0031db901360af8007199211bc0a5804d01b6016c5968acf20ea37fa026c04d1119052e47f814b1099057e0af89bd000205ac0af8007109223bc47292ad11e105ae0af81bd005a0ca41aa415f800e057c0b58a0e84ab09dc894415f84aa001c0af425f863e45144ce4255800e05ae000816a82bf2e5c16f889e82970b7c5cb410f945225bc7058a2680f3353c68b4067814225ea01cc8d3123a246420a9268800f00e40de800700ce0c3c192832700f20bfc4a6825f138226fc6b689c280f3038447588ef1d7a23c2033c34d001a01e201cc00700ce0bfc0a5846f021e0c2c1938325061e4394068800d007229945308c0f1942291201cccf300722602087c30b064e043a0a5ccc900cd00e60a784d114c602842b3803913ee3944237862323222fb412a8752821f4394068891d12361f6c48c87a90eaa234c2378323050d019e003811701a6019a009c013122d0386000803b94be00ec52e40bb923a245c75e891a803311ec264801880cf001c033800114ba25ec0a7869b0296297a033c91711a6246c8c987691a1e1a6c8ab891c802723cc175815e800f019c006826d00ce123417f84e701c20a3c0898f1b01a2453c009830f055202ec5088567142a001c087416f991e11ba05dc2e120b1004e14780bb0062044c7ff84ff1eb206bc2578013016243a403a40e181c201344b4410f88de323c6fe406780ce01e610a88e680cf019c0008a0f05c2019c0708079061e000452e897b0652297c0a68e7502dd01e60008821103e25ec03c81c1091e043c520406791fe0b840e0810f00ce2442070c16d01c206f4140802d8fd6000401640e1a5120382143cc8f15150a06006835684ef)))) (q (q (q (ReplayFast.packedGroup 6 0x43447ca80cb0792130a009c001001a001412c8357031e11bc0c6801311e60056440895922161482009c46f01f20732008c0e9019d003e006800504b2063c1ab400791f223f460788f48003001412c8011038a001c6cd8015001e00040088007000a09645078a5f0032004c44f4015800e00440e2800504b20ca41a68189001e000403c8a0f14b6227c31a8f9105c629046e2822a800f003c0708005002209643078005002209640038193219d001e00780010022001414980ef141e18d40034011801e08fc678801080270c7c7a487c50eca353c6aa81308023003c00089f1141e189416c8c24801f245c00a8013000a096400881c5123a003c6cd8193255e0d32007c005001e00440098015123a04ac01780b911a5005648b802d002600440028259002a23fc426863b02ba35d2016c013000a00440f0801984b2073a00ac90d10b611ec00c4011922e004c008802d02c60044192811f0026001412c8d1f030a06bc2538119069a0be402b82c9033e11bc48e865b002a034438b40158592087c67140118022004e007800504b2274c00a81c503a6004a017c57b0069005600789d3002900661539192802b092c479400f922e00540028259001e006408f80d3046a00b60c480568033245c48c84151e6e1da4469845312390046469806d1239003e00a8005002200643ee800f19e1006600280150022006412c84c9005a07140d980390eea1dbc3688793001e11ec01787de801f0c9c08f82490366071404282c904b2003c19d85c1058d00be20a828b0b8a486c04e900d01224ae2016ccf100290066193811f010a3c443218c9304b2062496c830502323f740d784c104e2143409c857d00d61fda008c005002a0c9c12c80110326071c469884d015e42ec00c88f705da2dd200cc06f1231004648b8015064e333c002801100322462008c011005a11ba00cc327015e3c8c85d85c5005e3f741b38018805f0c9c05790bb0b8a048c01782670032244c2b2891106f64b52016d2bf004f03441494015922e005400988ff02ba009c75e8946804f001412c802717e60b8c426402784b2062408990cf02ba48ec5f984c920320b6447e88f50cb63f4a00ac917123223fc00280130652096400a84150992001412c847b0c6a13cc3b687651d8223cc00381b3038a1054264847b09e61dbc3c987750da21db46a787650c6a0a2c12b85c502860d641af82650bf20344078855b18223f5c034911f0c22007c1c08b5a802b0ca4174401391a604dc48b400788de13340d9825908de08bc311911f0ab600ec1494005802627040038015031a063c002802d13a6004c0859121001a44241878027129a3edc37c87cb1d8e270a016c013000e0054013818d031e253443789bf07e6314c4db4015804e004c10a40058026001c00a800511de26c400089d7031e063443d8955029e00b44ef863b176e171409a804f13a100b64aa86bb016602840f58b0e805733bc6b24005802626b400a8013000e00140c7818d11ce00b4015886e805b1aec4d680b310de42441718b0e800b004c0138005005900560098015138100ae84a803f12ae00ac14a403f820a3dcc08a829f0de50056003803f002a004c4d6818d009a0d24609404d929a0b8c7c3403f8026005409180070326009c002c0051379009e00988e6802b004c0038015031e063442e887910da3e3c62986f510e61d3420980a710ea10642c19073187d00560098007002a009c016c0130059009e0c4800510ed005600980071092239447688eb0312132436988ce8027005400982f51662001a009c015038a0be40038013004e0134017cb3911a5009e0038015069607140068cf1007e001c00a8347038a02bc351846119e2004c1a58b3904dd004e00a81c505f2009c02681c5001a0be40094027800e005417c800d038a0d2c1a3816d004e274c05786a5005e17142ed800104ce05644824027804e004c026c0010039009e67880af0d4618bc013803f800209cc5f9402f809a3002013ccf1005e245c4a2823d03d100560038027031a00fc00a897e807f001c013803f00a20054029818d00b60bd412e8bf280b725f40a0898080a706344e98e79236a017c25685c508c603f427e8401253a25f200ac01500a2053c02d810680a3001c013818f1146001c013818d031e00540d38007004e06340c78861000e009c0c788a5007e001c013818f002a274c73c91b500be12b42e2846301fa13f420088a1029e43ac783878e807f001c013801500ce0974029818d031e014401f90a900b64a82029c067069249fc028c18d031e0144046805b00a625a2046c18f023a0146028888c80cf063c0e881aa80a704040508eb30de61bd46a786cf0682028c7c9405185c2418201fc03f11920a24449403f82d6217c0d08894804f0054013800514ba00fc00a8027000a001c028825d0346014c192811f029a08dc124811f064a00140c484ed00ce016c17a927515ba2fac554846f00ee121c410827d06fa4acc5e5852317b6093c2cb8bee80a700fc00a8027000a001c0c4824680a300fc00a8027000a001c0c480510692014c08f806700b60bd456e8a5f14b6172461190a1182e0b443228bd3048233045ef4067800a062444f40539fea014c51488c71dae2a72029c05301be0bd424180951421014e4618287112101460028d9b02ad00fe0138079002a) (ReplayFast.packedGroup 6 0x243c48e82ad07361f6403b86b90efa3af417c891b015616dc8e74077923211ec000890f00ee476a00bc03709b2121c2448911109a38fc48b891d002e0bcc056c001121d02ae68487c91a66002c18991f5109a03ec48840a78096029c0318075038a0a0c89886191bc5029e14c807481470b9c16c89008137131c1264097801a0de204ac301121d01be000806e802b174400a40918646114c3b49055092a124c04d408f85de3902040d19300ef3454702405f8916419a020c25b040d00262de8008806f3fa4213804100be029c629809505e2028c1d9800d0b76096c03b8081011e00dc04b840701222b1a053cc8108be1dc2048c0a5006d0106020825b00bf1dc402f848501d5010604a842705e2017c05183b30b7601040bb84d5001a387427e8c5308ba02040488db922662c5a048c08f15c600dc2038096810302440058080814706347f44045877e135402240979262002c535409589aa109c27e848d1fd20236000819080bf1dc47f4848d011a0cdc0c88771012e02340058337091a109c26a8d890d760bc42f6800d012a028c5c283e7018e017c47f40a3801630bc48884071225025e0468771091a05f2046c0a30ee212342138e1d012e035c26a8d890d760bc400085bb011a029c5358a7503de02941b182b900620772053cda3146228bc3a980a5080e07bc1bb874906c60ee41f240a38ee2123404b80998002059204bc771091a213404b80990ee2123421384d51b121aec112891e81333c6c4694097800205b43b8848d03223fa204ac00b109a13546c480770016239c2dd842709aa362435d833705e20034045806115c6023c2038036812309a41b8408f95c22ba43398ae6811b13f40ad850280e7286c0128900809300340464045808a0e8c0394045808a0122046c13b0331018e2e1804a805300a4000853308761cf436480970016018c53c407992d602d446a407580020714037400f88f6003a037c1fb11e501b60ca8916806b0c5c0508035067d01ae000821080cb156c0324069895213f200fc01f16f1019e00f836080bf007c296405b803e15ba02bc01f2205014e00f8f7680a3007c723404d803e350a025c00105a900fe264847b03c900ee32181a503520cac08f82d2807300e400587d88073000440540358e4e1cbc6458d33249205d2018c4ad206d007e00f8001101d00be18c8ea2803f002c3ed401d8eea0b9417e8dea80371cac226401788fa017420891f50eda1d943a08d4f024e3e2a00ac40b08fa480c6bb401388160c6407f84930922325c22a8ede8023012c473400989b60b5c1b78540800f00042188489022e001c1be84eb09da191428a8d73001244c485140098862122408b837d213a36a2003c01b0a2a35cc00380010022004c13880090222065c17882608027004c08b843109121914276846d070a001c03a80111ae6145489881468023006c2448431022e278c32285190a2e004c00b812f05a613b425884b5039602cc008801f002a08b410e808e802b001c00d8001022e191400b82610b7210c424489e3002a04ba00bc0010c8a045c2448431059e425c66140078036191428a81171ae6072404282cf000e0d248988da8800f045c0038d730a2a19140e482cf002e44c402c4007803635cc28a8117010a19140e482cf002e00740fe825b061e122421889e3129e44c4003802d8016009451a40078bce10ac0038b4f005a2f1c611828d16a500b61978a3d0251007624491310dbd005e28481170b861914641855303920b3c04285190a2e14542898d73226209c414780170666086433280ac8037045c24484310036330c2a88ab515861934560401b8036045c32285151ae60b4416791311b520d1c84b801b0c8a045c16885151ae60b3c8988da9068e122426d8445001a10c44f1854f08da154c3058d6100b205ec9518ddd17a1006e3228515022e12246b984db0862170c223868b226212cc66182ce8027045c26d80128033009400e4015896636ea009c48901da31ea007c65b02d100061318000800b105407240018002001412c8013002a402c193800f227a03aa007c005002a00040e2900b001e004c0d98259006200b200ac001002600640098035000300044fa800504b2004c0178181000225fc0028259002600bc0078015001a00e41a7830f19d6006c2374039801e0004451402f801e00540098001000a09644fa802f001a0d5c0c6897e805f003439f834f061e3dcc3798d4f11460364234400f801e004a00ac0011235004e00082391235000600282590002004c00a8485005e43743b880319c3a06cc242843109ce077c6298cd51e6608a4132914b02423b52017c001002a43740028259001a0d3c009801b890a1dc4242850f09a6006c70e8431005e06dc0da8cb502f2046c2738c5320ce00e2017c00d006200ba01ccf0122960b14106403189a6121469e8f01040a083a00ac00504b20004009801503660034867834f031e00b61328275161a0b0c16082bf0062354a00ac0130002003400282591b360d5c0c7846f005a03e400a402d81ee2134479862b01ba2d52009c001002600b401ac00504b238740d9800d01ce4342017c0e70f3500b60008013003300140d98259219e063c14990751f92314c76a40138002001412c800d06ae06341a783350002004c057800d000a09641ab818f1c3a134c21884e7196a)) (q (ReplayFast.packedGroup 6 0x36e8688138818b17b4874810f0bce02cc0858b1480bb17b48b480b30216043c2f38b20808b34f4045402b8272008401580c118a6022c022831f181d011604580071f22002c70080de805704e4010800b09a204f40918105027e050409d808b00ba104c0b3802b1a4a1f143e38d4f0d9e35941a080c501e20584022402b80ba002c072806901b60d0401586dd06c6135420c83bf0d9e39ec1eb4141827a008469e8f91011504fe09e80210bda001c7dc8342827b04e41d980988277314c09c4071801602740528c6500e104e60168021026a34bc03a41378c4637dc06041358016033a099c4230115030648d800b018100a601480068263107404540298bb600a40cd412f891e190c08b84eb25164b2465f8177095a12e404b91d880571204015843e825b04cc70392848257123c04540d391a2002c06940e781ce002c49a4129884a022a093c37b01150496245808a8243102464f87691d3903ae075800b11b103b607786de808f011c52d40d584420352034c93b001603b2024c4e700d100060008048823b00040c3411b80020a72039c00100e5046600081f080f3000403c402d800200b208ac001024900860008020822700040e141118002085a087c001046100ce0008032821700041b6410780020c42080c001072103fe000864680b3000402c400d8002003207dc001152d03e600089f881ef00043f440f58002287a079c001100503c60008a6e81db000453b40eb8002260a074c001142d039e0008a7081cb000453f40e3800222b2070c001111d037e00088b281bb000450340d98002225a06bc001130d0356000898881a700044b540cf800225ca066c00112b5032e00088628193000419840c7800229ea061c001147503060008a38817f000451b40bd95a2082400840bb800224ac0128a8281730ec404540a980020a7448940978c86047c733408988064aaa03ecca1011501b6629808a80cf001c6c48051895a32fa022c419008a0142026c32b023e096c0d9820f0492019a003c001009a002c003808b1236022403e806c8113002c0448913080e39a426b88ff1b2e0b747f5884c8113000423f800b00fa01b435d8e69012e246447f859f082607e203ec00b082241f43ba87311c0a39a447f404d800e0132038c00100922482026c0011472243c01282ab00d9001e000808b000e01b4038807d112e00dc51b8f91140e0cac3218f43009901f601b8001091a062c51b807d230628c203ec00101c501c6000800700da022c038800b07de213402e82f300fa246420987ad08b211546c18e09059501f635d891301524a2a038c001000e01b4005808b11fe0c44871884d031612340388037123101c6005829b2306244a026c05d082615942fb87970f2232ec3a2876501ea204404484d3024d001e000808b004a11e42648007121e246427885650eda1dbc3b2879300e223fc94585c51c99001e000802509de022c487800723ea01343b58775065632fc67e86d1017212b432c80af00fa372c48a404d80160132003c007011602ec00584c9017a020447f811f243602740ec8085002102f6005832b009b020447f4007800219c404580bb170a002c264808111fe486c784809d009a076400380108177002c2e285db0992022c489840320fe1da43a480a51d2902e600092cb19f6213205bc3171f5900d617e8034803b00748f1408b811602da020c465096e2a9455d8041155902de0008a2e814f0c64774400f8c463af423d84c9001e0ce466c40a380020662008c001002102560008196810f16e4004407f8002289c4b78043143501d6000806c808332cc1fc4007800e0102031c007196d015e003805680a3001c56f404f800e30da025c00716250126005802514e100f6003813c805312f4784401998a6013c71c8c88801b2d9c4cb809480131a14003c001038a0be4014800d032e00f400c891700ea001c1738008800f001c004c029001a071417c8197007a02ea003c1c505f200a40068197007a006400390b91229001e02482d500c600a400681990072122426d800717e6089c00480510d0501260e282f9005200340cb803d003202fc05e8d1903da0be419e872f1a6634f48fa91ff126500f616a8029001a065c060800d122e00a40068197038a266c03191fd00ea028c05c82f9217207b2014c04b00922bbc0148acf007a02dc581403d8ce2033c0318ba900522b3c0618b7100922bbc01e8b6300fe2eac14287870dfa489c0ea82b7233901fe1228b6d18c22e9c0f385ef0b41012611980a68053000403f80490052021c03a407f80ea0a64014c233005201fc1138af280ff00a457b8075038a2bc4146827915d62bd406680f315dd00f6061803c80530004014807505320124043403d80c608ea014c0cb00fe0714064803d044e000400680cf00922fcc435813f018e112460680291679033e1138b828197030c5f28227000201d45b88049166a0a445f940c9844e0004061807517e603245b88049166a0a445f240c9844e07cc5e88243161209046008b830002003476240c780ea30f41488b4c8187088c0534095812a28e2060c00d005902fe016839a802b029400a40bd85f2071405dc019121d02e603a800d124624947a2890081570004487891d0c760ab41cd80ab122a11c403b8c4d205a1da43ba891b1a1e1cc434986590ece1df2055c4d90002) (ReplayFast.packedGroup 6 0xc010921f000900060008005024602b40068009011a010c06f400d81be02b400282f309ce0034027843109a612140078019023e190c033832b000e320c03582d119c2324c04280a906ea0e1c20680a50b961d3c5f9855b03ee04cc01680b8801f392400d400d815a00141798623001a02b400284830032041c081400d8c46001413d806f1b220344149800500ce01ac0aa81250c86047c0088f830ace115c50080a90262049c0244005800a01d4010800500ea00340998419053602a2006c00500ea007c2468cf8800b007c0028009001e014a002c00f0006003401c84ef004a02b401b80190026040423d8631014e3af417380c100de011402784c7000a00f40354013804a02b40078003002602a2007cdf709de000405680c1001e002404a8042801f000405684ef0182003c0278c4d0eda1d043b287690e92132401b8019001a00d409584110c4636b400880570152029404482130b8a01ac784804d015d00d6060800f009e13bc00080ad006e006400680c124ba1b7a007c4ef000202b401b8019001a10c42448045218e01bc0578375006a00240038f09015217142059209014a3cfa006c05500960034007804f0862122402c8df7000e0304054919308161dd43688ecc80b3000c007804f001a00940568101014e3af417380c11ae601ba007c00d004a02b462687691a1e0164001800f01824b0c02dc6590c29016662687750da2015402c80a908163b3202cc00d009613bc02bc0290045003602b84ef0012025423d805901a2016c02780ef1bee030400680431ece02b202dc1370f05016602584ef0012025402a8059009e31343ba86d119c6461c09540578012014e0488002809713bc0258018809f044448a404b806e00ea022c48901d900ee00080ac806f01d401b800b00760b7431a8045122a31343b687651b3e011a022c0630102030201dc075001602aa01bc00b00ed00ce20b808a805b0da4045402b890e022a00fc17d01b100660ed80dc8013086c067400383fe030a000c00b0002000c0674001803201d4048800b005a030401b800101a24afc18340018012007c0008117005600640018033012a051422f8f9c806700dc2658033011611e427a876f0f261db43b28769191600b4060800b077a02fc8dd840f0aca116490891c31ee500de01b80190002007c08b8003012a369a01bc02d0016003401b80f9009d00de00c8033011611e47b380d10002007c0018058806700240158001003e045c24786431cce00640018095154d00b66fb8008803f007c00c8074803f027c04c40198006002c06780191c4600aa00cc0370006002c04680d9017e0fcc03e4003800600640544007812e001a00cc001005a135420c80190076001c019848b18ca46e404b85df086a10cc00f4019805a00dc0358c53083200dc04580191c3500ce08f86430076001c245837b1f82457c04b87790a7210d40298f088057000c08d4023800e16cc09780a28007000c011802d0129008e69580030059002600580c2800700dc035829b00d90006001803700ea009400083e10016042c04a91888007000c0354001800601ac011808b006e00ac00480e7000201a402580ea801300240058033029e011408a80f500972eec023c087018101166828253002100ce0048d05002213a42478047038200cc0649007012a2da4551912c8067002468280110382002c05d863b063e46e403885c5021100ae01b80090046022c015819b1a0a12ac0088033005a011c00580d701ee1dcc02b80450eda030403787651a22372c17d4047801601cc069403380123414008819b078e12dc1fe809d0baa123c005816d029e094c0798115242203f4733863d00b63f82015c0370016039c00080e91afa03aa011c02308fe01d400580dd099600ac1c4803309ea1da46458e6102690116005807917aa0bec03180c08067002c00380ba8057008c016868f019200ac069831f012a2e7a015c075029e132c69a402380060082004c003023a00dc0168008804300dc03540098012000c043806a8013000c00580c10012284445080d5021a39847dc80a124221bcc02380c6801300dc046800b0012028401080e1035a01fa010c0090142053c060800b0c6a043418e8e6104a64844379801101c600cc3b28d550906371c62c8e29057a01bc02a825b0366156c0df80bc8013002c0698119019640bc825804501fd000e00485ed077a00ac09c80210016008c04680030182135c025808b0916337406490070189012e0058f91019639846fb804a8007002c7dc80cb1cc21bcc3b28ca10006022a011c009004200ac09c80db011617b41de8475099e18d40118f510022398437886f318e21d9402e80c10c46464421e864f01a2019202ec00b1bee0172011c5ed077a02d400580cd00be044c14380110046017626b805c80470304150802280bf0aac211805f001603fc07580b30216103458c40db8272123401080090056039407d80da81cb0a6c00485ed077a008401581390192039473086f30eca000c06f40e5a0ce03aa06fc2ab0181036e607829b082615942f683bd08ea18d406d811301d604dc20c8c3881b7104c267842d09ca053c08680a11cc249b41288ba30de21bcc0b0838a80971bcc37c87650f96458c69280de801304e401580db090a002c70e9067079a02cc0858b1f0096002459186730181))) (q (q (ReplayFast.packedGroup 4 0x3c1cb400d800a00ec177800700c2002c0008075001a01bc04d804f0db613142648d67072e0304007c01700d500360028007000201d436d800100ea132426380c10106013a003c00d00d6000401d8075000a048c00780070152102417980a3171d001e01d80130012002c0038101001a000401d803700460062003c0130012003c006806b0076000403a8005002a001c015804f05e6362a003c001007600dc00c8005000e487c0014015882a0102009c03b0002001403a847d03ad003e01d800100ea00142008e9d0ed2322c00780b70011003e20080150002001401d80370032048c007809d002500560008075000a3a743b48d0f001a01ac01d800b000607d42e4869500b601ea009c11f0656028c0c2400f801e00cc054400f800200ec01b8019023e01d400284011d3a1da43a4800d00d611f409183e10242172c00183e90c860cac22b812d014600440d78185192602c2006c129000201d4002800d0152003c00a8002801f003c71f80c0801f00140008075007600dc00c8123030600242dd800f006232fa007c00100ea0d8c0168eb1009d0036000803b006e006403a80050246003432180291ac600240c180c0801b049c01d800100ea001400181f521c2171400687c91a6631348f1804f018200b45b5400da3d6011a000c03b0002) (ReplayFast.packedGroup 3 0x374422a8ff30726034421d91a1009d002e0008075001601bc00291a7009e003c031800300760b94053400f800a00ec005806f000201d400e80c08017000401d800b000a01d41798bcf018213240078055004e186a007c005000201d423e8bcf018244543b48d0f0076048c0c18009001600dc00c804d005e000a006c47d222a1db46a7876505e6367c3118eb108b249dc328400b800a000403a803b000e0044007806b00160034001847d179e030488a87750e621ab2007c0611106103c2b4876d0e82353c1cc808e801700440378001000e0014030807500760bbc04d804f001a000c00586db007e18c426280c11c06)) (q (ReplayFast.packedGroup 1 0x3c06084c905e635c42b28183001a3fcc3188009009e024c0288002801f000403a8007001601ac441876d0e821d94207803b000a11f41798d710aca) (ReplayFast.packedGroup 0 0x28123000201d401d80370032001c005806b11061db43b287411a9e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26977 : (runProg 6 (evenMask 217) (s26977,get4 s26977 0) p26977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h24 h29 h60 h64 h72 h78 h86 h87 h92 h93 h102 h122 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s26977 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4472 u29 29) u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1031,Z5623,Z1031,Z1031⟩,⟨Z2049,(R (R (R Z7666 u24 24) u64 64) u128 128),Z2049,Z2049⟩,Z2872⟩,⟨⟨Z218,(R (R Z4980 u29 29) u93 93),Z218,Z218⟩,⟨Z1315,Z5779,Z1315,Z1315⟩,(R u43 Z2251 43),Z3204⟩,⟨⟨(R u43 Z519 43),(R Z5128 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1538,(R Z7063 u16 16),Z1538,Z1538⟩,(R Z2484 u128 128),Z3496⟩,⟨⟨Z773,(R (R Z5267 u29 29) u93 93),Z773,Z773⟩,⟨(R u107 Z1827 107),(R (R (R Z7341 u16 16) u24 24) u122 122),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2677,Z3795⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4536 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1125 86),Z5678,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2083,(R (R (R Z7762 u64 64) u92 92) u128 128),Z2083,Z2083⟩,(R u60 Z2957 60)⟩,⟨⟨(R u23 (R u8 Z308 8) 23),(R (R Z5008 u29 29) u93 93),(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨Z1339,(R (R Z6254 u16 16) u92 92),Z1339,Z1339⟩,(R u45 Z2310 45),(R Z3258 u128 128)⟩,⟨⟨(R u107 Z558 107),(R Z5150 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1591,(R (R Z7171 u64 64) u128 128),Z1591,Z1591⟩,(R u113 Z2519 113),Z3581⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5309,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1873,(R (R (R Z7382 u16 16) u64 64) u128 128),Z1873,Z1873⟩,(R Z2756 u22 22),Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4703,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1159 23),(R (R Z5720 u29 29) u93 93),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2178,(R (R (R Z7842 u64 64) u122 122) u128 128),Z2178,Z2178⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z5045,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1398,(R (R Z6688 u64 64) u128 128),Z1398,Z1398⟩,(R u109 Z2327 109),Z3351⟩,⟨⟨(R Z612 u92 92),(R Z5185 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z7248 u92 92),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,(R Z2574 u122 122),Z3654⟩,⟨⟨(R u23 Z941 23),(R (R Z5371 u29 29) u93 93),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z7460 u64 64) u128 128),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,(R u102 (R u86 Z2779 86) 102),Z3881⟩⟩,⟨⟨⟨Z161,(R (R Z4926 u29 29) u93 93),Z161,Z161⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5748 u29 29) u93 93),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,(R u107 Z2229 107),(R u45 Z3117 45)⟩,⟨⟨Z478,(R Z5071 u78 78),Z478,Z478⟩,⟨(R u60 Z1422 60),(R (R Z6855 u64 64) u128 128),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u45 (R u43 Z2393 43) 45),Z3439⟩,⟨⟨Z688,Z5241,Z688,Z688⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7305 u16 16) u122 122),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2640,Z3718⟩,⟨⟨Z999,(R (R Z5587 u29 29) u93 93),Z999,Z999⟩,⟨Z1996,Z7597,Z1996,Z1996⟩,Z2834,(R (R Z4209 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4513 u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1038,(R (R Z5654 u29 29) u93 93),Z1038,Z1038⟩,⟨Z2057,(R (R (R Z7684 u24 24) u64 64) u128 128),Z2057,Z2057⟩,(R Z2887 u128 128)⟩,⟨⟨(R u65 Z232 65),Z4989,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1319,Z5788,Z1319,Z1319⟩,(R u107 Z2272 107),(R Z3208 u128 128)⟩,⟨⟨(R u43 Z528 43),(R Z5133 u78 78),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u86 Z1560 86),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u86 Z1560 86),(R u86 Z1560 86)⟩,(R u113 Z2506 113),Z3517⟩,⟨⟨Z809,Z5273,Z809,Z809⟩,⟨Z1837,(R (R Z7351 u16 16) u122 122),Z1837,Z1837⟩,(R u49 Z2682 49),Z3816⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4545 u29 29) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1133 86),Z5701,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2092,Z7773,Z2092,Z2092⟩,(R u60 Z2962 60)⟩,⟨⟨Z341,Z5014,Z341,Z341⟩,⟨(R (R Z1356 u92 92) u122 122),(R (R Z6454 u24 24) u92 92),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,(R u109 Z2314 109),Z3263⟩,⟨⟨Z579,(R Z5155 u78 78),Z579,Z579⟩,⟨Z1608,(R Z7179 u16 16),Z1608,Z1608⟩,(R u49 Z2525 49),Z3615⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5347,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1882,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1882,Z1882⟩,Z2762,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4905 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1163 23),(R (R Z5732 u29 29) u93 93),(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R Z2205 u122 122),(R u60 Z3054 60)⟩,⟨⟨(R u1 Z420 1),Z5052,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1407 u92 92),(R (R Z6747 u64 64) u128 128),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u45 Z2332 45),Z3380⟩,⟨⟨(R Z616 u92 92),(R Z5192 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1659,(R Z7263 u122 122),Z1659,Z1659⟩,(R u49 Z2591 49),Z3680⟩,⟨⟨Z971,Z5377,Z971,Z971⟩,⟨(R u102 Z1970 102),(R (R (R Z7488 u64 64) u122 122) u128 128),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u23 Z2796 23),Z3885⟩⟩,⟨⟨⟨Z177,Z4936,Z177,Z177⟩,⟨Z1283,Z5757,Z1283,Z1283⟩,(R u107 Z2239 107),(R u109 Z3139 109)⟩,⟨⟨Z489,(R Z5079 u78 78),Z489,Z489⟩,⟨Z1427,(R (R (R Z6883 u64 64) u122 122) u128 128),Z1427,Z1427⟩,(R u109 (R u107 Z2419 107) 109),Z3455⟩,⟨⟨(R Z695 u16 16),(R (R Z5247 u29 29) u93 93),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u102 Z1768 102),(R Z7312 u16 16),(R u102 Z1768 102),(R u102 Z1768 102)⟩,Z2647,Z3758⟩,⟨⟨Z1009,(R (R Z5598 u29 29) u93 93),Z1009,Z1009⟩,⟨Z2021,(R (R Z7643 u24 24) u92 92),Z2021,Z2021⟩,(R Z2838 u87 87),Z4214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4518 u29 29) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,(R (R Z5659 u29 29) u93 93),Z1042,Z1042⟩,⟨(R u8 Z2067 8),(R Z7703 u122 122),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R Z2891 u128 128)⟩,⟨⟨Z247,Z4997,Z247,Z247⟩,⟨Z1323,Z5816,Z1323,Z1323⟩,(R u45 Z2299 45),(R Z3232 u64 64)⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5139 u29 29) u78 78) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u23 Z1577 23),Z7137,(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u113 Z2510 113),Z3559⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z5283,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1853,(R (R Z7357 u16 16) u92 92),Z1853,Z1853⟩,(R u113 Z2714 113),Z3828⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4549 u29 29) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1137 86),(R (R Z5710 u29 29) u93 93),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7790 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5019,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1362,(R Z6546 u92 92),Z1362,Z1362⟩,(R u109 Z2319 109),Z3323⟩,⟨⟨Z589,(R Z5163 u78 78),Z589,Z589⟩,⟨(R Z1621 u93 93),(R (R Z7201 u64 64) u128 128),(R Z1621 u93 93),(R Z1621 u93 93)⟩,(R u49 Z2529 49),Z3619⟩,⟨⟨(R Z908 u22 22),Z5361,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1886,(R Z7423 u24 24),Z1886,Z1886⟩,Z2771,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4912 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1167 23),(R (R Z5737 u29 29) u93 93),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u43 Z2214 43),(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z459,(R Z5061 u78 78),Z459,Z459⟩,⟨(R Z1411 u92 92),(R Z6781 u24 24),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u45 Z2339 45),Z3399⟩,⟨⟨(R u45 Z627 45),Z5203,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z7285 u122 122),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,(R u113 Z2605 113),Z3688⟩,⟨⟨(R Z985 u87 87),Z5401,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u102 Z1985 102),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u102 Z1985 102),(R u102 Z1985 102)⟩,(R u23 Z2807 23),(R (R Z4079 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4942,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1305 u93 93),Z5769,(R Z1305 u93 93),(R Z1305 u93 93)⟩,(R u43 Z2243 43),Z3158⟩,⟨⟨Z505,(R Z5087 u78 78),Z505,Z505⟩,⟨(R u60 Z1431 60),(R (R Z6945 u64 64) u128 128),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R Z2456 u64 64),Z3462⟩,⟨⟨(R Z747 u16 16),Z5256,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u102 Z1775 102),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u102 Z1775 102),(R u102 Z1775 102)⟩,Z2661,Z3762⟩,⟨⟨Z1016,(R (R Z5603 u29 29) u93 93),Z1016,Z1016⟩,⟨Z2032,(R (R (R Z7650 u24 24) u92 92) u122 122),Z2032,Z2032⟩,Z2852,(R (R Z4425 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4530 u29 29) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5666,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u102 Z2077 102),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u102 Z2077 102),(R u102 Z2077 102)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R Z5003 u29 29) u93 93),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1327,Z5858,Z1327,Z1327⟩,(R u45 Z2306 45),Z3237⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5144 u29 29) u78 78) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u23 Z1581 23),(R Z7161 u122 122),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u113 Z2514 113),Z3570⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z5297,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1862,(R Z7362 u16 16),Z1862,Z1862⟩,(R u113 Z2725 113),Z3832⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4603,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1143 86),(R (R Z5715 u29 29) u93 93),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z2155,(R Z7806 u122 122),Z2155,Z2155⟩,(R u43 Z3016 43)⟩,⟨⟨(R u8 Z357 8),Z5028,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1383,(R (R Z6600 u64 64) u128 128),Z1383,Z1383⟩,(R u109 Z2323 109),Z3328⟩,⟨⟨Z593,(R Z5176 u78 78),Z593,Z593⟩,⟨Z1626,(R (R Z7228 u24 24) u92 92),Z1626,Z1626⟩,(R u113 Z2551 113),Z3637⟩,⟨⟨(R u86 Z926 86),(R (R Z5366 u29 29) u93 93),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1890,(R (R (R Z7433 u24 24) u64 64) u128 128),Z1890,Z1890⟩,(R u86 Z2775 86),Z3876⟩⟩,⟨⟨⟨(R u8 Z148 8),(R Z4919 u78 78),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u86 Z1238 86),(R (R Z5742 u29 29) u93 93),(R u86 Z1238 86),(R u86 Z1238 86)⟩,(R u43 Z2224 43),Z3105⟩,⟨⟨Z471,(R Z5066 u78 78),Z471,Z471⟩,⟨(R u60 Z1417 60),(R Z6821 u24 24),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 (R u102 Z2360 102) 109),Z3433⟩,⟨⟨(R u109 Z659 109),(R (R Z5236 u29 29) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7297 u16 16) u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2617 113),Z3712⟩,⟨⟨Z992,Z5411,Z992,Z992⟩,⟨(R u102 Z1992 102),(R (R Z7545 u64 64) u128 128),(R u102 Z1992 102),(R u102 Z1992 102)⟩,Z2819,(R (R (R Z4146 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4948,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1309,Z5774,Z1309,Z1309⟩,(R u43 Z2247 43),(R Z3181 u64 64)⟩,⟨⟨(R Z510 u78 78),(R Z5123 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1519,(R (R Z7008 u64 64) u128 128),Z1519,Z1519⟩,(R (R Z2460 u16 16) u64 64),Z3467⟩,⟨⟨Z756,(R (R Z5262 u29 29) u93 93),Z756,Z756⟩,⟨(R u43 Z1804 43),(R (R Z7335 u16 16) u24 24),(R u43 Z1804 43),(R u43 Z1804 43)⟩,Z2670,Z3769⟩,⟨⟨Z1022,Z5611,Z1022,Z1022⟩,⟨Z2044,(R Z7655 u24 24),Z2044,Z2044⟩,(R (R Z2866 u24 24) u64 64),Z4449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4474,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1034,Z5633,Z1034,Z1034⟩,⟨Z2054,(R Z7673 u24 24),Z2054,Z2054⟩,Z2873⟩,⟨⟨(R u65 Z221 65),Z4981,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1316,Z5782,Z1316,Z1316⟩,(R u60 (R u43 Z2252 43) 60),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u43 Z521 43),(R Z5129 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1541 u22 22) u29 29),(R (R (R Z7067 u16 16) u64 64) u128 128),(R (R Z1541 u22 22) u29 29),(R (R Z1541 u22 22) u29 29)⟩,(R Z2485 u128 128),Z3498⟩,⟨⟨Z774,Z5270,Z774,Z774⟩,⟨(R u107 Z1828 107),(R (R (R (R Z7342 u16 16) u24 24) u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2679 u124 124),Z3800⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4537 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1126 86),Z5679,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u102 Z2086 102),(R (R (R Z7767 u64 64) u92 92) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,(R u60 Z2958 60)⟩,⟨⟨(R u8 Z309 8),(R (R Z5010 u29 29) u93 93),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1341,(R Z6262 u16 16),Z1341,Z1341⟩,(R u45 Z2311 45),(R Z3260 u128 128)⟩,⟨⟨Z565,(R Z5151 u78 78),Z565,Z565⟩,⟨(R u23 Z1592 23),(R (R (R Z7172 u64 64) u122 122) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2521 113),Z3598⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5312,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1875,(R (R Z7386 u16 16) u122 122),Z1875,Z1875⟩,(R (R Z2757 u22 22) u38 38),Z3858⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4720,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u23 Z1160 23),(R (R Z5721 u29 29) u93 93),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R Z2202 u122 122),(R (R (R Z7852 u64 64) u122 122) u128 128),(R Z2202 u122 122),(R Z2202 u122 122)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z5047,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1399,(R (R (R Z6712 u64 64) u122 122) u128 128),Z1399,Z1399⟩,(R u109 Z2328 109),Z3363⟩,⟨⟨Z613,(R Z5186 u78 78),Z613,Z613⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R Z7253 u92 92),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,Z2575,Z3656⟩,⟨⟨(R u23 Z954 23),(R (R Z5372 u29 29) u93 93),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z7478 u64 64) u128 128),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,(R u102 (R u86 Z2780 86) 102),Z3882⟩⟩,⟨⟨⟨Z165,Z4927,Z165,Z165⟩,⟨Z1254,(R (R Z5749 u29 29) u93 93),Z1254,Z1254⟩,(R u107 Z2230 107),(R u45 Z3119 45)⟩,⟨⟨Z480,(R Z5072 u78 78),Z480,Z480⟩,⟨(R u60 Z1423 60),(R (R Z6873 u64 64) u128 128),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u45 (R u43 Z2394 43) 45),Z3451⟩,⟨⟨(R Z692 u16 16),Z5243,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1731,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1731,Z1731⟩,(R u60 Z2643 60),Z3719⟩,⟨⟨Z1003,Z5592,Z1003,Z1003⟩,⟨Z2017,(R (R Z7604 u64 64) u128 128),Z2017,Z2017⟩,(R Z2835 u87 87),(R (R Z4210 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4514 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1039 u92 92),(R (R Z5656 u29 29) u93 93),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u8 Z2058 8),(R (R (R Z7686 u24 24) u64 64) u128 128),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u65 Z233 65),Z4990,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1320,Z5800,Z1320,Z1320⟩,(R u107 Z2273 107),(R Z3209 u122 122)⟩,⟨⟨(R u43 Z530 43),(R Z5136 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u86 Z1563 86),(R Z7131 u92 92),(R u86 Z1563 86),(R u86 Z1563 86)⟩,(R u113 Z2507 113),Z3536⟩,⟨⟨Z810,Z5275,Z810,Z810⟩,⟨Z1841,(R (R Z7353 u16 16) u92 92),Z1841,Z1841⟩,(R u49 Z2688 49),Z3817⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4546 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1134 86),Z5703,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R Z2100 u72 72),(R (R Z7775 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2965⟩,⟨⟨Z344,Z5015,Z344,Z344⟩,⟨(R (R Z1359 u92 92) u122 122),(R (R Z6456 u24 24) u92 92),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,(R u109 Z2315 109),Z3317⟩,⟨⟨(R Z586 u16 16),(R Z5156 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1617,(R (R Z7186 u16 16) u122 122),Z1617,Z1617⟩,(R u49 Z2526 49),Z3616⟩,⟨⟨Z883,Z5351,Z883,Z883⟩,⟨Z1883,(R (R (R Z7396 u16 16) u64 64) u128 128),Z1883,Z1883⟩,(R u86 Z2764 86),Z3862⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4909 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1164 23),(R (R Z5733 u29 29) u93 93),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R Z2206 u122 122),(R u60 Z3061 60)⟩,⟨⟨(R u65 Z437 65),Z5053,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1408 u92 92),(R (R Z6767 u16 16) u24 24),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u45 Z2333 45),Z3392⟩,⟨⟨(R Z617 u92 92),Z5195,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1665,(R (R Z7264 u64 64) u128 128),Z1665,Z1665⟩,(R u113 Z2602 113),Z3683⟩,⟨⟨Z982,Z5378,Z982,Z982⟩,⟨(R u102 Z1980 102),(R (R Z7502 u24 24) u92 92),(R u102 Z1980 102),(R u102 Z1980 102)⟩,(R u23 Z2797 23),Z3886⟩⟩,⟨⟨⟨Z181,Z4939,Z181,Z181⟩,⟨Z1284,Z5759,Z1284,Z1284⟩,(R u107 Z2240 107),(R u109 Z3143 109)⟩,⟨⟨Z499,(R Z5083 u78 78),Z499,Z499⟩,⟨(R u60 Z1428 60),(R (R Z6916 u64 64) u128 128),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u109 (R u107 Z2420 107) 109),Z3456⟩,⟨⟨(R Z697 u16 16),Z5248,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u102 Z1769 102),(R Z7315 u16 16),(R u102 Z1769 102),(R u102 Z1769 102)⟩,(R u60 Z2648 60),Z3759⟩,⟨⟨(R Z1010 u24 24),(R (R Z5599 u29 29) u93 93),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z2022,(R (R Z7644 u24 24) u92 92),Z2022,Z2022⟩,(R Z2839 u87 87),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4520 u29 29) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1058 23),(R (R Z5661 u29 29) u93 93),(R u23 Z1058 23),(R u23 Z1058 23)⟩,⟨(R u8 Z2068 8),(R (R (R Z7732 u64 64) u122 122) u128 128),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R Z2892 u128 128)⟩,⟨⟨(R u8 Z249 8),Z5000,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1324,Z5839,Z1324,Z1324⟩,(R u45 Z2300 45),(R Z3234 u64 64)⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5141 u29 29) u78 78) u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1578,(R (R Z7144 u64 64) u128 128),Z1578,Z1578⟩,(R u113 Z2511 113),Z3560⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z5284,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1858,(R (R Z7359 u16 16) u92 92),Z1858,Z1858⟩,(R u113 Z2718 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4550 u29 29) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1138 86),(R (R Z5711 u29 29) u93 93),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7793 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z5020,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1365,(R Z6550 u92 92),Z1365,Z1365⟩,(R u109 Z2320 109),Z3324⟩,⟨⟨(R Z590 u16 16),(R Z5164 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z7217 u92 92),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,(R u49 Z2530 49),Z3620⟩,⟨⟨(R u86 Z920 86),Z5362,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1887,(R (R Z7424 u24 24) u92 92),Z1887,Z1887⟩,(R u102 Z2772 102),Z3873⟩⟩,⟨⟨⟨Z139,(R Z4914 u78 78),Z139,Z139⟩,⟨(R u23 Z1168 23),(R (R Z5738 u29 29) u93 93),(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u43 Z2221 43),(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z460,(R (R (R Z5062 u29 29) u78 78) u93 93),Z460,Z460⟩,⟨Z1412,(R Z6794 u24 24),Z1412,Z1412⟩,(R u109 Z2356 109),Z3412⟩,⟨⟨(R u45 Z631 45),Z5204,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1675 u128 128),(R (R Z7291 u64 64) u128 128),(R Z1675 u128 128),(R Z1675 u128 128)⟩,(R u113 Z2613 113),Z3707⟩,⟨⟨(R Z988 u87 87),Z5404,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u102 Z1988 102),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u102 Z1988 102),(R u102 Z1988 102)⟩,Z2815,(R (R Z4080 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4943,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1306 u93 93),Z5770,(R Z1306 u93 93),(R Z1306 u93 93)⟩,(R u43 Z2244 43),Z3176⟩,⟨⟨(R Z506 u78 78),(R (R (R Z5116 u29 29) u78 78) u93 93),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 Z1432 60),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R Z2457 u16 16),Z3463⟩,⟨⟨(R Z748 u16 16),(R (R Z5258 u29 29) u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1781,(R (R Z7332 u16 16) u24 24),Z1781,Z1781⟩,Z2664,Z3763⟩,⟨⟨Z1018,(R (R Z5604 u29 29) u93 93),Z1018,Z1018⟩,⟨Z2035,(R (R (R (R Z7651 u24 24) u64 64) u92 92) u128 128),Z2035,Z2035⟩,(R (R Z2862 u24 24) u64 64),(R (R Z4426 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4531 u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1122 86),Z5667,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u102 Z2078 102),(R Z7756 u92 92),(R u102 Z2078 102),(R u102 Z2078 102)⟩,(R Z2942 u122 122)⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z5005 u29 29) u93 93),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1330,Z5859,Z1330,Z1330⟩,(R u45 Z2307 45),Z3248⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5146 u29 29) u78 78) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1582,(R (R Z7162 u64 64) u128 128),Z1582,Z1582⟩,(R u113 Z2515 113),Z3572⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5302,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1863,(R (R Z7368 u16 16) u122 122),Z1863,Z1863⟩,(R u113 Z2726 113),Z3835⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4655,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1144 86),(R (R Z5716 u29 29) u93 93),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z2175,(R (R Z7831 u64 64) u128 128),Z2175,Z2175⟩,(R u43 Z3018 43)⟩,⟨⟨(R u8 Z360 8),Z5038,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1384,Z6606,Z1384,Z1384⟩,(R u109 Z2324 109),Z3335⟩,⟨⟨Z602,(R Z5177 u78 78),Z602,Z602⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z7229 u24 24),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,(R u113 Z2552 113),Z3639⟩,⟨⟨(R u86 Z927 86),(R (R Z5367 u29 29) u93 93),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u45 Z1904 45),(R (R Z7443 u64 64) u128 128),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u102 (R u86 Z2776 86) 102),Z3877⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4920 u78 78),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u86 Z1240 86),(R (R Z5743 u29 29) u93 93),(R u86 Z1240 86),(R u86 Z1240 86)⟩,(R u43 Z2225 43),(R u45 Z3108 45)⟩,⟨⟨Z472,(R Z5067 u78 78),Z472,Z472⟩,⟨Z1419,(R Z6824 u24 24),Z1419,Z1419⟩,(R u109 Z2361 109),Z3434⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z5237,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7298 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2628,Z3713⟩,⟨⟨Z993,Z5413,Z993,Z993⟩,⟨(R u102 Z1993 102),(R (R Z7568 u24 24) u92 92),(R u102 Z1993 102),(R u102 Z1993 102)⟩,Z2821,(R (R (R Z4148 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨Z194,Z4950,Z194,Z194⟩,⟨Z1310,Z5775,Z1310,Z1310⟩,(R u60 (R u43 Z2248 43) 60),(R Z3182 u64 64)⟩,⟨⟨(R Z511 u78 78),(R Z5125 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1531,(R (R Z7052 u64 64) u128 128),Z1531,Z1531⟩,Z2479,Z3488⟩,⟨⟨Z758,(R (R Z5263 u29 29) u93 93),Z758,Z758⟩,⟨(R u107 Z1815 107),(R (R Z7337 u16 16) u24 24),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2673,Z3771⟩,⟨⟨Z1025,Z5612,Z1025,Z1025⟩,⟨Z2046,(R (R Z7658 u24 24) u122 122),Z2046,Z2046⟩,Z2867,Z4451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4505,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1036 u92 92),Z5652,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2055,(R (R Z7680 u24 24) u122 122),Z2055,Z2055⟩,Z2876⟩,⟨⟨(R u65 Z226 65),Z4982,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1317,Z5784,Z1317,Z1317⟩,(R u107 Z2269 107),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u43 Z522 43),(R Z5131 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u86 Z1556 86),(R (R Z7108 u24 24) u92 92),(R u86 Z1556 86),(R u86 Z1556 86)⟩,(R Z2486 u128 128),Z3510⟩,⟨⟨Z775,Z5271,Z775,Z775⟩,⟨(R u107 Z1830 107),(R (R Z7343 u16 16) u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R Z2680 u124 124),Z3810⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4538 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1127 86),Z5691,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u102 Z2087 102),(R (R (R (R Z7768 u64 64) u92 92) u122 122) u128 128),(R u102 Z2087 102),(R u102 Z2087 102)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R (R Z5011 u29 29) u93 93),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨(R Z1354 u92 92),(R Z6270 u16 16),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u45 Z2312 45),(R Z3261 u128 128)⟩,⟨⟨Z568,(R Z5152 u78 78),Z568,Z568⟩,⟨Z1604,(R Z7173 u16 16),Z1604,Z1604⟩,(R u49 Z2523 49),Z3613⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5341 u29 29) u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1879,(R Z7389 u16 16),Z1879,Z1879⟩,(R (R Z2759 u22 22) u38 38),Z3859⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4729,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1161 23),(R (R Z5723 u29 29) u93 93),(R u23 Z1161 23),(R u23 Z1161 23)⟩,Z2203,(R u107 Z3045 107)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z5049,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1403,(R Z6736 u24 24),Z1403,Z1403⟩,Z2329,Z3375⟩,⟨⟨(R Z614 u92 92),(R Z5188 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1653,(R (R Z7255 u92 92) u122 122),Z1653,Z1653⟩,(R u49 Z2576 49),Z3658⟩,⟨⟨Z960,Z5373,Z960,Z960⟩,⟨(R u109 Z1930 109),(R (R Z7482 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2787,Z3883⟩⟩,⟨⟨⟨Z175,Z4932,Z175,Z175⟩,⟨(R Z1275 u29 29),(R (R Z5752 u29 29) u93 93),(R Z1275 u29 29),(R Z1275 u29 29)⟩,(R u107 Z2232 107),(R u109 Z3134 109)⟩,⟨⟨Z483,(R Z5076 u78 78),Z483,Z483⟩,⟨Z1425,(R (R Z6877 u64 64) u128 128),Z1425,Z1425⟩,(R u45 (R u43 Z2395 43) 45),Z3452⟩,⟨⟨(R Z693 u16 16),Z5245,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1754 u38 38),(R (R Z7308 u16 16) u24 24),(R Z1754 u38 38),(R Z1754 u38 38)⟩,(R u60 Z2645 60),Z3733⟩,⟨⟨Z1004,Z5593,Z1004,Z1004⟩,⟨Z2018,(R (R (R Z7632 u64 64) u122 122) u128 128),Z2018,Z2018⟩,(R Z2836 u87 87),(R (R Z4211 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4515 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1040 u92 92),(R (R Z5657 u29 29) u93 93),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u8 Z2059 8),(R (R (R (R Z7687 u24 24) u64 64) u122 122) u128 128),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2889⟩,⟨⟨(R u65 Z237 65),(R (R Z4991 u29 29) u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1321,Z5812,Z1321,Z1321⟩,(R u107 Z2275 107),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u43 Z531 43),(R Z5137 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z7135 u92 92) u122 122),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,(R u113 Z2508 113),Z3540⟩,⟨⟨Z813,Z5276,Z813,Z813⟩,⟨Z1849,(R (R Z7354 u16 16) u92 92),Z1849,Z1849⟩,(R u49 Z2693 49),Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4547 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1135 86),Z5707,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7781 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2971⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z5016,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1360,(R Z6470 u24 24),Z1360,Z1360⟩,(R u109 Z2316 109),Z3321⟩,⟨⟨(R Z587 u16 16),(R Z5158 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R (R Z7187 u16 16) u64 64) u128 128),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,(R u49 Z2527 49),Z3617⟩,⟨⟨(R Z905 u22 22),(R (R Z5352 u29 29) u93 93),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1884,(R (R (R (R Z7397 u16 16) u64 64) u122 122) u128 128),Z1884,Z1884⟩,(R u86 Z2769 86),Z3863⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4910 u29 29) u78 78) u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1165 23),(R (R Z5734 u29 29) u93 93),(R u23 Z1165 23),(R u23 Z1165 23)⟩,(R u43 Z2212 43),(R u60 Z3067 60)⟩,⟨⟨(R u65 Z440 65),Z5056,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1409 u92 92),(R (R Z6769 u16 16) u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u45 Z2335 45),Z3394⟩,⟨⟨Z618,(R (R Z5197 u29 29) u93 93),Z618,Z618⟩,⟨(R Z1672 u92 92),(R (R Z7277 u64 64) u128 128),(R Z1672 u92 92),(R Z1672 u92 92)⟩,(R u113 Z2603 113),Z3684⟩,⟨⟨(R Z983 u87 87),Z5380,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u102 Z1981 102),(R Z7503 u24 24),(R u102 Z1981 102),(R u102 Z1981 102)⟩,Z2804,(R (R Z4077 u29 29) u93 93)⟩⟩,⟨⟨⟨Z182,Z4940,Z182,Z182⟩,⟨Z1296,Z5760,Z1296,Z1296⟩,(R u107 Z2241 107),(R u109 Z3145 109)⟩,⟨⟨Z500,(R Z5084 u78 78),Z500,Z500⟩,⟨(R u60 Z1429 60),(R (R Z6922 u16 16) u92 92),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 (R u107 Z2421 107) 109),Z3458⟩,⟨⟨Z724,Z5252,Z724,Z724⟩,⟨Z1771,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1771,Z1771⟩,Z2651,Z3760⟩,⟨⟨(R Z1014 u24 24),(R (R Z5601 u29 29) u93 93),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2028,(R (R Z7647 u24 24) u92 92),Z2028,Z2028⟩,Z2840,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4528 u29 29) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1067 u22 22) u29 29),(R (R Z5662 u29 29) u93 93),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨(R u8 Z2069 8),(R (R (R Z7740 u64 64) u92 92) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u8 Z258 8),Z5001,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1325,Z5842,Z1325,Z1325⟩,(R u45 Z2301 45),(R Z3235 u64 64)⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5142 u29 29) u78 78) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1579,Z7149,Z1579,Z1579⟩,(R u113 Z2512 113),Z3561⟩,⟨⟨(R Z826 u78 78),Z5292,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1859,(R (R (R Z7360 u16 16) u92 92) u122 122),Z1859,Z1859⟩,(R u113 Z2719 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4551 u29 29) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1141 86),(R (R Z5712 u29 29) u93 93),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7795 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z5022,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1381,(R (R (R Z6568 u64 64) u92 92) u128 128),Z1381,Z1381⟩,(R u109 Z2321 109),Z3325⟩,⟨⟨(R Z591 u16 16),(R Z5173 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z7226 u64 64) u128 128),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,(R u49 Z2532 49),Z3632⟩,⟨⟨(R u86 Z921 86),(R (R Z5363 u29 29) u93 93),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1888,(R Z7426 u24 24),Z1888,Z1888⟩,(R u86 Z2773 86),Z3874⟩⟩,⟨⟨⟨Z141,(R Z4916 u78 78),Z141,Z141⟩,⟨(R (R u23 Z1170 23) u24 24),(R (R Z5739 u29 29) u93 93),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,(R u43 Z2222 43),(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z466,(R Z5063 u78 78),Z466,Z466⟩,⟨Z1414,(R (R Z6819 u24 24) u92 92),Z1414,Z1414⟩,(R u109 (R u102 Z2357 102) 109),Z3417⟩,⟨⟨(R u45 Z633 45),Z5206,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R (R Z7292 u64 64) u122 122) u128 128),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,(R u113 Z2614 113),Z3708⟩,⟨⟨Z989,Z5408,Z989,Z989⟩,⟨(R u102 Z1990 102),Z7531,(R u102 Z1990 102),(R u102 Z1990 102)⟩,Z2816,Z4114⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4945,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1307,Z5772,Z1307,Z1307⟩,(R u60 (R u43 Z2245 43) 60),(R Z3179 u64 64)⟩,⟨⟨(R Z507 u78 78),(R Z5118 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u60 Z1433 60),(R (R Z6991 u64 64) u128 128),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R (R Z2458 u16 16) u64 64),Z3464⟩,⟨⟨(R Z749 u16 16),(R (R Z5259 u29 29) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1784,(R (R (R Z7333 u16 16) u24 24) u92 92),Z1784,Z1784⟩,Z2666,Z3764⟩,⟨⟨Z1019,(R (R Z5606 u29 29) u93 93),Z1019,Z1019⟩,⟨Z2041,(R Z7652 u24 24),Z2041,Z2041⟩,(R (R Z2864 u24 24) u64 64),(R (R Z4427 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4532 u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1123 86),Z5670,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2080,(R (R (R Z7758 u64 64) u92 92) u128 128),Z2080,Z2080⟩,(R u60 Z2947 60)⟩,⟨⟨Z300,(R (R Z5006 u29 29) u93 93),Z300,Z300⟩,⟨Z1333,Z5865,Z1333,Z1333⟩,(R u45 Z2308 45),Z3250⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5147 u29 29) u78 78) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u23 Z1589 23),(R (R Z7166 u64 64) u128 128),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2516 113),Z3575⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5306,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1867,(R (R (R Z7369 u16 16) u64 64) u128 128),Z1867,Z1867⟩,Z2731,Z3837⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4666,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1146 86),(R (R Z5718 u29 29) u93 93),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2176,(R (R (R Z7832 u64 64) u122 122) u128 128),Z2176,Z2176⟩,(R u107 Z3037 107)⟩,⟨⟨(R u8 Z366 8),Z5041,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1385,(R (R Z6626 u64 64) u128 128),Z1385,Z1385⟩,(R u109 Z2325 109),Z3337⟩,⟨⟨Z606,(R Z5179 u78 78),Z606,Z606⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R Z7237 u24 24) u64 64) u128 128),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2554 113),Z3641⟩,⟨⟨Z933,(R (R Z5368 u29 29) u93 93),Z933,Z933⟩,⟨(R u45 Z1905 45),(R Z7450 u92 92),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u102 Z2777 102),Z3878⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4921,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u86 Z1242 86),(R (R Z5745 u29 29) u93 93),(R u86 Z1242 86),(R u86 Z1242 86)⟩,(R u107 Z2226 107),(R u45 Z3111 45)⟩,⟨⟨Z475,(R Z5068 u78 78),Z475,Z475⟩,⟨(R u60 Z1420 60),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 (R u102 Z2363 102) 109),Z3436⟩,⟨⟨Z677,Z5238,Z677,Z677⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7300 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u60 Z2633 60),Z3715⟩,⟨⟨Z997,Z5414,Z997,Z997⟩,⟨(R u102 Z1994 102),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u102 Z1994 102),(R u102 Z1994 102)⟩,Z2827,(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4951,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1311,Z5777,Z1311,Z1311⟩,(R u43 Z2249 43),(R Z3184 u64 64)⟩,⟨⟨Z512,(R Z5126 u78 78),Z512,Z512⟩,⟨Z1532,(R (R Z7056 u16 16) u24 24),Z1532,Z1532⟩,(R Z2482 u128 128),Z3491⟩,⟨⟨Z764,(R (R Z5264 u29 29) u93 93),Z764,Z764⟩,⟨(R u107 Z1818 107),(R (R Z7338 u16 16) u24 24),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2675 u124 124),Z3773⟩,⟨⟨Z1027,Z5615,Z1027,Z1027⟩,⟨Z2047,(R (R (R Z7659 u24 24) u64 64) u128 128),Z2047,Z2047⟩,Z2869,(R (R Z4469 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4510,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1037 u92 92),(R (R Z5653 u29 29) u93 93),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u8 Z2056 8),(R (R (R Z7681 u24 24) u64 64) u128 128),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2885⟩,⟨⟨(R u65 Z231 65),Z4987,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1318,Z5785,Z1318,Z1318⟩,(R u107 Z2270 107),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u43 Z525 43),(R Z5132 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1558,(R Z7109 u24 24),Z1558,Z1558⟩,(R u49 Z2505 49),Z3512⟩,⟨⟨Z776,Z5272,Z776,Z776⟩,⟨Z1833,(R Z7344 u16 16),Z1833,Z1833⟩,Z2681,Z3813⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4540 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1132 86),Z5700,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u102 Z2089 102),Z7771,(R u102 Z2089 102),(R u102 Z2089 102)⟩,(R u60 Z2960 60)⟩,⟨⟨(R u23 Z320 23),Z5012,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R Z1355 u92 92) u122 122),(R (R (R Z6290 u16 16) u64 64) u128 128),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,(R u109 Z2313 109),(R Z3262 u128 128)⟩,⟨⟨Z573,(R Z5153 u78 78),Z573,Z573⟩,⟨Z1605,(R (R Z7178 u16 16) u92 92),Z1605,Z1605⟩,(R u49 Z2524 49),Z3614⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5342,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1880,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1880,Z1880⟩,(R (R Z2760 u22 22) u38 38),Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4904 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1162 23),(R (R Z5724 u29 29) u93 93),(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R Z2204 u122 122),(R Z3047 u124 124)⟩,⟨⟨(R u1 Z414 1),Z5050,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,Z6742,Z1404,Z1404⟩,(R u45 Z2330 45),Z3378⟩,⟨⟨(R Z615 u92 92),(R Z5189 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1654,(R (R (R Z7256 u64 64) u92 92) u128 128),Z1654,Z1654⟩,(R u49 Z2579 49),Z3660⟩,⟨⟨Z970,Z5376,Z970,Z970⟩,⟨(R u109 Z1931 109),(R (R Z7487 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2795,Z3884⟩⟩,⟨⟨⟨Z176,Z4933,Z176,Z176⟩,⟨(R Z1279 u29 29),Z5756,(R Z1279 u29 29),(R Z1279 u29 29)⟩,(R u107 Z2238 107),(R u109 Z3137 109)⟩,⟨⟨Z488,(R (R (R Z5077 u29 29) u78 78) u93 93),Z488,Z488⟩,⟨(R u60 Z1426 60),(R (R Z6880 u64 64) u128 128),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 (R u107 Z2409 107) 109),Z3454⟩,⟨⟨(R Z694 u16 16),Z5246,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1756 u38 38),(R (R Z7310 u16 16) u92 92),(R Z1756 u38 38),(R Z1756 u38 38)⟩,(R u60 Z2646 60),Z3756⟩,⟨⟨Z1005,Z5596,Z1005,Z1005⟩,⟨Z2020,(R (R Z7633 u24 24) u92 92),Z2020,Z2020⟩,(R Z2837 u87 87),(R (R Z4212 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4516 u29 29) u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1041 u92 92),(R (R Z5658 u29 29) u93 93),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2066,(R (R (R Z7696 u64 64) u92 92) u128 128),Z2066,Z2066⟩,(R Z2890 u128 128)⟩,⟨⟨Z244,Z4992,Z244,Z244⟩,⟨Z1322,Z5813,Z1322,Z1322⟩,(R u107 Z2277 107),Z3211⟩,⟨⟨(R u43 Z532 43),(R (R (R Z5138 u29 29) u78 78) u93 93),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1572,(R (R (R Z7136 u64 64) u92 92) u128 128),Z1572,Z1572⟩,(R u113 Z2509 113),Z3553⟩,⟨⟨Z822,Z5279,Z822,Z822⟩,⟨Z1850,(R (R Z7356 u16 16) u92 92),Z1850,Z1850⟩,(R u113 Z2708 113),Z3826⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4548 u29 29) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1136 86),(R (R Z5708 u29 29) u93 93),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7786 u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2999⟩,⟨⟨(R Z348 u72 72),Z5017,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1361,(R (R Z6486 u24 24) u122 122),Z1361,Z1361⟩,(R u109 Z2317 109),Z3322⟩,⟨⟨(R Z588 u16 16),(R Z5161 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z7190 u24 24),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,(R u49 Z2528 49),Z3618⟩,⟨⟨(R Z906 u22 22),Z5358,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1885,(R Z7399 u24 24),Z1885,Z1885⟩,(R u102 (R u86 Z2770 86) 102),Z3864⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4911 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1166 23),(R (R Z5736 u29 29) u93 93),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u43 Z2213 43),(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z455,(R Z5057 u78 78),Z455,Z455⟩,⟨(R Z1410 u92 92),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u45 Z2336 45),Z3395⟩,⟨⟨(R u45 Z622 45),Z5202,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z7282 u64 64) u128 128),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,(R u113 Z2604 113),Z3686⟩,⟨⟨(R Z984 u87 87),Z5389,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u102 Z1982 102),(R Z7507 u24 24),(R u102 Z1982 102),(R u102 Z1982 102)⟩,(R u23 Z2805 23),(R (R Z4078 u29 29) u93 93)⟩⟩,⟨⟨⟨Z187,(R (R Z4941 u29 29) u93 93),Z187,Z187⟩,⟨(R Z1301 u93 93),Z5768,(R Z1301 u93 93),(R Z1301 u93 93)⟩,Z2242,(R Z3153 u93 93)⟩,⟨⟨Z501,(R Z5086 u78 78),Z501,Z501⟩,⟨Z1430,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1430,Z1430⟩,Z2435,Z3460⟩,⟨⟨(R Z746 u16 16),Z5253,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u102 Z1774 102),(R (R Z7320 u16 16) u24 24),(R u102 Z1774 102),(R u102 Z1774 102)⟩,Z2660,Z3761⟩,⟨⟨(R Z1015 u24 24),(R (R Z5602 u29 29) u93 93),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z2029,(R (R Z7649 u24 24) u92 92),Z2029,Z2029⟩,Z2841,(R (R Z4272 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4529 u29 29) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1078 86),Z5665,(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨(R u102 Z2076 102),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z2916⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5002 u29 29) u93 93),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1326,Z5848,Z1326,Z1326⟩,(R u45 Z2305 45),(R Z3236 u64 64)⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5143 u29 29) u78 78) u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u23 Z1580 23),Z7160,(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2513 113),Z3569⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z5296,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1861,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z1861,Z1861⟩,(R u113 Z2720 113),Z3831⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4552 u29 29) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1142 86),(R (R Z5713 u29 29) u93 93),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7796 u64 64) u122 122) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u8 Z354 8),Z5025,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1382,(R (R Z6598 u64 64) u128 128),Z1382,Z1382⟩,(R u109 Z2322 109),Z3327⟩,⟨⟨Z592,(R Z5174 u78 78),Z592,Z592⟩,⟨Z1625,(R Z7227 u24 24),Z1625,Z1625⟩,(R u113 Z2549 113),Z3635⟩,⟨⟨(R u86 Z922 86),(R (R Z5364 u29 29) u93 93),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1889,(R Z7429 u24 24),Z1889,Z1889⟩,(R u102 Z2774 102),Z3875⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4917 u78 78),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R (R u23 Z1173 23) u24 24),(R (R Z5741 u29 29) u93 93),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,(R u43 Z2223 43),(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z470,(R Z5064 u78 78),Z470,Z470⟩,⟨Z1416,(R Z6820 u24 24),Z1416,Z1416⟩,(R u109 Z2358 109),Z3432⟩,⟨⟨(R u109 Z657 109),Z5207,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z7293 u16 16),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,(R u113 Z2616 113),Z3710⟩,⟨⟨Z991,Z5410,Z991,Z991⟩,⟨(R u102 Z1991 102),(R (R Z7538 u64 64) u128 128),(R u102 Z1991 102),(R u102 Z1991 102)⟩,Z2818,Z4116⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4947,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1308,Z5773,Z1308,Z1308⟩,(R u43 Z2246 43),(R Z3180 u64 64)⟩,⟨⟨(R Z508 u78 78),(R Z5122 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1434,(R (R (R Z7000 u64 64) u92 92) u128 128),Z1434,Z1434⟩,(R (R Z2459 u16 16) u64 64),Z3465⟩,⟨⟨Z752,(R (R Z5261 u29 29) u93 93),Z752,Z752⟩,⟨(R u43 Z1789 43),(R (R Z7334 u16 16) u24 24),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2667,Z3765⟩,⟨⟨Z1021,(R (R Z5607 u29 29) u93 93),Z1021,Z1021⟩,⟨Z2043,(R Z7653 u24 24),Z2043,Z2043⟩,(R (R Z2865 u24 24) u64 64),(R (R Z4428 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4534 u29 29) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1124 86),Z5671,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2081,(R (R Z7761 u92 92) u122 122),Z2081,Z2081⟩,Z2952⟩,⟨⟨(R u23 (R u8 Z303 8) 23),(R (R Z5007 u29 29) u93 93),(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨Z1338,(R Z6122 u24 24),Z1338,Z1338⟩,(R u45 Z2309 45),Z3252⟩,⟨⟨(R u107 Z557 107),(R Z5148 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u23 Z1590 23),(R (R Z7169 u64 64) u128 128),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u113 Z2518 113),Z3578⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5308,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1869,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1869,Z1869⟩,Z2734,Z3849⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4701,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1147 86),(R (R Z5719 u29 29) u93 93),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2177,(R (R Z7836 u64 64) u128 128),Z2177,Z2177⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z5043,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1397,(R (R Z6628 u64 64) u128 128),Z1397,Z1397⟩,(R u109 Z2326 109),Z3339⟩,⟨⟨Z609,(R Z5183 u78 78),Z609,Z609⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z7239,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,(R u113 Z2558 113),Z3653⟩,⟨⟨Z936,(R (R Z5369 u29 29) u93 93),Z936,Z936⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u86 Z2778 86),Z3880⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4925,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1245,(R (R Z5746 u29 29) u93 93),Z1245,Z1245⟩,(R u107 Z2228 107),(R u45 Z3113 45)⟩,⟨⟨Z477,(R Z5069 u78 78),Z477,Z477⟩,⟨Z1421,Z6850,Z1421,Z1421⟩,(R u45 (R u43 Z2383 43) 45),Z3437⟩,⟨⟨Z679,Z5240,Z679,Z679⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7302 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u60 Z2639 60),Z3716⟩,⟨⟨Z998,Z5417,Z998,Z998⟩,⟨(R u102 Z1995 102),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u102 Z1995 102),(R u102 Z1995 102)⟩,Z2830,(R Z4176 u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4979,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1314,Z5778,Z1314,Z1314⟩,(R u60 (R u43 Z2250 43) 60),Z3193⟩,⟨⟨(R u43 Z516 43),(R (R (R Z5127 u29 29) u78 78) u93 93),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1535,(R (R Z7058 u16 16) u92 92),Z1535,Z1535⟩,Z2483,Z3495⟩,⟨⟨Z772,(R (R Z5266 u29 29) u93 93),Z772,Z772⟩,⟨(R u107 Z1819 107),(R (R Z7340 u16 16) u24 24),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2676 u124 124),Z3774⟩,⟨⟨Z1028,Z5616,Z1028,Z1028⟩,⟨Z2048,(R Z7663 u24 24),Z2048,Z2048⟩,Z2870,(R (R Z4470 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26977 ok26977)
