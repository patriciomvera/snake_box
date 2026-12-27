import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s35500 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228003) (lf 103365905023024) (lf 57349)) (node (lf 2080612379) (lf 6346391609265000529936) (lf 2080612379) (lf 2080612379)) (node (lf 105015844192414) (lf 122608164077576) (lf 105015844192414) (lf 105015844192414)) (node (lf 942183) (lf 936836692819181580) (lf 942183) (lf 942183))) (node (node (lf 9740205138888510980100) (lf 107212048171024) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691307015) (lf 819738699360550936) (lf 3691307015) (lf 3691307015)) (node (lf 972891882211819716) (lf 122607358967856) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1941613) (lf 1062952875682791438) (lf 1941613) (lf 1941613))) (node (node (lf 5301739535) (lf 810734798842003486) (lf 5301739535) (lf 5301739535)) (node (lf 8707709974640019669132) (lf 918844280247222300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 116011094638640) (lf 1712209) (lf 1712209)) (node (lf 16846315707) (lf 93469226237994) (lf 16846315707) (lf 16846315707))) (node (node (lf 1220629) (lf 100066497658934) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 819754094670823476) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827015) (lf 846754804398145544) (lf 1827015) (lf 1827015)) (node (lf 3244337) (lf 7674638258362913259556) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3482023) (lf 8781532982476628590642) (lf 1335435)) (node (lf 1279072873654468620) (lf 819734301314039824) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1663171) (lf 116011228561420) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 792710503989641228) (lf 1990819) (lf 1990819))) (node (node (lf 110511187435657) (lf 89620398735384) (lf 110511187435657) (lf 110511187435657)) (node (lf 1400875) (lf 918817893310365720) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 130856044986478) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 909391) (lf 87970863185940) (lf 909391) (lf 909391))) (node (node (lf 1187857) (lf 954849988058570782) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 7379508364282998194206) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448465) (lf 116011630624824) (lf 14027448465) (lf 14027448465)) (node (lf 3293443) (lf 1062946279820984368) (lf 3293443) (lf 3293443))) (node (node (lf 99516071190661) (lf 109962102112320) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642841239) (lf 7822257256844736544822) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368537) (lf 1098966279136378888) (lf 14564368537) (lf 14564368537)) (node (lf 3522875) (lf 1071960076413943844) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 130849266532408) (lf 9463472261)) (node (lf 8191210140627843104918) (lf 711652306021744664) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412634141899923931268) (lf 116008006647822) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 8781587004781436207116) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476885643) (lf 98960543219740) (lf 11476885643) (lf 11476885643)) (node (lf 26941055131661) (lf 94562295316508) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 116009483436068) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846332147) (lf 936830091722686484) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520417992845) (lf 837768497676632116) (lf 88520417992845) (lf 88520417992845)) (node (lf 102816485367955) (lf 837756398552432670) (lf 102816485367955) (lf 102816485367955)) (node (lf 102762974726248130400632900) (lf 129757338894444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3178773) (lf 134151156957240) (lf 3178773) (lf 3178773))) (node (node (lf 3691175943) (lf 954873083104755784) (lf 3691175943) (lf 3691175943)) (node (lf 32439015923739) (lf 927843783054721082) (lf 32439015923739) (lf 32439015923739)) (node (lf 2056415) (lf 104466222219272) (lf 2056415) (lf 2056415)) (node (lf 3408201) (lf 801734195918815274) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2617368583) (lf 819744752043212816) (lf 1099009158747635816) (lf 2617368583)) (node (lf 1400995) (lf 7822131139562495524888) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 950352989795991572) (lf 40136939708425) (lf 40136939708425)) (node (lf 197919140249672) (lf 855774098683625486) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 112709673787531) (lf 109955995164700) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915460059277) (lf 900819985864507420) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898132620) (lf 116009885696042) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443547829) (lf 90170691747876) (lf 16443547829) (lf 16443547829))) (node (node (lf 114910844690577) (lf 878304194132918326) (lf 114910844690577) (lf 114910844690577)) (node (lf 29140480991253) (lf 7379517379178834346028) (lf 29140480991253) (lf 29140480991253)) (node (lf 729111) (lf 1071979320014913604) (lf 729111) (lf 729111)) (node (lf 3408159) (lf 134151156957288) (lf 3408159) (lf 3408159))) (node (node (lf 10330573028832560988168) (lf 6641512492847125954576) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015911211163) (lf 113256140750912) (lf 105015911211163) (lf 105015911211163)) (node (lf 761933) (lf 6493893502061884063756) (lf 761933) (lf 761933)) (node (lf 3359063) (lf 1098981674580869162) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155655) (lf 3178857) (lf 936853187909517360) (lf 155655)) (node (lf 2080595987) (lf 711647910256951312) (lf 2080595987) (lf 2080595987)) (node (lf 12819284126) (lf 1004417075240370184) (lf 12819284126) (lf 12819284126)) (node (lf 1892581) (lf 6272631652368769122316) (lf 1892581) (lf 1892581))) (node (node (lf 84122371432583) (lf 107212584484888) (lf 84122371432583) (lf 84122371432583)) (node (lf 15503646887) (lf 837753097870065688) (lf 15503646887) (lf 15503646887)) (node (lf 972891882211819656) (lf 14161510560) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15906726093) (lf 882783599270068238) (lf 15906726093) (lf 15906726093))) (node (node (lf 113809185431691) (lf 819741998096760862) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449485355) (lf 927853678659469340) (lf 7449485355) (lf 7449485355)) (node (lf 53331750412361) (lf 1004410480854859824) (lf 53331750412361) (lf 53331750412361)) (node (lf 25502318684) (lf 936842191719497770) (lf 25502318684) (lf 25502318684))) (node (node (lf 29139004497941) (lf 102265520652346) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098977826827436180) (lf 918833285130879028) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1630359) (lf 738678308946083848) (lf 1630359) (lf 1630359)) (node (lf 3227955) (lf 801730897383931940) (lf 3227955) (lf 3227955)))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 1071954575231877170) (lf 7158066364012550996100)) (node (lf 1288046537603203086) (lf 7822239221555506102288) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 97926681079912863791333380) (lf 122604942589964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 801717706465624076) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 927848735823216664) (lf 1138699) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 774706000279355420) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 42336231399437) (lf 1004393987374891044) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958125) (lf 738671706507608084) (lf 1958125) (lf 1958125))) (node (node (lf 26939175854089) (lf 810742501865848876) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879686289) (lf 6863008537417445982238) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 130856044576824) (lf 14027399313) (lf 14027399313)) (node (lf 3178761) (lf 103366039699506) (lf 3178761) (lf 3178761))) (node (node (lf 810731505810817156) (lf 113254932676643) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107989974220161190) (lf 927841584031465526) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761931) (lf 7674593206973476683784) (lf 761931) (lf 761931)) (node (lf 3440961) (lf 1071946878650482724) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 129755124301932) (lf 10000375941)) (node (lf 88521357598865) (lf 837753097467166744) (lf 88521357598865) (lf 88521357598865)) (node (lf 5302198343) (lf 122608298344462) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 765699907113009166) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143932939) (lf 100060054863900) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926403964941) (lf 954857684640038940) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323589) (lf 950352991003951142) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846315699) (lf 1098981673104474132) (lf 16846315699) (lf 16846315699))) (node (node (lf 97316511015049) (lf 107214463828020) (lf 97316511015049) (lf 97316511015049)) (node (lf 133603213631667) (lf 954849988058808350) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704738771093) (lf 122608701390916) (lf 134704738771093) (lf 134704738771093)) (node (lf 3326229) (lf 12617777256) (lf 3326229) (lf 3326229))) (node (node (lf 12282175639) (lf 954875282128011340) (lf 12282175639) (lf 12282175639)) (node (lf 1414162721943142426) (lf 7822338323837052616762) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1728667) (lf 1062952875280138248) (lf 1728667) (lf 1728667)) (node (lf 3260747) (lf 103365501976618) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355786375) (lf 837748700024881168) (lf 13355786375) (lf 13355786375)) (node (lf 10773348927599370608674) (lf 7379472332187444281368) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 44535120437257) (lf 116011228626964) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 846767998940528654) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552868493) (lf 113254932701212) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 100062001020956) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920481182758551622) (lf 122608298573866) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 974963) (lf 792724804620124198) (lf 974963) (lf 974963))) (node (node (lf 7674638256168252850316) (lf 107214598045750) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 64325255864357) (lf 918828887084367916) (lf 64325255864357) (lf 64325255864357)) (node (lf 974919) (lf 129757338239080) (lf 974919) (lf 974919)) (node (lf 3522847) (lf 6567806592340562624548) (lf 3522847) (lf 3522847))) (node (node (lf 88520954929289) (lf 7822104113566684741648) (lf 88520954929289) (lf 88520954929289)) (node (lf 7010609527555859234970) (lf 954875277631717452) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832795852) (lf 8781289767206029213708) (lf 14832795852) (lf 14832795852)) (node (lf 3391835) (lf 7231925414389403238448) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1098976173398360114) (lf 1204357)) (node (lf 10671579283) (lf 774698305040252944) (lf 10671579283) (lf 10671579283)) (node (lf 175926222979120) (lf 122606285062156) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925351) (lf 846766899294666764) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370119) (lf 774708756306296856) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879637129) (lf 900803493190172696) (lf 11879637129) (lf 11879637129)) (node (lf 7181295691) (lf 122608701145156) (lf 7181295691) (lf 7181295691)) (node (lf 15906676909) (lf 747685509006147604) (lf 15906676909) (lf 15906676909))) (node (node (lf 113810124955787) (lf 878304192522305566) (lf 113810124955787) (lf 113810124955787)) (node (lf 2886000655) (lf 113256140750876) (lf 2886000655) (lf 2886000655)) (node (lf 44535388905489) (lf 122607492333618) (lf 44535388905489) (lf 44535388905489)) (node (lf 3129454) (lf 1098971778305130538) (lf 3129454) (lf 3129454))) (node (node (lf 46731190509573) (lf 918841538850160698) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339772796967) (lf 900818887963639860) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288981) (lf 801728703729385480) (lf 6510288981) (lf 6510288981)) (node (lf 3359031) (lf 9002812838871671652388) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 114361826410552) (lf 2483101701)) (node (lf 88521357615255) (lf 900799095143661584) (lf 88521357615255) (lf 88521357615255)) (node (lf 125907840344261) (lf 122606285078542) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 1098955282677432332) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885804043) (lf 83569326710808) (lf 2885804043) (lf 2885804043)) (node (lf 129205167022219) (lf 86865713807388) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928820162573) (lf 950357388916310052) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040730801) (lf 846770198366470164) (lf 16040730801) (lf 16040730801))) (node (node (lf 44531361882121) (lf 94562496806956) (lf 44531361882121) (lf 44531361882121)) (node (lf 63225878470707) (lf 7600878300367170224158) (lf 63225878470707) (lf 63225878470707)) (node (lf 1745107) (lf 107764756668484) (lf 1745107) (lf 1745107)) (node (lf 3195149) (lf 1062947379332612146) (lf 3195149) (lf 3195149))) (node (node (lf 954862087049461892) (lf 116559171977280) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 900819987475267638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558296054108602394) (lf 792708304966385672) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3547567) (lf 8707655927592038826022) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 116561319460899) (lf 1071964476071067716) (lf 13221666949)) (node (lf 88521290481808) (lf 927825091356753944) (lf 88521290481808) (lf 88521290481808)) (node (lf 13893181639) (lf 1062965520066510862) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 882793497424855054) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143932933) (lf 102259078152220) (lf 42333143932933) (lf 42333143932933)) (node (lf 59926403915789) (lf 98960341893148) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 122608164323366) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852679221) (lf 765702107344224292) (lf 7852679221) (lf 7852679221))) (node (node (lf 88520417976457) (lf 954862082686615587) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929061901273753084066) (lf 7822338308443889827870) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9003002018649834406084) (lf 129756533604460) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3522841) (lf 12751994984) (lf 3522841) (lf 3522841))) (node (node (lf 12282224791) (lf 113262784675918) (lf 12282224791) (lf 12282224791)) (node (lf 138001528627387) (lf 918844280247222336) (lf 138001528627387) (lf 138001528627387)) (node (lf 9224371956932425629850) (lf 7674728314962298044424) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3359055) (lf 1062942977796014122) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208417415) (lf 107212047908880) (lf 11208417415) (lf 11208417415)) (node (lf 12148121765) (lf 6862999526919656341528) (lf 12148121765) (lf 12148121765)) (node (lf 99135164195684672269221896) (lf 90170691575844) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726091) (lf 7674638246268285353998) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046280383705464964) (lf 116553870237724) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 927843783054671900) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920480632667160590) (lf 1004417077522071594) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2023667) (lf 882796797167697958) (lf 2023667) (lf 2023667))) (node (node (lf 3422724115) (lf 918834390481076278) (lf 3422724115) (lf 3422724115)) (node (lf 103915996995733) (lf 7527172396562072010796) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777875) (lf 1099009165123027054) (lf 1777875) (lf 1777875)) (node (lf 3260709) (lf 7674611236765148987428) (lf 3260709) (lf 3260709))) (node (node (lf 119307817394313) (lf 810727101253779472) (lf 119307817394313) (lf 119307817394313)) (node (lf 9224218816401005428890) (lf 1004379691844468744) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401323098192) (lf 747685508469276684) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408225) (lf 882802288551723056) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1071960077353467954) (lf 1204359)) (node (lf 12550627467) (lf 810727102059282448) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 1004396184787566604) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 6567806579146423091212) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499205) (lf 837753097467224088) (lf 110510650499205) (lf 110510650499205)) (node (lf 96768164659336) (lf 83569326686232) (lf 96768164659336) (lf 96768164659336)) (node (lf 13758980235) (lf 14161281128) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 87970862792724) (lf 1957999) (lf 1957999))) (node (node (lf 927820697673220230) (lf 107212987432990) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1450033) (lf 7822194193255813709854) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 950373882530496562) (lf 14027448525) (lf 14027448525)) (node (lf 3187075) (lf 104465417109552) (lf 3187075) (lf 3187075))) (node (node (lf 83418980840616371454885892) (lf 954865381221621818) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11437512781245968695318) (lf 7822347327737772490804) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 6510288921) (lf 936836692550746120) (lf 6510288921) (lf 6510288921)) (node (lf 3277113) (lf 882808892064038948) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 107759119401016) (lf 4630618117)) (node (lf 105014166282391) (lf 79171280175120) (lf 105014166282391) (lf 105014166282391)) (node (lf 125908377247941) (lf 1004393985898496014) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 103363489103884) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 107212987154460) (lf 13624254603) (lf 13624254603)) (node (lf 8633913990596238000266) (lf 954849988058529820) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939107644646129676) (lf 122608164306980) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1712305) (lf 846774596413046804) (lf 1712305) (lf 1712305))) (node (node (lf 10035389073414974177288) (lf 819754091852234787) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 92487031319405306755432466) (lf 7379535385880762466334) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1744981) (lf 116012436914256) (lf 1744981) (lf 1744981)) (node (lf 3375377) (lf 107762877497400) (lf 3375377) (lf 3375377))) (node (node (lf 2080579607) (lf 6442999872) (lf 2080579607) (lf 2080579607)) (node (lf 35737953542169) (lf 927841585239539766) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056413) (lf 7674647250169005228040) (lf 2056413) (lf 2056413)) (node (lf 3260741) (lf 8781713119864653971494) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1006706695) (lf 107212047613968) (lf 129754989428840) (lf 1006706695)) (node (lf 352291) (lf 6715326495137909162008) (lf 352291) (lf 352291)) (node (lf 13893165191) (lf 116009215361044) (lf 13893165191) (lf 13893165191)) (node (lf 197919140266084) (lf 1071944681774759950) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 81000834017453136398098442) (lf 4496818204) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130304007577771) (lf 954862082686615580) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960629901) (lf 1098994318696153126) (lf 130306960629901) (lf 130306960629901)) (node (lf 13724904574675183108148) (lf 103365100175396) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 114909770817677) (lf 98962489499700) (lf 114909770817677) (lf 114909770817677)) (node (lf 1482805) (lf 7527082324569524437036) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 134154580115572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3473693) (lf 114359947558992) (lf 3473693) (lf 3473693))) (node (node (lf 31337759285257) (lf 116561319559252) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399583387) (lf 927853678659469376) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321693) (lf 9002947931467330224136) (lf 6510321693) (lf 6510321693)) (node (lf 3391829) (lf 936852087995236394) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40133852209159) (lf 954842291477438480) (lf 40133852209159) (lf 40133852209159)) (node (lf 15369412773) (lf 7600869289869380583448) (lf 15369412773) (lf 15369412773)) (node (lf 110514274869385) (lf 122606687879206) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 936826793187803150) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 6442999836) (lf 1171471) (lf 1171471)) (node (lf 6936768500368374268044) (lf 112155286831132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8191291231262545068174) (lf 1062972119015325738) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577781943) (lf 1071947981517602854) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 954863187500105782) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 819754092523339828) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777815) (lf 846753704886501384) (lf 1777815) (lf 1777815)) (node (lf 3162411) (lf 6567833613938326896676) (lf 3162411) (lf 3162411))) (node (node (lf 972861642219094152) (lf 900799095143366672) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685099188) (lf 1004396184519131144) (lf 12685099188) (lf 12685099188)) (node (lf 843877) (lf 87970325921804) (lf 843877) (lf 843877)) (node (lf 3514795) (lf 1098975073886732336) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3260771) (lf 1062952877964492848) (lf 90117)) (node (lf 1946378259) (lf 6641539514444890226704) (lf 1946378259) (lf 1946378259)) (node (lf 12819316918) (lf 122608298295304) (lf 12819316918) (lf 12819316918)) (node (lf 942187) (lf 87970326315020) (lf 942187) (lf 942187))) (node (node (lf 9740205143286557491204) (lf 83565232750616) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6912663591) (lf 7379517368183718068248) (lf 6912663591) (lf 6912663591)) (node (lf 7969930299079227113608) (lf 122607493185586) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742797) (lf 1071960074937548814) (lf 7315742797) (lf 7315742797))) (node (node (lf 43432789794823) (lf 878300893987373086) (lf 43432789794823) (lf 43432789794823)) (node (lf 8707709976289488437388) (lf 927851479636181020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523156041) (lf 122608164405296) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846250171) (lf 103365502828586) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944596496403) (lf 100062001127478) (lf 15944596496403) (lf 15944596496403)) (node (lf 846776247694688404) (lf 837768491032854580) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2023647) (lf 7674485120582419595272) (lf 2023647) (lf 2023647)) (node (lf 3309873) (lf 792723701350400036) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3178869) (lf 936846586007912498) (lf 1597579)) (node (lf 10478164980977407000588) (lf 7379517363785671557136) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 122608298328076) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 846773496364531724) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490069641) (lf 83567380529176) (lf 13490069641) (lf 13490069641)) (node (lf 3959791659) (lf 7822347312344609701912) (lf 3959791659) (lf 3959791659)) (node (lf 1679437) (lf 130856850292846) (lf 1679437) (lf 1679437)) (node (lf 16040943823) (lf 1062937482922655764) (lf 16040943823) (lf 16040943823))) (node (node (lf 9346855575561) (lf 954849988058832926) (lf 9346855575561) (lf 9346855575561)) (node (lf 1369129474381414416) (lf 7527082316872943042590) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14027432137) (lf 116012436029496) (lf 14027432137) (lf 14027432137)) (node (lf 3318163) (lf 1071953479075741744) (lf 3318163) (lf 3318163))) (node (node (lf 117108257235077) (lf 109964249595968) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642742935) (lf 837769592691966006) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777865) (lf 846766899026231304) (lf 1777865) (lf 1777865)) (node (lf 3350935) (lf 1098981674178215972) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 107764891746372) (lf 10000343173)) (node (lf 8191210140627843104910) (lf 774702701744455704) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670170696942895236) (lf 116011094360078) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 846758103335731214) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624500363) (lf 107214463729692) (lf 13624500363) (lf 13624500363)) (node (lf 59926672416811) (lf 900814488306286620) (lf 59926672416811) (lf 59926672416811)) (node (lf 112713566560397) (lf 1062965521542905892) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662515) (lf 1098959680723943444) (lf 16443662515) (lf 16443662515))) (node (node (lf 97316511015053) (lf 878304193998700596) (lf 97316511015053) (lf 97316511015053)) (node (lf 133603213615283) (lf 900806791725056030) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762089264516544363790356) (lf 130856045215854) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3195157) (lf 12752224416) (lf 3195157) (lf 3195157))) (node (node (lf 10268893331) (lf 954873085252239432) (lf 10268893331) (lf 10268893331)) (node (lf 172627285393450) (lf 954865381221597242) (lf 172627285393450) (lf 172627285393450)) (node (lf 1826971) (lf 882808890184990728) (lf 1826971) (lf 1826971)) (node (lf 3424585) (lf 7231925411090868355114) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9597689991) (lf 819734301515366416) (lf 9597689991) (lf 9597689991)) (node (lf 1466531) (lf 711652310450946072) (lf 1466531) (lf 1466531)) (node (lf 57729259986953) (lf 950357387842568212) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 7231862345302922264590) (lf 1925227) (lf 1925227))) (node (node (lf 112711552835723) (lf 109964249595932) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812884139) (lf 918834384642424860) (lf 130304812884139) (lf 130304812884139)) (node (lf 8707854107422429315212) (lf 116011094589482) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443416757) (lf 1062939682751217700) (lf 16443416757) (lf 16443416757))) (node (node (lf 6493974569610265067656) (lf 100059853537315) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 64324987412517) (lf 819749696624312364) (lf 64324987412517) (lf 64324987412517)) (node (lf 680007) (lf 122609505992784) (lf 680007) (lf 680007)) (node (lf 3440927) (lf 1071986464424575084) (lf 3440927) (lf 3440927))) (node (node (lf 10330573028832560971784) (lf 6715299469142098378768) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 138001528610987) (lf 116554675683392) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241755165) (lf 846754804666581004) (lf 6241755165) (lf 6241755165)) (node (lf 3473751) (lf 1098971775352242218) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 1098975073887125552) (lf 77978150488493595035746308)) (node (lf 2080595979) (lf 711647912404434960) (lf 2080595979) (lf 2080595979)) (node (lf 175926222979120) (lf 1062972116733624328) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925349) (lf 6493992581253686394892) (lf 1925349) (lf 1925349))) (node (node (lf 9731907719) (lf 711652306357305368) (lf 9731907719) (lf 9731907719)) (node (lf 1035927981061849222) (lf 7379535382582227583000) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 972891882211803272) (lf 14966816928) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15906726061) (lf 936826794798612494) (lf 15906726061) (lf 15906726061))) (node (node (lf 87420906365063) (lf 878301993499017246) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288653839) (lf 954875276826345500) (lf 3288653839) (lf 3288653839)) (node (lf 44535523123217) (lf 1004417077924724784) (lf 44535523123217) (lf 44535523123217)) (node (lf 25502253148) (lf 93469226631210) (lf 25502253148) (lf 25502253148))) (node (node (lf 46731190542357) (lf 102259078201402) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 927840484519837748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023575) (lf 747685508200841224) (lf 2023575) (lf 2023575)) (node (lf 3277107) (lf 846774597486788644) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1089541) (lf 3309941) (lf 9003074055346641010738) (lf 1089541)) (node (lf 157232243359766) (lf 819734303461523472) (lf 157232243359766) (lf 157232243359766)) (node (lf 97926681115941660810297348) (lf 1062972117002059788) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 9002812825677532119052) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 954870333587488792) (lf 1006739467) (lf 1006739467)) (node (lf 102815948431499) (lf 810734797835190300) (lf 102815948431499) (lf 102815948431499)) (node (lf 59928551710733) (lf 950352990869733412) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960209) (lf 846766899831537684) (lf 16040960209) (lf 16040960209))) (node (node (lf 44531361898505) (lf 819749694678155308) (lf 44531361898505) (lf 44531361898505)) (node (lf 1450129) (lf 819741997895434270) (lf 1450129) (lf 1450129)) (node (lf 941365585509941392) (lf 134154579509304) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211529) (lf 882803394237464626) (lf 3211529) (lf 3211529))) (node (node (lf 954846693886673028) (lf 113260637044800) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107989974220161174) (lf 954863182198341686) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761883) (lf 765686707202113544) (lf 761883) (lf 761883)) (node (lf 3473729) (lf 9003083054849314373668) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 936856487249707076) (lf 11074117765)) (node (lf 88521290481808) (lf 83567178907672) (lf 88521290481808) (lf 88521290481808)) (node (lf 6912811079) (lf 950367283044712462) (lf 6912811079) (lf 6912811079)) (node (lf 7047274535) (lf 792721504877281294) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957921293) (lf 107214597963804) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 94564442800156) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 1004396186532397094) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224480056519836713138) (lf 1071961174851829780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697059465) (lf 900818892459933748) (lf 114908697059465) (lf 114908697059465)) (node (lf 133602945163411) (lf 86867861569566) (lf 133602945163411) (lf 133602945163411)) (node (lf 134705007206597) (lf 122609506697296) (lf 134705007206597) (lf 134705007206597)) (node (lf 3375385) (lf 129754989854828) (lf 3375385) (lf 3375385))) (node (node (lf 10671546515) (lf 954875284275494988) (lf 10671546515) (lf 10671546515)) (node (lf 1414162721943142426) (lf 918836585008037946) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 2056395) (lf 1071960074534895624) (lf 2056395) (lf 2056395)) (node (lf 3391821) (lf 882798990016839722) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10134610055) (lf 878304191582781456) (lf 10134610055) (lf 10134610055)) (node (lf 10773348923200854310916) (lf 7822194189957278826520) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 1062965520469164052) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 8707610878401625505806) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552835717) (lf 113262784528412) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511117) (lf 102258876825628) (lf 103915728511117) (lf 103915728511117)) (node (lf 12322785372643846045710) (lf 950367284923760682) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7986896951) (lf 801732003874881574) (lf 7986896951) (lf 7986896951))) (node (node (lf 7674638256168252850312) (lf 900819991971561526) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 64325255864341) (lf 927836086473326636) (lf 64325255864341) (lf 64325255864341)) (node (lf 581655) (lf 130856044576872) (lf 581655) (lf 581655)) (node (lf 3178789) (lf 765702100364902436) (lf 3178789) (lf 3178789))) (node (node (lf 88520954912905) (lf 684626314640162832) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227824150620029098) (lf 954876377143345230) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 720657313635139596) (lf 1827023) (lf 1827023)) (node (lf 3490139) (lf 801737497674924080) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 104466222563378) (lf 1335429)) (node (lf 10671579275) (lf 774698307187736592) (lf 10671579275) (lf 10671579275)) (node (lf 175926222979120) (lf 1004392886252634124) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990887) (lf 8781388846397831544844) (lf 1990887) (lf 1990887))) (node (node (lf 13490004103) (lf 810737553325326360) (lf 13490004103) (lf 13490004103)) (node (lf 11879620745) (lf 918817891968090136) (lf 11879620745) (lf 11879620745)) (node (lf 99740291179273090748661770) (lf 114359947386960) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906480301) (lf 765699907515662356) (lf 15906480301) (lf 15906480301))) (node (node (lf 113810124955783) (lf 86865713848350) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449436199) (lf 116554675683356) (lf 7449436199) (lf 7449436199)) (node (lf 53331750395921) (lf 116011094655026) (lf 53331750395921) (lf 53331750395921)) (node (lf 25636552814) (lf 801737501433020464) (lf 25636552814) (lf 25636552814))) (node (node (lf 46732801187861) (lf 927848738104918074) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508531) (lf 7600977391653600460852) (lf 65424767508531) (lf 65424767508531)) (node (lf 5973385289) (lf 87970057486344) (lf 5973385289) (lf 5973385289)) (node (lf 3424567) (lf 103365099323428) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 129754989428792) (lf 4630585349)) (node (lf 88521357615247) (lf 918813493921579024) (lf 88521357615247) (lf 88521357615247)) (node (lf 112713432342661) (lf 950349690858405902) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 104466222252044) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 107212585041944) (lf 9597722763) (lf 9597722763)) (node (lf 837764100167843978) (lf 900806791724777500) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 59928551661581) (lf 1004400584444756004) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941713) (lf 792714902036152340) (lf 1941713) (lf 1941713))) (node (node (lf 44533509398541) (lf 107213926957100) (lf 44533509398541) (lf 44533509398541)) (node (lf 92484965266054652776169490) (lf 7822239229252087496734) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728707) (lf 116011631607876) (lf 1728707) (lf 1728707)) (node (lf 3244301) (lf 1098976176351641650) (lf 3244301) (lf 3244301))) (node (node (lf 954862087250813060) (lf 116561319460928) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953558581) (lf 7822338321638029361206) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 846773496096096264) (lf 1827037) (lf 1827037)) (node (lf 3178821) (lf 936852087726800934) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 878285499884830736) (lf 114361826607184) (lf 13221798021)) (node (lf 10805772432) (lf 954846689523630104) (lf 10805772432) (lf 10805772432)) (node (lf 15503794375) (lf 1062972117136277518) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 936836692953399310) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217805837) (lf 107214866432028) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 900818886352863260) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629957) (lf 116011228774438) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852564565) (lf 792723705108496420) (lf 7852564565) (lf 7852564565))) (node (node (lf 97316510998665) (lf 954862082686738484) (lf 97316510998665) (lf 97316510998665)) (node (lf 8929043885775664726162) (lf 918821191845249054) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8117540287063797563540) (lf 129757338910828) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3375389) (lf 130854635700334) (lf 3375389) (lf 3375389))) (node (node (lf 12282159239) (lf 116554675683363) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 927851479636181056) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321749) (lf 936823496263729160) (lf 6510321749) (lf 6510321749)) (node (lf 3408207) (lf 1098971775351849002) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13356032135) (lf 900827137522073616) (lf 13356032135) (lf 13356032135)) (node (lf 11611185285) (lf 810731500105793560) (lf 11611185285) (lf 11611185285)) (node (lf 99135754527527676485877768) (lf 116009483894820) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726059) (lf 8707655914397899292686) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891648401546) (lf 116561319460892) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130304812884133) (lf 954865381221548060) (lf 130304812884133) (lf 130304812884133)) (node (lf 113813078204559) (lf 116009886089258) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023655) (lf 936839992696242214) (lf 2023655) (lf 2023655))) (node (node (lf 3422773267) (lf 918841538581725238) (lf 3422773267) (lf 3422773267)) (node (lf 134702859460787) (lf 7822338316140471222316) (lf 134702859460787) (lf 134702859460787)) (node (lf 1827033) (lf 5239505895649074839560) (lf 1827033) (lf 1827033)) (node (lf 3309861) (lf 765702103586127908) (lf 3309861) (lf 3309861))) (node (node (lf 720660063086346376) (lf 819734300642738192) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9224227823600260169882) (lf 950337595827666952) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 193520556802136) (lf 765699906978791436) (lf 193520556802136) (lf 193520556802136)) (node (lf 3440993) (lf 936845484885475376) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1098981675117740082) (lf 1335431)) (node (lf 1279038238836817932) (lf 7379508356586416799760) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 614467) (lf 1004399483322499084) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 765688906225369100) (lf 1925315) (lf 1925315))) (node (node (lf 10268778629) (lf 837753098071392280) (lf 10268778629) (lf 10268778629)) (node (lf 11141415048) (lf 7822320290746845429784) (lf 11141415048) (lf 11141415048)) (node (lf 15772278987) (lf 14966587496) (lf 15772278987) (lf 15772278987)) (node (lf 909419) (lf 103364831641620) (lf 909419) (lf 909419))) (node (node (lf 927828394321764490) (lf 900827138461597726) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4362477613) (lf 774706003769131038) (lf 4362477613) (lf 4362477613)) (node (lf 114912858316945) (lf 1062965522482430002) (lf 114912858316945) (lf 114912858316945)) (node (lf 3227907) (lf 882802294725836848) (lf 3227907) (lf 3227907))) (node (node (lf 99516071190675) (lf 954870335869190202) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512781245968597014) (lf 927840485727911988) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 5973286937) (lf 87970057879560) (lf 5973286937) (lf 5973286937)) (node (lf 3359035) (lf 936852087592583204) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 1071964470836232248) (lf 2483200005)) (node (lf 105014166282383) (lf 7822320286348798918672) (lf 105014166282383) (lf 105014166282383)) (node (lf 117111747289221) (lf 950352989393338382) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 1062952875548573708) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403045515) (lf 94568939094044) (lf 10403045515) (lf 10403045515)) (node (lf 1053944578863022218) (lf 86867861291036) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939109294114897932) (lf 116011228758052) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130857723101360) (lf 9002812830075578630164) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 10035389090457605750796) (lf 819754099167117364) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 102816619602099) (lf 7527109338470707314718) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972254741) (lf 122609506680912) (lf 48933972254741) (lf 48933972254741)) (node (lf 3457297) (lf 114359947362360) (lf 3457297) (lf 3457297))) (node (node (lf 1677910023) (lf 13087014976) (lf 1677910023) (lf 1677910023)) (node (lf 1405154423445291032) (lf 954863183003811894) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810587) (lf 9002812823478508863496) (lf 1810587) (lf 1810587)) (node (lf 3293509) (lf 6567833617236861780010) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543577607) (lf 878288798419763216) (lf 130854501073000) (lf 1543577607)) (node (lf 417827) (lf 711652308303462424) (lf 417827) (lf 417827)) (node (lf 15503777927) (lf 122606285127700) (lf 15503777927) (lf 15503777927)) (node (lf 1621353597059760200) (lf 6125057700878335901710) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 81000834017453136196747268) (lf 13086752796) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915460059301) (lf 98962489376796) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132676) (lf 950356289807319082) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662549) (lf 104464611803172) (lf 16443662549) (lf 16443662549))) (node (node (lf 114910844559501) (lf 107214464090164) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339638579237) (lf 7822230229749414133804) (lf 31339638579237) (lf 31339638579237)) (node (lf 729171) (lf 1004417079266902084) (lf 729171) (lf 729171)) (node (lf 3490077) (lf 1062963872007028816) (lf 3490077) (lf 3490077))) (node (node (lf 10330428896601853558792) (lf 684626310076760080) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001394393259) (lf 954875276826345536) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241820749) (lf 720654015100207116) (lf 6241820749) (lf 6241820749)) (node (lf 3424597) (lf 103365502369834) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40133852209157) (lf 79171279937552) (lf 40133852209157) (lf 40133852209157)) (node (lf 125906229502117) (lf 7822230218754297856024) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614601) (lf 116009886548010) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846250155) (lf 882808890587643918) (lf 16846250155) (lf 16846250155))) (node (node (lf 43431850270727) (lf 13087014940) (lf 43431850270727) (lf 43431850270727)) (node (lf 8707709976289488486564) (lf 113254932676636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297806) (lf 1071972721200316458) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023669) (lf 1098969579281874982) (lf 2023669) (lf 2023669))) (node (node (lf 12013723795) (lf 954863182198366262) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 7379517383576880857140) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728711) (lf 7674476113383164837896) (lf 1728711) (lf 1728711)) (node (lf 3244331) (lf 792723698129174564) (lf 3244331) (lf 3244331))) (node (node (lf 972865490711134344) (lf 918813493921284112) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685099180) (lf 1004399483054063624) (lf 12685099180) (lf 12685099180)) (node (lf 876645) (lf 103364831576076) (lf 876645) (lf 876645)) (node (lf 3539297) (lf 104466222546992) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155653) (lf 3309923) (lf 1071960077219250224) (lf 155653)) (node (lf 1946378251) (lf 6715326490739862650896) (lf 1946378251) (lf 1946378251)) (node (lf 105015844192414) (lf 1004410478170505224) (lf 105015844192414) (lf 105015844192414)) (node (lf 942147) (lf 1062937482385784844) (lf 942147) (lf 942147))) (node (node (lf 9740205143287027277830) (lf 89620398440472) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144912192639614982) (lf 7822239225953552613400) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 936859236700815496) (lf 14966587448) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315497005) (lf 1098981672701820942) (lf 7315497005) (lf 7315497005))) (node (node (lf 5301854223) (lf 819741997224189982) (lf 5301854223) (lf 5301854223)) (node (lf 3288686631) (lf 954873077803057180) (lf 3288686631) (lf 3288686631)) (node (lf 53331750412365) (lf 122608298623024) (lf 53331750412365) (lf 53331750412365)) (node (lf 138004951548090) (lf 104465014456362) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 46730922074131) (lf 107214598307894) (lf 46730922074131) (lf 46730922074131)) (node (lf 1098981675319574692) (lf 837768493180338228) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1826967) (lf 720657313366704136) (lf 1826967) (lf 1826967)) (node (lf 3162419) (lf 8781442902787499622436) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335443) (lf 3195253) (lf 8781587025672157134898) (lf 1335443)) (node (lf 1279072873654419468) (lf 7527091316375616405520) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 46734412161093) (lf 1004410478438940684) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 7674638245168773726220) (lf 1876069) (lf 1876069))) (node (node (lf 13490135177) (lf 107212584779800) (lf 13490135177) (lf 13490135177)) (node (lf 3959775243) (lf 927825092565123096) (lf 3959775243) (lf 3959775243)) (node (lf 44535388921869) (lf 134154579869812) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 1098966279941685268) (lf 16040911055) (lf 16040911055))) (node (node (lf 26939175854093) (lf 954870333990141982) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879686289) (lf 7822230222052832739358) (lf 11879686289) (lf 11879686289)) (node (lf 114912724066449) (lf 14160822328) (lf 114912724066449) (lf 114912724066449)) (node (lf 3350935) (lf 1098975076840013872) (lf 3350935) (lf 3350935))) (node (node (lf 117110136316053) (lf 112161125400640) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802505322663) (lf 900819985864589366) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564270233) (lf 7674584199774221926408) (lf 14564270233) (lf 14564270233)) (node (lf 3375425) (lf 8781532974780047196196) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 114361961513040) (lf 11074084997)) (node (lf 8191210140627843072142) (lf 810731499300290584) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670172895966150788) (lf 122608164126734) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 738678309348737038) (lf 15369543845) (lf 15369543845))) (node (node (lf 7453250302387237781643) (lf 100059182293020) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 918828887084204060) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 1071972720797663268) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846348531) (lf 104466222317588) (lf 16846348531) (lf 16846348531))) (node (node (lf 114908697059469) (lf 98966985769012) (lf 114908697059469) (lf 114908697059469)) (node (lf 133602810945683) (lf 918821190502973470) (lf 133602810945683) (lf 133602810945683)) (node (lf 102762974726248130400632852) (lf 130856850522222) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3277077) (lf 107764757299268) (lf 3277077) (lf 3277077))) (node (node (lf 10671562903) (lf 109964249792584) (lf 10671562903) (lf 10671562903)) (node (lf 172627285393434) (lf 102261024358458) (lf 172627285393434) (lf 172627285393434)) (node (lf 1728715) (lf 936852085713534984) (lf 1728715) (lf 1728715)) (node (lf 3162443) (lf 801734199140040746) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10134560903) (lf 878301992559493136) (lf 10134560903) (lf 10134560903)) (node (lf 1351717) (lf 6715389545532692463640) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 116008409301012) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449976939) (lf 7674584203072756809742) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743109) (lf 112161125400604) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125901) (lf 927841584031383580) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 122608164356138) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1103514964915290292) (lf 1098968479770247204) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7674566190327676371080) (lf 100066497396790) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64324987412501) (lf 837764092986343468) (lf 64324987412501) (lf 64324987412501)) (node (lf 974931) (lf 1062972121565462608) (lf 974931) (lf 974931)) (node (lf 3473695) (lf 1099008062188847212) (lf 3473695) (lf 3473695))) (node (node (lf 88520954929301) (lf 6862873421732043227152) (lf 88520954929301) (lf 88520954929301)) (node (lf 102816351084699) (lf 7822338331533634011208) (lf 102816351084699) (lf 102816351084699)) (node (lf 761885) (lf 7674485122781442850828) (lf 761885) (lf 761885)) (node (lf 3490135) (lf 801737494453698608) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1106053) (lf 3228009) (lf 8781713125362212110384) (lf 1106053)) (node (lf 3959676955) (lf 6641602564839673528336) (lf 3959676955) (lf 3959676955)) (node (lf 21475369016) (lf 1004380791624548364) (lf 21475369016) (lf 21475369016)) (node (lf 1990885) (lf 6567779557548658819084) (lf 1990885) (lf 1990885))) (node (node (lf 110510650499207) (lf 711652308504789016) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879637157) (lf 7822257240352062128152) (lf 11879637157) (lf 11879637157)) (node (lf 1663051) (lf 14966833312) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 8781713106670514438158) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113809185431687) (lf 837756396002107422) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449485351) (lf 112156629106716) (lf 7449485351) (lf 7449485351)) (node (lf 53331750412305) (lf 1062972119417978928) (lf 53331750412305) (lf 53331750412305)) (node (lf 25636552814) (lf 1062942981286101034) (lf 25636552814) (lf 25636552814))) (node (node (lf 46732801155093) (lf 107214866481210) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675319459988) (lf 954862082686713908) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9076798002143725928598) (lf 765699906710355976) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3309875) (lf 855781796741529636) (lf 3309875) (lf 3309875)))) (node (node (node (lf 872488965) (lf 3342709) (lf 9003083062545895768114) (lf 872488965)) (node (lf 157232243359758) (lf 837748699823554576) (lf 157232243359758) (lf 157232243359758)) (node (lf 97926681115943859833552900) (lf 1071979316256817164) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 103363488710668) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885787659) (lf 83569326448664) (lf 2885787659) (lf 2885787659)) (node (lf 129205167038635) (lf 819741997224149020) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928820162629) (lf 1004396186398179364) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958097) (lf 9002749779680795328532) (lf 1958097) (lf 1958097))) (node (node (lf 44533509398543) (lf 94562295316515) (lf 44533509398543) (lf 44533509398543)) (node (lf 1466419) (lf 7379517371482252951582) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 14161526972) (lf 696403) (lf 696403)) (node (lf 3293449) (lf 936846589766008882) (lf 3293449) (lf 3293449))) (node (node (lf 954862087250813074) (lf 113254932701248) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1107986125593821334) (lf 100062001102902) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 679963) (lf 846770197561163784) (lf 679963) (lf 679963)) (node (lf 3506497) (lf 846770199574429734) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 107764756840516) (lf 13221601413)) (node (lf 10805821592) (lf 900803493189877784) (lf 10805821592) (lf 10805821592)) (node (lf 4899528711) (lf 1004417075643023374) (lf 4899528711) (lf 4899528711)) (node (lf 7986864231) (lf 103364831592462) (lf 7986864231) (lf 7986864231))) (node (node (lf 42333143965709) (lf 102258473984028) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416805) (lf 819754091852234780) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960662733) (lf 116009617260582) (lf 130306960662733) (lf 130306960662733)) (node (lf 2007157) (lf 8781532965983954173972) (lf 2007157) (lf 2007157))) (node (node (lf 97317584773263) (lf 918833290969448500) (lf 97317584773263) (lf 97317584773263)) (node (lf 133603213598867) (lf 7822320294045380313118) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206549) (lf 14161526888) (lf 134705007206549) (lf 134705007206549)) (node (lf 3408153) (lf 130854501482606) (lf 3408153) (lf 3408153))) (node (node (lf 12282159251) (lf 112163273048140) (lf 12282159251) (lf 12282159251)) (node (lf 105016045559987) (lf 927843784262795322) (lf 105016045559987) (lf 105016045559987)) (node (lf 1663131) (lf 1098981672299167752) (lf 1663131) (lf 1663131)) (node (lf 3457357) (lf 936842186350592042) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208351879) (lf 89619861864464) (lf 11208351879) (lf 11208351879)) (node (lf 10773348927598900822020) (lf 774702705234247704) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874249) (lf 1071972719723921428) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 846770197963816974) (lf 16040960235) (lf 16040960235))) (node (node (lf 774698310208405636) (lf 116553869975580) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304812916909) (lf 900822184887795740) (lf 130304812916909) (lf 130304812916909)) (node (lf 12322920481182758551566) (lf 1004410480452206634) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 974951) (lf 91270202982438) (lf 974951) (lf 974951))) (node (node (lf 7674638256168252833928) (lf 900827140072210486) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 64324987297813) (lf 954857684640202796) (lf 64324987297813) (lf 64324987297813)) (node (lf 974871) (lf 1071986467847127148) (lf 974871) (lf 974871)) (node (lf 3195173) (lf 846770199440212004) (lf 3195173) (lf 3195173))) (node (node (lf 119307817394325) (lf 711647907975233552) (lf 119307817394325) (lf 119307817394325)) (node (lf 9224227824150620029082) (lf 14966587475) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826975) (lf 846758103201513484) (lf 1826975) (lf 1826975)) (node (lf 3318163) (lf 9002812845468741419056) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 103366039240754) (lf 1597573)) (node (lf 12550660251) (lf 6715425569931664982032) (lf 12550660251) (lf 12550660251)) (node (lf 1597507) (lf 1004393985764278284) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 9002749775282748817420) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432581) (lf 819744752580083736) (lf 84122371432581) (lf 84122371432581)) (node (lf 96768164659336) (lf 927825091357048856) (lf 96768164659336) (lf 96768164659336)) (node (lf 13893214411) (lf 116012436684880) (lf 13893214411) (lf 13893214411)) (node (lf 130307497500845) (lf 792721505279934484) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 711647915559436422) (lf 89620801388574) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449436175) (lf 6715389548831227346974) (lf 7449436175) (lf 7449436175)) (node (lf 53331750363153) (lf 116011228872754) (lf 53331750363153) (lf 53331750363153)) (node (lf 25636552814) (lf 96767761121328) (lf 25636552814) (lf 25636552814))) (node (node (lf 83417800140907063963435012) (lf 954865381221548067) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11437233557518980268054) (lf 7822338320538517733428) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 5973385241) (lf 103364831543304) (lf 5973385241) (lf 5973385241)) (node (lf 3178809) (lf 1071946878650089508) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 130854501072952) (lf 1409392645)) (node (lf 105014166282395) (lf 927820693310537744) (lf 105014166282395) (lf 105014166282395)) (node (lf 125908377215173) (lf 1004392886386851854) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 882808890453426188) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403029131) (lf 86863767650332) (lf 10403029131) (lf 10403029131)) (node (lf 1053944578930204834) (lf 918821190502694940) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100344237589254090412032012) (lf 116009483042852) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941681) (lf 846773496901402644) (lf 1941681) (lf 1941681))) (node (node (lf 44533509398537) (lf 94568939520044) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031319406406334308386) (lf 819742000042917918) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1990867) (lf 122608701374532) (lf 1990867) (lf 1990867)) (node (lf 3293453) (lf 12617777208) (lf 3293453) (lf 3293453))) (node (node (lf 1237015) (lf 6442975267) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 918834385984782390) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810643) (lf 7674638242969750470664) (lf 1810643) (lf 1810643)) (node (lf 3195205) (lf 103365233934374) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7231862348606289805445) (lf 79167186239504) (lf 1062963873886077008) (lf 7231862348606289805445)) (node (lf 303139) (lf 83569326391320) (lf 303139) (lf 303139)) (node (lf 13490512007) (lf 1071972719321268238) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 87970460532750) (lf 15503777959) (lf 15503777959))) (node (node (lf 80999653353768227677749252) (lf 4295254044) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511147) (lf 918833285130780700) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793800333) (lf 122608298541094) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852564533) (lf 801730904363253796) (lf 7852564533) (lf 7852564533))) (node (node (lf 114908697043081) (lf 98962489376803) (lf 114908697043081) (lf 114908697043081)) (node (lf 8929061900174174208146) (lf 954849988864278558) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9003002018649834406036) (lf 130856045232238) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3391773) (lf 134153170583668) (lf 3391773) (lf 3391773))) (node (node (lf 1253401) (lf 116559172075604) (lf 1253401) (lf 1253401)) (node (lf 103916399648923) (lf 954873077803057216) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321741) (lf 8707800026287440527368) (lf 6510321741) (lf 6510321741)) (node (lf 3457359) (lf 104466222497834) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7305658333200028598407) (lf 918841536031588368) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15369347237) (lf 7379508360984463310872) (lf 15369347237) (lf 15369347237)) (node (lf 99135754527527676485861384) (lf 122606553661476) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846282987) (lf 9002812826777043746830) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891447050372) (lf 6442737692) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130303739076749) (lf 102261024309276) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 122606955855914) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023607) (lf 91270203375654) (lf 2023607) (lf 2023607))) (node (node (lf 10134659219) (lf 927848737836482614) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 954857685445673004) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777863) (lf 720652915320127496) (lf 1777863) (lf 1777863)) (node (lf 3326245) (lf 8781415881189735350308) (lf 3326245) (lf 3326245))) (node (node (lf 7969714099905612644488) (lf 837748699420655632) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916399665325) (lf 1004393985495842824) (lf 103916399665325) (lf 103916399665325)) (node (lf 193520556802128) (lf 792721504743063564) (lf 193520556802128) (lf 193520556802128)) (node (lf 3473761) (lf 96764003024944) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1098982774629367858) (lf 1597575)) (node (lf 10478164980977407000588) (lf 810727104206766096) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1614019) (lf 116011094343692) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 846770197829599244) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370117) (lf 878304192119652376) (lf 110511187370117) (lf 110511187370117)) (node (lf 11812520072) (lf 900803494800850968) (lf 11812520072) (lf 11812520072)) (node (lf 13893197963) (lf 129756533358700) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 104464343269396) (lf 7449927759) (lf 7449927759))) (node (node (lf 927828394321764486) (lf 918841536971112478) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288702993) (lf 6715425577628246376478) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 1071972721737187378) (lf 14027448521) (lf 14027448521)) (node (lf 3252619) (lf 936845490254381104) (lf 3252619) (lf 3252619))) (node (node (lf 117108257235091) (lf 102265520914490) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512780695877238806) (lf 954862083492184116) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564368585) (lf 1062937482117349384) (lf 14564368585) (lf 14564368585)) (node (lf 3391803) (lf 103365099716644) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 114356189265976) (lf 4630683653)) (node (lf 105014032031887) (lf 927820694518611984) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670172896167502018) (lf 1004396184921784334) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 1098981672567603212) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 107213926793244) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 810742494416699420) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 122608298524708) (lf 114912724082885) (lf 114912724082885)) (node (lf 7852679219) (lf 103364025581588) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389090457605734408) (lf 819754092724666420) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 100617462112403) (lf 7600896314765679738910) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327672045589) (lf 14161510504) (lf 64327672045589) (lf 64327672045589)) (node (lf 3490065) (lf 10738270264) (lf 3490065) (lf 3490065))) (node (node (lf 3691192343) (lf 918844288233209928) (lf 3691192343) (lf 3691192343)) (node (lf 1405158271937314840) (lf 900822184887844922) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1827027) (lf 103363220275208) (lf 1827027) (lf 1827027)) (node (lf 3342661) (lf 792726996664057898) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 878300893047848976) (lf 1071986466303623276) (lf 2617319431)) (node (lf 1351843) (lf 7379409281792660979736) (lf 1351843) (lf 1351843)) (node (lf 8486430125394151096454) (lf 950349691261059092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621353597059760200) (lf 6567779558648170446862) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 81000834017453136398098436) (lf 109955994902556) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 95119232770189) (lf 837769590141796380) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 1004399485335765034) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662517) (lf 882795697656070180) (lf 16443662517) (lf 16443662517))) (node (node (lf 97317584773257) (lf 837769590141796387) (lf 97317584773257) (lf 97317584773257)) (node (lf 31339638579221) (lf 810742497369554988) (lf 31339638579221) (lf 31339638579221)) (node (lf 729159) (lf 122608700686404) (lf 729159) (lf 729159)) (node (lf 3522845) (lf 1098992669026058320) (lf 3522845) (lf 3522845))) (node (node (lf 10330573011789929414664) (lf 5829855753602429288464) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911276715) (lf 112156629106752) (lf 105015911276715) (lf 105015911276715)) (node (lf 761941) (lf 6051171644292049518604) (lf 761941) (lf 761941)) (node (lf 3473749) (lf 1062952877561839658) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40133852274697) (lf 89619862126608) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412526040113556504708) (lf 810731502253277208) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455598217) (lf 122606956314666) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772246187) (lf 936852086116188174) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080514063) (lf 774706000279396382) (lf 2080514063) (lf 2080514063)) (node (lf 8707655931444491223180) (lf 116553870213148) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125265038) (lf 1071979318270083114) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007257) (lf 792727003643379754) (lf 2007257) (lf 2007257))) (node (node (lf 12013756563) (lf 954870335600754742) (lf 12013756563) (lf 12013756563)) (node (lf 134702859460773) (lf 7527091336166825705524) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023635) (lf 720654014831771656) (lf 2023635) (lf 2023635)) (node (lf 3260715) (lf 846773497975144484) (lf 3260715) (lf 3260715))) (node (node (lf 972865490711117960) (lf 927820693310242832) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12685050028) (lf 116007603994632) (lf 12685050028) (lf 12685050028)) (node (lf 942181) (lf 104464343203852) (lf 942181) (lf 942181)) (node (lf 3162467) (lf 882808892869345328) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 90119) (lf 3342691) (lf 1098981674983522352) (lf 90119)) (node (lf 3959660571) (lf 6862900443329807499280) (lf 3959660571) (lf 3959660571)) (node (lf 12819316894) (lf 950373879711924232) (lf 12819316894) (lf 12819316894)) (node (lf 106994141370981130044981282) (lf 1098966279404814348) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9740205143287027277828) (lf 83567380234264) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12282290311) (lf 819738701508034584) (lf 12282290311) (lf 12282290311)) (node (lf 972888033719779464) (lf 12617777235) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13429720636300764741676) (lf 7674728318260832927758) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 87420906365067) (lf 819744752982736926) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288686607) (lf 109957605818396) (lf 3288686607) (lf 3288686607)) (node (lf 44535523155985) (lf 950367285326413872) (lf 44535523155985) (lf 44535523155985)) (node (lf 208914994790492) (lf 882798996190953514) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 46731190509587) (lf 102258876825635) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098981675319574676) (lf 900818886352961588) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2023623) (lf 7674512142180183867400) (lf 2023623) (lf 2023623)) (node (lf 3195187) (lf 9002803831672416895012) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1597587) (lf 3228021) (lf 9002947954557074407474) (lf 1597587)) (node (lf 1302559) (lf 7600878292670588829712) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 1004417075508805644) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315726437) (lf 801717703244398604) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379382255801213173892) (lf 900827138058944536) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7181131819) (lf 954846690329395224) (lf 7181131819) (lf 7181131819)) (node (lf 59928551710789) (lf 950350791846445092) (lf 59928551710789) (lf 59928551710789)) (node (lf 131407344877774) (lf 6567779561946705330196) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 44531361898509) (lf 107212987695134) (lf 44531361898509) (lf 44531361898509)) (node (lf 1450157) (lf 810734800788160542) (lf 1450157) (lf 1450157)) (node (lf 14027432081) (lf 129756532932664) (lf 14027432081) (lf 14027432081)) (node (lf 3547567) (lf 97867272749106) (lf 3547567) (lf 3547567))) (node (node (lf 117110136283269) (lf 112163272884288) (lf 117110136283269) (lf 117110136283269)) (node (lf 855784546461073558) (lf 918834384642506806) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777817) (lf 846767998537875464) (lf 1777817) (lf 1777817)) (node (lf 3408193) (lf 8781587017975575740452) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 12752224360) (lf 13221568645)) (node (lf 8191210140077751713934) (lf 819738698689249304) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 116011228577806) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 747685508603494414) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 100066497314844) (lf 1155085) (lf 1155085)) (node (lf 59926403964965) (lf 927836086473162780) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510062301381) (lf 1071979317867429924) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577880243) (lf 936852086518841364) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520417992841) (lf 98960543318068) (lf 88520417992841) (lf 88520417992841)) (node (lf 102816619585683) (lf 927828389891932190) (lf 102816619585683) (lf 102816619585683)) (node (lf 134705007239381) (lf 116011631624260) (lf 134705007239381) (lf 134705007239381)) (node (lf 3293461) (lf 114361827065936) (lf 3293461) (lf 3293461))) (node (node (lf 10268893319) (lf 927853686511222860) (lf 10268893319) (lf 10268893319)) (node (lf 172627285327898) (lf 900822186498523194) (lf 172627285327898) (lf 172627285327898)) (node (lf 2056403) (lf 103363220668424) (lf 2056403) (lf 2056403)) (node (lf 3244363) (lf 9002812842170206535722) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208302727) (lf 837748699420712976) (lf 11208302727) (lf 11208302727)) (node (lf 10773132750418740527108) (lf 774702703086764056) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874309) (lf 116011094409236) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742795) (lf 738668411193950222) (lf 7315742795) (lf 7315742795))) (node (node (lf 112709673787525) (lf 113254932439068) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915728511141) (lf 954863182198259740) (lf 103915728511141) (lf 103915728511141)) (node (lf 61028331806735) (lf 116011228807210) (lf 61028331806735) (lf 61028331806735)) (node (lf 2023543) (lf 765703206855852070) (lf 2023543) (lf 2023543))) (node (node (lf 7674638247921714299016) (lf 100060054945846) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 31339638464533) (lf 900814488306450476) (lf 31339638464533) (lf 31339638464533)) (node (lf 679959) (lf 1071979320820219984) (lf 679959) (lf 679959)) (node (lf 3490079) (lf 6567788577942053109796) (lf 3490079) (lf 3490079))) (node (node (lf 84122774184073) (lf 684626312492679184) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001260109995) (lf 954873078608461896) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832804045) (lf 639588119879991308) (lf 14832804045) (lf 14832804045)) (node (lf 3359067) (lf 846774598292095024) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3260777) (lf 103366038847538) (lf 1138821)) (node (lf 3959644179) (lf 6715389541134645952528) (lf 3959644179) (lf 3959644179)) (node (lf 21475369008) (lf 116009215295500) (lf 21475369008) (lf 21475369008)) (node (lf 1876131) (lf 738667308461096972) (lf 1876131) (lf 1876131))) (node (node (lf 10268778631) (lf 878288798956634136) (lf 10268778631) (lf 10268778631)) (node (lf 11208532105) (lf 837753100017549336) (lf 11208532105) (lf 11208532105)) (node (lf 5302231115) (lf 116011631378500) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 738678309751390228) (lf 15906676941) (lf 15906676941))) (node (node (lf 113810124972175) (lf 837756396606275614) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449485327) (lf 954876376337989660) (lf 7449485327) (lf 7449485327)) (node (lf 53331750395977) (lf 1071979318672736304) (lf 53331750395977) (lf 53331750395977)) (node (lf 3129462) (lf 1071950180540858410) (lf 3129462) (lf 3129462))) (node (node (lf 29139004465157) (lf 900827140340645946) (lf 29139004465157) (lf 29139004465157)) (node (lf 1499191) (lf 98962489475124) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 792721504474628104) (lf 1777753) (lf 1777753)) (node (lf 3326259) (lf 8781451909986754379812) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 12752224312) (lf 1409359877)) (node (lf 157232243326990) (lf 837748701971038224) (lf 157232243326990) (lf 157232243326990)) (node (lf 117111747322053) (lf 950340894765252622) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 76972793724940) (lf 7852630117) (lf 7852630117))) (node (node (lf 5033271307) (lf 89620398997528) (lf 5033271307) (lf 5033271307)) (node (lf 129204227498123) (lf 837756396002066460) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535388872717) (lf 1004399484933111844) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958065) (lf 765693304271880212) (lf 1958065) (lf 1958065))) (node (node (lf 26939175837705) (lf 94568939257900) (lf 26939175837705) (lf 26939175837705)) (node (lf 32439284441139) (lf 7527091324072197799966) (lf 32439284441139) (lf 32439284441139)) (node (lf 942163) (lf 14966833340) (lf 942163) (lf 942163)) (node (lf 3326217) (lf 97867273142322) (lf 3326217) (lf 3326217))) (node (node (lf 7822230218758660702340) (lf 113262784528448) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220062870) (lf 7822320307239519846454) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 614427) (lf 7674611221371986198536) (lf 614427) (lf 614427)) (node (lf 3522881) (lf 846773498109362214) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 1062957276816310340) (lf 11074183301)) (node (lf 10805821584) (lf 918817891967795224) (lf 10805821584) (lf 10805821584)) (node (lf 98531217785703672605851654) (lf 116008007041038) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 104464343220238) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217707533) (lf 102265520603164) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416781) (lf 837768490630152220) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301325) (lf 116011094556710) (lf 121510062301325) (lf 121510062301325)) (node (lf 7852679253) (lf 747687708834709540) (lf 7852679253) (lf 7852679253))) (node (node (lf 114909770817679) (lf 927848737702264884) (lf 114909770817679) (lf 114909770817679)) (node (lf 6863008549520194945170) (lf 900806793335734302) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134704470204565) (lf 14966833256) (lf 134704470204565) (lf 134704470204565)) (node (lf 3424537) (lf 134153036365940) (lf 3424537) (lf 3424537))) (node (node (lf 10671546503) (lf 954876383787122766) (lf 10671546503) (lf 10671546503)) (node (lf 105016045559979) (lf 954865382027067450) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056347) (lf 936853185225162760) (lf 2056347) (lf 2056347)) (node (lf 3490125) (lf 93465468141610) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13355835527) (lf 79169334018064) (lf 13355835527) (lf 13355835527)) (node (lf 88255274414894044026257412) (lf 6715425574329711493144) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99135754527527676485877828) (lf 1098994317488193556) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846266603) (lf 846773496498749454) (lf 16846266603) (lf 16846266603))) (node (node (lf 918813498284261508) (lf 116559171977244) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304007577741) (lf 918836583665713180) (lf 130304007577741) (lf 130304007577741)) (node (lf 12322920481182758518798) (lf 950373881993625642) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 974903) (lf 103365234393126) (lf 974903) (lf 974903))) (node (node (lf 1204243) (lf 918834384642424867) (lf 1204243) (lf 1204243)) (node (lf 103915996995749) (lf 94564442964012) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104419557378146326) (lf 1071986468652433516) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3227941) (lf 7231889378995314442276) (lf 3227941) (lf 3227941))) (node (node (lf 119307280490633) (lf 774698303697944592) (lf 119307280490633) (lf 119307280490633)) (node (lf 9224227824150619963546) (lf 14966816851) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401323098192) (lf 738678309214519308) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375457) (lf 103365904629808) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 1062952878098710578) (lf 1138823)) (node (lf 12550627475) (lf 6862999522521609830416) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 950352989259120652) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 8781397853597086302220) (lf 1892515) (lf 1892515))) (node (node (lf 9731907717) (lf 878301993096364056) (lf 9731907717) (lf 9731907717)) (node (lf 11812520100) (lf 954846689523925016) (lf 11812520100) (lf 11812520100)) (node (lf 15772262603) (lf 122609506451536) (lf 15772262603) (lf 15772262603)) (node (lf 1067481769849749676) (lf 801728704534691860) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7600770206283894702214) (lf 86865915412510) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7449403407) (lf 774706001621647390) (lf 7449403407) (lf 7449403407)) (node (lf 114912858317001) (lf 950367285460631602) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162371) (lf 103365905481776) (lf 3162371) (lf 3162371))) (node (node (lf 83418980840614172431630340) (lf 954865386523361338) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11437512781245968695334) (lf 918833286473154612) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 6510288969) (lf 104464343171080) (lf 6510288969) (lf 6510288969)) (node (lf 3211577) (lf 1098968476816965668) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 134153036005432) (lf 2483134469)) (node (lf 88521357582479) (lf 954842291477413904) (lf 88521357582479) (lf 88521357582479)) (node (lf 117111478853765) (lf 950350790370050062) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 936852085981970444) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 86865915133980) (lf 11476770955) (lf 11476770955)) (node (lf 1053936882281627786) (lf 927828389891653660) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939109294114947084) (lf 116011094540324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906513073) (lf 801722101290909716) (lf 15906513073) (lf 15906513073))) (node (node (lf 10035244958226898321416) (lf 107213927219244) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 92487031301390908245950482) (lf 837756396404949022) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728659) (lf 114361826435152) (lf 1728659) (lf 1728659)) (node (lf 3326221) (lf 12751994936) (lf 3326221) (lf 3326221))) (node (node (lf 1677910035) (lf 10939531328) (lf 1677910035) (lf 1677910035)) (node (lf 35737953558553) (lf 7822347328837284118582) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810635) (lf 846774595607740424) (lf 1810635) (lf 1810635)) (node (lf 3227973) (lf 1062952877293404198) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 79169333723152) (lf 1071971073140834384) (lf 1105927)) (node (lf 319523) (lf 6641539518842936737816) (lf 319523) (lf 319523)) (node (lf 15503843527) (lf 1071979316391034894) (lf 15503843527) (lf 15503843527)) (node (lf 1108016365720617126) (lf 1062937482520002574) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000834017446539126980612) (lf 10939269148) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 927840484519739420) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 1062965521677123622) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852433461) (lf 90170691354660) (lf 7852433461) (lf 7852433461))) (node (node (lf 97317584773261) (lf 98966986031156) (lf 97317584773261) (lf 97317584773261)) (node (lf 8929061901273685835922) (lf 810742495222071340) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9002984002601856041108) (lf 130856850538606) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3440925) (lf 1062957274937262148) (lf 3440925) (lf 3440925))) (node (node (lf 31337759301641) (lf 116554675683395) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001394393267) (lf 109957605818432) (lf 138001394393267) (lf 138001394393267)) (node (lf 794717) (lf 8781587002582412951560) (lf 794717) (lf 794717)) (node (lf 3375445) (lf 882808892466692138) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122313) (lf 954842291477176336) (lf 1122313) (lf 1122313)) (node (lf 12148056197) (lf 7527082313574408159256) (lf 12148056197) (lf 12148056197)) (node (lf 114912455614661) (lf 116009618112550) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943819) (lf 103363622928398) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891648401540) (lf 10939531292) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304812884109) (lf 109955995140124) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092566125297862) (lf 1062965521945559082) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880247) (lf 1062940782262845478) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 954863182198259747) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573477) (lf 6863008549512073887796) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023641) (lf 6493884492663606050824) (lf 2023641) (lf 2023641)) (node (lf 3162407) (lf 9002776810074652622884) (lf 3162407) (lf 3162407))) (node (node (lf 972865490711134356) (lf 79169132396560) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 103916332548268) (lf 950352988990685192) (lf 103916332548268) (lf 103916332548268)) (node (lf 193520556769360) (lf 801728703997820940) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490145) (lf 1062946276330897456) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 882803390479368242) (lf 1204363)) (node (lf 1279072873654468628) (lf 6863008529720864587792) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1630403) (lf 122608164110348) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 6567833600744187363340) (lf 1990851) (lf 1990851))) (node (node (lf 10268844169) (lf 83567178965016) (lf 10268844169) (lf 10268844169)) (node (lf 11812503688) (lf 7822338305145354944536) (lf 11812503688) (lf 11812503688)) (node (lf 15772246155) (lf 129757338665068) (lf 15772246155) (lf 15772246155)) (node (lf 909415) (lf 936836693356052500) (lf 909415) (lf 909415))) (node (node (lf 927828394254614662) (lf 927848736225869854) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362477585) (lf 810734798640676894) (lf 4362477585) (lf 4362477585)) (node (lf 114912858284177) (lf 14161510456) (lf 114912858284177) (lf 114912858284177)) (node (lf 3285391) (lf 96767761514544) (lf 3285391) (lf 3285391))) (node (node (lf 117110136283283) (lf 107214866743354) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642841255) (lf 837769590544482358) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777877) (lf 1071944681372106760) (lf 1777877) (lf 1777877)) (node (lf 3506491) (lf 1062952877159186468) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 1071971067906097208) (lf 4630814725)) (node (lf 8191075032088930599054) (lf 954842292282884112) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7822338331541218279556) (lf 1004399483456716814) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 8781532961585907662860) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624270987) (lf 98966985670684) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131685) (lf 819749693805658140) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 950367284521107492) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577896691) (lf 104463537209364) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724190736521) (lf 878301994975412276) (lf 79724190736521) (lf 79724190736521)) (node (lf 133602945179827) (lf 7822257243650597011486) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327135043605) (lf 129756533588076) (lf 64327135043605) (lf 64327135043605)) (node (lf 3522833) (lf 129753110380600) (lf 3522833) (lf 3522833))) (node (node (lf 3691241495) (lf 927851487487967304) (lf 3691241495) (lf 3691241495)) (node (lf 1531963) (lf 918836583665762362) (lf 1531963) (lf 1531963)) (node (lf 1827019) (lf 936823494652919816) (lf 1827019) (lf 1827019)) (node (lf 3293511) (lf 846773498377797674) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764803079) (lf 819734300642795536) (lf 936856481612562500) (lf 4764803079)) (node (lf 1368227) (lf 7526983234382605828120) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 950350790772703252) (lf 1646665) (lf 1646665)) (node (lf 197919140266056) (lf 846766899428884494) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 95117487743115) (lf 109962102112284) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125925) (lf 100059853537308) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707800064226900869260) (lf 950357389318963242) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443547861) (lf 936838893184614436) (lf 16443547861) (lf 16443547861))) (node (node (lf 114909770817673) (lf 837769590745808950) (lf 114909770817673) (lf 114909770817673)) (node (lf 64325255864371) (lf 819749694476828716) (lf 64325255864371) (lf 64325255864371)) (node (lf 974937) (lf 1071972722945146948) (lf 974937) (lf 974937)) (node (lf 3359007) (lf 129753110380648) (lf 3359007) (lf 3359007))) (node (node (lf 10330573028832560988180) (lf 6346364587667236257808) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 138001528610995) (lf 954876376337989696) (lf 138001528610995) (lf 138001528610995)) (node (lf 6241820701) (lf 6124958620587021942796) (lf 6241820701) (lf 6241820701)) (node (lf 3490133) (lf 1071960076816597034) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9739988966106397196292) (lf 79171280199696) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 6863008534118911098904) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 116010289201200) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 103363623321614) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43432789811215) (lf 810734797835231262) (lf 43432789811215) (lf 43432789811215)) (node (lf 8707709976289488486540) (lf 6442975260) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092016033906830) (lf 1098994318964588586) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16510779608) (lf 801734202898137130) (lf 16510779608) (lf 16510779608))) (node (node (lf 7748434236364146507923) (lf 100062001020963) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460757) (lf 7822239241346715402292) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728663) (lf 6493893499862860808200) (lf 1728663) (lf 1728663)) (node (lf 3211569) (lf 7231916400593078714404) (lf 3211569) (lf 3211569))) (node (node (lf 1269787) (lf 79171279880208) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 116011094310920) (lf 105015911309471) (lf 105015911309471)) (node (lf 876647) (lf 882793497290637324) (lf 876647) (lf 876647)) (node (lf 3195235) (lf 936852088397889584) (lf 3195235) (lf 3195235)))))))
set_option maxRecDepth 524288 in
private def p35500 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c12e827d06fa376487f837d1bb20dbc6dc86bd09161a5c3368dd71ba618a436c90bd104a20d440550ff8a7214fc6e88445883a135c22250f9882e18d429f842c87d70af48628d8705ce36d412e82c11b5e19cc1f58dd906fa43fc15b50c584ba013c1bd827c87d70af41738db5058236bc12e867307d6122c6038c09218a09f41b78db921f2374434b910b221b134c26085d0a21719cc12e83db056943ee38c8785066d43e615e841721f143161738db5058236bc15e848b04ba003c02990c5057237446dc83bf082e18d429f825b0d7a05c419c87850e321d043d9819901a610b287cc6970c6a14fc251871f08591d4641987848e4f07843938750a19f172c2704dbf883a1112414c0730b191dfe40f88288e3f1af43dc871f10521b622a4c8350efd122e867848b077e0d6412e85491b7e43ec6dc90cb1bb20dac87c50cb84ba432a87ccd87009e05e413e860d06a915266df85491b7243cc867848b077e0d64173825d221637641b58d8702f243e2885d0f30a9236e4867848b077e0d64173825d0d8643dc1a845499b7e0d7c6ec835d1b0e43cc6d78dcf04ea0d641738db504ba301c60490b3060e0c246c18dd700da194c14583a3074a15243728c071812186435386fd221313d42c6481d8e4a2072883c8330eed433e12c8daf21e6096c6dc8259219e36ba882c0ad096643041545103902a1a1a403c6070e4a201a87fc2bd05ce36d412e800f016e09f46bd863f059e3752245c48b1b7243fc15e8dbf21f70d6412e835d06be361c87d8dd8a1ff122c6dc835904ba43fc6d78dbf1ba60d741af8dc51b0e3764027864304fa0bc41798d7b1baa02b4313866905521de438c88150d0e440625184b32146374287fcdbf06b209741ae835f1b8a361c6ec82db21f7013c321827c8a9315242a7858d090a42c620f806f09ea194422e448b86b20b9c12e848b1b0e013c0bc90fb04fa183483390f72162373a87dd0fb21e343c46e250fd8cde19c42e850fba1e6122c6c3817906b20b9c12e90f9869e43de859839f1b9d43d60e983ae8917122c6d790cf21e70b6c6e250cf86b20974867860b0c1a37141e98355003e0ae2867c35904ba09f40078011219e0d5430c82b8a18b012c6bd800f05ce36d412e82cf1b8a37541e990c49b53097432186c304fa00441a9448b89160af46e282f105e635ec6ea80ad0cd20aa43bc8719101220546e986270d0e128c2598dd121ca117c32f448b9b7e0dac6e28dd906b2097487942e784ba0b9c6df848b1b0e36a41ac835d06d636e46e28dd921e7190c13e801121a643c61e68dce9b530a346d450ef8ef60aa2876c8230db143ae33982b6a1d305c4199478b8e3e1e2a6d4cdcf1b52376435a8dc51baa190c173825d06fa09f4007804b00a635ec6e884df09662d641648daf079e0aca873c78510661e5285fc25d06de42fa872c41d00a6191422050e38a7214fc6e890e1883a014c3228442a18b19cc15c4da99b520b9c8628db91b8a436e1b783fca193167c2ab474790121962391c1970e461d1a863c8330ef143166df839104ae1af42458d8702e20cdc3c287191012374c31490698c961962245c48b0d6a37523c3c8350f0d122e86d848a8013096c1c880088917122c6bd804f05ce0a346d490691b5e431407681571b31431605990c4a0d30b9c12e9069091635ec272c0b7056d122e340804f05ce097406384e51b5e436c13e90c90c1a1914321828d1ba2137c6e284b3218e36fc6d48db9072243845be40098916002419b50e18dea0eb486fc5790dfd437600b82b689cb0b2427290db86f63712272c0c70d02013c1738dbf04ba09f430686450c860a346e88dd90966371426f8b5906be36e40bc906706aa1bd41e686ff0af20eba26fc4e50b6e137a173c2e71b89436624c84e0a1af169424450d590361cd63f687348f6f1ccc41787b6a1a71b0c1aa50d190321dbe417876ea19b18cc01d826ea19343246c390cd1b7d433e1e98dc4a19b0d741b58dc51b7237641e990cb8c861b0c1aa801104f94326027827d0c1a190c6df8dd906be37146dc90c787a605e41aa50c58622360a400c71d1002181a861c679056d430634387791066205285fc3cd069e0d44008860d04f942f61be8dd31bb218a485dc6490cb10476422875e8237046c00b811ca173030c2e850b7817a19cc15d50b58ca619b435350b39b5236d41828daea10f17ac8434d09816e0b5c0764d079a12341c2c64c219842308c2c650b184c60f741aa8619056942be33d82b6a15b0fc4855c7030e02188a854d077048e429e1098028a14b114c22a828a8917192c1424485891615d424250a3883a153c3208444a14319dc33a85d0a13f16940fc509d8b4a07ea3ecc7f10cc320ec3ec465f8cc217e432f509b8426031284cc5df0a86087484bc7db10621d5a84ac5d9043a424e2f890918eaa423e41d87f0a11b123c25a508b834a07e2844c56d0e1d421e22884fca10b125426d50838cf20aea840c75f108a1d2a83fc5a703f541f6387907b8ece1fe44265079840e0f120fec3eb05720f6c2e841f383fa15e40f943eb87b2030415c43e987d6173c1f45077839608441235075840241ba839c215048141c62c885d30be541be0df822aa0db175428984b48bdf16642f7506b816a02e42e850698c3a182c027827ca0cf05e41a9506584aa09aa831c04901dd) (ReplayFast.packedGroup 6 0x85412351f3840e47128e9c5cd09c50ea62eb91d2874f0e9c2c583a8a3e31d6c3fc883ea0fb41f411551ef839247b62d081f6a2b717b48ad51eba22e103a8f4c5a12349479e050909ca3cb081c3fb51e3812a022401451e190761e728efc52d084a15023c8c8450f211f8642287e10add47768b684108f5f1ec43d751db90961f5641087d4a3b301f40f051d78316077a8eac49509ed474e38791d1a2ca17ca197c32f20f115560d28554a39f0cec1c351cd86d607728e5c5350ba147268358028a38f148427e51c58312087a8e1c56b03b945de03e81dca203080410f910122ed470610f9101108546fe1088028a35746ac83751bd8b2e14542f851bb8bb245428dcd151037246de3fd822b0ed31ec43b447f78fde1fdc42287f90f36210c3d683c70e220c24207479390621e4a8dac5d90b3245440ef91b38fe646c6418874ea35f1bcc3788622a35b450c8d5d07b22b91d7e3d287ad108a1fe43af87f7045616ac2f95119a23208aa8a6d14d22b9445e88b8842a33317648cc517fa2fe1d7a8b5c0490352007c07a50c98a6243223b3c76722d6103a8d4c3152009469e08784f8a34b14c42f38554a34740c41b38f9aa34314c42aa4551885e15428a1c1bf2285467e3d6911f045946762988550a3371fe43fb434f82f20d3a8ccc59922df45bc2f95197840e087a8cac7550e99464e10081b9222608aa8c8d08103bd463e0dc9142a31b073c8c5c4550b19462618f840ea30f0edc2065185876e10428c1c0fd045d1b7636e86e10c4544a60c5852d225146062d381f6a2ff21143f7517d8be645ee3f79179908a45de3af8843225545d62d39124a2e7084c083823ea2e341c48b7c40d22db1fdc8b5c7f90f5945a68389167a2ba45963f79163908a210a8b0c6f503a20cec1d5515f8fde41c2897c5e5225d4576377870ea2b70ffc0e89072a2b30ee420651578b561c228aac5f322a7157c38751518b3217ca8a7c70f229b210c42287a5081920e62eb8709226a20e42af883b22971fc42f951498dde44d28a3c4510911451641d8838a2870834115483d907a1f6c2a251418fe241c289fc7df0ff244f641f8708a277033403e8d74a2731c2484790708fb720c43ed51378a5a16442a287d920e144d6384870f226720e4898c83b108d44be3848839107644b63b088472257422411551298a8a1f6c4188757043d449e38485f3211f423c41c5125839207da891c5310dbe428431151218d9a1c2288fc7f90ecd4476848821e8eab20ec3aa511ba0ea4466206875f222f21143d25115840241d4889c21f22231d7c880c8450ea543fe0e2907284d700fc13550fb8bce10bc2a94777816e430a30ec0810eee20cc394448b8de6122a0bec6190c3a05f41aa50f7809203d2878c0b701d943be3a8876aa17f050c07645498a921db26e7c0c10ba103de0fe829b1b9e43c485f40f381e6003c07b50dd8ca619e486e828aa1c719cc15a43a1838a0e8420050bd84c642f285fc39f080542f60bc837921a542ce11d8400a1471bd46ecc5a30dfd375e05e82b69bab105c259842c9ba7174483584c301e93746863876a8f771fb43dd4db9898a13642e84db588a612226d7c1791b0f01240d44d7b8c961972603c4d50ba1283622a8028905b105c29f842a8f0b098c3088619051600641ab477984c6005c00f828b0c260d5a38ec0ab024a035238cc59d0b1919ae028854f0361122e32a858c85cf014485141fd85ce301c87f90f71b7236bc6da8dcf071e0c1c6c1866b04e6374c12c81fd091642f46e283bf05e60bc46ea8d7b0cd2189c05682a90ef21dec38c871d102a1e24343833521d21af46c391011bb119ae6038daf0f0a19a43358dd50d52375a392c72510591e166e287851ba218046038daf04b207f424582e71b6a0c1c87f8dcf1b060e3c87b8db922260c7c85e8d99141a0efc0a083351af61e24056871d21dd1e166e886010bf2374c6038daf04b2122c1b7837b06fa36e46c38dd902e243fc1c783370f0a1c64404882321c6197a6e8cdcf1b8a42cc6e98c071b5e09640fe848b05ce36d412e90bf1b720c2418390ff1bae360c1c790fb222642f418f8d99077e283435481411baa35ec31391051ba2014c322827ca1f7301c6d7825909160dec1be8d871bb205c435e90fb2221444e0fe848b16ad44466e9862909162024411865d21c71b6422f90e2a17f0e7c85f480d905e203287fd0b3180e36bc1738db504ba43fa887c219042e00a287fc309060e375c6c1865300da0a2a859cc0705ce42ca879c17903511cc641a87308e2f1c5c00550bd9b32302611d8406980f0b9c6e78dc5079e43cc12e82b50ce619e435d44e580da0adc308828a87d7095c1c8833483fb0b9c6da825d057a07f4305863f1baa0b3c1618d7b09ca36ba0fecdc5057a0b9c6da90c51b0e0fac0158035007a35ec6e88c071baa0b0c0fe8dae980f135c85e41fd84ba301c60480b703fa03d21f5c2bd218a361c1738db504ba0fac6ea82cf058635ec6d7804b016e09f487f80f4a21719ec2e850ff86de36e41be8dd9016e09746038c09221614fc87f510b8946375431780b7091609746038c090e3e43e487fcdd103fb135426181fd0cf617441ec82b2904f209c417881887d70af48628d87091609741f58d7b009609f41be836f1bb236e487f90bd0946135c6e886350e3e43e285ed0c51b0e)) (q (ReplayFast.packedGroup 6 0x17bc12687ef0fa24a0494581d7037a06dc5af926d23ea39e45b28207212a02ac8e3d1c701ad4a2e935927716ce2b04126928114ce17bc3f991b10fe21d543f787d10bce448c0ef9289a50e4a145ab5287876a47cc5af8b6524da47d2942c59f25071b8c9215281888e11245b5810f24ff125427c527d8dce1bfa93bc42f0909448e2cf81810312448c8d0526b96de49ac5608a6716da062c2ef85950bde09343f787f10fe61f443aa91b103ba15ac0de8b5f24da49ce8fa926fa47e2d92935cac114ce2db42ef859500ee49bc5b4927302c249dc5b48a6716da062c2ef85950fe21984910854524d610943668b6724f7168c24392798b0e1bfa939cac114ce062c2ef859524e6488433087f124ef17c45b75275840248b2939c423084a12145b3526f8a4e2dbc03b8ac114ce2db40c585df0b2a14b42f7824d0fde1fc43309221084612145b3846124de031c0a09095040e2d948fa8b5f037a49c637787e0a4df2b04533818b0b2a177c2f787f10cc2488403b8423090a2d9c2308ac114ce177c2f787ef0fa20934936832b02cd49b607c810f16d61a84277526b96da299c2119221031a2d5c926c29f04f209dc6df51c780161cca8e2d0e5053d463637a86fea2731144240513780c601a427c51298d321c42891c6e316ad441602180470aa54406034858ca1d310e48ce50e38d9a43760c08556a19b114c31150a98d9a1a0438350998912121492d8447085e2dac5b4848f0a0a1a84274508b839a00a26eac6db224521162d0924c907718c488248358bae44e2419c5e5220120be2ef91288e3f0d7c38f48258bda42a2410c52d2131207e2e99136902f17948e248138bd6471a135c63904d520162f6918c89cb0984272480384c2438a3ffc6311ba91ff613090dc8ff3096c87447ed84aa43323d8c5a121150cde12d8336866b096c19a433984b60ce2199c25b06650aa612c82a88853105c214442b882e10aa216c417085909a612a826884df095413745458a5a15122a0c52d0a8109b612a826c84cf095413347a18f621e822d8c7f90b611f163fc87c48e7b1fe439e475b8ff21d6a005c82f00151f8e41a87e28fd720d441247b5906a1ed23a1c8350e851db641a876c8fd320d440b47cd90421f3239dc8210e751f1e41d87c68f9720ec3e547c9908a1f223cdc8450f351e8e3d188128f7b1e8c3de444f8fda113a396c7ed0e591e6640f87988e8b207c3a247e790661f9a3dfc8330f7d1c5e41987168c0f200c30347e78ffa181a3f2c8050c0d1f8e3ff86068b631fac2d847c98fce16c23e3c7e90b6115be3f1856e8f8b1f942b744938f92124a3dfc7c509251c6e3e38492889f1efc227400b8e36002a934c64b050b095c14245518b3a179c2a85267838a09021a7c263069d43fe2f690fea1f300f487c4dd784c2375a3bbc2610eed42de13090b6a1a7098c86950cb86ee432a6d4c3771b51429612f90a4a15f0984857508384c2420a13ec25d04f910f620e843c8887107422146cb8a6a1b2a0bfc53702fd0a2e12f828a8567098415945598a6215622a9c5310aa5155e298855689431084250443f883a10fa220c41d088113e62f584f888bb107c22e42bb84c20aea15ac26105690ae613082b8856f098415b44fb8bd613ea27bc5eb09ed13f62f584fc89ff17ac27f4da583fa36921aac26306a90d5e131835686a7098c1a9435184c60d42833c26320cd49960e4907e848b17b4122423f8bda08fa839c5ed20e509062f68240848717b412151f587fe47d283bc5ed20ed498e0e181f4848f17b4123526188a6163292fc22924bb16bc275525b88a2147c2445259803206ba92bc49509c11c9e39387faa4631404291851d24622da292ac5eb08a21632929c70924a31b3437f524f86d60db47c9524d83ee07ec0ce91e2a2e717b48b9524b87fe07441d5483d8dae20f2924c201043d491e8ea92458d9a490e37f92418dce0ea291fc5e5232d48f610091aaa47720fc3e7c7f90f9d20f629685e5107948e61c3832d078947562f287088e1b164c2398475088e15a422484250e1a2dac5b486990a32475291bc1c903f120f63848193107948d6083810b005148ce21a8622a46342345b5522f834a47ba916c1b9045548ae2ef818b232d48662849218a22f06040fb440ba22e102a418c7a5081d1f0e41887c28a8714b40c59197212e150a0edd1b303b51d3e3a788310f521032914c7fb232e1d763d8875ca44f16649134843908a210c3875227840e17643fb85f28f1320bc3c451318dde0cbc3cec70f22621e72912c5d9040e45f68be85610abe41f2905d20b1421469e2f684510a3e469a911c0e7005148862968542a43f0334110521d8b8a163290dc7550f4d48662248472a42f064c10f521586ca087a390c00b0fda1c82909c5d9040246e2861c261218548460dc81dea41f060410f520d8a5a06042a2520b96d203cc06685131c0148260e48b5ea40f16240fa47df8ff21f7a39fc7b10e7d1f4642287d0a1d7010407641e384c243aa0edc1e30ac2076a902c1df23621ea22a8c5310aa143ee29890faa40703341125201830207fc10f44118f4a10428ebc59523ad47fe0e285ed049208fc0fd81f7020e066c8f151fd8a3a421a8fdc18b043d15562988554a33f0c7c07e919f081d47e68a287a6a3ef17940c491c5232a077a0cfc1a7033e00a28fac5ed03a2) (q (ReplayFast.packedGroup 6 0x1c2223acac114ce062c5b785d90b322dac2f787f10cc21514533807914224b545b3807d08e94b5636685a325954a9e02684408f8b06f437787c5109a1c52936d2a710952dae28080791422175c28a85130a1a2d9c5b48b6b08a2125493684f6a5a713a4968d1db0e294b3e8ad8b16a4ef148c93b52cd816603c223ac5dd14ce1b343698b6f0be21fbc3f991630f8646c496585a316ce24b423a52cba4862dba946c51d2519470e3e1847088eb11d4239853f238549be2d185890b16121c93786fea59317740c686d70a894b1e2e584e2a58b0a2437c8656a58703e412352c180c6029a95fc0a7257b00640d452bb8faa1d928c5c06b23154836366920ca573012407652b7892e188a95ac6f7067e1b2a959c43709054ac68b1915ca55f188c956c49b0d4613da955c33b23ea0fb41f487031bad4aa63f4880aa54f1f5427652a587ce1742951c215048d4a8602180a6a53f007c0d4529d886e1212949c1cd2525430e05e90c2a53742048ae529980f2094a94bc56b08e14a563508712a523108c26f528d88a213e2937c6cd24dd4a2624c84dc92631124275492d926224b41d487110dda1ba4943c69b0fc719643f1880aa503011c21f526f884615028dfc4970ba1422e05980f483a7074c8455081909a324e88f822e8fb31f642a0421d8fde0474114407980f22dbc2808a670bae49bc10e807701462d9c284850f16d62da424a91bf1582175c2cc928101f2043c58b81b9040207748408228843b01e4195850114ce05b40b580c701f2324c5b59095021e2d9c58b850f03722da4560914b040208748888228a50313ec34c85f30fde1fcc8b191b10e2a15b40ee526f96de175c6498b6b00f242545b3850f16d2125453385990a02093408784fb24db1a648e8d1d10e2146fe560914b83162db42f39122a12b028c2d1925a9927299c2cc80790a0214242828b6716d2028c242927708462db464992211d8319848a54c93814601e42809277251124ce3e687dc925f13bc8ed871088c7488433087f10be1075e2d8884c81ef072c014407994ce2dbc2cc81d701ee24bc499846319261fcc8d8807900ee022c04b814b03ba06d40dc8b1722e646fc11f407996de118c5608a6719261fc43aa80f700f206f40dc8b5f162e456c937407996de118c7608b6d15821764533859903ae324c3f991b10fe21d543f787d101ee07740ef9095162e149c03c852916ce49b4371854f07fa3d142358f48a4db167c5b38b69247e2d9410a85210dfe2dac2c58449091e49b411f40c9848a01ee11f8215080501e65b4859f03ae03dc5338931125a48fc5b2915b16be0ed45ab86e30aae14a45b390e500f601e474782670ed6089410f80c904061c5a84acac114ce324c3f7811d0b3203dc1008229212a03e4063832b02c53b06533859903ae324c3f88661158217642a286cd2442108c93d8b67084a149c5b44c938b3217da231cb6f0302299c2cc81d7158217bc0c581890fe62db45ab87c30b3e448c37185e70aae108c294852106562d9c8728b6b053e112403b847083af4a4407b8e9f250e2db45338b6f0b3224bc4998ac10bb217bc3f887f30eaa46c40eb8d9903ba022c0da81bd03722d7c58b915b22e62d940cf91f316ad075e07b8b6f14ce16649489281250e2db456081d70bde1fbc08e8077251a2c5c3f88755247e2d948ad8b5f076a2d5c2cf86e31d82324c231927d0fc1118e5b384631eb14a4e19e817ea52303dc533928103b206046cc80a316ce025c9438b6d16de16642cf85d70be21fcc3e18ac1224606242f38b570dc6155c21190e5088211c423a8edf0c4a112c13487750f461962947c64108814a1e5b7928f250e174c53385990be21fbc3f99163236242240ee528fa50e2dbc2e98a670b3203dc03b85f10fe219849108423090a2d9c2358f58a51b080484a8229018e03e40b2528b892a13da944cb6d250f299c0c58ac08a9341942a48322a50717c43ec8544a50303dc79d5279839605fa939c653051549b607c84eaa4d743941c647e58e421f928e2c147012e209287ac28721e94266029864504f9417e3f785f69cf3123c27440f781ee2dba230c755102d03de07b816102be053c230926b1582299c2cc85ef049a1fc43f98755236239e482f81dc8bdf17642f740f796de2b042f2846114ce16642f7824d0fde1fc43f987d10eaa46c407b81dd0ad649b482f40f794ce2b0493585e50bde1fcc3e1859908c2167c0c0818922462d5c2db85e70dc6155c2118ec116ce43942388389088e112407b8b6b028e13e2760c0a324f21222230cb6f158249ac23081611d82053c2cf8a670bb216642f7824d0fde1fc43f987d10eaa46c482f81df0a5214845b38b6b08924a0a82fca67037a49cc5af4ec180ee39e62cf8a67030206248918b570bce1b8c2ab8529238911865338b6f0b3239e4560926b0bca01dc2cf8a670bde1fbc3e89281065611840eb81bd16be1bd4760829f0dfe013c37186df04f911861958ac124d639e41268a670bca17bc3f787d125021fcc8d8807703be0a7c84c8b6721ca4a1c230846320bd4a1e2f285ef0fe21d543f787d125114a0e943928316ad42662cf9098a50301dc2cf8a67030206245ab86e30aae0cac14f909921c939e6560926b0bca01dc533927716ce166c5b78a6724d601dc93b8b6700f601e456085e72246128c0908931125a) (ReplayFast.packedGroup 6 0x466c274855d0be14ef62d08095034607d29ddce231efa0b4480153b9856a0aec05b830287d71af41f553b785ba012c07a53b582a2057c26e53b38026008407653b19f3a38e41659000a75f0e340bc8356a3e74ebc8f98e1d058e38428f9c2c923e54ebe71d8f9f058a3f729d6c2c920a94eae007801f03554a0e2c89282a7531cfc3fd53a79f3638dc1658ffea3e70b447b650118eaa086a7ddc67905693e461638ea29d774c248f94eb7a0d64dec0764ea79d6e3aec7c8836b1d4d3aee1b483671d753ade8088eb706da3e2270fcfbb1c1a0afc70f4fbb858a0b047bc4e199c323eec1658f6896bf01240d842258ca62d7a10dc21b0b5608929d2c4ed274716a42f853a18baa17c29cfc113273b0444014539b816603ba9ccc0f9036a08fa9cbc8110cb54e5602780530aa54e4e8b385f2a7231674992538da33a4e348d0538fa34246740bc938d80a206a29c5c52909114e2629490e4a70f122c1455385819a144409c5383a0ee073c12388250b9a4e0622c84f8839f16240e784f926ff127401450fb8b3a43ea9bec30b1df14dee024804d0aa548d63508449091e4b4a853d363246a4d8c1228243039e429a9bcc097011600a2999c04b26654dde0598118a6eb426414c5373814605aa9b8c65b26df1e8c3ba517f837e08048bf822aa6db172c26d536b842a090a9b4c5790b12121a837d17f20dd4d9e22c810d09f14d960519344a6c708440e58240a6c31b5c40f4ec18ba63b029afd2cb085149e61089278a6bb196c040935b8e5a20429acc1bd23694d5e10885d0a6ab010407753538a0a4d4624784eca69f034c6f6534d863a388a07bc1cf01ed46460c58595040246429a5c6a11cb112ee2ed8425097546460df919120dd4d2689f85448e671dbc39953478d0a1c2a9a2c52909094cfe99f9347268a3efa9a3c2bf059638729a2c2c51c454cfe7be933f1ed94d0e15f82cd1fb94d061639002a67f0b047085259801a496299ec04f2677190c13e533980a236fa8b2c71322ca17c254ec5910b2a164c54e53378dde4cd698c85f0a66718fc17a827ca663043c11f41df837a077a997c42524411b1e3639066a65b0fb485783e8a6570b940f15329855a188a993c2070bca08826edcddb1afa04bc725532588a2147424453238ebe1032990c3b523ed46d60c491b4a63f1e3c40e8686a60f0624983531d837e460a98dd1b123ad4c6642187eea2831d6c3cf41b38eaa45020d6c1b3002206b298bc18b23694c562d18480a6271d5491f53118a4e059a987c7c90ea54c3602580ec895312a43e44801817a00a238dc8010e35139605e84e4a617062c2ef8201223b44748dd5309a12246ea983c3b503bd4c1605b82b6a607146427d5301808e36fa97fd19b20e14bf62e985f0a2ff45fc83852fb863204f297cc6ef07514bde36b8708a5eb19f406182b6a5e71e4c424915ca5e308348be52ef8c7e4bb6025827ca5d718ec33686228f6f1edc214422981fe08a2965c7bd0ee92dbe31e844096cf084c088823e96af0804115493388ba163225dc541126612ea508c753023a1f445ab82288f43190421e4427878a1e84420407980f2109c2d08b6f0bae28445b385970be61fc48a287090d9a4b2a8a5d249212217ca508ca1100f2109c2d080a503e642742c4858b090e448e2a786fe96d3466c2f94ac1816603b2508cb6f0bae28445b385970be61fc48a28079084e16848909242942301e40528b6f0bae109c2d092771582452c5b4920b030228443aa875b0fe220fc2fa912325d3140458bc5870911284603c9249044a2c5c066824914214b9e0e481faa5cb114427b52e3a2e62112970c08f038e07d296fc7f125bb451438452db811e071c90552d9891e1f2296ac04d087d49162c581f6a41317342705103809a19042214b6d889239e2213cb6f16da109a231c5d30b22143c21284629d833b042a25085888618f42704b6d80f2169c5b690710fe219845b685d303021644922854496bf01b41454427884e2dbc5b6807922ea45a45af492d8a324212386c7e7220517be33387c8884f2dbc2f78b672412284428a8b6d20e21fcc3e187f10cc21fbc8b185d30b2201e412785ed038a482c03b84270e1a1504314892c884f17b428a90710fe61f0c3f791630e1a109c83887ef22c61644496520996da41c43f7811d00f209245609209162d4b3e8bf85f0a41301e4100809f24114a6604f81faa4df0d2436552318aea16240fc520980f2482c8379208a417169c0fc52038c8a36fa8a5c5a50b1207142448529049d448e03c85a524a52dae2c581fa8feb1f543fa4b65838a07ea5abc56b09d517be5b78b6d00f202942e985910be61fc433085ef0302151491086cd084649ea533c6f106a117be937909e88eb019c14b407994ce2b0403c8a1116de16645b585ef0fe646c43f887552532480c5b3807d08ea48fc0ee8b65037a4b3a23aca6700f228445608b6f16ce01f423a8b6d0b3e17bc3fd873f2532452c0c4912316d2482c5ab85b7019a14ac37181390dfe1ab407c858709fd480e5338ac100f228445b7859916d617bc3f887cb0eaa176491892d524062da2918c47516da167c5608b6f0bb24a6403c8a1114ce06048a5818916d2482c5ab80cd0dc648c496bc4230aad4b565338ac116de17bc3f8847516da4b542a852cf83724b3c5af52d58d9a45145608b6f0bb2)))) (q (q (ReplayFast.packedGroup 6 0xca49fa42d985b209c417282bd18ea30e43578ca29873327c3328c3899674fd46464ca98bae123c2828c2ba77e1c425f7c59717a905ce0b98c2b09530bbc69743338e6603520b9cca90666160c2c2817307550cce1c782e504e20af41ac85ed19664fa43b88799049a07541dd8d1082e717b420383bf05de4fc41c78ca904e20b9415e83590b0616141c18385075a06049f393f5024232e45f78c45006e4fa4055876b0ee61d4439a833301ae03540b984a30bc6087c1738753095234d2668c66521a132a61778c8a98731ae486884b1192d30ae2f684089843170c2e085830b0a17b41f683ad0811302e0cd824c98071fbc08e8105045930060a381f885df09c41774bfb880e0eaa177c2ef07ea17b42038cbc85df0b9406382bd06b2099401b93e90ee61cb45fd8c0318020c9c17e868105de302c61f4c018bd617b4a038c0305ca09941fa80c705fa30846008c2a98070fd416a8c031841302e2f68059024601fc0ea824d1901300e1fa85ed080e300c6ab908327fe02f466a830b1891300e187830d18924f9c66a4bfb85ca0fd46018bfb015202ac2f6840719a23122601c5ed080e300a5fdc2e5018e09946058681006e0d6415e93e90ee61cd41fa8c391a8a0bf45fd85ed195202f42038d0b094612c42598d4b1a9211f41fa85ed080e4fb46a44d0b8bda035c0908125049e30c2654c35927d21dcc39a80370bd617b465480d70242049412793eb186132a625184b1096632a46ad80471ac6342c6a7c45f0882182c15d4d0ba7c2420c6b34ca98966128c654845f08fa35749f090831ac132a62f585ed0a56052c203908318920c3c6ab4bfb85ca00dc1ac82bd27d21dcc39a8c0b07ea30e46a285eb0b02160c2c2857317f6353c65484a3096212cc6858d0708fa14ac0af8c80a7db160c2b9800f0882354e32086fe995317b465480d69a9f02a40558cd1187d351616a8bf919d231f261cc68104ca031c2f682a105fa101c6018c3918920c441488cd4987317ac2f681490235302e1778c391a1a302c64f8ce98bda05741274c3985ca0bbc61c80ad06b20af49f487730e6a00dc2c085830b0a17b42b982ed17f633a406b84a31902093412780950142057c68584af16de341a674c5ed195304841278c80987330e417182ed19b930e668682d519f10bbe1fa8c01185617b41774c2b8bda0b8c2038ce898030b9460080c704ca0c6415082fd061217ac6ab8305216a3352600c3f517e90bbe2038d5285cb0b941fa85810b0616142f6857318020bbc17283f505d630866828bf58bda101a177c2e507ea2fd417785ed080e17ac2f68ce9060e0c14624940919a930062038c2097eb0b84177c5ed080e308a172cca904e20af41ac85eb05de0c646158bf50062099c3ba87a318020b941818c2d0ce630a431686a70d56191c61e8c2685cb0bbc6158bf5195209c460082e5187131e602e828485cb19e42f586a70c8e02dc84193ff06b20af401882670eea1e8c1724c3d88da196a172c2e50b0616142f68c3d08120f741d64c3d9aa6503c6a74c3998563512600c31905f60be42f585ed187202cc08f811b00da050463c830518f92fd661582ef063209c42f585ed18020bec17c8c390166305408f8bf900da0c145fa4c398bd633f485a93ed187a0c1461c53ed860e4fb267eccfd060e315a60ac5eb0bda5012600cc2b05de30041728c2d17e217ac2f690b5182a0c2c60680bd2819300661582ef063209c418180b71801503e319865899a317ac2f6940c980317ac2f68d4518024ffc668830b188a5036031811e98570bbc615940d061a0c3c62285eb0bda046c0a093e718f150361778ccb18554dc6316864926e209a2a05c6490cb5332e2f585ed06120c341878ccb187a502603680b3023d500609080ee98570bbc18c827105f20c341878c1527ce3032177cca904e20af41ac85810b0616142f685731a060bbc3b58775220e2074a0082d905ae30ac6108633281230549ff8c2d0cca10241cf8383070a30ac2df85b30d721a1c61384e1095a0b9c612540985ae17b4a048c0d00c230a4934838f081150262f585ed280f0ca408d54019a0617ac2f693f1184633a43578d57062a500462453f18bda4fc42045405827e046aa01c06700510bbe15e82690c5a18cc6b482ef185150060a1811aa7e34fc42034ca984e232a46098cad0bda31d41278157028232bc1838c34998f054414f4ca984e2304c16b8caf19524f9c61a93ff061e331a9ffc5eb27dd32a616b85eb0bda32a461a811b028231d2654cca9061632ba9f7c67927dd4ff605e9082a7f707e412653f98bea17dc2d493f8a7e3170c2e093f0a7f3157427553f78242093a9fac5ed049d4fce37193c8a5fb164497e53f186760fc29f7c6530d4d4f6e25693daa7db0c2c66553eb80c6045a9f4c03704cd4f9e2f585ed27cb02f4036811e872f0d9c7d14395872e15b41ca53e380e601b427c50d18c664f7c8688686a7c31924316937127bf00dc83253dd88fa43922fcc5f90bfe1a1a9edc02f08d243e49ecc08127af1ef439753d58d421c429e9c9cb139200a29e8c6c306a54e6e020813f27354f3e352845709ed4f362f384950a321a3c21c84daa797044484d53c98b4e463225dc59309754f1e2cb85090be14f162cb85f6a787148419486baa7832a442a88a92a36f15742b591b70be14efe425884d0faa) (ReplayFast.packedGroup 6 0x507634082fea837148427d5397823a4c7238cc5eb08a21c6220cc419272d11d623a829ea8331a2c311447588ea029aa0bc685019e12da99cc63d267150562288c808fb3143c21287d90be1504e033828aa82309741c1540f85460f1aa04c5d522a1501e8fc840ea7f700340078114a5774aec27553f58572182c13e53f1883e14cc2c653eba7d6141458153ed81be039401452638b42067493153eb8a06143c58853e7868205fe0e1817ea48b15dc92253e184c6097c1d653cb8afa14d41aa83ac9a5f072469781faa40f3ff4803853f1d6923be2ba9206810f23bc4798028810b232c4638028800302140008086a6a31c4c8ed9350a76f08343e4529983924a629bfc907121600a29b9c52926e54dbe2e6823ea65f176c99750d185a243429b4c5d92725487e2f1921ea60f06f4983529b837e4a6a9a0c6d710690fae1af83eaa507174c941439786d60e5a924c2bf26811efe2ec92488927106c3df444f8836124a20cc419089d44be100912e98b7190462d533d893a4f2a995c0b7276d4c0605e82b2a5931654964426b84aa09aa3ffc0390ffd47761c0933c87930cb41e482a105fe0dbc17e4d49832635228a5c3c50f3e478488f8847196543be27e84fb08b24dfa38cc5310e3113a6284844909d13b0e2c485790d5a1222756c0a50f61374610a823e9a9709240e281fb22e6478a6a4c5d30b22452a6a2c5990b2a27626a0c58b0dfd34be2bb83ac9a1f149c26e4d0b8dae4d22682c525195933f60f3858c99bb3a9c761835b1d5933462948cac997b4da484e4cb3841a44aa1f0c3e10ba112ee28884ba995f4ee417d49c79ffa39ec1838fd6937f271c282850f137d271e4e38509137932b620e841f014216942414ca3883a107c98a4c9f8b3e154a64dc5a70a66107c37a81c90b1932361fa827107093206084849d09f131f628e913898b7153c221482f8b2a20ba62bd1672375314e052829e989b1fbc624d16327a930fe6408c31061e328a254c4a919ba343c18a8c3e9827340c6098ce4888b013431e8444988b28e45ee851117ad302e26490e498030034007811e940304143508c5682e74fac60f415d9402322c0ae8c0b0c36280460081730b86170462282b707e1311650093ed1a5d05765008d2f02ba02dc9f84c0b981628046978c01188a05742c285ed0ae64fd40a88141189200a402493fa989316042c285ed00ea0a1c2044c0b9802170c2c285ed0682302c0bf4c458b86170461cc26304c20fc261ac0b72655305667282c71a8128060ae83590b0615cc37f837d06fe28046598c150d6a1abc63a8c9f1936316c6518633007619249b74c1582ba30042b985830dfe0dfc5008cb306fa0a7c60a8c8d079e308e6408c31060e31f2177c2ef190130868778338980b11b42338c04980317b42038c0098270afc65c4c119a82340c1668cb8980350246974b718dba1bfa500c5850bda15cc67e81f6852b4774838415d940205745b88c11052a30fc62282cb186a0df46a4429598222dc414a815d180234bc2c185731a0a0b2ca068cbc980305cc2e185c10bda304c6008d0b1872501a600c5850bda15cc6004c1196e20a540ae8a0102e616142f68573181a307c6118c1318030dec1268c01049d2dc65b882950bda352c1274b71852a2804656429582ba05cc6088b7119023514645415d940205746188c11191a322c1ac85eb0b0616142f685730812101c19d83ad050e0efc1e7825f0512047c63e802301521bfc36e837d0cc631d41548dd127d105762f585ed052a308414a8a01189230340ae8c350d6a1ae462986af189a12c46688c56852b4c0450093e1188a342ca038d2f0b8617042f6829518730dd45fa83f127ce30e42044295852a4fc2656d3f5029a3112610c14d0235306635e83389827304c6108c19195e0b0469a8cac98330b2c1628d3519b9304e60d8c13057e307c69a8c189a23307c610cc21197133a601b8d1098430b2c681415d99d24fd40ae940706ea2fd41468c2099d316142f6857306f633a2a06c37d0dfd50260b983faa80b1a6435d53018b0615cc37f837d26012806500940527ea17b46b385830ae6501c1c086fea80f16142f6857327f5501650093e126034fd42f69300a7ff027c14f53ed8bda2fd419d840899d3093467481f8a7d732e41688d40a7c30cac9fa536f8cb24dbc1365301853e359e04f824c9ac71cb403f4d5781021cb43b94d4b82ba16142f6857327f60dfc6a44a019822355c5008b71991a352c6454a019402355c07c81730b7e16cc35c86b51a922dc40b284e10dc21b8c9804d5781f228040b48c8102e6322c64683fb079e1ab4177c2ef18f935262c185730dfd28066088c8b1a9232046ab8a01024e1ae464b4d579822322c6a48c81191a352e0b983fb079e1ad463e82c9193d35260b98125140235161608c7d191a34d61e783fa940305cc2f68a0113de284c648c2010bb245f25b8cc91182216fc2c085b30ae61ad435c8c9b0902327c2718c9708ce12cc5b84d11866609ba685c14727e933f6127815103f1335607f8c3099970e7c1c44c398b0616141d783ad18724fc2659c5ed049912a66658cfc85df0c2465142e580b2020214ac0bd05290b66091805900fd0a562f585ed27ce0a540a393ea82e705cc17782e5018e09c416c82f9095230e62f683dd080d0b6617782d927e20ca465942d985b2)) (q (ReplayFast.packedGroup 6 0xb2c71d556985a20b34711552f9f3e54bc9dd5567891624caab2c6ef0735558e33d82b4a32706248c951398a2e44e2ab0c5d50a2617d2aafc5d525b155760bb81a8aab714c429a86e4aab313bc2b48714a5a3162411f456b845e08b42b5856d0b5e4b4427842b98022003c1e982db057218641aa5557805a189c259955588d610a2aa9c39f044947ae8f5915ca3ff47fc1088d4aaaa31b5c685954f8abe44d2aa6c6731bad552e2ec85f2aa93062c8c9553b92ca540e0e486f527c153e68b1811d2a754e963b293a50faa157427754ab8bae17d2874c6df0b3e43a210bc2172a0550d62c894f8a65f14a4a55526f8dee49ba3c2c593265d19f633e94348ef30e7c1ee87790f0a0aea75bc5311d6d45f62eb917ca46b140c91a41cf8396073a990c1bd264120ee12c883aa24f175c893554786ee551636186e4aa87460c3f755418bae53f2a9fc20d22f110de05e8436aa7b4ac4a964d53808e354c221525d8a1a4972a9dd089045d54e628a93c4a4bf114c24045ad8b5a1f82275c50d01fe165c8de84490fde13ac3e8925e9087210c3d255378fde54d68b18710aa67190c372475f8f4a1d7c8b19088aa630ecc8a65183a2c604748449182aa5f0b3c708552d8fde17d28d9d1b303b954ae1e683aeaa5318ec3724439a67610e413e5527a1561bcc37f51cd884210742714e71a39a07826f2cde5025e39c2a92c5370a6a0d4aa91d3d5192621342b0919b28fd324e9ea884d020a324aa8fc74b236204743f9951eaa43466c88f951fa2a216ac916551d8b3206e437793930b5641f2a8dc5a324a554662cf91a4a4fb1b3493e525d8fa2047407f822f045a15ac92e5517837208baa8ac59928fd51862829460a2db45b42fb54158a3e5052a0fc04b283d544e1388382aa23028c14f550f8d26138424b9435064e0bfaa86c31b081d542e2eb870aa9e353c4426550983d60a72a83c1c917f554162eb8708aa070d1c0bf541184c65042a80c49509f553fe2eb947f29fb423c38554fb8e8a1ee2a7cc5d30a8153de24a851909c153d62918442a9e701dc0fc54f1a33617da981c495260551a629885eb092a14649e79468a9df10ec2a9528383024a0aa76c65b085253ae3da880aa747125428b92e489d71d9408e87d50fde4e8c2755469a79a51a2496c519092a4f3c2f58451255a472c34784311259472e31190ab23954e963b2811d0faa1fbc9d254e98a324a2aa73c4571025470e28491c3278d5346a688846a39315fc0e391c8a9cb115c2c653bf8baa4efaa71d0910f7d538634f87e496d715dc5b554df83161512a6ec0c70435536e0c087bea9b3004c01281a8a9af41ac07a548981460c94a4454d5a34215642ce90e4a9a712549b354d1a3c20f1a6dfc63d1b7d533e1638f02a99b00c4319826ca99705e4a64c04f0361531e21289cca98b4fb40b14c5b80a2316aa61c645088553060e48404a51f154c94791a0a97f2da43d6534b823e1a9c082934aa7cf066c9f340558b4a068c02a54bda41e46823b6c76d04d90ec6131825f07614dce195937287d3098c13083e8a9131494a4454bb830248faa5cc329079152de3498329060552d62f58495279a4f3c85585d126ce443aa59c0c7044552c608693eca95f498c01454ad8c7a18ec8ce54a98bca52a2a55c5870aee515aa54c685292e47c4385527f8a3649faa53d309264d529604f832b02d9528e21d84dca8bb1774a2e524d81464d94195924ca373175c8dc54a180c600a2a4fc52702d95276207921b0441208606684251041526e018826ca7cf085c9f35085a10a1372a4cc309078d208e3f38822a92f178c0698220a92b02249f68168a29708348a554938a4e137aa15c32d28551c8e0b88722887310e42ac54918a4e05a2a47c31b1e2d16c62d8879e8bfb0ce42fe826e8e471c8c3c6548d8642103a9bdc27114854a860658220a20b028c0b6443780da045202ac437220a4dec9ca80548ecf1d9c1154b6d8a062db292cd2592541522e2ee8708a91303a40b65487a80e1c22a42d16d28fd520e88785d0a387470c3f95481816605b2a3fc5d70be551f68f88220942303fc2478a110441467e100919ea8f7103c18383c6a8c7123ca31547984e20c0aa3bc271053d51d60529324a83f0b74a0f54738c7a10f2a38c1c928df029484f546d8bc24d1aa35c5e10e11128633e84a0a11b141c8465469a1561742a33c33b1919519615083c6a477439418144b9a47612e2a31c50709d551862b48e78941b107c506545f8d061f92a2ec18d1a1501d603a8028a8b7116c32b50878a3e421a03ac1d3050e022c086845900e9516615082f8a8af028c24454558c161a4415d82fca8a73e4c80783611d79109e2138708a8a30a2c22b865309fd513e329829ca89b0034078544b89fe1ab427c54498166510aa23c2dd07e151160e483aea887018c08a544188fa0a7ca1fc053240510fe21f90e5008e0a7a1e5c25904b60f2aa1ec27107194ebe9d78384a87702cc08a543982f20d52a1bc4590b1901c6038848aa86b030c15d543384ba098417c54318aee15e41d6542f8ce60aeaa16c6c10e0950ae3cd83c49e7f3cfc75181d91b390e9e1cf8356839b0e9c1d781cd06a9504e14b9413053d50a616b941ea84f19040268dbe8ae715cc2e853bf891e141435093bf0e25509622a8488a84714149d054218c7e09f2a0fc0b701e1) (q (ReplayFast.packedGroup 6 0x1740ec9634ac7f1cbc3d1865a8f731ee46fd4f659e220b1c7b2563d9eae0b1c7834f919f223a4ab1dcf0b058e3d7aa67d4cf1e9558e66ce82c91b1958de30c86e4ac6b19749ad80828c4b0af486286250c7e00b4146963305923d7c7ab87eb1dee192c02e865d101620443da872d0852033c04056339e1a3c2c7838ee72aae11ac32595c28fd73d7c2358f568f733d2c1648f028e8b0b047814199ac5e58ac15e8efd1bea0b1478b8ed30c7e431474a80350d2e19b479196331e4a066487280532406117ca1085391e3e0d641b786290c923c4c32d86bd10161fac36c4199857a3c5c1628ed30c7e431474a80350d2e58cc7928f1b0a7e58d451b80cb019e43e43dc874503322e541b58f1483330d641b7819902e23c4ab1ac2c51da63c5c15e863f218a4322b19c61906fa58a43728053008a14e478d8d8f1e3e18ac235842b2c6353ac32f562f857a03cab16c45f014d58ae15e962501e6588ab14c37d2675589e14781f2ac4b589416782c91df9589678682c11e41588e6fa8e05058637cab10c09f20fd587e1dc91b4ac3b1cd406b561b88a231f438c92ad2c3310d48d751f1a3e248fa83ec5670aca41f2659c8470ec232cab0bc63908564b2e965826aa3b7476c3c255a58d025692b0ac253049e07149515191876e4642b09c0f70b1913be224850b09dd24be350892ea82f123ca0b55a3ab464bf2a42d485081d4d1e2f29346ac234f1c35087ef22c61c52b07c18b244158361dc9198ac174c248cb51db8fae1f445b64e79a3b639e2b04c1b9040241f2952c27107110f961f292a4a9bf177ca6f56078b3e4672b02c1812c071b8ca8c56018aae060410d508d8bc603348464c49881a31243d2530f8bbe14b4103930f245557fe2e7823ea453062c2ec8599245217c28d0c19f234157f68f891d4a22717941008767268644bcaf9812506d6444c11655fb8ea61d548b187f122a9090610a81c504920902afcc6810e1557de0e282491ba157d62d391feabe708041108753023a458caf8d08916ad57be04d81f8abdb1c3caf5c84723c228ea508c201019a141c50855e98636471aaf3c09f03f157962ee85931a15578e2018f42abc3168c92a55df8baa14144f455dd8a0e49b2aaac1c323013ed62d184889d1718acaaa4e879fb63ed41888e7e9b073a2c6c1846b1d0d576e2f3842f09b5439e1af90e6abb3029484e55d78386066c8c041db83b617caaeac0b501dd40ae1ad902aaba7098c13083f2aba314d41aa55cf817e0462ae6cdf50246363a23dc1c7220101a623d806908b9526e31b949aa393070c8e453438402453c2b69118a2c30ffc8b052498b3e110a81bc157028608fa7b6cf6d268649247df4f6d9efa3e7c1618f6ca01f084c11f4ebda06e3af27c9cf9306be0da47c54f939f260d8c8075037a49e40daae5c6a325c957261d9911aa42f177c90b55c78b8a4952873c3bb21ce562aae2c02f0c5211ac29f842b2b8753ac32e55c18c660b449ef526d8d4204049368714ab7f1bd41d555bd8b320ea2addc1c9075556e68ba9265008606c2adbc6092b6b1b9437f5459840e4c9c1e380c728b1447610691b8985706c40fc4a3f8312447251bc877146d28ee103940e93d31a842478c2a90f30ecc2064877947e21dc43c95b113d228ec5148a3f10721b3443c88772b624f244f455b38b4e1bfaa5fd4bf081d2da62af8b68ab63175c2cc85f307521fbc3f887fb0dda1ba48b191450f5e1c443858709081a1a6c31783b91047208c36c52e98d9a475251dca3f0dde0ea42cb92e9147556be2b484f08ac71f1c3ea856309e156b68ea8181065a1b341c455aba37e188aad4c2ff06f60bf2ad3c2712b4b0a8417e52e98b4e175c052915d22922134366919b1bb24ba42fa51878bae1664a5f9186ab4755a43f7475f8f4a1d7c8b19152ab430edc8a6516d877216648b6840c906354d4418559f8afe15c40fc559da28a1c2aacdc68f0c45470e2cb84492385566607180eb005130862fd8603184209baacbce9b1e9e0dac79a5595895a11a4214478982b603ca2fec77b0ede1e242fe55938cd20aa2ac8c69309bd1c9639286d880f701ec204537dab1e3c8c9be8e58ab1f563c18783171dd1563e725830d1c8d406e18b8e569f47406c7558fa306ca3e2a80dd01b1d720d8c764501b86da0d8480d558d82e2065aac5c6bd066d5626316826cab0f0e4430041df876e077a8ecc59b23b1120e2d28a0d005202442415571821e1484ab8558580c64dda95dc211047d46de082822d236e4aea944c1c70492042c11f4055814216942f3842f21f6149402a8483033a283407092888823460c18f8410a9f7065ca7d842c80bf017c04155838c824a9aac0c37920cd55fe00c801f023155f625990d0aaf7174c2ea85d916150876100821d0be955e63aa87f10be94ea69d4813a8c03441c3a88c790c020cdaabbc62b08d600049eb8428aaeb424491f55738a6e14c40d85571838a45cc11f816b0422478a849c5e1019a424c993556f80b200b40918080987b189c3258c3caadb02f415d556b8a1a52aaa97c00f02314eee9dd952e8aab16842aa4c97a0363e8c1ad9036992b325464b85d08ecf08043b3840f0ada210aab4c7d122c65562aa4c5dd2a9151868b187d10d42518438a53f5993e1b9215cc36f05b60f4c15c8355003e4fd2754cea906ca3e5a9ddd5692776) (ReplayFast.packedGroup 6 0x1cb421484a305ca1bac02c808102421c9414680f31bdd1c960798df085cb002416183a11da63ba40cc828f02420b946c746eb8dd6362c1468d888dd70a441498ece8adf0af47698df51c96011453b44198c6200241648669058609641d082bd06220c4c20c852f0cb6202c3da8429094612b42b781991bea055478e456f852637bc722804102a64b32297c2bd1b12363c6ba8d7d00961e2220cc631082e017431288091016204488387e70f6a1cb463c852f2b2a3a2c2158083010206f437584a70b2a04ec39c873b0fa213b420c856e8c4b18c432e45178c62002416183a10d020af476c87b91e2e012c149828d1b2a3d24777803308d6192c1888e4d0166050c07884a32b863a2a21cc631006658c4342842880133c0c0048f070c6210e422f83a11da21a0415e85170c4a1fac149828d1e223c2c6c68ee70c9658cc32e95c51be6202c749804b1ead18961d08ed100123c1c318843908be145c34082bd2c4a588c02596291e223c2c32f880b0f6a189474987251b1a028c052962b0aa206b2312c03d1059145e702837b007a3a4a004c43908be0e8476882bd0c8a014c13e83591e02145c6c6828f1e163b9c313864b0cb63c0c404962906de441c3a88f111dfe1af400445179e020e847688053057a191421c845f0d02145c773828d2c4a3c2cb118f030cbe43144088e930e5a00bc0ec8ea28a2f0e847688053057a191413e83590872117c02e85171d2600bc0ec80830e52189477f836f1e0518960b895868a2f0e8476882bd0c8a392221cc3a11da20af428b8d8d08720a347738f010c4a3c1c32287411c934314781474180a60af4322827d0e82110ca8c90e48e830d640298645088614e462d83771d263bfc01781d902e25634ac387408c4b10e41d08ed11e160a34773864b0a2e189c3408f031b1a11ac0198423057a38143f58f111c92013c312865d1be6202c7abc7b50e4938161bd837d1d263c44702882c9e0b01749344e499d26363478081f303b20dac53a4e0586fa3c4429f836f1dfe1c7c7804439857a0e8476886812c4a588c0258f032c523c4431785171b1a10e4862837b0c8a3c2c783846b2c621c96019846b08563a2c29c84a30362007c87b4439857a0e8476886812c4a588c0258f032c523c4431785171b1a3a4c0178e051e0e4394a6184d50a7210e41ac836f1dfe3c040b886bd03b2065c39287489c0b00bc15e83a11da21a04b129623009639243de872f1e0207647028ea29c9300bc15e83a11da21a04b12962300963c0cb148f110c5e20b4702c46b1e15145e1d08ed10d020af402285172c4a3bf4b11828f1dce0c2c7248a77827e2b0228bc3a105263b421d0c2cd058e3bf41688df30a2e36340a980410d02533c13282bd1b5229dc1d0800500763a4c1bf837101e603b47b28eff003e38142a880a50355381600b80a70522075477384018722439a1d0ca7706b209946d482c70a2e36341688df3059a3bf43198681299e0af4136876b0eea441c3d1963b0742117c702865a8743054c02083a1014e005c07643a185223b9c0a9804101da02d40598e4900c249a41c783911dfe3c141e683a1047e100279fc4a30851381632582911dcd29de15e868107fa533a3bfc2bd07f9145e16382d11be60b3477e86330d02099415e807700621dfc7028da91e7e145c74980491eae3c24aca84690f7629dc3b980f301da09b400f849906d206c426d854d1e213d5e024815b01e603b425184cf003e06c40d485390b4210b40fd919d0f7607243b993d104da0d6c77f4f3f84ca1a043bf8e0500620b1c1688df3059a3bf43198359299a1dcc3dd95951e12056c79f8e8b1e153cfe15e8f31894603ca53bc1210286056c7248f0900b24f64aca477f8d020b1c53b877f1f2207647804f0d82e230623bfc2bd0d02533c16682c705a237cc53b804d006201dc77e86331eae09b43b587710efe3c34788837f1e7d3c363a881d51e620dc477f86bd1e1a14e40d5801f02de05dc0ba80ed2b160ce481b838f077e10047824f3183aa06b40d4853902f23bfc786c6bd0db129de16382d11be601340188077059a3bf43198681057a3cc47498f0d1eae09b43b9872d14ee01fa7abc3591e7e3d941b48f009e7f01342a78c5b036206b40e1909c9e630b1c1688df3059a3bf43198f3106b2145a798c04d00620af413687730e5a29dc03f8f0d824201340798ac1099639240958f0894ef01647248789816642fa28bc2651b520d9ca6687730e5a1eec0c0807703e6076401d82c705a237cc1668efd0c661a0415e85171eca1e24b1e804d14ee3a8e041800100b204845608e4894ef0b1c1688df30d020af431982cd1dfa00ec1b381d9299a1dcc3dd8f650f1258f453b84cb1e1211b47854a778d0a29da3c4d59521f23c2425187888a2f36a40ec8367299a1dcc39682c705a237cc3408f0b030201dc0f9803b057a145c22f846b08da58f478484cb2b05145e03b8083000229d402b805902423924560937701e6013428b84849c0b58f476e4da99dae0b1c78047eb857a4774321933b25da00ac02980451c0a5894b1c828d2c6a3c347518f570fd63d7c79f8ef704b202b420b864b00ba020c39491070e2e31e40b8838f1b523cc2b1ac2c91d263c1c7858f011dce11acaab81d900ba1ef439780829c0b37acb118e051bfe35d414686311c0637c46fc846b0c96))))) (q (q (q (ReplayFast.packedGroup 6 0x533c76c4da98dea36962f681d127e136862e385c10b19364e2cb92189b234ea42f84139844204e40ff92c29b1b05640794d8b8d2250626c4c63b0c45358e1b4949a9a5f4b7c8dd4cbd8c86551a63cc23b28851c6e224844b0e3531ce0928d7498e306c4006952e987b388470782bf1c353066059944d26ed1f363e684b496f706948f64b5ba2a651fa53bc1891d3128462cc92f8905b0c24820482b838a5882408d2ff1099203e42587d516d910ce244848508662832312c6252ac1202606695612122086a3f5c1a50aad1f860c091808f731bbc9df47b5aa6a457a3d9c40f0f0f53e418795348e8f0694b014743837e4bccab24741838a479a0ebc1d70e1d0b963779234832b0b940ca47398b3645da397d39526751ca612f825d052d1c962ef91fa8e3f161c37892ae8dd720a4ab3465d84021efc888822a8cb714dc9ab4625a122487a306c51909bd180636195808adf46540ee453d80864afa29dc0b320c514be0198e8a8a2f027c12743119f5e39bc1888fbe895b16bcad74195832a2af221cc599260d10062f3946887a317948c943c18a3a4b92172c18905c90ef625890d08743178c50842e583162d6a142c201037247da0cac18d03122b220b7c05908d60ef4040413b8c56119ca764009857a0e840b78ed900120ff202dc04d1ba500261d08009059205bc6f7805b1dba36a41618ed31db20af402f8edf032a04840a981431b123914151805902763b94172828506b200140178e8f06e2306476a4285850a020477083bd8e5e1e8c32f42e58f1e1e8c142865f1dc10a162368ee0827701641ac837306fe3b54747817103b200bc09d8d630f1904ee02c83390c0a04ec394807e832b0e8400482c902de37bc02d8edd009a3b6463a8c73057a03cc07684d520d60fec1e88eda82df016c004816f057a0b0c78d82c91bfe012c3c48e51051a0c44778416f8872002416482c307420af43228053218a09f4b14835906de05bc6fa8f151e4a3a54789862f0d7a065478e8f1f02e21af431782851b1e0a3c774864b0722196419b878710150a16236865f10121d447868199877e0fea0cac053057a191413e83590996439490193dd0332117c29c8d8f02421b640ec80010e5a20aa0b7c053057a191413e836f2c5243141648293051a05bc142805f1aea37e47038deb1bee06546f842859e763cb47ae8da51d3e0654779416f857a0a34322829300a609f41b79629218a05bc7508f611e5e366c79e8ef5032b07640b8840082df0af414686450526014c13e836f06b258a486282c9058605bc3758e911df63bac776846d0cbe076401781711012202c40787510e861e647868197032a0ef41e0853d293905be313864b02de364c6c28d9105ca1d1a0b7c64b08da017461e88091022441c3a8872d050a0a8c0b783911d323c347a0416f9e4e05bc74b443980b600241618681057a1ee47a28f171e6a191414992ed051a36547a48eef0c96017402f8f4708da30f44048811220e1cb414283911e520dd474d816f83b200bc041405f82b6132c079405b80b60e8402f8ee08277096405880590e2d017e02f803300ee016c28b863100120b2416182bd1e3e380c79e804b2c523d8409d90c506f618341468ef508723cbc1af8391095a06b48b581a90a72128c0b7842d0c021eca256cef51e7a3cbc1c88f6106be01dc2118cbd1a5e2dec2348f5902b603cc07684cf003e10640d8443982f2419ca1c81a9079a2daca22413b857a012cb148f611e7a00cc75081d906d604ec86d8f2e827714fc31881710d0a53ea02fc05b00120b0c02f8d9b05263c7a02fc05b07423b8202dc5170846002416482c307420af402d845f08d6119c02f84391da637bc09d80491582391418886ea8873013c8ee837b087237d46c78f1d02aa03cc07684cf002e007c05381b103de467221cc37b23ba013c1498d751b3204ec07980ed099e007c0d881a9083316848ce405f80b611ac00482c30742017c7478d8505263a52172c7510dd60e4415187f880bf0e84004805f00b6119c76f82c30d723b4a02fc05b08ce11ac318800905920b0c340805f0fd60b9420c8df51b1e3c740aa828f2c563ba4251864b21f21eec408865888330a4c35c8d9880bf016c235851700120b0c1be805f05cb3c941498da080bf016c23580090586017c6c982931e29017e28b836f00b6119c23580090592017c17282931ae90b9609d82e505263642172c53f007a18c415e871f1e6210b209dc15302b6366202fc53f007a016c233846b0c62002416482c30d0237d46c78f1d1e26055438f962b094610b202dc00905920e8415e805b005600cc02f86eb027637bc6c4815315820c44722413b80be1bac16482c305260c44297405f85920b0c7698d8f051e15bc1888ee880b7002416183a100b6192c02f8ed31dd20a3c21c8d8e80bf0e8402d864b08721baa02dc5170c62002416482c307420af4172805b1da637d42b7804b0a5e58a479295c50cba3a54405837b1ead016e17284190c62002416482bd00b60a346f88e470cba012c0598143101603c43da8f3e80b70e8417284190dd618c400482c90cd20b0c12c8da929da37bc72280b318e218c420b82bd094612b487b865b1d1e2024405881103b21f9c3da872d0002017c215808302761ba429d805b0fc21ce2172c63100120b241d082bd0622189440588110f6a) (ReplayFast.packedGroup 6 0x62c20e885116ae149c4c783fb0a123b1a453c4a901fe22a4682898f0b2e142446985670be21fbc3f891630eaa229c8ae8960914f169c6d4893729b62442254c8a90ace229c68284a911c624fe62693c68953327c45384a9126f326c2d981c90b4e10742109175276a07e2254cc9f127e343c45385a7193624dc30a861b0d4e008c00e811f0b6610742108d3b09ba136c61a84a89a7706042b3850129c617d249bc5b3083a108494c816102ae1372453c8a90ace24dc62688a6926f159c4548937189a17d2687c93f193e22a400a8027117234ec7238d0f111e247c49281ab03162144293891b0a123a7a687c41d0842326c2d98d0e9c8f34ec49f8c9f1152031c45c85671c8e223c48f88a7124a1fc40c590109c8f10846828c9b24ca246c2d985c10b86055464ac509192934ee49f8c9f115209347238d0519360564074891b02ba14241fe8d3a9c8f159c20e8421049a341464d891b0b6614249e284e30fe21a04ace4c9f993e3886a9188a8993f24fc00a8027004600749bf89190dde327c682891b1c37165c1d44c9f9172223c48f81bd076e4c5c492491f883a0054013859f0bce467448f894f8bce327a49fc8a90c36185449f86a722b6253c4b4894f11b61bbc2b3961127aa21348cd91bb114a34144d1494fa2b6007430a828b0d423d4c77c8f4d10620c141e78f0e927f149c20e82490ace1084454893f11b6229445387f10eaa451438586812926136c06385e70436062c4d9493f883a09242b388a9127e524c340894f29fa229e8dd88a6929f159c49b94fd295524fe1248567002a009c011801d018e05048fa8e1b127e253a70dc8a722ce225a49fd1bb0fe21d5410d81810316062449f96032b4225f249fd5a1127d383e29684490d421f12703c4610fe138161db91989c07008c00e8dff823247d26f9c5d923f533760c086cd19a13356899870a8e8309243a04cd1a3e24752656c7af2311325e984922a9807531c4ec4bed9be21fc25abc52701d256424e8c5230d26576a3ecc5910fb1273e371855092eb36a44c249378a122144471441599ba3a9c1af83631d5103fe20a80ff115226ec4528599126e24644ba92f912d125d62f689bb03a236a46fc85a31346142446d9229136524de20a80ff114a44744dd48f38a12568a413cf93192d105607f88a9104e105443889bb0a1a159ca9e4827882a169c07f88a9004600744388969193636a448c8117049e335220ac0ff082a22a230fc3671e4d159e2eb85e511f510564dd8415134e34144d185970a12236c30f89190bae159c96788268c3f175c2d3861e904f175c2f891430fe225a43aa94bb22e9159e1249225123110564dd85d7091e236c41384150492508c48c87ef023a4edc2b38b56904f26ec2cb8cd11345105628285d70b4e105448c861f9b524cdc4b44415891e175ca1187ef023a4edc8a18bed193625a21abd131129103fe1ab88f3115203fc247820d0bc225d207fc827139a0d5c479882711f6105445983bf1152008c00e861f049e045c44080ff1c9e30c464d84048c3f107421085270bca46b44c28c9b0b66137406395f286af209c20a83bf0c3e009c2f688b319360d5c4c289cf049223ec440913112b617948ae9149108e213c36687550f5e48fca468181254a24da4e7c5ed193626140e288fb230206048ae9313108d26be36b91489207092441548f3924e209e45488f3135e175c97885a7083a00540138023003a209c3f7883922c61b348ae937f193616cc0ae919d12064d0449248278bae4f1c2fa956b12361404656885a8db31b644138686935f23cc20a88a9111e175c4d788a7a78e229c2fa49af841a300a453c8a70a02328a479c415115210742eb88f31112081c41c86cd135e225c8ae92f9108e163c2c88755115643748cb49af9b52163c3fb947e91e717b42d381c527e223cc4c9c9930fdd23ce2d385ed038a4fc483888f30ea6264e8b18da491e717b464d85a711e6175c2f681c527e21b9c20e91972ad6060489a89930d9a155c4be4993838a4524366855703ee092451b48f38bae107400a802700460074479808522921b343f595311185105620a88a892eb32cc83e87c690a314a4651441593a2264c20a88b9139e1fc48dd8926882b10542f6897503a237e44ec88512b6125d600a8027004600744a7841d0bca56844ba897d130a06044d788389327264c42693d49b4b1b9c38749cf883a1d548a2922b247e47544e7892493a308348dc918f0ec245143aa841d11f648ac91f91d513b2273e0c089af8d9a43224c9d19b0eb648ac83888fa92eb00540138023003a2614b058084929f23ec8c38084923f1b8c0d448eb8b2a5172454cda5115227442cc947f0fde1fc48b1875522ba25d44d7894f1bfe273c6f9891f22c223ac4c94df39b4a22a46f989d09bff369445489d11bfe37cc48f4dff935e253c0ae8da5115227442cc947f0fde458c8ae897503a237e62cf86f527e126be4d78da5115227446fbc59928fe1fec3d7915891d748ac4754df3a42623aa6d2cda513a137c68a2948a9b4b36944ba85a711d617646f8891f0bda07149f886e71be645a44e74df3935e107489a95310d9a1fac4a74df19b4a25d44d788eb083a0804ae4894f20de273c6f7c6e30fd536962d388eb0dea3694648891e9bd716842a947eb8b421faa66ecea719ba0d741b08f969ba7)) (q (ReplayFast.packedGroup 6 0x20e2be85710dfd01fe4e18571000e15fc03b81f918c2076401d802b199237fc67b94cd0ee61cb46c28c171cd630ec02c808300fe04ac0948cef19b60bac02f8cf308d633aa735c07704be14cc29b857b0ae201b40598029009a33ac679848708d629d26c2cdff018e39ac320955a800f14c429b8d850362010c0288bf7000e39ae67586391386305c01b826d0ee61eec67b955719e5001e4e18531035a07542bf85710a6e06c402181fb17ee014467586391b0a305c01b826d0ee61cb439a83fd05b230ec29882bd05da336c097807f0002001c23480d719de10947484b599bfe33dc60b85c50b6a556c3208ceb09c612cc5ac49c386b20d9c1b4835b18c233fc66f8d85182e14dc3358e8d19d6270c5fb4d85809255ca4e1cdff19ee33cc23582d11b0900ae13f8ce700560d641ad8e8b1386338c1e68cde805739ac0154e8d8a6214dc02183790361393e29885370086393a015ce8d00553a561df84029d23053c51b4e8d8eea1e8c8348cf2805700ac735c62d19e500ae136802b006200ec5fb8c611cd631ea745c35906b6549466f4e73808214cc29b80b3294139ae29885371c9f07ac0d54e4b98ce07645ff45738ae215ca724c5e709c1391e8018e2305923efa710c2cb059e330a70bc23b029a093a701c369205535166a286fe9bff18ecaad4de98b26477a6efd4f90fdd36962d280a5228d13ce2f5857b09e617421cbcebd072e3aac1b48ec89b0b12cc4b04d458dea10221f0c3e307c134ee0bc81aa987b55042fb42c5987a0b147bd82c11ed50b1616582c51f79343e0199576843b176410e4d0b8a26424a4b0c03f12c10b6601682d88c2b164430a491d8bc22472682c5e50e1531e605e8c78994700fcb0b4c9f8b2a583a618c6312b291f662ea87d8938714dc4e1483b859220ea216c6390859300e1b28f0c945304fca244a018b2a537a250c49b2b95030e06184a093d3179c87449cd863e0c7403c49c5a88210fa4e1c57f279520ee334883a937f03a4a5b47978bba4bda3b6c0a32715001631490e7077600143b68796937b0dec02781a8935f05e41b881ae885b00fc21649a784024a824c8c1c5277a429a4c7c041158125ce380926e92db010405b815501d9258631c935f04d524de31990648e6724dc39995c0926f00dc258812701ad24962f394ee923f182cb1b491d8a0e505a48dc91b1f720c3c735491b861a0c2c7464911859e2444186830b1bd1244670b830f1bbd187e7d8900d062e39ca1b0c3610c3d22ce22f845c9153489c4548a290bb246243d287ad22c6466c8aa48a991522a12455c09f241522a691289031665229e34985270d75040e0558103238d22762c38fb4911f164441e482b8bb234ba077c015003a029c01180ef114a269c46d88712276268a30dd19d0702154a30ac18b1d81159eb0a936a845b080411641178bba26ba07fc567022e03fc49388a90c36008c30a801d2695159e08b88fb01fe249c454861b0046185400e824d0ace261464d811f0d4e28022b3c11701fe48f449340ff822e17b42b3882b110203fc4598c9b130a092e8ae8cad109d03fe08b856701fe267c415824b111d20ae08b89ba8acf045c4dd856701fe045c4154567822e09244598567111f56844c24567822e23ec12488b301fe267c45485670946107400a861b004e18546d491610b3e168c4ad81a90d4e27140c486a118063b322b3c82b0492267c4e688b3123e159c47d8d4513b2062c68595a112b645844c2482b933e456c4c295a1105622ca254d31b0f51045e08b84a9111e577c4544897aad254b2447c88f10a226fa447c8a910a226f462693c490ef028484f4853aa6e4f12254c117115212a4429850d0be2143443b891c90a7045c429486b8c561f8a429c8a901fe12a442985d70a1a17d43f78e0322c621ac28688778bae27a2435d15d12e5214e2eb89912ad61fc43aa87cb228a234c20e80cd211a086c0c087090d9a14fc864899a895312a443a45f1820a1a849d2856a895322a4254885b0a0a17542478859040246da254c0ff10d622a412587b910c9092e2f6915b1936094a08bc1170952092c710885a8497227425488710496214c2cc841d28fe1fc43f98661236217c443281bd03be0edc0c0894f146e475c42c45f18bda07446fc887722c24b2442e424b8bda107464d887110ca1bbca9883a910ba16446f78a36822f12a412585f1049e007425480230be2045c45481011862326c2048e4e8be322a428685670bea1fbc8b185ed0b4e07146d293f089d70604a79424b8952092c48f88ab09d6094c44e859122b64be444b44eb9152143448f88ab25fa1fbc92e888e8497229c254801d113a092c0118dff1152247c2548015004e06ac00e80a7004613ac4b6808512fa01f40c582531b0913ae2cc850d0ace17c43f991b10fde00540138023003a06f4275808711c614b4224927089d706f42cc84eb0316270c8ec83b7136513ae0de873903be268a125c4a91152159c48f88a70b3214342f887ef023a005401381ab049600740538911037208a4275820111c5244648d88b9124a01f4488489d895203fc453898f113a234a453c523194522764358015004e007422f88a7113a247c053825300fa06ac4cd891183163612453c5d9237a1fbc8b185a7192245744888da912c112a625480ff114e22744548015004e234c48f81ab1336) (q (ReplayFast.packedGroup 6 0x12cc4e28d4688570c1c182800b19a630dc1e68c0918ed0e9e18283071a5a333caa98c4284df002c137837301050ce601b803518b909be63382c1015a00d41378d391a7e04cc33484b101ae1cdc40e8d3d0c4e1a1a19acd270962348a137c6a90449002e112800b18c6344c1608035015a095465883350ee61cd4298857b0ae209bc3568d190266035c25184b11a3636fca39804709110cd61ac93e884df02b41608255196200d41ac8d170c7209bc3b98735066a035c09986ad1a310cd625784b31a361aac68c4225801611d4112842b06e60c246b842598a6a14dc1e683a6844b1b34041400b80160efc196852b061215f42bf830704b20eac112425980160efc12c8265065a0e0c1c4852b04be0c241508319018e0cd419c8ca0866b0c1c00583bf04b209941968383071214ac12f830905420c64063833518aa0ce632985fb0a6a14cc975433580160efc6044259866a096419a832d001632dc1df833905420c6406385f90bf70bf41fd45f98d0219b43234335866a0c242fc800b077e0cb416085fb0bff09c41fd45fd847609322fdc25d0a6a14cc298857b0ae20e1c6a186430ca6188c138828f0cda34f4acf8bff1c9634fc097826d13be34cc3b690e0844b311c1128d548bf3002c1df852b865a15f42bf83ad060a0c1c6698c37216631da19ac52b196a097c00582c106b214d4299853106120a9c1838c651a3e34a4620817106fa194c1128d2b04f209c4147838f0c463494acf8bfd2b1619b4314878f1a4e17e440e8687032a348212cc305194d002e00582c1015a0d6412c8c65196a00d40b8833486730c246624335984217f4154425980163194132800b065a0b04056825906121c5c6944259980609c413b8d1f2c5234aa005c32d058202b412c83590bf617fc3b593e9066a00d40b8871718060ce43fc86050c060e3c1c882a90ef6002c02b92730c6d1c5e2be857f0f161df4ac982a9060e198c1828647075a31dc6698c3704761022323c5350a66097c329862304f20e2431d8cc2866b0d6416080ad0bf617fc3b593e90a6a14cc6338c5d04ba0df419a878b0efa564c1548c6b0cc60c1431f8c5f0ca6188a19acc6f0d7a0d641f5833518be0e3c1128307185d17fe863875105520c1c3018305066a0ce41c78171185e089462f45fb86120b04056835918da350c0b885fb198a4fa43b590c70ea20aa430183388bf70b04056837d1ae2300c3c7878b0f461df415485fb0bfe19646b54637999e33641be8ca68bf3031c2da84230b8a138c298853f14d62dcc0ec84b31a4d14ae1828ccc88eb0c2468e442b8612350a002c0051956338c04182d98a6a14c4321837d0dc909b62598d0e84ab15c42be940c832b128ca1f41858a6214dc2bf8571185503ee2988537299100ee32186fe805718b46bd400788da197a002cce119c603ec0c2804900760bac298853703560654076801703aa001c1bf8cff0c6e0dc466f89c3005633241488bf719e6358c0028775071e1e8c14586470cb106562bf857102a6055c0fd418598f600ac664803b01f6055c2bf8571052207e412940fb8076001c4e18c17006e06145fb8cf32b121dcc39680fb18c2076416c8c3b18f6385c67340fb8afa15c407d41859b0a00ea03fc6490c5a196201dcc7b19b6270c298807f030a393c0a88c610076065415e82cd01e633dc25184d1088a33bc675863904da1dcc3dd842908ce33ca0cace4f18c200ec4e182670eea1e8c0ca865f19e506567278c610076270c13387750f4620740158cc904be0544739845f19e618b412a8ceb08ce33bc215852b19ee128c0ca408180b204a4040442b85ee13446c6407f982e00dc4e18cdb0596099c3b987bb000e09942e485c70b8a16d4679807f030a393c630842b19d611d42fc90f912c233fc233837319de057c12786b305fa138c1fd852b04760fca2fcc4af096633bc3598cf688eb33cc165857b0ae2117c24093710d5a33ea215c02b1992019c3168c17006e270c16582670eea1e8c40e87730e6a097c2e485c50a6a14cc29b8047005202a4062814704aa117c23e937119de33ec099865301ae029425889df1b1633da12ac0470a624a0422184a30c7a33dc0cac5f90cb10616132829e80ff33cc66d80070afa15c403f8bf703b2318407dc37f0dfd01fe0ea8c170056332412f85c90b8a14cc298853700ce01fc07d8ceb008e00a40628147258228dc23e813319dd03ee3168c17006e270c16582670eea1e8c3b987bb19461ffc2338cf719de1aac0c2407f9c9e31840ea862d006e270c16582670eea1e8c3b98735000e00ac664818b0e3a30ec0a3807f008e33ac29f8cff06e603ec0c2d0bb19f503ee2be857f044a0eac11d93fa80ff00dc4e182cb04ce1dcc39a871d187600ac664806704be14cc29b8029258202a422f80d501b64dc40998cfb19de11f43558ceb096633da003c57d0ae21bfc0038c6100763a2c63d8e6b19b6270c132802b199201fc5fb8cf32b121dcc3dd876b0c5a0754033825f04aa171429985310a6e37fc67b82cd16b201047398151005211d461d81950152117c07180fb284e10ac67540fb831606144f8928d15ae03ec460871696b337fc17e8b589d17001c7358c610076270c132857d0ae233ccac487710f321bfcaad860907760e3ca09452b8b8a15eca25852a9cd701fc5fb8d8580560a44664407f80fe) (ReplayFast.packedGroup 6 0x183c953807718d61794a6c8553129a252c2cb850f274245943f985690dde1f0c238842512f1252e4e0894b022e25aa4a6c01300364f4c4a6811712e131ae45f88d711ca237c442850f22d931a60878c67847e374412285cd080630842c393e098cb043c29084fb102617349684c63821e00a40e7936f26cd318670f8e18801b003400b80f48c970174325935c98bf3f7c1878e6c988f10846234c5d8b6e16ec0624c5585823f6a628ced91e060afc78b44f7883e108427b80fe9897107c21080ff0a42312a627c6790d4d30ce05b8c32989713dc86192f509f1176e2ed8de8988f107c61080fe9883401c71e82c11fc130ee7f78eb506ba3f9a60fcd0319ca0b0460f4c379c8e30dc61d82c11c7530ee7ee8c37859e0b0c70e4c33808203d2617c30b1f5930ae1b58ee49843148427c4c17802600940d84c0383de55cc67e4bff803200340d84bfd98ae2dfa5fbc10f28352fce1599301018208fa151c2a329a21c3a5acc495279d1cbe397919c94ef07ac4e2c0430351270e32192ec925f0c6409a81291bc924ae24a913691833cd476c83671d3521e60638761907e1d6c10d46cb9dbe3cec1ad8f2c884f081c213434386861b2a3a4c5e72c0d1c36080892e8cbb18bc386432f8e1e1ba437685650bca080489787672be257cc3b091450f8e3414333862f059e12ac3864197865e089443c4171a3c241e201ac1bf0cba450c3b091e120f205c43aa9327006a08041e3811d0fde45142f29187295641bc384870b0962065c31786690d0e20743a4480b8b4a496a3ffc69316ae03a429389bf05fe438433e8e488ffb55fc63847f98b9a16ec073851b021e137402381648bdf17bc38547ed8b3e46323f4d20b03e6071412747bb8fe255823d0c40f0f1b1e943d6877da2c6466c5ad477b8dd60eb210cc2b725ea0ad410c85d08e670b44399476ba0d643da3a8c7510ed63fb41ad8f868ed70da41af8f788ea33fe47bd83631fc91c8e2f292dc8e43425c3c24717817a0462323cf1d1b3204bc70046378526132424490e08c5318b48324345868a1b2a302c59f0b19180e2f392568bf70ee453b45f98bb255e410d45b1840e1794a3e91d48a672b0400693768a57003495e447583e20a7a215c69301d213821f5d50313010e9e3ad921e86fb0a241d7436f801e4a7a19cc42f22710cd62ec8eba857317648de427982e200d4391958a84df48fc8a09078831b063452a42678ca21172132c06d270d09567d78317200908963cd87a4810714dcae8407f8dd60eba030c40d229e2da43d6400b8106002c002807f079e01841fd4195840e16c41e340d78476053c1274061810601fc0058005079e09bc1ac81950672095411282670eea1e8c2e485310afe0184203823f017a0aec3058663193a4344abe84a3191e10f422f865f19310186041807f001600141e7826f06b2065419c8255044a099c3b987bb0e6a1dc43cc8061181209e420183590afa15c41c786ff063214c413283bb03aa094c453852902be1e8415c812101ad0ae66288bf31896555c62740d781560c3c06b8d6d0966357a13cc26f00c20c6435d426f8106002c002867305c6375c0058005010609bc0308c47061e3552137c2e31a69020e0ca80610016001413085350a6615ec2be80830ce601fc1c187790cae36241c6407f86b2065419c8255044a099c3ba87a300c2355403f8d4c810734fc12a8319032a031c1818359067208941338775103a0184005800501060d6431985311a8634f4621866504ae4dc48688d3308be128c21e860b1bad09661df90b6844b09bc0ca8061198a0954005800505720b8c66182251982189c3248261063214cc29b80bd04b201b4014829f008e09e465f42b9832a002c002831907060a5c3bc8cba84df065465b819500c2002c0028cc5061e30cc98083cf1975095616581950016001471082bd00c23314aa68224832b0184005800504aa09c40ca826f0572350a0cac27104aa018400580051a86065415cd54d061e310a13cc257255219620cac5311a7e350c69e86650c92189c32c880b0fd2095c34381951a6509be1678d3e84cb34a41878c4084af19942598686844b0c3c6194083861e350a030c08300c23192041c0610016001404190c327fa0fd468f4083844a0af4041833900c2002c002831906b214c468f82e3196a310469380ab024a1fb43b9873501ae128c19a84b3138a3482112c0610016001412b8d1f199a0894137425781060c6413f82968107002c00280610a6a347c16d82b9218609bc620830b1999018600580050106099403082bd059e430c12b8fbb079e0f7469f8c430bf20dba12bc00b000a020c03082bd0b92171c12b837d06ee0fb47dd4257801600140418061057a430c16783a704ae0e1c6678fbb06761ff212bc535057209bc3548cd680c3020c00580050a6a09e416d82b906fa430c1378fbb0afa15fc1d6800b000a0efc1e78cd3188e31a46ac8d1504ae02ac030803507d60e440b8878d12561c82137c57d0afe09ba13cc0830016001433c82610a6a14cc215865304f2188a215cccf0106002c002827121860c2c62143a78616311a1b7c30b199d020e0418319052e002c00282610cf214cc32986dc84df1ff41d583cf1f75096618c8296844b0f4c7dd400b801608941d3800b06de09bc11283190a6210ac12c86ab1976354433490d10946)))) (q (q (ReplayFast.packedGroup 6 0x29ea0dbc279036e10fc4cc49c9995a1fea4e0c24922b526664b88afd15ce254451b899912062ae24ccd2b10fde51fca91859725362c3c58280f9092a1144610437986f21bfa4cac69d0cb910fe21f81b71786324459f890312a510fe0db8279192210fa4bec6892b3525e62ec8b3322ba211c42692f9228a466c2cb85f5169a1404a8d80a5113910fe21f89718dea25ae2d3893a929b1b3441c493ba4a220e221fc93b087e25344a949578a4602947da494d9206027c195829f04e21e8418d8b18925b25f44bc95f5166510fe2d385d9136226cc5d58b49042a57d451b86ef22ba0ea4426859723362f542fa85230a1a2f7c49684a118fa10c421f493b927625344a9ca3712a30c7c3d0494d9276240c4a5cb332a622c9249dcbab16924574426919b120628dca9c94ab17aa14042868da517bd24d62d3914524a524a629385a70d262d5c4df80e9013e438417f8fb5264a1aec33c86510d4d13fe27f80fe91db1d548a282210e16031ca0e41db8a461aea0dbc1b715fa294c47888ed2b6106de0db81db178612b64cc89952b6106de0ed81b7126a456c8fa916104a6043c0d691f501f245841ff91bb0fde1fc43e891630eaa12b4494895312a256c2256cb8d17be205c35084ad0e2924d60ed89352426248c49095b0926b484c5a4492983120ee475f41db8bb206dc54681db22b647d412988ef821e2a8c350871110722134366919b21464f1c54d41db992229820dbc279036e076c5088bab12ee231e4bd95b091230384911478d8b16437a21cc5892545104e265830283b72a3454b87a106360c7c5358a3707ea09c44df41b7836e2b64573953115f906de0ed81b723761fcc8d884391c0a2e320edca8514f654c454b41b7a3761fec3d787f10eaa17642cc897b175625dc5bf83b9031246d420981db0436087c0db81bb005a04bc10295e8887f46bc2db85b9279e1b741a1862287ef032c10d4279887e2f6c13c8b5107ee2f6c5f48b0b0f1a489c5e4443f887e2f6c3c68bc917d22c2cabd82072bf6087c0c09175153e1fdc8dd478d8f1a2f6c13c8b5122b622423c6cbdb04f22d444638b950f1a0ee41fbca9f04920fdc51b478d97d21e3420648c784f22d448b0843f976610fc5ed4891887e2eca405c133081d10fe21f9531172910fe5f4843f25f21e84ad08a370b2e0c641908a9f17ca2dcc279c27118a510fe13c8b5113962724ad09531153e57d45ca442d8782168cae3440b8142202a13ccb0b19222fa2105d07b065d082610390790bca475491f9327242a09e2017c1b922b21b4436a83b90f4a1e9c3d4914f22320474a9a91452362157c37682090416545c3858e712422199402c802f0fc90fde18f87a117d109168ae83b7081505be88b923e8187030c1f0416599aa457203ac06f0af6174427995ce80af4b2c216400d8a42043c623800d0656015c12e933326f2059a02bc32b021e311c02b825f26f20a7a02bc32b052d00f635294e6801b09141fb810f188e148419586bb0d4a01d400688ef00ae0a7a006c0750a420cac122816507ee043c623800d007a015e0a8937927760c0c494403d8a42043c62383f702ca0cac14f800d821e048412e937902ce012c0d4802900ae4d9c0069095092a0b74872894b007a3ff41838e7a807b10fc18390011d6a36cc01e816e887f3a047218d811cfa4f6c74240758a420cac35d86a5048a05941fb810f188e10fc49a889104ba01d49bc821502ce100402581a90052231ca6a48918a42043c62383f702ca091419586bb0d4a24d44488d87072d24d608788ef198e22460b393bb06064de403c8891126a583445d443f8a420cac35d86a507ee043c623843f11de24ec9bc825f052d24ee290810f188e0fdc19586bb0d4a10fc14f88ef821e097403a864326f247d410a90ab02ce4f44a2389c2887f05940d6832b07ee043c623852111de4de40b38397009600a4a6983f702ca06b41cb943f26ca10fa477c26304ba3e8a463c5b726cd10fe0b281ad0a420cac35d86a507ee043c623812111de47d421f839704ba4de414e816705164cac02b88c71276252c183900706d63ad24a5cfd71fba3f847588fd927b636b249dce4306d63a12463c43f1276231c7f88eb31fee3fcc7fc93db1b6124ee7e58fd11b563f347e993db1d5d23be1cb8075821e09749bc816700964e0c03a8402918f0c1c73b489596f229cc5088b8e9127143c9e24245821e148463282450d5e224a122c521021e0fdc12285891842172c6238c630b9a30e40e8840304850916290810f188e319c6314165821e311c2908249038a08fc12285cd18420594631950300f5059604a93bd02ca2d7c477489382d601040b4460f988e0cac9bc816a87ef183c1fb4553aaf617ca1fbc3fd021e0fdc623852126f2059c178829e801b4d9c24a800c87ef0fdc124894b0aa6183e19483fc8aa70fe408791f50a42059c03b855312ca25144db88d71142183c9ac45539126225449d83b70aa522561dc9531118e26042f281890b32076a449c8932a6222524a5c25d04be055c0a882988c1f25944a283b51141154e4a289571126466445f43f78026043c29085ed0aa605940b582eb07ee15fc2c48c210b6e172c24a94d68aa7319408785210aa61abc0b443f79ba20fda2a9cc65021e31a42bc858903a2071461085b7092a154c4c089b72b4222ba2a9d3730d32) (q (ReplayFast.packedGroup 6 0x2d84a3f87ef0fe2458c3aa8661228a086c64f8d05018e108c259868110762df41298e9b1d260f3c74e4b7da9262df48fa810f27aa2e4a5b0c6cd0a7206b45c083ff23ea456c1298141029a051c0a7810f17361a8476590a3053e1aa45c890e109bd25be227874faa621d3a227ccf322c225bc1298ca7089e2a1c4a889e2889f1b3c36691610bbe062c2ca8b6128fe1fbc3f887fb22c61d5433091450f5e086c64f8d05082e12cc8c487a107521c4442f844e96c34584515831f081e1e943d387a90f1a458c3aa91b120e61c3c10d8cd301962d824b7d1610a7225bc54388390f421b3418d8cef14c925be2ca818b22c2177c66786cf19fa51fc3f787f122c61d5433091450436327c68280c70966105c2118681292625bca5f83a90e22113e18d86ed089d33f666786cd22c214e467b8b6319df0fd41948cee99ef0c6c20788310f4e1a643508b5117722ed4290810f2a0133ce67995a119ed33ee31687e299ef45748f5884d233641c418f89ea99e756842ef8539229245748f586cd109a0c648cd9071063629b41fa8cef84e2323414f838d012e34ea675d2510c29339e2c5857924a24522604cc0923e9339608795f69087210c8c444a98772453c206856d0951338e18f85910bbe52fa3bdc1c50bda169c1248d4b0ef60844998499f840e267c8cb4ce18dea56ea4cfc181247126764ce899f2be9337e59395311669336e66f8cdb13d5337e66f8a05261628aa66fc1bd23220edc98b8a0a99b7278c8bf89dc854b061c152416f908e1d540b74c77a25e4d0c63b883298e331c423d4cd9840e47848a283c72b4a3412218c4df09c210c495b47ab8e761eac2074cd784e2323466ad20d0705333e2ef8cce96c31b9c2b68dd90e722d82669c27107ea45143aa872304361b3438580c7191a1a041ee8300999f44fc5004a15999a164497c8a14999b287408b8a2a9993331c8388c910fde4ac45024cc7945648f45054c99ab4248f464c8caa998b07142d38b652302025460b8403214d1dee0e285a70dea06dc8ba95b90e8214dc0bc877a98ef31dc8a54cc3840e48ac98785430ea61d543ae826f08361e6c8b187a71082096c660c3c70e1e103c68285ef05861bb4253865c997f177c36b954f107932ee1448296996b2c74ad08a56996308048d58c91170132ae53192f914b11d3e3a7916914f9329e2ef913d23361f7c8388a01150d20862c9882098f71d548f08c7a99471824a094ca1834257ba3a7c18b0b2a1d3a5a6c3b107562d3414f4b979cde46a47df425584aa39ba499c019038624ca09dc64902752e465cd8b9123b62e5a5f6ca7d07662a1a417cc99105e298c5f6947e905f20bc50082070cc22d043f8947e993316442ca8a6287931a041e44a15911e285263dd1450fc931de0c390e698e3172411f4c6f966a223c58e41df831616548dd930b0fe21fcc3aa91b12456077c5944c6d821e49fa635c3f528f131a654395c914f9319e41e8b268e9f0edc3a781de98cb2d9c08980288fcb41e4ad6923e85070a0c3f24c63820213ba61cc2070441308690d821a974356845dd48a9974222a45dd4c0980ea16325fec3f52a252fa624d867e97cb1bdc1d54bdb84e2504a5eac1c703f52f26a40816a94d729ac5aa4bb3909a466cab0417182e2211a5d7d5432ac12e5622986a696ff0804a544563891e1a849ea88470ac6212a5b9d1672ac10fb62e585cd07d92d468a2946c969b0cf49bc4b0b840e525a54fd23d175d29ae91e8bba8db30e1c17f8181296508263a9883723c208221e2c9c928fd06de2f69503193657d20c1c50d0be900d60db8183006a0e3c198c1d505470a8c3aa91e107890a8e3f8884716b500d60db803503060efc19883fb054622a41df880b0db228da4e5c0cb06425272405c2492bc50a8e10388a9054601e2198c1b7066222a236cc2070bb24574a9e95fb109e08843d7880a86630af410385d92262457442391e1228a41e41e387090e160cc4334862f0db125e605287e8806b060c0db803504f124a62dc85cb09b900d61df8979006a24a437a85a72a0e027c37f832b21960a7a4bcc8a9247a25e23cec7a7231100d601a879d1253093c10385d90b4e1bd48ba8181043e1d744208877a4a247523cec3bf01d20ca429381c90d261e7449480a110ee059cad493fd0d7524a637a85a716ae03a41948527039243846a989bf24ca482c0b3837118120eaa01ac2070bb200d412785a712521d4c41b821f23aa06043668999a48a1bfa01ac8a9057a081c2ec83bf0b4e1e741ac89290ea61fbc41b821f0be647540c085970d9a00d46a08876806b2f5401a8b4c925322a408e914312f11e7619483f912510a8e37782a287930f241c4478b8d3a113e332865c887f1fbc3f8879b0eaa0f168a28208830710fc0c181b6854b18bc103940f20f20f1cac582a7263d060e3ce838f0dea26648dd87f10eaa081c2ec821f03061fbc1ac91630f361c3c38883c727aa0f142b286e90d360a9419b87c90f16113a4ccc2070bb22a5c3fb85f30abe165c3878a9b108e4514a8d479d840e1e7419a91bb0fee2e323cec2070bb22a5c53d80610fee57ec10f85f306ba157c3ce9078887f06dc21f8278844b503c112950c887f22a421f8c57040e17648ae86ef2bf6211c151822123c229ac06383c70d260c9cad348a991522eaa21fc43f066a2ff221fca852262) (ReplayFast.packedGroup 6 0x447c10f870b015e199c1168191030e0b3c25586870206124c40a47218af21c82254c32909511c862ef87210b2225345be87208f2b06042a14721966a45748a4884723d61b343aa914506321e342a1870b03021a0410d80c7059e31ac58d437983921bd42d3950706f2150a34ec3cf07a60eaa31ac09f246d15e60ae82b19936072437a833b075a4f9ca8185a719420a1c14485430dfe443c0148b7106fe1b8415890ac8a87169caf3824f230112a604f9476878b1bcc3788d8a84df568459a41df84de0e3c1e281df2a92324463b8a8e84df095c0ef95491922326454341df83be09bc12b8cbf071e222c531426f8b2a062c12b83c503be1bd42ef882f0d9a376437f857917f60cb413790710fde1fc43f987d10eaa19848a287c324564884487890d1672108c367870b08c6087c10d8681167616bc06384df292614645038b3d00fa13a4332869c84df09bc5a041df878a095c65f8cb503be1f9452c41df878a095c0ef95a10a850f1612b8635078a1c8483887ef0f2a460c25447958c6a095c1e2872120e21fbc1c78359067623f48c1888a8e43250436690a3153a1c84a33919f18cd1c868cf8a631636062c0658c2129190f1631a83c50f2918d639087b5192212a629c81ad04ae09342548cbf14ad12a612b90710fe219843f791630bbe062c30a84a9193e3a8448088ff0c6a1c4432486cf250d1ed6390825720e21fec3d787ef06b2226c1c7833b11fa222c3da94f9061e103a445d0710fe245143f791630b22177c446888b22e20ea4384870b0d9e1b4c53748fda0e21fc48a286610eaa1fbc8b185910bbe062c9098615193e1b3464694bf04361c4438786ed0dd2341420b866509660b3c47e865c91371c8412b8cdb1932226c6488a58913741c43f891450eaa177c29c818b2426185436687a10e1633bc10d82cf16291e761fa8cd68e43095c390879512821b348518a9d18ce552441e8a7c8e43095c3ca879d067625043668c8d2146226c4a18b5314c62c6c5a780d303161c824a1c2012a922a84a548a6c91372504366832b0a4e226a4a0cccf225e298a44dc72906761bd44b9878d191a0eb4144889b2a9229b418d876691372c6c493831b12fa5014418479d93d65524505479584ae326459a9549150d0b2612481c50b4e07dc5b28c17012a06c4013879c854b0b446fd425784ae226c164879519c61e542c88539111e51fc3f787f122c645741528a1716ee25044a1877a8f2b1e5453c899491db081c8f0946511d91e763bd8cc48f2b32fc4818a1c8593226c12b8795078a41c43f891450b4e4754366918d20e21fc43aa85df0592100c1248a148f2b095c44d87950f3a29e637a85a714f11e761ac8bc704960a943ce4bc784962e8a4cec1c50bda2d9c6328c7100511e5612b889b133a081c1ac81d50bbe2e6c1c781b710fe21ec15287a7108e103420787110e1e1a6c34f83090dd20eec1e387950f361f9c41b86d323a92e6e5cd8985130257d45154b9b933a4574423875517351a766c9869d10d6470a164d0710fe245148ea86cf1a0a1fbc8b1915d0eaa1e6c2c885df0a5a217c50f886307521c441038c390dda19943e383c7059212ac32e4b9ba2ba452442386cd0bff47848a285fe933b26745174b918d9a521a271c5b50b8a138a50ac1c524ce48048c0489b84ae169c44d8a1520e21fc48a28b909727026c9ce4b918dea4944a824a15a2c21bd42d389c1142a29e618f840f0dfe1e9c3668722942b32fc50e489b913629e45c890710ff61ebc8c48a14972333344cac24b197e2e02248c50b089224c42779463092226521e2c59107892a9629f91c294f3226c12b8aa514f12df62d3924294f3177c2d38a7914560c7c20787a50f4e458c8a2870f24fa4752552c5a715492d863779294954b41c43f891450b22491a53cc5a7229247ac36683190dfe1bcc5ed831f14270c6c5094a718de6267e1938bda91e7122c14b489b9206095a40dc65f26b600023a7c6a111e51c86390821a889f168c63e4257889e206c12b874f16fa1644a3f888f0fe20a9453842578a7206b41fc818b1d3623ac12b8b85040e48ac76287530eaa08ec3cd87a728f6390a44cc0c72925206e227899f20e2206c8f287e520e21fc48a285df0e121b4c3678d050fde458c2c883591132226c1d4917114df1c4437686078cca181c3cc83ba9037267c12bc6150bbe41c43f88661193e18d43aa818b0fe646c48a287ef22c616446828df3043612cc1028039297e422438882cf03ba095c097961d1035267e22787e506b2177c296899f151e0a943d38847081e462438893d513d6065634c8309154a0654290810f091a13ea152c2070bbe14b43aa91e1228a1f1c993923f0e120a94682499f8bbe14b40c58595199e1b3c2a186f51986333c3668dd9178e267c3d38847081e1c449ea831f0d322f34517810f102615d437f499f83161d54a6e818b0bbe19848a28c9f0f0a34142118bcb0d02524c26f8a2f0a320c7c5e6896f8d4220c22a1cccf0d9e16542ef852d1746260c4bf820724564c3c2a187530eaa1d743cd91630f4e210466042a589560a923f2c5df229256848ae86cd108e21343aa91e1228a466c8388a8f0bff267c2ff87e4889f113c4b78b6116fa1644447947f14de1fbc8fa915b22c6094c08793d514f12df665f8a7c96c314e40d683bf0bbe062c2ca8ccf11d6))) (q (ReplayFast.packedGroup 6 0x1a848b187550f9645145dc870f23aa100437386cd176a1c64066921f1762086c2d7851103024b5c25a4655838a167c29882150bda220443e8a2b0dea0ffc8fa858d075e0eac0368655068e1fb436686df23aa42ac41b807522c615349ea9237172628f213cc279049610e6a988a1c84f3199c379824b071e47ac18c8bdb1425075e446825322b62574543843904a6456c4a1859f042a17b437181d723122ed43d38b5104f12576129915b0496250e4f595a11455223651b888d032b065401a488d911a28dc1258a791775231e366894323a9223651b825322b6223401a95610fde458c8ae88c71509250e656884092831b343f6493d819a558431287f10b5e1f2c83649398dea199a496c599297d243e0be90a092031bd460448af891622a629889e90bce20be85595aa901706044bc47f58a3a586a2b2c7192c3231f21d8c6f3235e42ac8df42258a0a1fd49a941959392558203fc10300fe06520cbc249080626420cac197076220bc0ca85ed038a09248b9884507f2202a0cac197105e06541d888a9129a22ba0cac3b107f22a3c10385e5044a29b419488ed0f4e211c207870f0e224f542b2819491530e3c48088fc905f065c1d886e30f3220bc45488af85461fb453f48a98dc61fb4543482f8cce20542ff92f90b2e4cbc54548158bfe2a3a1d8c903115220bc2ec89010b3e14c42f688af0dea07448ad83ff23ea37e487a83b1238a041c0878814915f20e436686ff0b0e1b9c98c88ae920317648a4953125f21b342cb8a75265e3762457c5f30bea165c2808a8301463ed2454c82f0b3e1b8c3cc916111521e8418d87b514c922a63cc86e30b3e199c8f592f90b2e0c6c3da932f14d120be2cf8531115227048ad91f5115e20ba40ac14d029e2052454c8a9120623f65f6914d150d22a62cf86e30f32458454391eb06361ed4536407f820601fc47e91bb0fe245140cb890f11524ba43f648a9ab4222a419a8900921f065c37187ed11fa5684913890192ba257cad848ff8b7607fca5e48fd832e23f447f86cd23aa20dc420879b22c61ebc388840d081e0ee45c28207293123fe3f684a491fb065c2cf86e3231a065c477d5a1174617fe2f286e30cce1b9c38788470eaa17fa333c6e30593167c37f407f82060b240cb85ed0cce07441ff91f5021e46ec3f891452a0a1b3437a859f0a62428c03f46678cce46ec3f7916311de4224b0f48efab4222a649e89392b61199e2cc9285032d154e371878c8593040c1648197094a47d48ad81470216041c087814f0dea07441ff83b10bda37e42cf853124960ebc1a386eb09d74a7401444ad99020032252d5a10873226c5c042c9820645840cb86e30b3e568467b82798f6a2d8a0ebc981130a199a0cbc439032e22a413c81d7094a12b4103803509460b243fb95df0aa6165c47f44ad932e266c3bd8a8c894b27644ea877b154d075e13c8439032e22a40db8a8d09d62a9c10384a30bc657ec61c87f70aa617d42ad855f094a075a13cc2790872489c256427984f22e7444dc1890772453c206856d0abe481213cc439179e065c454820713aa276437a822516ea0ca444d8279249a09c45f382970512203c5f5810f0a4231ec42387110d321aec27d868b1b16172c36e92b4901f1a8440793d491370ca40748b571136211c3888699114d226e2f2914519b2546c8704197ab42065c01a85d9120654f4287850511fd065ead0843913b227545538bcf2bea065a21cc43904f2178c44d890111fa243c4e091f511de2a9a487cbbb150a3394aef8bb691fb231c8fa810f11fa46ec3f7946123320ee45cc48fda3ea043c47e8b9c921b0ee462448c792ee231c5dd490191365684a98890314f5226e1139161113625dc4968bbb12f656c4542489bab4210e413c85e311364574afd92f9108e21342cb914523361c2c2fa84b10a0a086c0c088ff038a09248c048ff9546425454d4439894600d444d8b9d2a622eec4e083ff154e10e447ec3b918922faa44dc9d513b257d48b0888d97422a9a422d50319362112445c2a1018e1a0413882fc8feb1fd42fa417f833a05fa417c107021e05340a78147102b07442f686f50b1a0ffc92583af053e0d1c3758a0d0fcb014c24247c781a2517a3daca710dfd1e660e2824916f51dc627c80fe8ecf10d42ab4721a1f633742a846678dc6179c4f4859f0a6215e6a9386ff0ba2125c8d74197832e2e7228bc52524bd13ae01a8aa6892703a408384990556426a21cc10f087231b2116d5f30ece0494105822c826f13ac09b4405a57600321d3c50f1e39095e66a838483bf1694a3a41878d9a1f62081c25703be040c0c385a7074e1bd41ddd251225d0e9e65f8cb086f31bd42d395070dfe1b0ca1c917504d3145c91b4191814214a47da41878b4e061c37a86ff0d9a475441f919b20e232fc593418798de45a466f416f874e2132081c10303be095c1bc810302de077c0ea8c91247a31dc5d1416f8206095c2028187049e3d0c1fd82bd03be3cdc1ac85a703aa177c1388f511db618b413487710eea1e643d183bb0cbe1bbc8ae8ce70b260ea40b78b40830f095c081840503be14e409081d50656027c254829f07f6411c6e0881b08be11ac87090428207077c12b857904ae077c3908103233e3322081c1210402177c2968c91225e1d9c36995f3247a25fc4c1832f108e21343aa91450f8e) (q (ReplayFast.packedGroup 6 0x69e0d38924842f067410b44a98d42318a252c5230776576a241c52721b110e635182ad17d1109e2f586f929c90fae28686a1112d089635082248307466c0c143bb893243ec2178523033a120a158c48f0bfd09be3c387ee845b19243f1422b883e108427f4209864a53120ebc5e5084d05be88788a88207483c8ba407f80fe040c0eb816f0412217c104822d049e28dc01a8809030245d41154209845a09bc8cf887b10fe082450e426f84de21f4505426f845a28dc5aa9113173908b611686f50cce254a116c26f0dea0ac449c85e513ae274c11642b18cce28da137c93916a906561dd8a3682df075c03f810302de09bc648819484df06541589113198d06560ca8cdf129617642d381d504de10e458e890b120e0a8c32a8b29165e12943f787f10fa21d548a287090d9a46942a8874911fe06041f584230802087c10d8515166216bc4988123238512968de956b165a0ce459844398b4e54c432a883925f22c8c36685970aa22c82137ca052a62280a0cac55504de17640ca8a591a5e1b342544195ab4254c452b416f80fe075c127810302de0de451b8195087229aa0cacb3316aa2dcc0ca443984020eea0b7c4a502de324421c44a5894a1b8c254c4a50b3e09bc25495a10a8512a613784a913ba154432a8a5e894b2984ad08b3282df080451b816f0777189401a416f977605bc55343798b4e1b8c0d289988113072440a95030b3e45d42a981f9042e02540448151028e478c88782ab18ba031424c928e83af0de4081807f03ae129425a83bb0b1622ac0c085fa8777075c1bc859f077517ee37382010bca47043874379820601fc0eb84a50bf6217c1bc481581fe17ac6fc4379896a249c1bc467f8b3e1b7c37f4379aa0607241bc809f0fda0cac455829f053a1b3436d86df23ba06740d18289050e188c85587230052362c156849f108e44a433f45fb80fe12940eb8cdf00fe17ea215c527085517ee2cf88390d9a1bfc373932f0752165c1f58b20896b12d42fd87ed0d9a44ba405c1b9077244622ffc503126117ee25a87ed0d9a20e4593889b14c512d625a8555992231a41e882b0896b09bc65a95310aa912960eb859f0dc646340eb84b50949154e0509231032112e634280d329524d1c2d784b8896b06942cf85532bcd12960eb807f094a324425a455594b2150e48489052b6112d6333932f0952166492044a994ba165c65544a580fe075c137843988721b9c3334439840246acb048a8684df09bc53143ebaa622cb2197c1a312490ac691e8b808417167c2f39519271a4e3c0ba95be83af01fc08181d7041608ac4b88c91129508ae1268c91035a2c942fd8a6084172e744e989d716aa08262f28201268644bc197836b2381075e03f810303ae08ac104820b03aa0e3c64882a3167d082e1f582098456075c1c78b55179e082ca9f82091965082e4e989d7041649d2115c1d702ba08ac15883eb9922248449195b114c108ae5aa89d713a608042f2832f108e21343aa911f043e48b41158181154e06d42a141d794d60fac0eb85a7006a176421c911520ea060408e87ef2a9617d42cb8501153e02849188488887345744238b5109522c620ebc1d707d7324459941d7992238145304195806a29aa0b7c3b7223501fe0eb807f020605bc4a883eb032a10e425281d50546217c50f44a5894a489c15144a593ca219c43495b0887312d425243eb92a206542cf843907d64fcc3a3855487d71b8c3f683ea88730654371859f071e10e40e281a51bde1d1c3da946f07f649aa25ac5d925f254c4afd8597142e48fc4058a1a894b56844f0913113c90fae1f58439ab4217fc4f2416f820601fc0eb8195087205bc252887d12fe260c25a8ba2894b28bc51582070bca1bd449a87a7108e103c3888309078e1fb43cd86cd106e47520b7c16f094a2054430889b116222b425a486192b2255425a4815951e226c5c244a593d6226c50e416f887205bc37184390b3e46342524439887220541c785e504962e6a0b7d3f30e8e199c5158ba3176a1b9c103816f0e1d10e621c83f90bca45748f59531108e0c641908b8511da2d72421c59f0dc64682252ca8711de129240ac38f102a129625288fc902b0e3c4778814832b28dc0ca8a37179e275c4e984b58bca081c4e5831f10864624a438831293a1bb437487a70d36033432e959c84f308542f6890083af01fc081888d03ae09e44a884b48cab558449e88090fe2108c0c0914525d2155a25ac4b50b3e19542aa885f929a1fb22aac55510ca289441c87a12bbe1b3418c831b144e283c37f86e70de60ea4a09859704ea288c28e871e8cab15540e2859f0a6208542f689e90bce195437a83ff23ea37e42c683af00ea122c85546558aaa21941d8893a8aab540c43044b58dde17648ae91eb229254c41d48847109a1b342cb9145233634142fa86810a020c7c8ae8847228a0c642cf84b51436029458b951a896b071410a81a51bde4f9c3a3866716f61554905841d0b0e1bcc2db85b9008e1aec25a84f9022608ec08895d3005112d6353860b12f2110213cc27900fe094c8ad810303ae25441f5c85f10c656c44f1427980fe094c8ad810303ae1764446859f2b4247ac8a495310d9a0c7c4f087b50636277a0ebc88d0b3e075c13c897504f20fac32a81c50b3e085425a887d918e1fb225ac5e5063e462441887a50f4e) (ReplayFast.packedGroup 6 0x253c2ab8bdd13864d3a399c73306563ad2391c2bd00fe28e412980cb1d361c8c6fd473d90f24752399c5e5059a0b2c3b0870a8e470dbc95c453dabfa205a275c77f0111070629e85fe81e7022403f8a9903822f74079807f268e20fc3ad890316960804a4b40f381120af40e080f300fe28e45ee80d307fa1a1471d86b52699070603f8a9903822d2c10085e523562eb437a89352259070603f8b8f09d62f8c41e81c10abe164c41b8bd722c61c5434c93a30d422f82275c07f153207144dd89b709d6092497144eb80fe2a6419785a1038a022415e83fd1472032c2758dfb0bda22b456095fe89d701fc54c85a101121c8c27590fb03d649da391c07f1472032c2f289bb136e1c8c41f875b25424c9c0ff840117891c8e28c89e90e3e21da275c07f17ae0cbc15e89e904fa28e406585e70b4214c40e285ed0bca0ff45c789bb136e2f8428584eb2542086c99381ff0302493c5e283b103f247543758077107e1cf497d829689d71d4c3e884a8894b05e45af43d1abfa17fa0c7c07f0196034c5194103865e1292044c18f011201fc1e88b8e8113063c03f8079153201fc5c78201011213ac5f1408980fe2e3c0448bc5106654fc8a5883706ca4752044c07f247a2eb42f282010fda1b348ea883f0eb6040c1008227049e087c0c0808887330d941b583988abb0ca407494908a7b460c3a944eb8dae57f490b4461a1561cca226d2970e71112e1d784ff087714c4457418f831e01fc03c8b4b089601fc21d8bdd171e23ac5f1818903aa11340e886f50e322f842308a3909d61c8c5e244eb83a21bd4298859f100a26ec4db915b07fe47d4adf8107029e051c1a384ea88c301fc2f28121019a094c10d915b0ea62f141fc8207190e4b62226c44b00fe10ec5ee8b8f175a113451c807f08c242545f044618dde06242f286a122ba0eac42391b10eaa4514983821b0e1615742588460889b01fc5c78189019a086c9588752889701fc21d8bdd171e14f451c807f17ae26d44dc844b175a1d345e291f5021e11323a6c07f11d62f8c0c4872392823342226c07f17c2203c5eb444b8b3606242f29321260e155410182050e9a11342258755228a1c8c10d870b0da21b543e3453d80fe2f5c2cd8b8f03120754090807d019a094c29e821b07f21d5c8ad91b1260e2eb2326c447089231b45f0443b80fe2e3c4758be313d2167c4dd89b708761544217852313a21b6c2408497219910ee349807f171e23ac5f189e90bce26ec4db8bd70b36193451c80e90a4e2d5c241925709c210ec5f0849701ee11248d7878b0aaa2eb23c5c59f0a4e179c34980e924ae17b429886eb06521e2c1fc87fe8f170ffc1d7464d80fe2f5c2cd8b8f031226ec4db81d5024201f4129853d07f208548ad8401175a2f842248555837a1bbc2aa45b1a3624c1a29ecd950a7a3a6a230d2d30e2a16bc23088468aab4c1c2aa93208ac7165441e44ff8dee0d24925447b8da21e2a1d5c8490e1d0e5628e84ff0e310b96350850702024d420c7c07f031e01e2141c07f00f1088e063929083831b5c8ea418f831e088c0e081c900fe2e3c4db8b4b13762f141fc85e50bda081c65f8be30a62167c37a858d088e0a0c9329175008611ec0ce8d4b133a00a451c8be1042604042b1870d047e2f7428093770bce543a141c07f171e1bd465f8be30bca26d44dc8249126a28e4423870f27aa1c4432686e917c21a6434d828317ba1a4c2f385192606495c11d80c7209219742d84283819a25042d842238382072403f8b8f169617b44e083ff23ea085451c80f90b4e1bd41d783ab0692088c5f1883d2b66164c1938cbd18a62f5a111c6f500fe17944dd89b70a62163424584470fda22a436686df17ba188c85592dd0fa6518c6c5843917c1070603f8a98831f01fc5c78b4b15322eb42f2913122ba2f14423884910961d548a287930faa1c24385818f00fe2e3c8988bc5038a37442f2915d108e451438486d717c61b3442587d50eaa08544dd89b703822f741118a3919ca4a240838be1118e0b940508bd6844701fc8988bc5038a374437780cd0b4e071403f89bb136e2d948c08043030206741118c650b5e57745f041c1842a24244818a38831f01fc36b8be30d9a085437789b51372092451c818f12122f720c7c6d10daa487c34180cd0406081410d818f06ca0dac0e08283072924264dd89b7080215445f084a917ad0df637c837c920f074c38c490584e20c9c14c490184ea328a3cec33b0f3909a62d0826923dd21ee29094a5296221ea47fc0ff021e311a47ec19b067a49e2477cc7b108d23b66d981231cdd04de06581370435231e9de94ae91630af415f82c11db24bbc6fd48ad81e6179c75b489b96de0c0a153c2a7078d0a068d290e483830a040e0488d8d5a059a43fc32901d2527a1cdd0f503a22d3414f91c522e507060e0839a90fb108c40a487ba92a05aa434d4710dd5219e24c90848ecb25f426d44b5896a1d92399d32907dd1c0627b90ee8907038424146e18dc21bfa055c0ab0e6518a6018862886871c041a14863827e263a430c14718f120562ef8c9e8e3700cc618432f8b420cba250c51d0941106e20d871a8e97184cadb471f8de61c7a2c2c585239117fe2f289a68bf7376cae6812918e516b687d837f0aa115562d6874a8a8706045fe44ff8b0e1bdc95744b58faa0ac21a0c34124f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18bc30384178b325684a3f83a90fde1b9c2b486e90dda458ca8d83378e2219943f987c30fde1e6c03f87f70612083c1e1825b066e1e3c40e87a3100e1a1c32c841711c2143c237460780fe0d642468a4725f2165c9bd95111499123603f8883110e20e42eb877d0e1618bc1c786f52a3629342cb947f07521fbc37486ed22c6181c38843c98bae0664246859928fe1fc48a2870b0fde458c340832907921c449ea869927862bea1e4c271079112362eb8a4b040e123454095fb0efa4be4a9e82210e1616442cb84b1165d1236525838f0dea175c3be951b153e1fbc21f852d0bae458c3e4871127aa123434c8bf715292d4e33287e2969f0af41fd4b4d857a06623bec8370efa20fa5a0c78d17f52cfe18d87a0966b0af459a4b3d8bae46ec00494fc96772d2c03f8aba967316ec8e94b23964601fc03c83f517892cd65f98008966745cc47f91e2965f297454b47bf840245443f887550e4a2cbc3df4b3187ea2baa597c181165b580c01a4b2983022c9eaba947e964b2cac9128ade96472bd41fa8aca96431b4c3f14b1d80fe461c88e8aac925b0c6c4964b1b8b222fba58cc5a7162f1bfc58ac6cd224d2ae613088011049210e3f88a9e8b6f469ca0a85b710852a9e8dd86150fe22a965a8803495432a8401a4aa3840237ca550c2071be50f2610385d923761fbc3f8879b0eaa451491f932723aa1c2c0c080c70d9a0f2254fd1bb28fe165c54849058b3a24123acc207243e033428887530eb21e6c39d83c7027a0c1c9c2490581461db48528904953b290c1fa8a488fd706942d087eb234a108c49e8bbe953717540678d90951f01f45528738951b14542898bd08f772d443dd47dd96a21fc23b3c59d0ecd1f363ee85af0f991f2610387c895172a2c52283b3148d15062f0854095170edc1dc8acc950b568455f4541884a164c36b913f0a812a0e37a8a7f83920eb2106c20d15d529f68ae8ba694f74f84a0180dc94f310241f94a75851e0eb2538ca4d0b5a293a2b7c595031615bc10d42298b2a062c0ee41bf837e08a21b9cce106e656ca472c9a500fe2392537cb4900fe2ae2536c07f155d29ae516807f13e927b6504807f13d929a65a1807f15652996518807f13f1298e44884de94c3080459b4a5f9e3237f40978d96920f50544834a5d952616b45484a59950248f452d4a57a47a288251ec6110c261c1239ed1450e7928be2ee95508f171e2c2d5880a872b10d41ca434d869a0fca514d46d0636501a513c11d01f2545a512cd8f1e3611ac78f4a238bc2452250fc5dd2691287609681331ae5286e0988de0942f2b7c5d385e5097128565a88ba69427460c3d29188941f2bec4fb850715f1282e0048d9c93d711b46ab86288d7b1af43f1495d92ba27aa4ecc9d90a1e14145e94a078a0e144c5f049e393c623da501c13f2b0927ae8298dc508d6412a4f2c2c11c6d278e03f89b68ee3072c95d441f883e10843b849e1996e34041658c1c8017002c68049df9bda38d429f8e3c93b32f5c2818be093af0efc1aa49d582822752214c429172d2756036823b287524d611d84369213242449a8db293a72ffc96d48ed849a3d2a15bc2bd056d218643088ec93a305449aa49cb816e0b749864935926a3ffa4e2c46b2c6214ba4e1c2e925d9269e236881a933b3f649d68e36924b01948804311924a0c424cdc1511e9503b615e80ec933305e44e249979b2a37ec0988f46932b167c2d190e0932316e4867498f8b724b1a4c2c5bb2411260e0e282469303094c121497f8986301a4bdc5a31f6a451c5ca4979849e374a1a8d3af06a125de3228053064e09f24bac49527c5257e7d082c71fbd25764ae904d08da370a4aec46708d2371a4a6c94d20b125666d18dc9058e36b24aac9551f160d74755495586b60d9c75c493b927641524a6cf9d058e3f6a4a5ce5f058e39b2302c5310c09250e82a8f9b05a238da49dcfd9058e3e6a476c8ed1c4524d60958e6e8c07439430190e0856b0af415a49318bda584a493c0f7048d24964928e6d060a39a2492c307185d1b163628da0921324246e2812d1b01248e14b865328250f8e36083e30e4503760e983ac81b3036400180dc92430b0c824400b80163072430c8611af204946c04861825204bc6f1442998be0c241838e82807f21847a5402b8c7200fc21494eb0055242e22f8440900b11ac4024909826a04a473e411582420452477c2d72609231e0a980411a1122be16e8776915b08ec5144879958a1414563483380da1c5a402c0330c5602049ad940a8fff58fcab747b7807204cc25787b701b91f4e31e92a68f8f028c9ba93648f1700bc38491f922b11dfe5ee8be3084a2f5a3b0c62b281503c615e80f08e9b040457d473d8bc21c2a399c67d22151c8e33d87048c9b00247b1444d80fa166c3e191b1089905c60b8915c8aab23bc8ae453d80fe28240668b44854b00247a5420b85963b62079cf4b054a3b62044c08900fe2e3a044c07f011203cc0c4820b06df2f740698761268d082e079807f11d62f8c1058b4b040248f429e89411759082e07981d5011213ac0c4807f11d62f8c399836f0e460af410586cd23ba1cf43bf420b80fe03cc4758be30112075427581890e4615445eb859b0c9a15545d6820b0e9a0ffc5e2477f8a4e0af42a784df0d6a078c99f47338e461dfc3998eaa8eff167c15e807f2132) (ReplayFast.packedGroup 6 0x108c25c41498b224f2497c8b2a80c309bc030814900fe20e436683db15ba45a497c8af30b2e069457684918f1a51ba1edc5a7066f1b348c6426f8272175c19b807f04de0fd459f8a43155245441ecc7ef06f71e1c3d0426f80c204e419b807f155e1e842eb8a4904de454219bc1390bae0cdc1ec8ab114960dec4fb43d987b20fd403c83370272175c1ed91bb0fe21d545a884910f7e17fc519449194122d14065821b0302062c59643db93ce296c52c83d10bfe1bd436687551bb2210a1ecc06102720cdc2eb8b37151228b41bdd54322a10cde09c85d702920fd403c824d066e2ac4525951d22a2166456f87f1224e1bd48a286cd0e1600243c6869c866f04e40a4824d058a0fd403c91bb0fe22d443aa86610bae45143858681066e00d459e8c4b07b60f6413092f506f6106e6488b4486f7149c3df84010bce16b45a18c95168d0cde55183cb16890b166488a5a829301845a78149166201e20a4c13900c2324459b4139827205241fa82c500fe2cfc4a889ee858b240c0a483f5027201848b08b3f00fe2a1454e4149829204e403f806112a227d20a4c149027201fc03088d3119e57d20a4c13900fe01840a48539119a2344ad88a488293175c030813900fe2bcc1fd90710fde1fc48b191450e161a0403f871127aa1a649e18af0827304e42eb814907ea458403c82c5038a1d1c6f78423142e0cdc342877d0e150cde3a381a525f2165ca378bd0858b05248b0813906f60e4c12983f500f2458437182c5066e2cf21bdc14922c20e4c0a483f500f2458409c82c50b3246ec3f88b510292458410a81390bda23fc97c86e30a6225945d389e90bce0ec416442c595020fd403c92f90b2e1df49a38a5c829304e4371806115d60b1451687eb02910b1609c80610f320526544859906e224e409cc149058a12441fa807902720dec57e4139a2c2164420d84f30bae41c43f891450e161a043fd873f0eaa1fbc8b18591224e1b341fa80790b4e032c10d818102720f341d483890dce503209cc1c507ea01e4065821b0302482c03b91610b4e159c09c80f90a02145409b83190c0e1bbca0287148c0f51bc5d244f38b22458497c8a2089230b140308bc30b22449c36693c906e34be45cf42c58292018412982c522c20dc41c9c4f314950dc61fa807906e20dee51b87bb00690dc61fa80790bae164483891270fe21b348a2870b00120cde1e7878d20e50b1612985d71512262c4c38bc315d60fec5168615031646ec15e86cf10121fbc3f887f3177e1f443aa8661228a46c434987250436205438581ff018e108c26f85190a462f045de8a8f273212420a4c0610bae0cdc0e285a704921d048c08b652bae0dc41bd860707ea0904afb8ce500f20f3c431814916663184162953b135626841c996108c0f26244c695f4866f018419b8aeb14964584279c59908374be456f433780c20cdc1fa807908362a5c01a87dd2375106e1fa807922c241c43f88b51083612362c8916125f22e9a20dc5d720e21fc48a2870b0d0219843aa85910796105e97c8a808797062c40a821b0846226219bc5d715122f0c1fd818b23761fc43aa8661228a086c40a870b0966108c5ab8bbe80c3106c03083370bae4bc4127841706f21644537433788360f2c03085d7066e4bc403f8aad22ba21348cd907114de06943a38553156a54f42878ab2879701849f986f50836175c97883ca883701840e2833700fe0efc1fd87a10632240c20b855f0b22165c387884d2336106c0d2874728de27e4ab08b00883701fc2798b04882f0ea43738b18866f175c19b841725e22ac220bc061066e236c46b85d72bea27dc0cc8adf2a7a4be428a85130b222bdc57c85ad15f9066637a93f303322bf219bc337244a018420b824f06f229bc2c89071164e1fbc0c0916322ea4574592441780c20cdc9128417164a155497c837b0b2e154c53444178dea4fcc1e5c19914dd0cde03081c5040e06dc19b80af07923ab40ca43c98b2241c44c98b18815f169c10380af0e8e37bc8728555144218945d340af840e175c0ca8b1b0a5a41c48938b270fde1fc43f986cf0da6060429f91630f921d548a287c303f24574110870b0bde01dc5108963174a02bc2558515083611c219bc1c504921d041bc918116362ca20dbc207036e1bd49f981950333164458c406183322d342eb835925e20f2403f8061148222d445b8b1d0f421df4ad88839076e166438590710da61b3c37a83a90fde546c19b43c98bae066497883591562296c48b8207192e46ec2cc87ef0fe2449c3cd9163228a1c2c153c62f054d0cde2b486ed22c60cda153c70f054e0f2c37486ed104506665a685d706b206641e488390f421df4385862f082e175c030807f06b2276c2468a4725f254f42c885970a2629c452943c983322d341e4859928fe1fbc8b1915d0c0e2b7c5108207192e2c9c31281950302580c5d346078bae06645a683c90b3251fc3f891450e161fcc8d887c30fde458c89383590dea546c21f89f715ee145403e88d511b218bc38787110ada15a437486ed0cca1ce423887e70a7e43b221fc207192e24e40ca43c99496279c103862507922a0497c85910b2e2cba1e4ca4b071e1bd410388a3113e175c3be95050e16546c5488a9f0b2e1fbc21f83a90f361b3c37682a70cb906660cc8b4d0bae0d6419483c900c220e43d0877d0e16)) (q (ReplayFast.packedGroup 6 0x128c25984ab06521974a2c943f1a61088603f821f04420dc449c8bc286e3087c110807f0dea46ec3f991b10fe219843f791630b32034c2ec86150316488436684231bb22ef42318bbf16ae28b484487388443034c10391bb0fe245143f7879b0b321764a5391d5164e031c366870b03021a041c394b9087d087e10f807f15022a2410385d900fe4e4ca9e877d2bf616442cb91d50e16088454b86cd09624f0210fc07f0dea2a2410385d90efa57ec8ea951b043e1b3454f81810fde50ac1c3434391fe21c2137c6e30a62179c4f483b1068620ba0e0c07f142904e61ff873e81a704e403f80790382034c8dd87f10b3201fc5a892f90dc645844b4896507562e9a069c1c123761fc403f8079154a070409c818b00fe01e48dd87f10eaa458410d80d3091a01fc03c818b23761fc43aa821b0196451433087ef22c617648ae807f04de28820e0c13922c2085403f80790bb222844528a810dde4574423884d228a4d1c3848a930d9a4bfc54b84012782584454a41398e96166403f807902720f2c49c837123761fc43aa87ef22c6176403f82071616070410f960514f90f2e8dd87f1228a19843aa85d900fe07045e193470e162efc3408b350796094a3a5c07f00f217645448a3b0f3e2da4af6473f842a0184955473b867e2f9213dc0610c1609ec392c691195d1c0e2898a9a8db31b340c0832d070d1b3e3668181071919762f287c888430cac3e343bb88420eea0e7c41f039d18de20f93828c0f01fc54544eb80c213aa21cc703087117fe030943c8a2f168c28b45ef80c2473a1c5c06107150e1e0308386871b01841c6438580c20e121c1c06107050ff603083fc87f301841fc45ad89ae1f4a2bcc0611bfd1556030941084f3074413c43b18afa0ec2218d1cd08610eee19783ba844b1754112425780c2095a279c1c9108912e6a81877a893f14dc49943fb8086300a1c4c2492ae10dfe379874a8107020c48740758b0201d21b9c637287d0dbe030820720f21c2438583c7065a1b3434082a10db10cde3cd8a3a84972c6c1248207038a17642f987f10eaa1f8410f41c196162a8209cc78d0d9a1b8c55341378d2603a4293898480c3018409c83f5049604dc59d8b2303820c6c8f541c1a47a2bfa09bc1c100c2092c59182bd07f604e41fa85a713c6129c8ff813700fe47ac19089fe826f2bfc2d389e3094e47fc51c80cb0bca071418e915d108e212c3aa914516a21cec09b821b0e122f7407c810103021b342b38be1079a125428c838909f2161ca06413980c2092c59182bd03820cdc59d82bd066e01841fd84a709e6093c09c836f00fe28a4586436f95fe2dfc5ee413989e61bd40e4869d27ce169c1b7852727e6540c2d392370aa6025409c436f86fe463219bd16107f5092e0e083bf0496101c1b9806106de0fd425c89ff1576284c57f424b86de0efc0e0806107f60cdc1fa849f13fe092c57f449f84e2155219bc4a7038a169c47e93f306e613cc11a823b093e27fc57f8b13063e177419b9486893f0c9c24f456f8b8a4f3a24fc07f14720dcc37a95030b4e32841388c53052e463414f8bd7073e0a2436e80770eb229ec24f8bdd01c60abc06244f3a2ea0dfc9e4436f83820efc030836f080e0dcc1fa84b9235a2aea25cc07f040e46ac5a544a791f601fc4dd43f5975a01fc57443738dea0dca1b7c5a711fe278c8ff41c180c207041b7839b0382018457f436f86de07040308aff11ea23e44ff825314260c7c418918915761a7c34d87a522c2458c1fd870f0dd209c41938f1f19f63b4a1cdc39b14a90dbe1b781c100c2295457f839bab422ba21b7c1c100c229541b78abb07ea2bd41cd953f0d9a1b8c41b948b16250fd657f83bf164606e418d8c93145220c42078b11161a1a643d28a2726050e6e55d86f515ea452c1968b4086df070403088fb11ee0dbc36686e31626522c41b91630e224f5434c8b1117ee043c01e849b0db90dbe37a8dd9160e45841fd832903a223ec47b82710fda0e6c8c6829f052e2c4c2ba8097199606040d5801f04220dbc11f815128aa110c5ab8b0d101e1e1458887d71026458c894436f960e0ca4087813f16225154407844316ae2c320e0c07f00c2070459184a717c60fd403f8079064e0dba253c20700fe2a644da89b90bca14b466786cf0e4a1d4c3ab875d22c61f243ed8841102a1c2c2f784a70cba1bb438743f592722eb21b7cb23040e01fc03c85e522ba211c3aa91e1228a4c9c1e3888b0e15070603f8061057a2a641fd836f14720fd40e08b3a87eb032c03f89bb136e45845d681bd09722f8c37183f4897301fc667818b0ade1b3410d807700fa1d5c5eb87db10fa49ea1b7c2bd07f601fc0308a9906de2cec10091ab175a0666aa4819886df01fc54c836f0d9a1b8c6678be286df01fc4dd89b706de2f8c1fac59f07ea0eac5ee43f58bca034c9a384b9107e108c3ad96008757167c29882150bda179c4f4857886df01fc54c818b06de01fc54c9161175a1bbc2f2915d0756211c3ed8755228a09beafc83ca833324e45f1413982a2051c8f18c5d10cd01862eb826f00c20fd409c807900fe20e436693c9157e45a49c98ac90b2e06942488ac282732cfc13781390bae32440cc8adf22d2059457e86850e8e2be20a4c3db224d04e659f826f02722ac42eb84f314de164489386cd029113ce3a38def168a) (q (ReplayFast.packedGroup 6 0x6da0cac24b22c201fc0ca8bab16e600d20cac5d90326458406881c50bda01fc2c8907125f21fbc3f9896312ce2ea48b187c3032a1c3c38886e70ad21ba437686990d36069c9818ba5174e14543ec84250da61f8c2374195a2c225a49f38194849702bc03f8bc301a202bc03f859125f22e7c2ec90710fe24514101c5a7224246320cac5a7038a044c0888ca10051064e08083ea82e301fc06880af02e2176451691611442457443881c5109a466c4088a37034a199c3718def0e8e06dc9058767146611f42fa85050e3e28d20c1c54d04f105c62d388ff23fd02be068807f032a02bca9d82a7034a1552057c18302e206540c980af040e03440e285ed0c4a092c29885a501a601fc101826f22622e9a137c5230bce10bc2a883bb0db61d920c1c19301a202bc0ca81c50dea1c646ec86cd040e18942ec807f0e421c245ec8183107d092e03f8721171105c60ca8193015e081c06881a521f624e43718387065a189403f8171174d0656068824b040e0f240ca41938496034403f8193146e09bc51082a30dc606941c3832d02e109be125807f01a202bc10381c50bb21bd438c8dd9146a1b34a8d91270e4220dc2ad955f1465064e125807f0bb216440c993931441064e2c880af01a2169437a8b16815f034412580af032609bc15185a10bb20aa42cb82b90fde1fc48b18755232e060403f82070c4a29f458a91a4855301fc5d29131170d0a8e03f8a1922622882137c193071e034429c8330832702bc125826f0496081c0ca82a9015e01fc0c98b870a2a1bd415142a980fe02bc1258a19032628da0dbc1a50dc637bc3a390e5071902be0db807f049603440e280ae836f06dc068424b81a21d04068824904961e640e580ff038a4ef40dd82a91d2a429a154c07f2a760a9e89889448497034403f824a854717642fa87f1228a03442d3887684df081c2ec807f163609bc0c9819484df4e4c5bc421f84c609741c2420380fe0d5c4b441bb838a09248b985ed09e6326c25c40d38de64982068c20301a6034403f821f0b3206248dd87f323624c1c510826f10561b3440481ba84df01fc2b18baa843f080c03f8a8100fe034c8988a89042a03444f388a51142223c54b821f10122a4c2008a950a1a09ba10fc07f01a603444478a9713ce060410f826fa2ce52aa10fc5150a262a4487d8a9284070344129915b01a601fc15380d104a6456c10f41bb974e1d242a8842304062e92069c0d300fe225403f80d301a22864129915b00fe29cc03f8b8323761fc48a287550b3217643848b271a1606ec550420584ea188a101c5150899070633490c1055106ce40481c11279064e0c985d90366465a0e0c42321c506ee36681812a322e22068c26f01a6176403f82a3073a0e642cc91bb0fde1fc43f987d122c61d548d89307107a20ac40b8bab0d9a16bc0688ba9037651845d341bb8aa22e9435084e881a306243aa807f260e086c06388170406081436a86d1107a2eac8a2870b12ca259c4b18969042a043c2908401174e0704068868300f20ca40b380771ce206eca70871087330e74069826f054608542ec807f1142229454086ef111e2a5c1d58a9508022a4c97c915d0efa57ec2b08849109a1c24385879323360e64a5584b104350eae03f839d111e2a5c1378a81114a228406982a30bda0eac54883cb0f722a4a1e5d2770aa210bc04680990db6145c0b743ab80fe09bc54086ef0bb258421cec0d304de01fc44a42a380fe0a8c1ce859923760cd43f985b1173d0e7603f8a8122622a22151c07f14e6315c5bc41a788a2069c946426f83a2034c2f6826f054647d48ad80f9021e051c1ce91bb0fe21d543f787d10dea0eac11286a10ac600d4302844709e216bc40b43ab80fe158c415894117bd0e768dd87ef22c61f4403f8b8b0d425564112850917122e1c35091bb0fde458c03f87150dce49dc2d18ceb17190a8e137807f05460a9e19a818926c220ac4a08bc28547034c13791bb0fe245143f791630f3616642ec807f128e2e0c893870b040e325c153426f81a6176403f8a73043e47d48ad80f9021e051c54a86a1044a225c5498509152201fc4479277152d087e03f8a8901a629cc1c7888f0545072e290821f0b12072c256421f821e45cc20241a78b464872069c21f04de094c0d391bb0fe646c43f787910b32034c1d581bd0dde09c41938297053e09fc03b839d03ba0cb42a143aba2b601fc51083cb07562eaa1e5d1bb0fe646c43f7916300fe18540c586cd0e1e1b9c2b687391bb22e92137c0d3043e45840d3826f07571b8c2cf87b484df166497c91bb0fe219843f7807f1756062c40a842316ae2e9ca3084631752113c5d241a780fe087c8b08a81034e279c377826f152e1b8c97c85970e1e2ecc9e0426f80fe164410f9161082d069e03f80d3043e228445283ab034e2a4c8b08a81114a228497c87b90b2e2a54548810f0a4247f4250897b011a16da0d3c59f0dc614c410a85ed092654644f485e7034e09bc0cf83b108b624c21d5c07f043e45845409169152d0dc60a382528443439444d421f80fe087c110837114222e7a1b8c0d306e2167c37191bb0fe245143f791630b3201842ec807f294e2c9c38581812c06155c53e8681018e12c4255865d190e34dc12981610a5248ea1b8c061040e46ec3f891450eaa1fbc3cd85d9294e325c3858aa1032a) (ReplayFast.packedGroup 6 0x9446cc851901dd0c0607f841d089d08ae05788da810f1664a90884d0e221a6427b822b0a0203e46ef85f6804f008c452807f1111008e07f85eb193600540138023003a021c180807f2a620212180c0ff0bd6326c46d8969094e02bc91e8918810f03fc2f58c9b083a021c4b489491bde26cc8b484a6810f01fc42c88c3004e01fc00e8015004610746f7808701fe17ac64d8085094e41c418087ef272e22e2180c0150046007407f85eb1936009c0578085083a4be4a988591060237bc04342ff986e0bfc03c44219e6a0d7c7a7430192b602bc461428390ea28dc440846310e509fe0048f4b1e0622c478b4187860247cc03c409d89f613f424d858708ae2dc203cc283159601e40c3827f0a0202742eb947f297e1fbc3f8831922c64514385868122521aea13fcac704fe16442cc847f09e6290a13fcc4d28fd080e2eb8202813b02742cc85971486102c5614187813a22f445d827f030e2aa421095f51485108604e88bd117616642fb87ef22c61c4434c86a1158e1c3c0878813007a2fdc373857509362dc20c3c227030e290c12685992a4217dc42687ef0e2253e407c8699013a17c418a8ac70a4213ec97a8f08830f09fc04e85d7295654f43f78abf2a6a53e437a85a727e61a6407c847f0be22b1c84393030dfe2b0c0c38ac484ff01e455e809d117a22ec13f8abf08422aa42f88ac70ab612e42c785910b2e11fc56186f50b32241c28f845114860254959455b88422aa43af855f0bee1ecc3f74421813a06ec8b68a4284ff2af404e916d1486156c561827f12062aa213fcabd076602743a1827f0841156e37785578b2e12e62eb9334813b027456189ef159601e419cc9c92a7102764f785a306721fbc04e9183155102762d184b908a2155c2f588bd1176156c0e2858d0a6e02722adc5a300f20ce43fd87af13de273425c84510aae17ac5218253230a2afc0e8858d0b8a31fc35783c08aaf1b9c56585571c362b0a2abc6f5157e15dc8b38339959612e44f7956120e22b1419c847e897312e45634555a7aa41ec2b545438a1a1664ab4905e897301e44f781011596143425c91888a2f14340c985a90e1a15a493644f3958e22ec286850910f227bc02a8ac289731e943d687d123364fe223fc07900fe2b2223cc47908fe1632256cbdd00fe2c32255c07f1611124e4db80af11ad12464a2807f117d12361309328875f1be430983af075a0f34a1c4473815e0222069c0d31d3111be1b18ed6883f057c0a3841f26f1116e29885e701ce520a1bbd3bb21e23db2102c3770409113684c872e889705e44de443f8b32165c52644198bda167c10a843a882f175c3be870684df16642eb821704de0dac89344138bce1062202c6db12e50fae371874887970044013817901b90f2607e8101156d0eee4f980af14550eae52380af150d0e76239886b08e10e662ed86cf08c50d5e30986f32b690aee39982ba8687024ca124331811e2f52194c38d02f20e120fdc5750b1207ea15cc49528950aa630582750e490a9e0bd8352854713242094281834a1b8c24881b684df16640dc872722a1085e2cc81b923664542102c3750502155a0d9c4db186a13720cbced506ba3b5a0cac2cf1ffd060e2cc912682e3381c8dd411380c20e3485482fa81a70da474740d19b1610e410240af815e060c06881130b4a01fc0698171014a49da057c183022602bc068807f01a621b44e08ce5014225944d587b924ee26920c1c07f01a626c483887f10cc216442ec807f01a6098c12e883d04ae25120b8c6551349044e068807f01a626842cb92f92a7502be057807f1312034e0ca817101a6060c089819700fe03440d382150b4e071410b84010fea01fc137859725f2449c0d98ba684df01fc5d28b7317a1092e2cb92f8842f10744b492f90b2e31f44d141a78bda326c10b419781a201fc01a95610fde1fc48b191452a0a1b349e4915d1755044e2c880d10b4e071403f888f25f225245bc91f50dea492c0898111068e00a404e809b170e1bfc90585150d9a4a0a0c1c0d3032a04840b880d10bb201fc0cb81a7030601fc2ec81a7032603fc06885d900fe2ea497c915d0efa165c426870b17a6466c340956102062f620c1c53101fe169c0e285ed0dea0ffc33f83af09161bac3f690ab030651c20d3c19317bd065e2ec807f0326223c5c540d3832a05c406885a7015e07142f685d900fe26345c1888f03262f0c5e08531032e2e7c97c8597177a1c6463e84a101a61bc491941978a6202bc03f80d10b4e071437a9255177a165c4a09126832b01fc1a1817101a2169c05781c50bb2069c0ca8197042a339451b84011466085c51086ef0e1e211c426914523361c2c9a3868100f210e444985651461085e2d381c523ea085c08981110052068caf74195815e034403f8591032a339441e8a18834f01fc1a1817101a2169c05781c50bda17640d381970496092451a8a370d4214c46548a3305462884377826e854717b410a85e713d20ec42d381c507fe112a125c1a701a2169c0e285ed0bb201fc8ad824b0a6209e451a8a212bbe1bbc519826fac2228c4069826e84f30714971424b80fe2eac01a87b917bd065e03f834314d62f0c0dd8196834f03442c8807f107a240c50c419580fe20f45c14171832a05c204ec5a7264a0274048802902221274946419581a207140ca81a528de)))) (q (q (ReplayFast.packedGroup 6 0x149c12e819f040a130415e8011008a16dc13e861b046f0e0465e92788023042c12e819f020e10cc3498689056e043c293832b0bda08dc10285c50b9a1314260816d057a004211bc25d033e041c21986930d120adc0878527065617b42da85bb09b2179c269816d0023092411b823b07fa0fbc0088029009e09dc32d86132a520d54390901304b611cc5298afd11e256c4589465b8bee1174378858c80231a4c31f825d0bda004413e829d09160a2c39d85f6840b17b432d825d0052188c10244338a4e17b49b2876d0866134c260857b26ad067e12e819f0eda4cbc22985f70d8237620cfc5270fee172c195825d0bda067c2c4858b01ee0384083816721360a3c36288018d52195a362c6930c7e173c2e585b90d1209742b582b4833f1a4c31f85cb04ba067c36286a917ed067e29387f70b9e172c2e385b9065617b4309848b033e038408380c5048e0f8439147f78b9616e4025820580a613720cfc5cf0b9616e412e827d00520a740cf90e1210a4ed43d9823e833f09740cf820524f11b162fb845d0d89192e315846b0c951c7ea568696894f05a46b3816688b7179c9e68521092a4d9c9e785eb0a3e129c22d94a280df01bc014444d8b4e56cc8c68a66857b0af422640798e3e01e2246c48d00f11fd6453807886ef0af41bb42a9855201e23f5c90100f1034606880788e0f1c1c03c442b885601e2151c2a300f1044e08980788443088403c4139857a04e213dc27b00f10dbe1b78078826f04dc03c47e7920a01e23f0c2bd21d51f7615e8c328fb70af49d947d3857a4ae221cc43900f115762ae80788d071a0c03c446188c201e23e4c87f00f11e763ce80788bff17fc03c4209841201e23e3c99f00f10f161e280788f7f519c03c41e3857a078a3ddc2bd21151dae15e876a8f6b0af49864219857a08623d9c2bd10c514ce15e85328f5b0af44b645db8bb601e23d4c2bd18311e8615e954c8f3f2d5c03c4789857a1e2202fc2bd00bd016e15e805a8f330af484c4793857a4bb23c8c2bd2ac51e3615e92f48ef726fc03c4777857a4cb23b3d50f00f11d96a4480788ebb0af4a104759857a200a2b2c56500f11d5e15e8fba8ea70af4861474ba78601e23a1c2bd15811d0615e93008e7f0af48ee44e5857a139239cc2bd0eed1cce15e90ae8d1b1a3403c42f385e601e217ac2f500f109ce139807884fb0af413e42ed85da01e217bc2f700f10bc6178807885bb0b7403c42e185c201e2174c2e900f10bae175807881d703ac03c42e385c601e216fc2df00f10b6e16d807885a70b4c03c42d785ae01e2156c2ad00f10b5616a8078855f0abc03c40e381c601e2138c27100f10ace15e82b28d171a2c03c4327864e01e2349c69300f11a5e15e869681eb0af407a4303860601e217ec2fd00f11a5634a807884eb09d403c46918d2201e217cc2f900f10ff615e83fc864b0c9403c40df81be01e2072c0e500f10aae155807881d303a403c40a7814e1032386c2e50ad21c32397d00f0051186e2f886fe857f001468082bf196d113630d844c831b063456d472586760e12390cc41240e277c1608eb10a7e3f5a180c3011ed23ddc1af8f6a8e3f09c41c14719a0aa3e6c1668ffe813b3d2c76c82cd1e2d005600a809c88b7005422d4419802a1062246c015091909e600a827881a300540684707802a566237cc015273d1b7600a8ab8872b00541ca40dd802a0372367c01512611ade00a89268877005421d4683802a21ea230c01508c1040e00a81028cbb00543b2416f802a05ba104c01504110f1600a83c4876300541d84625802a22a2311c015112117de00a897c8be300548d745db802a362a1c4c015071116de00a93788b63005438f40f7802a03da2c2c0150b0916be00a95268ad700548e54401802a10022b2c01527d9074e00a81d28ac70054887455b802a1b720cfc015033d156600a8dd48a3f005485544f7802a2092279c015215912e600a86228053005401444a7802a149c2f385312969126e0e1907e8923027c14e436d802a298a1b0cb4500fe2ad2069c0d306c20d9c61543619e820db476b419789220d840cb44919d2e3a641ad8e8e81a7034c752447f8c7655121b2c3651c620d8c713436586b60da4715430186023f4c1ad8fc686030da41b18fc0850b0d947a040858a9a17a2010c0091eb5006e37a84028027278c00d8021114216644a2825d004a004c13188d7035202bc0c48915049a3a3c74b835b0509008600d89e32a76235c057923d1229006e00d95310921006e03f802103aa006a010d4d90601006e01280130042006c442950301090c064f1849104ba098c1808838889f16641dc916e883b1b340c143018d9a105217dd3f50ab10a0e03f88ce84a31adc0c3422b84c20974a19933f00f103fe17d8f6d00f103be37782e4814f1ea48d887a522c6454c90840878b724db2013c01504c22002011cb8f00fe2b6a00ec59903720edca8f81e0802b00744dd801d002a23fc48c8c9111b5007600a885100fe238c00e807f01fe17ac25385971112326c2eb939311950076253801500fe23fc04388b8802b129c180802701fe166400a8873010e51fc42d87ef0fe2458c330914522ba21943888da90d32167c27b8a370a324b2443a828310ba51b43ec818100f21b342ff401592a208ac180895113461454013807d0046005400e80a701fe) (ReplayFast.packedGroup 6 0xede00b80730d9d0ed634983b5076e01841fb84730d9a1a0420b8ae9144612b2206caf915fe32a457d43f783a256fc1ff83f8824f04b40938d76824704ac09143ef9bca04d450d43b780460edc12682f3032d0ede17982ed27fe008c1278196876b008c179841486670ccc83243b19e8211bc79340db807243e429f87bd0e6e036c01ac07f006a2f8a1d7d03f06b640921cdc6c327e90e4e1b6807f168e48f45d4436d95f600bc55b418d8046352401a402f805e0fe40c682c903921bd41aa85a700fe008c030801305120ff4193918d142627fc04f88ab053e06045178b13080a153c068879f26ca2c44256880f160d029e053948c86ab54ac1d6403b808a00ec13e42c9805e25c40c6c3f9005e169c15e83f500fe008c0308013268220e48be8ae70d9a07fc37f85830dce1bc437983a90e1e18942cb884d15c62b848cd932f2ac227ca053c7a50f4e04748b1914522ae44aa017c02f014e01fc0c682c914a5063605393410045029e03f802300c2295458983b9031a029a017c355005e0d5403f8a54805f008c1dc840d0f4e451440585ab00fe1c2447a88f9005d0d56164807f057a217c523434d80fe2b72164c0230b3206e41dc9322857b54c40114047833a00a2011c061008e008a13bc6411aa6556c23c42678a524412113c18b1402425c1fb4047808e02bc6488266808f011c13b41d980c21bac1d7845c808f018403f834d044e0af42eb82c915aa011c56985970a1e224c99b87f1159a45144a09504808f0d34030807f044e0af42cf85310bda004c1aa8ad72722147463e84a108a2011c21a85f103b2254436781cf020e27c21aac06100fe0b24aef8ad4859301fc030834d07f2089c15e821507fa004c34984010592040c2a8841d14890b26030807f15ae004c1a68227057a179c1fc82150bda27a41d885d715a64f1c3f891452a0a1b34164434d80c2099c03f80130ebe103c18c831b0f0e1fbc41b947f29565414a91858f0a021b348c686ff15ae1fac2d84345a0e22b6215ec3f904ce02bc03082bd068a164497c8acc868b02bc0308ad8857b099c057806115b2099c057806120e21fbc3fd91630f5e2b4415e8341a31227c215ed1f5021e4f5456b427780c22b42133c061163e01fc5554237959e01fc5c14123925e37940918e2484472f1403f8af482cb181c5258ad1076a2b7a0a1c07f07ea0edc52a413786824a4c201401184ba17b4293801102ca0c94349879f026e157407482770c8a059c0a1841f0116028c07b85370c0643843fa85e72142099c0ecc5f10c09059619581650d32149c008825d0bda0ff411b807f015e17940ec821523ea57dc1fa8a990dde1c5442387550cc24514385868102860af45f1818b102a088c10d42bd8a62116c2f390a1056e1a9c32983108287149c12e8017003e0384241836d02ce179c0a142378a4e097400883fd02ca17b425182370ca6076410a91f52bee49cc147897500e61a9c30c86251f6a43840d9831b200236cc4e28ffc83b3059435485270022059411b828f02d6097413b83fd0eae0af411a8167024217b42518355068a34047ff90011b663fbc4e2846d103607647fe834d1d690d16161834486ab097425180051fb23f6c6d68fc9138a11b440d81d91fae3ac41a6c4d50c8a265439f90a10c350d1674083071fb90af631b8fd51ff642d449042378022149c12e83fd02ca0c4439c86790d52059c15b9493090619144ca85e7014617c46a941b387262bfa0b2c52700220974a80823704921aec15e868123ea06cc0b380a302ca0d141cd843f29fd0d1657f8afb15ee10fc2848c3c82cb02bc1fa85e502c906ce00885270d76136426284d703660ff421442378a4e05a40708236857b004415e80e1169e0acc21442bd8a4e0974008827702ce05a435d863f0d1217c415e84990eb2426a15ec75d0116097407b841f09ee100c19e8a7484ef012c0228166846f1dc4307414381464382008c10702861a4c0f18011046e08ec0a684d9057908de08381430d26004426c86890c7e179c2dc852704ba0cac0b68045051e16dc13e82370d5217c430d83450aea081632b84b8828700442f3820507fa050c0a0814d29260bfc870875303b5050e00885e70a4e050c26a90e1065644120a1c527040a0ff426f81430d761d4c15242058022179c083810b04ba1e7c029864521c200a41388765265e09240d692792a8a37620cfc3f905b60d32008c0110656043c08385270d76067c10286a70c121944379825b0b8a09dc3cc879309bd09de12e879f04e62654367425b8a4e10ac3cc84da840b041c08586770cea08120cfc10f020e042c12e85ed00c209c413b875300520bfc29b82110f664284a2786a680230cac0878107021603e412e84a30c7e1a4c0f180110aea15dc2c7859f0b4e168c4ca835500c209dc01482370d52096c0cf84c50f660a741f78289086601fc0578a9917c22f5c5d68e0f17c510ce219831b0982134c1db8a4d14a229543a78a5289a70fd45708ae70e9e2b92260cff11fea27146d843ef8422018434486930bda15ac1f7948f08672bf457f8af70e9e2bea1f7c07f015e2f145f095eb27a9067e195852704ba13740b685cb051e067a12dc1410476096a1aac1070d26078c29393330eba01140b6823b057b0ff412dcffb1c660b047ea419f8cae0d142fb4011820e1a4c344863f0216)) (q (ReplayFast.packedGroup 6 0x3b544ea8f8c8073209c01c80c701560c9c17e40ab8006209c7c683cf07f1000e00180b9104e02fc01c8e0306b60da420a80d11fda0b5418080ab1cea0d6c1b48f331c2e4072055c36906b600e470180d11fda0d6c1b480ab062a409c358902c81a300dc31993df0ee61cd406880d70a92035403f871d1ce9035e0978f33081e36ea06ac63327be1dcc39a80370a9201fc06c8f33203a12c406b902681a318cc9ef87730e6a00dc090854900fe036438e8f33096239d40a790268007209c05f835b06d2105417582e10ea20c0400180d1060e39d40a08f3281a314ec1838e748007209c05f83f9104e128c01c8e0305c20c043348633077e1a1c0e0881900061dbc49b40bf87fa209a05cc36501a902c610085d9147e008a02bc7ed00331b3400c8057016213ac41582c509d502c6525818315fd015e03f802f1676060c5204019803202e405f86fb064e0a5c2d385370386008c8c08179018a122caec8c5b030241fcb10801f0d9a05ec24f858d07f20efc06882e126aa128c28c86bb0d9642c4058841f00ae25842328a1e81633b8c76e86311da207040588e4481a30c9c0bd82fd0d3a504a062cc75190a0d6c64140bf817200640e19181033a05dc0bc907f051e0184a9986c10d7e067c53f84088173006405f80c5064e018400986830bd6169c198817b05e21c1c14b829f2736026c9aa95d501720fe4a288439224a56e465d80850dbe15aa05fc0190b4e0cc419380610026046c17882e10e0e0a5c629829f2736026c37d8061003203442d380bf0392308c375411b803203162d38331064e05ec0308013018a0a7c17e809b00520aac1fc40c58032169c13983f9017e1bd40e492e7051e0d5205fc06127a200642d3833100c2004c01483f90556158c193817b0fd6102406283f301f202cc05f851f05fa1bcc08d8683279e115c35285011b42195c0da96270b82102403081810cd6263c1fd819103b200bc52f89ec83b32bfc5588af9175e27da0c8c4eb0bf2087429e411b8322046a062c3270fd6169c19880610026008c1fc955b0ac60aac1f985c10b9603141788297032e0a7c0f393868323169c198832700c2004cb10809f041206d43e48bc901f214040ec824109d608740c8839284832bfc57d95231561076603f802f06a60db40c8c22506c103462de857b0afe46041fd907e8033093c12685a7003218d40e486f5064a027c09081d502f6018414e829f050e0b6c17886432ab60fe41df80d10b1a06442d985bf18b6096c13681d904d6053c356824304820b8c68683091add0b8e41d8d0706123582136cd6919ea357441d8c2884d735946ad8cf11076309a0ecc5eb180a29a401789d917a10346192806101a21ab425390b109ea4d9408f801f0cd503462c0832502f61aec3a5852903b100661278325049a027c2d3806109220a7c16d864307f200642c481c303ca071c0c893d100260c9414f82730ac6102414583f306ae513c2dc87f5251d0066030824d049e0c9404f829f04e6482cab9860105b612442d3801307f2006433581b1268a1b6c135848b01a21bec375426b8b82170c53c401980c20c9404f829f2416190c24885a7003206741ab828a848730346168c25183620145f8424199f233b41368bf882f7018401c824304d6090417b93d102f60b8c12688ab049d0b8e01c824300c20bdc9e8817b00261b0c2ed847f0b3e15e417182f305da248c14b82ef09150bde03080130072090c36185db05e60bb465d426b8072090c36180610026176c17982ed19761802121c24100720bcc176806100260f14ad9824d0046018414f899901a50906030847304d600e434982e305e60bdc176868100c2004c1fc83af048609041a481d106fa176a120c3f90bda0184a9283b5052e09040e2856708ea09921dac35300460eae2eb844f07550d4e20d802284871a0417b82e30d2600e41fc806104d60ebc1ea82f305da008c8ad90ff20e6090c9b18165036a01ac1a9861305160a6403b83b5083754c457443b58756166439395148757008ca9883aa875f01842398aff15f2175c3858837107e458ca30919b22ba2bec56f933d068e0034ab089f684d700e409dc3cd07f10356706835f1c2900e635480d5076a1a4c17182f305ee008c1358e0906023dd41738f6f00721acc7b8813b1ee509ae17982f701aa10ac70983b50d263e3c0118f9506be3eac1738fa504d60b8c03086b31f4e3ea41d784af00fe11cc20d84ea88570c24135440f83d6094a1d7c3f71ede0c247d2426b81aa0ed434982f305ee0bb40118e0b0d661aa47c08f831f0a1d441738f7f007204ee257813a81ab09ac207862d05c60bcc17b82ed00461d441b28301006e4f7c05687730e6a0ebc090854900fe03521d7c2f304d60bb41da806100260f1437f95b31bb2167c92c829e84d7103c1da869305c60bb401182e70d661aa413583af06b640ec7e583091fe10ebe7f4902106123f0a135c62d04d61dd43d1865f0cb2119c32483ae883f3cac1ad8f38881f103c011841f06c60bb480582e31fc60c243549060883f0b8c1768feb1f8a0c243549028881f0ed434982e305ee0bb401182e7081e0d6c7f58fc5083e1aac1849028881f3fd481c8e2f1f9e103c81e86ab1059107e8118e29203e103c7f544178b4e06ba207c133006e18e4257826b0a921dcc03f873501b10fde233862b0f6d) (q (ReplayFast.packedGroup 6 0x36dc1b18dcc874f3fbc1af8fe6871b097413080fe870728e44fb80ab192228221bec0450fc9033e0c780ce86f7054c1c1824486f31ae435a894286e7283c05580af140e12b2067c9f7019e2be2178c07f2a622b92170c95f20b903ce12780f285b3094c07942c9870a0912010c0210012282c0958e56857b2a34622420b8f2e2d22104c0b701e9054e4aa945281f70b8433c866d01fd036e0318028816301fc05889db049e036c4f980fb001a4d0441c8941146d03ee8ba8181245e28dc1ed881e81b754c48b4800d06f228da05fc1c924160cec05f828f150502c6058807f13e6276ca9892f9038a00342cb859114ca3ab451b40b18dea01fc4b589da815b1b34ad94057815a0fe402b80db04a6456c4f6802f13ce02c44fb40db815a036c05789f301b602b405789f7015a036c05780572b42276a06dc0db00ae282450295a113b9036e02b80ad005e279ca8e8a2080af02b407d80af0046223c51b80db07fa015a06dc0ad01f6036c0578a5713d903ee4fb80db87f202b40308013004601fc16489ed038a036c4fe82bd13e647d437a80f909fe0d549a08a37083208944fd40db80fe02b42eb83fd07f2018400980db13e6452436682e3058a17c4ad940db87f202b416489ed0046018400981a7268228da056c4eb13fd0246437807f10ad00ee04780288017293c03f8a92800b00ec298800500c2191429a857d0ae256d2002c57b0ae2036c244803b0a6250fc322825d0b8a14d42be85b500160a4c056828f000a272c10484e1100212e2005c03b0a6215ec2b880db091250fc12e8537001603ec383809106f9002e0a9803b0c8a14d429886e50702002c06dc153007611f42bf80db0702427c01d8531071a50fa06dc03b0a6e19ac01d8531287e149423e857f213e0df2005c00b0a6250fc2e2857b0b6a15c41b982e909c1001629880050416111406d40ad8af615c42929456807700ec056838102a715f46ec40ad85b202b41bd857b0ae20ba424381532c5d0b6601d82d900c2340216cc0ad05b2001401d806104ba15ec2b88307188639cc24342d986f64caa07dc08d0ac902b62b8857b090e00ec149800b80c2002a01dc57d0ae20e9c01d82f1074e0ebc16d800502f60b6407d80a50146094c05643af874e02942bd8571074e1204644815f04a50e9e2b8857b090d02b66078c9d191e12cc05642f18af615c41788293090d0bc62bd8571090e15ec2b8848102aa0decb1782f1283e001412e8e731a020bc41838c42872b001406dcc1d05823402056c531181e323c6528c59015a036a1bdc52306f50e36292837d84a632221bdc57b0ae21202194c365065205e41b8c827048900e601c8f8886db3f644f28ffe86b71844304835a86cb0e341cb824486b7167c176434992963a021a2c78d07c20aca128c25104d90d06339863f0d2d0ace3c687911b9e0aca19cc00d15a10c0e09080ec860302dc3f042f789a258ba179c6a10a8509160068245171d091e34c8700848b003456880af19222c7a0e5c0b7056d0416090962e81fb1df4a36400d80fe2b6c03f81cb148a0034555824501fa04144f88ad7048e1fbca3f859708162b4a123c07f001a0dec5554245801a01fc5558213a9f21fbca3f8b5b0ac242020e5c07f15b654543f7807f001a2aac0ea8adb29f203e4a90884d0e221a6412681b91926460c3c38ad713e24c0c8fe852106562b541d38ad2801b01fc0068acd15b61bbc0e595bd1489072e481807f13e20034566831f15b61bbc1228517148a2b5c1d4859703be2b4a006c07f15b601fc0068ad70a2e27c401181cb0a0a2b54008877b063625ba0e5c07f001a2b5c0e58a450b320bca0e5c07f001a2b5c0dd82f6801b01fc56d807f03a2072c006830113e10036087824720ee084c006430180fe0c0419c8ad286030744009807f0605072e0e8801300fe072c5698adb06022b5c181c303109a466c8388ad90a621674213839518f90c0e38787110dce1a64216430180fe2b6c9ea884d23360d1403f81cb15a62b6c9ea8847228a1a846548ad50aa21b34a8242f78a2e27c20e5c07f03a22b6c17b81cb15ae0be635093d5109621343ea919b09d216a49e341cb80fe0be43fd87af03960d0217ccb67002601fca9c889313e22b54087851b092a08fc3b893670ff200a217bc07f15b6165ca3f807f07fe2b6c2cb82f715ae08ec3f787fb22c61ebc388950d0d320d040118bf7064a19f421442f78a120bcea7893d485df47d41b8915a843f087c2d742ed843e186a175c01f07950aa619382a885c70c9c3f542e1a77203fa16ac0330c95099e1958266859b0c943fa4279849209e20e0c6c903810b1e0a0853a858b1a2c21c426da67e0be210fc21f0025098e13186c30971097e12f843a84d70fa4230425b820a1a842aa4243896a545a08dc6a5023509069dd8302843b2f4c03f8b028417001468082c31a7d082613086110c3219cc21841e7a67e1ad40c341d986b202220e0c3e70e4506d665b8d3f059a3402093c0051a7e0b1c65b40d1824607f406881271afd067e13983028247048c1f741919b9236cc1668da283073c5c1058dfa8237115c96240d7817a1ddc3a040d58ac60fc2068c0d1125e07f2068c92f143901e619d8078817f0cec1c140b9975a02bc56f40ab947202bc4fb4039817e00e405c8003104e0b8418082eb0ea20c147b383071cba) (ReplayFast.packedGroup 6 0x185c309863b010a1a5c26c80491b7241ac0bb80290df61bf4021c071008502163378689010a1daa0a6c019186a1cfc31d8697098a0afc26c8c1300921ca425c855b0d821b6c1f481b0814f0a3c2be814c8103093c05340338032012c019828d0102063c3a18e7e831f0204684801901f23a1a040c01902ae3d22019c0190f32413499990592002072c829827d031e05040a88e7f12ba371c019871b27ae020213ec0192666416480082c313963f6a0e5c0192666416480082c31fb6072c4e5422780323d220e5c01902b23d220c7c019009609f430581cb04fd033e00c82a4814f006462840358dc61b340678035065e20e455d80a713fd00d600c824f00fe0e0c0658dfb2c5e128c01a883507a22d2a067c019059258bc37186fb0d9a033c03f818f015e0e0c60e8be317ba522c1138685107e2a6425d87cf038a2f5c48e95e117c1033e00c962f05b2033c1c18aff15f21a142898e3b0d6638da164c2c90dc61b34190832f95fe20d457e432185921b8c36682d9907227fc5898321280e522a164c4a30dc61b3401a948b106e20fc8b1875b00fe0e0c06580af264e088c8b0915d01710a5600c882705910a1600c828505b20a5417ec0ff05e71ce435d42d980320a54142836500920b64684827885b300640248d090e86094c207894d127625641a481d508da04ac40d42958032061c14a8365070a03cc16c95b327921bc41a883dd21fe159c20784e505350a5600c829505b60d94ad993c90d8d0b6e00c82d8852b00641b8428580321404142837904810a1635c8284813b006404e4285803203fc05b87d306c909e600c8dd2835f167c0d741a98352104c0d840db808202cc06d4037806e0cca12fc24d0022094a12ac5810ca21562105c55b067e0e12102c03113d506fe4ec807f27d506ee3a9888c832f065c4888254832f246c30f418d8a8e17a20bdce3918aa400209dc0191e2d01d66fd87451e2d01867a58f17059e37ea02bc3752995010e354945b0bed00e600c8182805f011c2d08330803300bc03a824d07fa0062011c0450eb9006601c80230032010c74e8f5506d63cda021c0390046006409d828500863a941ae8f3280870d7c1b58e96807300e4017844b008600e439f801980ea0062021c03900ae0fe401c83fd04ea013c0178061035a557402180750b3e351202bc3fd05b5010e2cf821f07e500e602b83fd031a01d4017829f0086006401180610072000c1a787ed135d015e02b8023032e0fe41e68e9d00460d9c79b405780ae0fe41e68eda80af065c011403982f601841e780391b5e015a0c6c3fd064d05362bd8535040901d6017806100260fe41fe821502f606340dd81d10dea456c1ff91f524961a741a3825300ea0534083810b05fa09cc01441bb80c211cc01183ab036506361fc806108e6008c57f8a5511d62c4c1a9859f0a6217b4030801303a21bd4177915b23ea492c1a3835504a60534087810700da1bac0a7829f06fa00a2081c10105e501d60a080df01ca1ada02bc3d305f900be02b806108e600ba02bc3fd06e600bc1fe817b07f201840098057076202242d38103072617ac0dd80750caa14c40c68360837701840d3cc91011106362f3832f13d2100428c94f70b62173c2b18585286d040e030808907fa01fc0118103031a3244595418d8bb214342fa87f1228a1fbc8b1811d00fe063448b89130caa1bbc38991d508f61c2a0c6c201037d040e030808900ea0e840c6407580c2022403f80230832082a02bc02f004607640178c91005e0ff40bd807f00c2004c0118b4b165617944478a6f00ae0e4c37796110f7229a4081836080af102c1258a68805f008c12f802f07fa015c1b995311559015e02b825f00ea0d4a02bc1a700ae0184009827880af097c4a88056834f01d412f80231206069c0dd83b312a20eea0ddc057063e0a520d3c95304bd01d69e483f90dea492c0308013037607141aa83d700ea32f48fa83470d3a169c1fe817b034e1be404d81f9864e0a7a0d3c06d0ffa4ddc0fc829105f901d68fa86f50b4e08540e285ed0a62181403a81a70a9a21a2105c0231686082c28a908f278910665a4820b0dae20fc8cd87df25fa50d4286842318fa2d1a1fdc49d0051097e1fe825f15620dcc56f915d109a447c1fd931d07050fee12f83fd06e62b7c57f915d108e4514a8286cd2b664cbc12583fa86e700649e4425f92060fe4030801304be02e405583f9042a2bfc030801300464574423884d228a466c3cb8afd0bae064cab082f108022be212fc1c5042a17b42d38aff0bae0ffc9e48ce10dea1b3436194450e12449c41f859123362bf4a5581a704be0dca20ac7530d750fee534802f15ed0a1679382851d31017602e861d1e0906961fd8aef0dde0ce48ae95bd0752213452485910b2e466c5798aed2ac206942a989f487f70fec8b48af287f72bac37795312b7a09143a38a48841b54f42d591aa840f292c0578a988347068c1038a608347083455840478346011a1f7c63109661a1c86a80d8807300e401143e982ee17421eac1c529810ec64f6802f070500e61268003876200e40018ee4879f008c12680d2833f03940cf406fa4f21adc03786ce85e30bc457d4369861e3a0201cc36906be00e2060c0c121710f2e7a28f4d1b2a3d2478b88051c990ed606685e310421e1421287cc875f19bc38243639b46))))) (q (q (q (ReplayFast.packedGroup 6 0x647ec424f803239b211ec0191e05088600c8dac840b00646c041e3803239da0edc0191c99072e00c8fee83770064716419f803236f20cdc019205d065600c8e6e831f0b3c00041838032065471b4175803238ca0a6c0191c720b3c800412d803210a206ccbd7015e2bda058c07f015e2f82055c0191e8d020600c826d09a203fa02fc019073e0dea02ec0192345003619c800d015e2e3a02cc019062100ee00c8dcb1b8a35e433283bc800f4f9c01d400180323d2c003800104a6093c0ea80ab005b01fc05889fe800f0064003905d0d5a00b201fc019009603ac3a980fe805b0064016900320aa04cc71d812d1d0204d46e48f4b115a4122019c07f160d00b600c80070d5e4172003c02d00660a340039404805b00647db80810032016400c800720aa017c6e4905908da40cc06c803f02ea38ec016831300ba3f741c8814c82eb006401f803301b2017c6e4905905aa413c029878881b3006402f8dc9007e001c82a8033026204ac71d8e8100961e2202fc293006500fe00c803f1f6e020400c803305a6036201fc019006600fc1469002807f006402f803f00020c6417f8437209208ec7a5405f803200cc74083151fba0b4c02f403f803200cc174900305ba05d2003c0190d72400c8248007007e000414e83690032275449a82fe807f006435c9003007e05d61848fdc807f00640ba803f1f6d05d61478032807f006418b9049007e3a020a6d049202e0f743a0414b817a08f41f082ba81030c34801403380320204801803300323d2c70b904881b30c4c7ee4085809a1d0a040c019063209040198085003241244ea8f4a80670064740803300bf0c3c8014033803200cc6e480d91d0100ce00c80811d023e7c00080332c5e128c0a5805f20b2413c316864908d6570c297414b80323a0434c800120aa540409584e7146a01fc4fe403380320b5c019408180323e7c12080810063006401840e788be316a040c0191d0202046e480d9862e0a447db408180323a0482a8e3b20b218b4324846d0ffd016618b8e8080670c547ee40318d720902000c01900024162003c0191e95000600c832b000e09044cd801900623a041958007048203fc05b90030002372401982f30e7214a482e8805209e4a9c30582b6806700640188e8100b2001c7cf832b200604841029055061e1ab482e403180320cac00380330481001e00c9059003202046e480310656001c17f900300020a7406c8e8102ce14a487281bb02990366195875309ca1d0407386bb22b614849f24081803200c4195800705fe400c1478fb706163a043a9814b0d7500c600c832b200600c46e4828f1f6e0c2c74081471e9500c600c82750656067c8018001024200c41918781101a060c82c403180320cac0cf8001024240cc00c8271048a09d41dc905902ea206a003c0190242001c1388031048a02046e4903307723d2c0ac9055134e4162040c0191335001e00c800713363722003c019000e0364827400780320204195800121ca14a400340d9803241641959003031e051474086ad01b1063e00c80810656001e80186bb0e723f7418380071d01020600c832b0636400a018c0190656400c09083230f02203401880df04ea012c0009059010237240c1c65f02eb006422f846b0882413a040c01913a23d2a018c0190656400c1c6800102423e7c07f8241016e416431681750a9200c46e4809f0b6e04fc4e88771010105d600c9059065603fc12080b7200600043ee80f5000e37240268e810e72053682780d9900a4172003c0190656400c000812101b20c8c3c0876f000e3e7c120939b1b9218a482c400780320364195900302420c8c3c0880d029a00049958175028e053c6e49055000e41620bac0190656400c09083230f0220340cf800104ce088482781750d5a052c82c905d1b9211ac3b04175803238ec82a84af17a2119c82c414d80320cac01982fe81b30064195800101b20bfc07f804b0f75036600c832b20061d4c82e808501b21d4c272874101ce456c04040e78656053c35d40d980321d4c82e80bd0656400c1868fb709ca1d0403689c1023e148435d403382823d2a000c019000200cc195824080670064000877b0a4e0cac17e400180320044019832504e2400c0008080806700640198dc90022128c090832b2006036404081d5000203848278d0f20b10386293825d0656039c070814d0e8e43820a6c1db1d86435ca37819b1419036600c832b0066149c17f81bb0d7500ce008809f0101000600c81d50a4e41542518121006603a471d809f1b92416423680010e561cb4398878301b201fc1914085861a3eda019c01903aa128c0908799013e413ca498dc91a1e00ca040c01911d901c61df8756809300649d3404380321cfc021826d0ce61acc31d869713c234440248c5b125201c42a6821880e31cfc14f80190e7e010c13686b300e21e840f1816903d64eaa024c04900321cfc021826d0ce61acc31d869713c234442a7854d12520862024c73f00920a7c038c0190e7e010c20781828093006439f804304da19cc02480a127560ada024c0190e7e010c13686730c761a5c3d093108087006461a873f18260afc042814d00e2185c31d869700921bec37e942d008605d40148623016600d40408d870ace0ffc0e29387062105d600c873f057e304c0ba88f28087185c309804280e3) (ReplayFast.packedGroup 6 0x17c417686a90dc6156c87084531b6a0a3c32b40e181e600d407089850482148c3cc864500a6110c120828104be0182076c73901fd038607980e101fe132c17940e18f3200d4265804d01e603b435d88af019e0544070825e81db02d407640f3806a049c05a804d01e5049e35a81270069010e02186b504ba0984021818706561f6a093c6b9130903ce19580ec80870e3426b822a806b049c01a84c90c7a1a2435a822b00861e644ca82ed0dc6156c8708377014636d2021c035024e1ad41a481e70d6a010a01ac12701e61e64002815d006a149c26384bd0ba214043228799089e19ec4ca8376806b03cc09380350656004417f8415094d00d607986450f32049c4ca803505da1bfc24b858709c2179c8708fb512ae0a4c129806081e7049c0b9818704820cac22d878d0c820f7c27082db01e6179c0e280350b4e1bec1ab8277123e1b944e9829b056a13fc14543df824e00c21a4c419048210c488641f98a9e1b920dac5a32491010e3ac83e70085049e0da84d709960cac093864505e603fa093c1b50656135426b8483024e07e439980fe83f3135c0da84d5024e132c3cc89950b82171c195838d0d76428417686e30ab6440c328876c836b049c2e085c709ae132c26a81b504ba1e6432281f913960f7c28f83f3051a0a4c01a86450f32013417686ff2142227487081b70e860d221f9c5c10b8e1aec850942d05d90f7e0da864503f21e643088377806a0bb21a4c2530012193480d8ef683f326540dac4d7009a0ddc26b8285024e013468481b50a9e03b4142801f0166115c0fc837b0dc60f7c86941b589ae049c14286c10c8200d4372412789ae130c265804d09aa15cc1a4857b0a6e14c40028127036a098405b82850052440c0498488836b0d240da80058a62001487041b589ae06d40ab834e8693135c26184d50ba205743cc840b069205743cc840b009a0fcc684840e88b70cac14240a18142005221fc55b2319006600c83d5890a005219ccaf100fe2f0218cc0a5002908766be8e5108d639520fcc983130103660588afa806719f40964015802a00cc10e82448067036403f88e111ba0c6452681f92b6200ca0fcc0d900fe293446e88e103f2165401995152b7a20e4a7f87ef0dda1ba436991630e222d4c113431981b201fc0fc85a7036e2c141a985dd07aa07dc01981810b22287c9c986cd27922b82152c5950bba1e7200ac01501b107e606c807f03f20ce410ec0d900fe11e20fcc1f901b2169c019807f036e2c142e9859110724e4c366918d15c107e606c807f149a2374470803304a61664ade951510725214ad894ff0dda1ba43f786d306321a048b187110d32199435d87e3061e053c15240d980662bdc06c8c9114d102b613881f8802b01fc019847b002a2b8437783a90b2210fc0db8b04802b00cc23d807f0dea00540db80bf160a0604056881e802b01fc23d916114d200cc46f8a4d08b654843f7884d29f254d407c869923064f54532821d0a42204c2ba801488f701fc19c8479aa622b84019934110be2c12019c03317ad11d61968ce088e748fc8ea86d920f10ed60c583b488df0c8415f84690799119623583f0865301040228240835f0914ad98329072e06bc17641ed859e0ccc120852921ca0f340f6846f00fe1194580446f83da0b3c19982410a5243941e68bd108cb11ac15f815f00c107b612084a3096207b49c4818288c32be405784ac8307060c000444f889e1ae417f434982ae0d1a170c3490876139c17041c7838e20a222ec24d00e9116ea3f91bb087d07b625982cf0799010e1bd8043052907960f6950903ca122a00cc01912b9065e00c819684a300641284075803201d2030c01900c10e5600c839488af00644bc43cb80320f2a1d3c019074d05ee00c817a871b00641c6432980320ca21b1c01906c50dee00c837a81f7006407d41b5803206d21bcc01906f1113e00c899c86db00641b6444b8032307a079c01901e5049e00c812685c300641704441803224220c8c019032110ee00c893a81af006406b40d5803203520f3c01903cd10e600c8718886f00643b3443580321dea219c0191285108600c842084570064115437780320dda154c01905510a8e00c82a2886300644f0442d80322182215c019132d09ae00c826a87db00641f64429803230ea20fc01911810bfe00c82fe88370064acb439780320e5a120c0190481054e00c8152869300641a4441980323442209c019138d05ce00c8172881f006460a440b803230421fec019276109b600c826c87f3006427943f3803232e21f8c0191c710fa600c904687af006471a43d3803239ea1e8c01920850f3e00c8fd6879b00647fe43bd80323d121ddc01920950ec600c8e7c8757006482843a18032415a1c9c0191b950e4600c905a870b0064741437d803240d21b9c01920310dc600c8fa086d70064708436980323e620c3c019030d0d9e00c8ed886cb00646d140ff803203fa1aec01920290d5600c904486a700647a1435180323b1a1a7c01919110d1e00c8c8a86670064800432f8032401a191c0191ef90c8600c8ffe863700647d94311803238da185c0191af10c2600c8dfa860f00646e242fd803239a216cc0191ddd0b5e00c8da685ab00646ca42d3803240c2164c0191e690b0e00c8e22857f00646d942a5803239fa13fc0191bc509f600c83f084cf)) (q (ReplayFast.packedGroup 6 0x714057845f22ba076442382450cc245149f3807b01b606dc3f4907f17c6060411d878508c2146424a93810e0d036e05781d9048a1794004807f09260364057845f036e1fa45f181810f0a488423084230d26183203dc5e50806002403f8493038a01ec1938271000e0aac136407b88064f9c06d807b03d60c9c1388007016e044a08ec02d00fe0c7401d85e522ba211c8a293470e121c2c23086cd0d02146401a828505260bca065c00900b601fc24980d9005a02e437781c5015e0764122811d2bda032c01d817504461ecc951411d80b6002403f80b922ba211c8a291e10eaa179424981c5015e0c9c138836f04464a8c0888007053d0366195838880b7016c59d859701764be459d405b80b648f41fa405b88be01fc08e403d80fe03b45d4859726d1002611a807f00b60364004802d021e00f419580b9015e07648ae8245108e45143e3809d8bca01fc9a3870b08c21a04008809c801301fc11a80b9040e02bc09082530bca45744239145037a032c01d870b06120c0400441bda2ba21248d881d9048a06f403f8271064e1f1c14f807704522f8c371835a80b708d403f8207046a02bc1fa823504f202bc0ec82450d421bbc389884b0faa01fc146801516da12a4230802d0022016c1f5428d846a09e405781d9048a1a843778713108e451403f89cf08c20b949a387e7005909e605786a10dde1c4c423866100fe2f8c2968595031620543e28423088e09e42248461002a148c98a42798d42476c1728267802a4d94016423580fe08d4540923d029908d603f823507ea48f45a542359922166497c80ba81a303440b3c167005908c617f802702c5017602e8350845f034c12241319b1e191c0988df48443171400284da84331214237801484130f5c1b482cb079908161188233046a13da0f6c4ab17b1008613c8293004106fe57c851315fd063e1eb818f079906ee199818f07e1064628a85110959047600a8c910bae24fc57d8597075217cc2b687ef023a460ca9a822f005a1a6407c830f065614849818af90a1e0c82097c40706a504ae37b8045003e0d2c06e411f836a448c99c40f582f203d437f918d0d8d03d62cf841681e7169400a40bb955a01fc59540b5829a01fc520409d848203fc05a8191016e02743f040b580ee00ea04ec1510139026e22f81bf0a0603b2042c0351251001e04d800680b700d421a403f839606ec097819e807700ec01f86b9003100ee05a803f00b600ec0798186807702d401f8085005a016c000878d01e61ae4357837901ea0b4405d803a81eb0dac098836481e70a3410240bb805a1ae4357820507e20c4423680bb002a0f0441940bb8256086205ac03f01e658bc042c32b007d016e35a803f817600fc042804d09ae16b422285310b3a03d405a811f0b0e1604182805b0a961bfa08fc0bb007e021426b962f0b5a11142ce876c81db2f8403f8b10810b047c00c803f05ee02ea01fc08503da0afc00a803f0a4603b4b1780ba83db00fc07680bb099658ba042c0ed063a00b201fc0ed005a02ec22080852c5e1d0c01f93a30a6505ce16a81350275021605d80ed005a11040598015010a1ed421c408581da021401680bb088202cc09a87b503210216016844101760214237414d840e296a076c0ed006a047a076c1730d7602ec076814d02e60064a1f87990b3a081435d8343127249ca0b9c5270a52053605d811f009a4394104411f817600640a281590d5a0f2a05dc14d0176000414d811f044200540b9949303da11941eb4221823e0b04242411f829a047c2948173817605340b98166823f02ec120803521c902ee133826d01760bf460582fd002a099c0bd82bf023e11ac11042fd81760b06294814c84430c2c1608220823f0f5c16083ce8177099c136863f05fa0064a1f90e50b3a0e54225814d02ce22748c5914702da1a5c05d90fd0a96376205dc0bb0466047a182c5b90cde1c7a17ec0350031099e0a686b304cd053601683070299093e0978308829b0bfc0a6802d085a093c28c883304090536189824105fe000401682fd085a093c102814d106614741824313805a0c1e359824e860b005487282bf08d604bc1eb42fd849e0a6c359800085af148c00a42cf85aa089c23583bc857f0afc1ab833285370afc167830a84cf059c3d08172840b081414e423d82760b64182823c849f093c133832102620b0a133c135025e0c42127c2bf060e04cc1854205865600b435c80190d5e0c9c079829b0f3250fc87293910b3a12241a185890f62099c16b87a9040a093c095838485af00b4129842a84cf0c6c1d0831304ce0c5c38b83b0849f00b4095813105fa09fc189804d2852093a102c2d707260c5c102416382c617ec01643ab838a0ada1c1c0f7056d082610480fe86af11ac1e6434981560ef4233822685e70c84199846707990b6e1c983ab08d60e42166c52900290ade3b8872e856b435c00a409381260052048c451002900b61c1807f13fe00b4a8a87ef22c61c4434d859907521ba437687f1228a075412985d710aa0244ad887091642089a140d3ef059a20ca13bcb4700fe2ada10cc13104fd05ce35d875305fd049e28883b481c319cc15b87a1001e007c380402d805a0e0a021c19d0bce011c38390d8806b00d42dd85c90b86173c07980e109ae1a24021821904d9010e07086890c7a13240218799132a) (q (ReplayFast.packedGroup 6 0x3ce07985a1022106860e3829c82af05b404e40f18b1207a400a4095abae00a40d0809503e502ce02080b3140603c424a93cf006a197204fc157020a027c0b686b90d6a1abc01d82930f660c6421d950105c204d628a80ec817f02fc00a409f918e00ea04ec29d013a1acc04f40d38992242a04fc16300da0a7c16a809d05fe018405e827504e6046428c80dd1216093c512409d8156027c04e81350059000e06981790005075e051802c834b002457f40a5921603940524131821e05aa081c2df0d7504060048af8814b00b405180971215027e6ba8d8f005a04cc6cc409d826200b2044c0b72801021600483ee80ff264404286928067040404481d7034a027404f82230b3200cc49c85d728fe01fc3f8866102060c9c1388cbb04ae0a5c1cc833d067e0a1c05285db0e0e0902081c09f03ae088c2eb892c820308dc0eb82231bee027a044c223013e02240cc80dd02060ce2044c223013e022419c86a10435022604881010446027c04480a529d21a6410dc711109a466ca8a408981f2075c04f82230b3207542ea85f30fde53e4044810f02da0c7c2898703064e3c72080c09f044616640808339012213f427c8699092a02942ea91d08203027c11181d502020534051803b02ce03a4aef80a4820305b4080850d1ca5082e24a81a6813f088c04f89710416027203fcaf300fe2f0a105c1a503ad081e0cc83d4840300ec0c4829e83cf169c91b41df821e0ada0ecc50f0155075e0048aea834b088c03f9531034906f6050816a836f02e40488014834f024427c4121824258b2078c12101e10466090811882db0484129402d82da00b20b4c169005905ae0b5802c813302640164199859a00b2051c0a300590236046802c8143028401640e981d200b20c9c5270059062e290802c828b0514016414f829e00b20acc159005905860b0802c82af055c0164141828200b20adc15b0059057e0af802c82ab05540164097812e00b20c4c3250059022e045802c827f04fc016410b821600b2086c10d0059043e087802c820f041c01640df81be00b2072c0e5005905460a8802c82e309240164095812a00b2084c1090059051e0a3802c829b0cac01641499b060f52070c26101c104e6310820a826f084409b4025804a0baa093c5b5044104761a082de8227117c21e411188be110a00ac489002903be240801481bb147400a40db88fa005206cc42f0029026604c8014819b11dc00a40a381460052046c08d0029032e22a8014817f114c00a40b98b46005205ac013097102c65d3807f15c502be540807f148d02965df807f15dd027e544807f149102761a68b9e811329b459b407b952a01fc528405b975201fc572405592c601fc462404f935201fc473403385062622008c96700fe2322006c9ad00fe23a2004c07f001a00cc0088277169624540278b1f00aa01ec59b8009049a02d48dd859902e206243f881ff0eaa53fc10d840100b614f4258852101550026004805500fe004401986f50a62003413b8b4b0392578400a8597029101ee008803300fe013c58f8b4b066a296c1df80550012101c670832d0fda1b340eb4055802200cc537807f002200cc0278b1f111e2d2a027c0110066013c53789390011013e03f803300222d2c02a80b523761fc43308599122a002429c861503161b3459386f5166e0cec39283872756013c06e828f00760a9202ac07f006600445a5805514de16442ec800920e21fbc3f8879b0cc201ec59b840708ea41e203dc0bf0676095c1c093c880ab4fcc004401180fe32444db800900f6072402a8089034e4fcc5f1859300220052044cc910112002403d820122f21f5c1ed800900fe324403d81c927e62f8c2ef80330f2a151203dc00900fe324454c81d903322e3a02ac00d192203b2019c0af001207641229161044600cc3aa91e1228a11ca019c0af001a03b400481d9048a458402a807f0f82211c38787110abe15a434c807b0066027423093030222027c0528741064d0296193803b0fc20a4c0f3409fa51615d48b080330dea1aec37086930d120dda019c10f17ee0cac019409d894601fc01682bd019a24e4188877f25aa0eea03dc015015e074403f85010a4214640168bdd12722f8c3bf812708e22a6403b920b27920e0435c829e80ab02bc00680ed00120764122807f09260744008c51d09421bd42d1843f0ade4952006c009001a00b408086a10e22211c42591450faa13bc00a85e50dea546a006c0110bb2003449f8014802301fc04f807f0656002402a8bdd0022076421a8245013a04e441b833704450156006880f00290036004800d00f601540ec89390489027e12d8b4a80ab1a8403f80af192232a448a805b00aa154420e814c80f701fc5f180af192229ba006c5a30d4200248c686cd001a1c4202dc07f08c20d82006cdf1108d0026004809f0bb200340c9802c801301ec03f809f015e24542ec805b001a00248ae86ef0f7258444268361002a466c02a907114dd027e004807b1676027c481802c813f003403d805b00fe2d8442587d51676002407784a908c2005429180a5090a435c01a90a5064e0a7203dc25b001b003400a807b01da02c4648827680f7077c004405b80fe02e405d403d813e00b2006c45f001201fc01e805b015e01ec2c98be3036e0764006407b8196100c02d807f0172002424980d9023a) (ReplayFast.packedGroup 6 0x584025406f800a01bc02686b90095014e2f683e12545012e35982408063014c002803100960134128404b809603fc0c3815b09965002018c089000a00c403980cd0c82044c05e83dd06a5033604480050bfe08ba05ec153048a1b8c1c5403180a6001405e804d285e00c205ec053000a1ae41518d4e80a7003c025800500de037c029408980a2012c0218051009600140a6824102aa0a7a039c0050d720a8a037c04b00871ae400282a30085014e0a68240809718f40694043848203fc0268088807f02f4013c0630231004e0318120800b00fc0138013064e00140b6817303d100160098027007e09c419380050d760a74329804300a619140da825d01d2037ca1f890b002a16242c380730dfe00a436d854b016a09549398563042205f45fd404382ae0bfc01680d1189e043c1264005864e014c32281b5007e009c009800504ba0bd4349868b078a055c01680d11216047c176806f017e098a01fc271002600fc066825d000a09c40098027007e014c32281b50096010c37d816502da062414e83b70bda4e1c11c819a819b0594164404382ca010a025c01304e200fc0b2824500a6012c1268421083643cc793404b8bda009c0098271007e05940298645036a001419386ad053a1bfc2c581cb06fa0c3c13281e2807f014c3228013036a009c002825d064e0a748c6803f009607dc36d94f5287d00fe0e8803e80970934097403f8dea17b401f858d1216033201fc4cb02ae064a013c2710026014c322800504ba0a4c147802727ba132426584c7097a036c17f8111007e05940da86f50fda1b6c02585ed05de074449281cd04be052c15b404b82ca1bd41268347124a04840c94043849a0b2201fc1230325009e32282710026014c01381e90146242c08885e7007e010c0b282d2808703a41778436807f093405540278c8a09c40098053004e059437a81b50dfe00fc051890b022203a42f386db0d2603c201fc02704e20914009803f037e0ee41108513001500fe009816d04e2009c0b286f50c8a014c0da86ff007e04d44958120807f09c41478293048a004c12e80d9012606b4a998cbd025610a438381330611009e00981230c8a09c414980530146242c08885e701d21a4ca7b804b05fe313c35d4013808600fc00984bd098e132c264864500a6001412e832703260b5c17f811101ce4b6c01393f70106071410281c107c605fc36e40278086004c01f82d701ce0c9c26584c90c8a014c0798027038d020e9fb85ed040a1742021c03f0026131c26584c90c8a014c079800504ba0c9c0c982d705fe044437f82ed2a32160c15682af057600bc0f593f7046610b2009c0130c8a014c0798043063256cc2c38014808709c401f80830026191402980f304ba04442f391e90086023c19880f50c3203c407482e92a1201b422040f58c8a0bb2041c693007d004e01f869304e200fc00980530c8a097407a811101ce179c36d92db01e202d407482e90e0e55549fb85ed24f21aec0b7808281eb09c401f864500a603cc00280d9063254cc0db80150d8216040fd9231036205dc4bf80f52a121aec9f782fe81eb09c44bb40f18026138424b80b4807f09c43228053121604e418c943f048a03cc19380b301e2482c17380f50fda0bb4ad982610cc6161c00a81990d5a00fc0cfc1a502021ee410d403f85ce09a436a83a70da208b40cf803f02520b1c0f1422d87660d7c02a801106e608b41ae4269863e0cba078c1c501e24fdc0cc41f7850e0a242b1848d07f20e7c13541398c8a014c485831916d656cc17381f2804f1914029842300ee00f4149831912160444013813904d2175c8e181f70a3208c2134c1a503ef0c7c09d4139811e09743498353008609a420440278c8a014c18c890b0222023c14980f304ba07141d581f70a9e0674383802705fe1a34176412382da0b22037c24d0bfa08cc083806e810b100c2e085b90b9e171c15d80b70cf655b4042816701a2048c120942d075e070451e836302720912042c5c10b72171c1a281c10b8216e42e785c7057602dc33d82a9010a1aa4a168241051e50c417640858cf6040ca1682948003000413f83d30cca0212004c00919d106fe00481be806f002401b426180120bc212bc0090e99094e00483f6849f002420641b3801206ca0b2c00902c9092600483c8846f002446b423580122b9a118c00915f508a60048b0e8447002458942218012295210dc00915bd07e60048afc83a7002452541af801223e20d4c00911b1049e00488d4822b002447a40ef80122ac2059c0dd036d01ae1938275048101760358114804305e40d4401380960914309860900ba049c4e1801301de184c30485e705f5004e304804b00ba270c30888ef029a184c00981af0bce0c9c01d809f016600820d7c6130c121b9402e84a50529049e01a8327009503be372839680bb012c0a68b59048a182426f897701de054c02e9545072d017606c813500b903be02584df12ee184c30481f90c1201443798611035d012e309860900261aec32786510096137c1208035132a014c09380ef0222179c27084370b7e12642c686cf03a6102415383ec80971aec32982970c122d6435d80130ca2193c3c98127009603a407180ef026a07a42d3821a81df02e407780d906fd086e36781f5a7ee02aa09ac50b026907a60b680aa838f4b840fa81c30461)))) (q (q (ReplayFast.packedGroup 6 0x53407a81331d2a01a411c828f0046006c1d689d7003e016404e81028047000c022825d029a14d437b812b075a022c01486c90d861fb42f480c100b10006002815f033205640a786b30d5a0b6c0a68001061e0afa004c009029a0544138826c8013053408380090cf212e43298271029a0a5a004c0030046051c0a8815f029a041c35d8137023a003c054802706b20534015802f0c5a0024161830f04fd00be1918003061e0c347328e611bba396c3bc825306f60a541738e628057053408380030146242c1b8862d006e38fc2338e40804f0d6405180031216009c199830f0721009e7338e891bce18e400440238046053413880270d7605641204027829a096461a86b302cd0096350824e8047053404e80e901be1ab40b3402181de0694106821a8027000c1208467031e1914485400780060db4024811d0305000e003800300260c9c0664013800e00840118013026a00bc0718027004a1a4c1c6831902da024c38387710492076a009c02b005e008434c802300260c6428a81a5063e20c2009c003004a001c349802b0d4617ac017838d01c603ac0118013007e1bec02382b9041615ec05e40478bd6017473991088027008c2ba80b900260ae201fc007231a0b8c176402f804a001c0178035800a0a7a017c021004a000c011821907aa145418f81a48043000c0128007004607d40178021053e00140fe82190252052411d80aa8043000c01280070d2600ac017802303ea07a401a8057124600bc0018023000e07d434981e901d600d402b807f000a0b74043806b007e0dd43008020807f001c001802303ea1a4c01281e901c603ac1c680f72302000c011800703ea009401782dd051e08ec02c40358056009400380fb1d2a00141478a832792029c4a78cbc805f000c1aa402b8006009435d80070d2500961938007800e000c01a802500320a4c14880030046128c0b682d9077a0d9c1a4802b044d009600380350006006418c80250d6a137a012c003006a001c04f8348800f000c01a800707aa0c64012802302da04ea012c31d0045001e011831d000600d41794003807e009426880e3064e0e3400380630006011c0f9802f09362d7a023c025007e03ac2688327071a038c01193f701ee17b40018063000e091416b8519030a482c0c0804700a61bd4af280d8808f0a7401f802501d613441c680e301ee482c2d381390e92011c37d83b68007018c01f8025000e1344193838d097e133c07580e30272008c04780290a6e000c9fb81eb03e2020c6f5927903821b2407f953304ea048c06a400380c600fc01280e309a203ac0038519064e0e340478029048a000c16e828f064e08f2001c5370006107c0f78179018a1bec0254063807e009400382d7064e133c07581390046018c0908067052e0484032852b00ce05b4122827508360e6c9fa82c90de20eb40b24063804605b416b8139059d001e01f84d1004a0c9c1c682d70a3203ac0718139004609c400380630d5a01b4014811902da1dc4124821c80db0a640b68a2500da0874187806e80c700fc0128023000e05b4075832705ae048403380630d5a4df2003c025064e09c4040815d007e13441c684cf01d6038c011813d27ee052c003808f0052081429b812e82970094056413d804a0c9c138829f004a00fc07180eb09a20c9c1c6808f2bae00a209cc025006100ce0fb8032810b0efc0424137877e50ba003c007006504ce1df8bf4825f0efc15d4125877e068a07dc3bf01f501e603c803282470efc226411f880a00ca089c7bf00650446162803280370efc00d4107877e09ea061c0c3006503ce1df956c81d30efc9fe40db92e600ca06bd1610065035610f803281a717bc01940cf877e1d6205bd1f50065029e1df90bc813b0efc841407f842a00ca035c27d006501a61df840680af0ffc019403f804a00fc34a806a807f146402b802500461a4c35c82ff013a00fc0ed813b024a0c2202bc0250d261ae417f80311672146401193f702da015c37a86f30de212342018983007e0a0414e4057804a1a4c01884e3004605b42d380250d261ae412082d70a324fdc0e285ed00621634138805303d601a44a7837e80a7169c2c6920b03420794459404b838655540ce858d06fe01a2012c6b90076012c022825d00460c7403b8501004a014c02b80c70f6614640ca813d0f56095a02bc6b305fd014e011804b27ee05b40e28057099a19cc31f86ab014e014a02bc02300961eb428c803f051e1ab40cb40538f1a17b4159834507ca085406b8052809702043d6804a804b00943598060804b008c18180b709a2033a011c193029a036c11580e900fe0334079803509be1a3c344803b01a604440228023007a022c147825f02d2041c3d08029026e17c41f58057004a0354201411181b6033401a80f3045603a401d80d3008a044401e825f02d104460318147020e4d8c01440f585e605d41f4835504a60f42079c0db019a00d426f803b007a093422e87a102d103a606d80e9029a033634980cc81e309340eb40e9806a099a073c0a30075036e0748035007605441a480a281b307e4a988234819b033426f40d38092082423383fc81a3116408684f8819b001412040bd924a0482021c63d0d7500c601886b3008502268ad803280bb03dc02e4073815a0912037ce591b3e04a4791403183320014018806f02b2) (q (ReplayFast.packedGroup 6 0x5a008c001029a062c00881690082073c009823f0b9a034200bc001029a06640b4816b0082037c04683828013000c00580051676278c08a81af095a000400482210f16096c514824501da0d4c03484090222046c2ad81128013000c000800b095a0534004880f01da062c01e816a801b39e4388400b8006005c006800b03da0be400d40178006003400581ed000600040a682f90332028c00f802c8017000c006800b01f2043c10983608017000c0c5800d11ca0014000814d02d205ac0208077014600f404585970016004c1b0801d2a3e54840dc80b1109a07740f08711023606041dc86990d76091427d911d0ce2156c0694013839e0ada006c00d03160004055850f0031003600995df04ee003407c8212801b000c0a680010baa4bc4027800d0036143c44980ab10a608343f7869900b653e461f869b0d3e563c3c3831505120a1c63f8f191dfa22cc35983a507460e7c0618f211e3e16347898627031a1af479240138002004c0c581d901460042009c0170026006c001939b029a007e103804d0f7600d200dc19900020534051816a8027577c00b8001029a224c3f7879b22c61c4434c801b00260a84096401b8a1e00040a280aa802f17b4aef85d50002053400d810f021600340278017071e02240e8801f0a1e165c44993350fde1fc437386e90dda1e6c8b191450e221a6ca35950b0d0218bc17f8807054203cc3c783c70786184410788b32b16181436b8228803f00040a6801e802f577c00d810f029a000402d8017003f06640eb401babbe053400081690316066444987ef22c61c4434f869b0fe61f0c2cb804f001a058c03b85010e1e15a4374839c8027457402d80b703a208fc0ff83c6801300040a681990379001600180050202086c0d280090f7208c2004c003031600240d28101000202ac287803d01220ad2004c1a5000a086c0e980092a3a03ba004c1a5000a086c004818b0462000c00f40098006069400980c7046e04040028001029a002400d8231021e004402081cf0191006e44987f10f961fbc3e8850f0baa123c5b684b70d321a0435d4009834a00040048013046e00040878011034e1dc4020808d07f5004e001800504360404000814d034a006c01681690dde0084118810f0026143c2ab40218006067a00fc7b90201006e00181a5000a086c0808199002f459c4494013814203c2004c0090155003e001806100ea047401c40058006040400081a5000a003c077812500264994050917b1125004e07781a5223a074a007c003020208dc00081a5029a074400788930fde458c00982310316043c00881690ee21c4402082468027000c4078100802300040a6818b0261003e0018001001e02cc003400f800608dc046809903be001e0128230800b000c00081a502020014342800724ca0284449873d0fe1001e0018101034a074caa09408800b000c000808901de04042f081a5046e053400281d328121fc4330800700ee01cc14f829d259209d413981f9023e00ca003c21704de060403c8244800b00f493240018006000400b8011000e00140a881410202003c05b824d03ce009c0c084632bbe07e41188111005d003e0018011000a04040a8801700260084004850f016500160a68005001e004410d801b01de008494d850101f2059a00dc005002700440b881b2800b000c0088101001e05341158007002e000414f829d000a09d41398033040e036c08f86cd0fb207e2007c1470002004401e824d016e06ca004c003001d001e0a680090076057c0a88329000e06ec00980a28013000c0088017029a00ec0af8151028e001c00d826d0d52040407080088037000c08e80450c7e028c0bd890b08ce104a008c003002e004400d801f001602bcaef92f900f6165c00c401f802e006c0b8802b004609dc05d824b003d008e00b814d02e2006c015802301fa102401b805b0316007c449850f0fde1e1c8044037802e175c9c98597004d008e00180170bae02c40f68023272500ae00195df2a460d8200dc0170036577c0088001005605c405b810f00f500be0e485a70dea14c4333811f0cfe109c05a402b849a25c400b4027829a028401a82068037000c0088017001605c41b0825b03da006c426919b28fe008e2cb801f814202ca00dc3d916b5004600180170b32004497c801f0161004600b814d003e00440cc80b90035007e000801703aa093406b8df70489004628795150fe61f0c3f891450fde458c2cc915d28da015400895bd1bee1c442b486ed0dd21a6c03980770739006e051803b040e005405f800501960a2c14c4019814602ca00bc003002e093459d814d0b4e006c1fa825b01da062c01e923701660a7c00c93c900a2190c485401b8006005c12684ad034a4ac4a988837048a51b401e80ac802f06940b88221002e56841fa4017800205c411081a5016e035c0878245121a03b2000c14d000200ec0a8815f028e005c17f86a90259005e06780710d75003e08080098a0a08c2000c003029a000400d8151048209b409b800f0d22002448580a28013053400d815f001200040a88017052d00260a6800100360544120826d026e007c115800913ae29dc1bd4017829a09041368137002e184c29a828b007a028c07a801f001e02143bc813300be030414a854d0355006e10080018002001400c80a304e2051c0a8815f000a) (ReplayFast.packedGroup 4 0x2e400783190029003e00180b9000a12b4000800b0a0e03b40488009255a278c11095a107ea003c59d84110772091408d843e801f000c00282212b420fd4000816d017212b4005850701da02442f581d10dea0d3c2c6400b800a002c0768009001b00040db831903d1002e0018005095a1c3400040098006001425680010a02002406e870d01d900260018005095a000418f800902da28a4193813a8013000c00284ad000228a4018831f001209146f78223084a1ae41e640098006001425685e100020c7ca98854107ea088c5c887ec800b2544000c00300020534005800901f212b40088b3b0026001401d800d0442545c121876901da213c0c5871101561a6400783bd08d2119c6cd400f8006010c052400d8016000400280170012004c006810d13c6042401492630446499404a83f5022e0912006c003095a03b404d84490d420032002c03d001204fc03b8013000a002c0088b3b01f200040a682210372166ca8b800f0ec646c40ee81e10302050c1dc8353048a01a403c4017812e004400480170316300200bc001029a00b401d80e48027002c0088b3b0032096c076401180060024005814d0002043c07686a10e22212c07c84ad0faa0ac424784ed0a0213c40eb939b088e02e400a40098016002400189e3002203b4256880f01ce))) (q (ReplayFast.packedGroup 2 0x40400581a48013000c00281bf0001001e0018005000e000c002800902020694006800b91261fbc3f89163228a4574101821a801307a400040058006002c00080050322002418f83210d6a0c9c14981050865002e0018001000a0644004831f00760c9c19040058006002400284ad0002002c28380ed0122) (q (ReplayFast.packedGroup 1 0xc0028009000e0374000800b03a601f408081a511261fcc3e187ef22c6165c0d481270e1e1c442b486e90dda1a6c1ce400b80060014004800701ba) (ReplayFast.packedGroup 0 0x3000a040400382310002095c11281a4800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35500 : (runProg 6 (evenMask 217) (s35500,get4 s35500 0) p35500).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h31 h56 h62 h63 h64 h78 h84 h87 h92 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u62 (R u45 Z3108 45) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have good : Claims4 f s35500 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3769,(R (R Z7655 u30 30) u116 116),(R u1 Z3 1)⟩,⟨(R u45 Z622 45),Z4769,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5996 u30 30),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u49 Z2496 49),(R Z6926 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4032 u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u23 Z953 23),(R Z4992 u96 96),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R Z1884 u116 116),(R Z6248 u16 16),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨Z2734,(R Z7141 u30 30),Z2734,Z2734⟩⟩,⟨⟨(R u23 Z310 23),Z4203,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1146,(R Z5157 u78 78),Z1146,Z1146⟩,⟨Z2049,(R Z6458 u30 30),Z2049,Z2049⟩,⟨(R u109 Z3150 109),(R (R Z7322 u16 16) u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z459,(R Z4494 u112 112),Z459,Z459⟩,⟨Z1353,(R Z5593 u112 112),Z1353,Z1353⟩,⟨(R u107 Z2235 107),(R Z6739 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3547,Z7428,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,Z7715,(R u65 Z29 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z4839 u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6070 u31 31),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6972 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z185,(R Z4082 u96 96),Z185,Z185⟩,⟨Z1042,(R Z5031 u112 112),Z1042,Z1042⟩,⟨Z1939,(R Z6282 u16 16),Z1939,Z1939⟩,⟨(R u63 (R u23 Z2807 23) 63),(R (R Z7183 u16 16) u116 116),(R u63 (R u23 Z2807 23) 63),(R u63 (R u23 Z2807 23) 63)⟩⟩,⟨⟨Z353,Z4229,Z353,Z353⟩,⟨Z1215,Z5238,Z1215,Z1215⟩,⟨(R u120 Z2085 120),(R Z6542 u92 92),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z3325,(R Z7339 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z499,(R Z4554 u96 96),Z499,Z499⟩,⟨Z1398,Z5657,Z1398,Z1398⟩,⟨(R u107 Z2272 107),(R Z6777 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3596,(R Z7458 u30 30),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R (R Z7760 u92 92) u116 116),(R u65 Z62 65)⟩,⟨Z773,(R Z4904 u78 78),Z773,Z773⟩,⟨Z1780,(R Z6130 u92 92),Z1780,Z1780⟩,⟨(R u113 Z2556 113),Z7024,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4139 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1098,(R (R Z5092 u78 78) u96 96),Z1098,Z1098⟩,⟨Z1975,(R Z6330 u116 116),Z1975,Z1975⟩,⟨(R u113 Z2924 113),(R Z7251 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z381,Z4426,Z381,Z381⟩,⟨Z1286,(R Z5263 u112 112),Z1286,Z1286⟩,⟨Z2176,(R Z6588 u30 30),Z2176,Z2176⟩,⟨Z3412,(R (R Z7360 u16 16) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u43 Z532 43),Z4598,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1483,(R Z5710 u96 96),Z1483,Z1483⟩,⟨(R u109 Z2320 109),(R (R Z6848 u30 30) u31 31),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3653,(R Z7578 u92 92),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4002,(R Z7846 u116 116),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4931,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1841,Z6182,Z1841,Z1841⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z7074 u31 31),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z277,(R Z4155 u78 78),Z277,Z277⟩,⟨Z1129,(R Z5129 u78 78),Z1129,Z1129⟩,⟨Z1993,(R Z6410 u92 92),Z1993,Z1993⟩,⟨(R u124 Z2987 124),(R (R Z7302 u16 16) u116 116),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z399,Z4472,Z399,Z399⟩,⟨Z1315,Z5445,Z1315,Z1315⟩,⟨(R u43 Z2214 43),Z6644,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3462,(R (R Z7390 u16 16) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R Z590 u16 16),Z4738,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1506,(R (R Z5769 u96 96) u112 112),Z1506,Z1506⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6889,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3716,(R Z7603 u30 30),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3793,(R Z7661 u31 31),(R u1 Z9 1)⟩,⟨(R u45 Z631 45),(R Z4774 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1623 u87 87) u96 96) u127 127),Z6008,(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127)⟩,⟨(R u113 Z2506 113),Z6933,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z172,(R Z4052 u78 78),Z172,Z172⟩,⟨(R u84 Z971 84),(R Z5002 u96 96),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1888 u116 116),(R (R Z6258 u16 16) u30 30),(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨(R u120 Z2763 120),(R Z7153 u116 116),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z330,Z4207,Z330,Z330⟩,⟨(R u23 Z1152 23),(R Z5165 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2054,Z6468,Z2054,Z2054⟩,⟨(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R Z7326 u16 16),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z471,(R Z4514 u96 96),Z471,Z471⟩,⟨(R Z1357 u92 92),(R Z5609 u96 96),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2239 107),(R Z6764 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3557,(R Z7434 u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,(R Z7724 u116 116),(R u65 Z34 65)⟩,⟨(R (R Z746 u16 16) u47 47),Z4843,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1754,(R Z6084 u116 116),Z1754,Z1754⟩,⟨(R u49 Z2524 49),(R Z6987 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z4096,Z194,Z194⟩,⟨Z1067,(R Z5058 u78 78),Z1067,Z1067⟩,⟨Z1950,Z6296,Z1950,Z1950⟩,⟨(R u128 (R u120 Z2868 120) 128),(R Z7192 u92 92),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z359,Z4318,Z359,Z359⟩,⟨(R u120 Z1243 120),Z5247,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u120 Z2094 120),(R Z6558 u92 92),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z3351,(R (R Z7344 u16 16) u30 30),Z3351,Z3351⟩⟩,⟨⟨(R Z506 u78 78),(R Z4561 u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1408 u92 92),(R Z5665 u96 96),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2299 45),Z6800,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3616,(R Z7480 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R (R Z7772 u30 30) u31 31),(R u65 Z66 65)⟩,⟨Z808,(R Z4910 u78 78),Z808,Z808⟩,⟨(R u43 Z1789 43),(R Z6140 u31 31),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),(R Z7055 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z256,(R Z4143 u78 78),Z256,Z256⟩,⟨Z1105,(R Z5096 u78 78),Z1105,Z1105⟩,⟨Z1981,Z6350,Z1981,Z1981⟩,⟨(R u113 Z2937 113),(R Z7263 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z385,(R Z4432 u96 96),Z385,Z385⟩,⟨Z1293,(R Z5271 u96 96),Z1293,Z1293⟩,⟨Z2197,(R Z6604 u31 31),Z2197,Z2197⟩,⟨Z3420,(R (R (R Z7365 u16 16) u30 30) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u107 Z548 107),Z4626,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1491 u30 30) u61 61),Z5726,(R (R Z1491 u30 30) u61 61),(R (R Z1491 u30 30) u61 61)⟩,⟨(R u109 Z2324 109),(R Z6852 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3666,(R (R Z7588 u30 30) u92 92),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4007,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z905 u20 20),Z4957,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1850,(R Z6202 u31 31),Z1850,Z1850⟩,⟨(R u49 Z2688 49),(R Z7086 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z289,(R Z4163 u78 78),Z289,Z289⟩,⟨Z1133,(R (R Z5133 u78 78) u112 112),Z1133,Z1133⟩,⟨(R Z2017 u47 47),(R Z6420 u31 31),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7308 u16 16),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨Z403,(R Z4476 u96 96),Z403,Z403⟩,⟨Z1322,(R Z5465 u96 96),Z1322,Z1322⟩,⟨(R u43 Z2222 43),(R Z6676 u116 116),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3467,Z7412,Z3467,Z3467⟩⟩,⟨⟨Z596,Z4745,Z596,Z596⟩,⟨Z1513,(R Z5823 u112 112),Z1513,Z1513⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),Z6898,(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,⟨Z3735,Z7636,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R Z7695 u92 92),(R u65 Z21 65)⟩,⟨(R u109 Z657 109),(R Z4803 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z6040 u16 16),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6937 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z176,Z4062,Z176,Z176⟩,⟨(R u84 Z1021 84),(R Z5012 u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u45 Z1904 45),(R Z6268 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u120 Z2773 120),(R Z7174 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z341,Z4212,Z341,Z341⟩,⟨(R u23 Z1160 23),(R (R Z5173 u78 78) u112 112),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2062,(R Z6496 u92 92),Z2062,Z2062⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R Z7330 u16 16),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z477,Z4524,Z477,Z477⟩,⟨Z1362,(R Z5620 u112 112),Z1362,Z1362⟩,⟨(R u43 Z2243 43),(R Z6768 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3572,Z7442,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R (R Z7735 u30 30) u92 92),(R u1 Z38 1)⟩,⟨Z751,(R Z4859 u96 96),Z751,Z751⟩,⟨Z1769,(R Z6108 u16 16),Z1769,Z1769⟩,⟨(R u49 Z2528 49),(R Z6999 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4103 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1088,(R (R Z5063 u78 78) u96 96),Z1088,Z1088⟩,⟨Z1959,Z6306,Z1959,Z1959⟩,⟨(R u120 Z2876 120),(R Z7218 u30 30),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z366,(R Z4331 u96 96),Z366,Z366⟩,⟨Z1267,Z5251,Z1267,Z1267⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6573 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3373,(R Z7349 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R Z510 u78 78),(R Z4566 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1412,(R Z5675 u112 112),Z1412,Z1412⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z6819 u92 92),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3620,Z7508,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3950,(R Z7779 u30 30),(R u65 Z70 65)⟩,⟨(R (R Z828 u96 96) u112 112),(R Z4914 u78 78),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨(R u107 Z1815 107),Z6154,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),(R Z7061 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z265,(R Z4147 u78 78),Z265,Z265⟩,⟨Z1114,(R (R Z5117 u78 78) u96 96),Z1114,Z1114⟩,⟨Z1985,(R Z6368 u30 30),Z1985,Z1985⟩,⟨(R u62 Z2953 62),(R Z7294 u16 16),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z390,Z4445,Z390,Z390⟩,⟨Z1302,Z5286,Z1302,Z1302⟩,⟨Z2202,(R Z6614 u31 31),Z2202,Z2202⟩,⟨Z3439,(R (R (R Z7372 u16 16) u31 31) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u107 Z557 107),(R Z4656 u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1496,(R Z5753 u96 96),Z1496,Z1496⟩,⟨(R u109 Z2328 109),Z6863,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3680,(R Z7593 u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4012 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z920 84),Z4980,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1859,(R Z6233 u16 16),Z1859,Z1859⟩,⟨(R u113 Z2713 113),Z7112,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z296,(R Z4167 u78 78),Z296,Z296⟩,⟨Z1138,(R Z5141 u78 78),Z1138,Z1138⟩,⟨(R Z2022 u47 47),Z6428,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7313 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4482,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1339,Z5473,Z1339,Z1339⟩,⟨(R u107 Z2226 107),Z6702,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3493,Z7417,Z3493,Z3493⟩⟩,⟨⟨Z609,(R Z4755 u78 78),Z609,Z609⟩,⟨Z1517,Z5956,Z1517,Z1517⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6918 u16 16),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3759,(R Z7645 u92 92),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R Z7702 u30 30),(R u65 Z25 65)⟩,⟨(R u109 Z664 109),(R Z4828 u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6052,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2515 113),Z6960,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z180,Z4077,Z180,Z180⟩,⟨(R (R u84 Z1038 84) u116 116),(R (R Z5016 u96 96) u112 112),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u109 Z1925 109),(R (R Z6274 u16 16) u116 116),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2787,(R (R Z7178 u16 16) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R Z349 u87 87),(R Z4216 u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1201,Z5216,Z1201,Z1201⟩,⟨(R u120 Z2078 120),Z6510,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z3318,(R (R Z7335 u16 16) u31 31),Z3318,Z3318⟩⟩,⟨⟨Z484,Z4531,Z484,Z484⟩,⟨(R Z1383 u31 31),Z5632,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u43 Z2249 43),(R Z6773 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3585,(R Z7454 u30 30),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R (R Z7749 u92 92) u116 116),(R u1 Z42 1)⟩,⟨Z756,(R (R Z4863 u96 96) u112 112),Z756,Z756⟩,⟨Z1774,Z6116,Z1774,Z1774⟩,⟨(R u49 Z2532 49),(R (R Z7004 u30 30) u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4124 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1093,(R Z5067 u78 78),Z1093,Z1093⟩,⟨Z1968,(R Z6316 u30 30),Z1968,Z1968⟩,⟨(R u128 (R u120 Z2886 120) 128),(R Z7239 u30 30),(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩,⟨⟨(R Z375 u16 16),Z4421,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1279,Z5259,Z1279,Z1279⟩,⟨Z2155,(R Z6578 u30 30),Z2155,Z2155⟩,⟨Z3392,(R (R Z7355 u16 16) u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4571 u96 96) u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1425,(R Z5688 u112 112),Z1425,Z1425⟩,⟨(R u109 Z2316 109),Z6833,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3637,Z7561,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3980 u78 78),(R (R Z7787 u30 30) u116 116),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4925,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1828 107),(R Z6170 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z7065 u16 16),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z271,(R (R Z4151 u78 78) u96 96),Z271,Z271⟩,⟨Z1125,(R Z5121 u78 78),Z1125,Z1125⟩,⟨Z1989,Z6394,Z1989,Z1989⟩,⟨(R Z2970 u60 60),(R (R Z7298 u16 16) u30 30),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z394,(R Z4451 u112 112),Z394,Z394⟩,⟨Z1307,Z5435,Z1307,Z1307⟩,⟨Z2206,(R Z6622 u31 31),Z2206,Z2206⟩,⟨Z3455,(R (R Z7383 u16 16) u116 116),Z3455,Z3455⟩⟩,⟨⟨Z579,(R Z4676 u112 112),Z579,Z579⟩,⟨Z1500,(R Z5761 u96 96),Z1500,Z1500⟩,⟨(R u45 Z2333 45),Z6872,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3708,(R Z7599 u30 30),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z150,Z4027,Z150,Z150⟩,⟨(R u84 Z924 84),Z4984,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1867,(R Z6240 u16 16),Z1867,Z1867⟩,⟨(R u113 Z2720 113),(R Z7131 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,(R (R Z4171 u78 78) u112 112),Z300,Z300⟩,⟨Z1142,(R (R Z5149 u78 78) u96 96),Z1142,Z1142⟩,⟨Z2044,Z6436,Z2044,Z2044⟩,⟨(R u107 Z3045 107),(R Z7317 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u65 Z440 65),Z4490,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R Z5588 u96 96),Z1343,Z1343⟩,⟨(R u107 Z2230 107),(R Z6722 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3517,Z7423,Z3517,Z3517⟩⟩,⟨⟨(R Z615 u92 92),(R Z4759 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),Z5980,(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2490 49),(R (R Z6922 u16 16) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3763,(R Z7650 u92 92),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3771,(R Z7656 u30 30),(R u1 Z4 1)⟩,⟨(R u45 Z625 45),Z4771,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R (R Z1620 u87 87) u96 96) u127 127),(R Z6000 u31 31),(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R (R Z1620 u87 87) u96 96) u127 127)⟩,⟨(R u49 Z2499 49),(R (R Z6927 u16 16) u116 116),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4049 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u23 Z954 23),Z4993,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1885,(R Z6252 u16 16),Z1885,Z1885⟩,⟨(R u62 Z2742 62),(R Z7142 u30 30),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z318,Z4204,Z318,Z318⟩,⟨Z1147,(R Z5158 u78 78),Z1147,Z1147⟩,⟨Z2050,(R Z6460 u30 30),Z2050,Z2050⟩,⟨(R u109 Z3151 109),(R (R Z7323 u16 16) u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z460,(R Z4495 u112 112),Z460,Z460⟩,⟨(R Z1354 u92 92),(R Z5598 u96 96),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2236 107),Z6742,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3550,(R Z7429 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3842,(R Z7718 u116 116),(R u65 Z30 65)⟩,⟨(R Z696 u30 30),Z4840,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1731,(R Z6072 u31 31),Z1731,Z1731⟩,⟨(R u113 Z2521 113),(R Z6973 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4083 u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u23 Z1044 23),Z5036,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1943,(R Z6284 u16 16),Z1943,Z1943⟩,⟨(R u120 Z2816 120),(R Z7184 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z354,Z4231,Z354,Z354⟩,⟨(R (R Z1227 u20 20) u56 56),Z5239,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u120 Z2087 120),(R Z6546 u92 92),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z3326,(R Z7340 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z500,(R Z4556 u96 96),Z500,Z500⟩,⟨Z1403,(R Z5658 u112 112),Z1403,Z1403⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6784 u30 30),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3613,(R Z7459 u30 30),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R (R Z7769 u30 30) u31 31),(R u65 Z63 65)⟩,⟨Z774,(R Z4906 u78 78),Z774,Z774⟩,⟨Z1781,(R Z6134 u30 30),Z1781,Z1781⟩,⟨(R u113 Z2557 113),(R Z7044 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4140 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1099,(R Z5093 u78 78),Z1099,Z1099⟩,⟨Z1976,Z6334,Z1976,Z1976⟩,⟨(R u113 Z2928 113),(R Z7255 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z382,Z4428,Z382,Z382⟩,⟨Z1287,(R Z5268 u96 96),Z1287,Z1287⟩,⟨Z2177,(R Z6590 u30 30),Z2177,Z2177⟩,⟨Z3413,(R (R (R Z7362 u16 16) u30 30) u31 31),Z3413,Z3413⟩⟩,⟨⟨(R u107 Z542 107),Z4600,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R Z1488 u30 30) u31 31) u61 61),(R Z5711 u96 96),(R (R (R Z1488 u30 30) u31 31) u61 61),(R (R (R Z1488 u30 30) u31 31) u61 61)⟩,⟨(R u109 Z2321 109),(R Z6849 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3654,Z7581,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4003,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4932 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1847,Z6190,Z1847,Z1847⟩,⟨Z2681,Z7075,Z2681,Z2681⟩⟩,⟨⟨Z283,(R Z4156 u78 78),Z283,Z283⟩,⟨Z1130,(R Z5130 u78 78),Z1130,Z1130⟩,⟨Z1994,(R Z6414 u30 30),Z1994,Z1994⟩,⟨(R u124 Z2988 124),(R Z7303 u16 16),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z400,(R Z4473 u96 96),Z400,Z400⟩,⟨Z1316,(R Z5449 u112 112),Z1316,Z1316⟩,⟨(R u43 Z2216 43),(R Z6656 u116 116),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3463,(R Z7392 u16 16),Z3463,Z3463⟩⟩,⟨⟨(R Z591 u16 16),Z4739,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1507,(R (R Z5774 u96 96) u112 112),Z1507,Z1507⟩,⟨(R u45 Z2338 45),(R Z6892 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3721,(R Z7625 u116 116),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R Z7680 u116 116),(R u1 Z18 1)⟩,⟨(R u45 Z633 45),(R Z4779 u112 112),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),Z6016,(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2507 113),Z6934,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u84 Z173 84),Z4053,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z988 u87 87),Z5003,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1889 u116 116),(R (R Z6260 u16 16) u30 30),(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨(R u120 Z2764 120),(R Z7158 u116 116),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z331,Z4208,Z331,Z331⟩,⟨(R u23 Z1154 23),(R Z5166 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2056,Z6472,Z2056,Z2056⟩,⟨(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R Z7327 u16 16) u116 116),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z472,(R Z4515 u96 96),Z472,Z472⟩,⟨Z1358,(R Z5610 u96 96),Z1358,Z1358⟩,⟨(R u107 Z2240 107),(R Z6765 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3559,(R Z7435 u30 30),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z35,Z3848,Z7728,Z35⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R Z4844 u112 112),(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1755,Z6088,Z1755,Z1755⟩,⟨(R u49 Z2525 49),Z6990,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4100,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1076,(R Z5060 u78 78),Z1076,Z1076⟩,⟨Z1953,Z6298,Z1953,Z1953⟩,⟨(R u120 Z2869 120),(R Z7193 u30 30),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z360,Z4323,Z360,Z360⟩,⟨(R u120 (R u84 Z1246 84) 120),(R Z5248 u96 96),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R Z2097 u112 112),(R Z6562 u92 92),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z3352,(R Z7346 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R Z507 u78 78),(R Z4562 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1409 u92 92),(R Z5666 u96 96),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2301 45),(R Z6808 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3617,Z7486,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R Z7776 u30 30),(R u65 Z67 65)⟩,⟨(R (R Z825 u78 78) u112 112),(R (R Z4911 u78 78) u96 96),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R u43 Z1792 43),Z6142,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2579 49),(R Z7056 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z261,(R Z4144 u78 78),Z261,Z261⟩,⟨Z1107,(R (R Z5097 u78 78) u112 112),Z1107,Z1107⟩,⟨Z1982,Z6352,Z1982,Z1982⟩,⟨Z2942,(R Z7269 u31 31),Z2942,Z2942⟩⟩,⟨⟨Z386,Z4434,Z386,Z386⟩,⟨Z1296,(R (R Z5272 u96 96) u112 112),Z1296,Z1296⟩,⟨Z2198,(R Z6608 u31 31),Z2198,Z2198⟩,⟨Z3432,(R (R Z7366 u16 16) u30 30),Z3432,Z3432⟩⟩,⟨⟨(R u107 Z551 107),Z4628,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1492 u31 31) u61 61),(R Z5727 u112 112),(R (R Z1492 u31 31) u61 61),(R (R Z1492 u31 31) u61 61)⟩,⟨(R u109 Z2325 109),(R Z6853 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3672,(R Z7590 u92 92),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4008,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z906 u20 20),Z4960,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1853,Z6218,Z1853,Z1853⟩,⟨(R u49 Z2694 49),Z7091,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z292,(R Z4164 u78 78),Z292,Z292⟩,⟨Z1135,(R (R Z5138 u78 78) u96 96),Z1135,Z1135⟩,⟨(R Z2018 u47 47),Z6422,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u43 Z3015 43),(R Z7309 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z404,Z4478,Z404,Z404⟩,⟨Z1323,(R Z5466 u96 96),Z1323,Z1323⟩,⟨(R u43 Z2223 43),(R Z6678 u116 116),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3488,(R Z7413 u92 92),Z3488,Z3488⟩⟩,⟨⟨Z602,(R Z4746 u112 112),Z602,Z602⟩,⟨Z1514,(R Z5838 u112 112),Z1514,Z1514⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6901 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3739,(R Z7638 u116 116),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R (R Z7697 u30 30) u31 31),(R u65 Z22 65)⟩,⟨(R u109 Z659 109),(R Z4808 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6044,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),Z6943,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z177 84),Z4070,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1027 84),(R Z5013 u96 96),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1913,(R Z6269 u16 16),Z1913,Z1913⟩,⟨(R u120 Z2776 120),(R Z7175 u16 16),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z344,(R Z4213 u96 96),Z344,Z344⟩,⟨(R u23 Z1161 23),(R (R Z5178 u78 78) u112 112),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2064,(R Z6498 u30 30),Z2064,Z2064⟩,⟨(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64),(R Z7332 u16 16),(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64),(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64)⟩⟩,⟨⟨Z478,Z4528,Z478,Z478⟩,⟨Z1364,Z5625,Z1364,Z1364⟩,⟨(R u43 Z2244 43),(R (R Z6769 u16 16) u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3575,(R (R Z7444 u30 30) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R (R Z7737 u30 30) u92 92),(R u1 Z39 1)⟩,⟨Z752,(R Z4860 u96 96),Z752,Z752⟩,⟨Z1770,Z6110,Z1770,Z1770⟩,⟨(R u49 Z2529 49),(R (R Z7001 u30 30) u31 31),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4104 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1089 u87 87),(R Z5064 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1962,Z6308,Z1962,Z1962⟩,⟨(R u128 (R u120 Z2880 120) 128),(R Z7228 u92 92),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z369,(R Z4332 u96 96),Z369,Z369⟩,⟨Z1275,Z5252,Z1275,Z1275⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6574 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3375,(R Z7351 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R Z511 u78 78),(R Z4568 u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1414,Z5681,Z1414,Z1414⟩,⟨(R u109 Z2313 109),(R Z6820 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3632,(R Z7533 u30 30),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3976,(R (R Z7782 u30 30) u116 116),(R u65 Z71 65)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R Z4915 u78 78),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨(R u107 Z1818 107),Z6156,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),(R Z7062 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z267,(R Z4148 u78 78),Z267,Z267⟩,⟨Z1122,(R Z5118 u78 78),Z1122,Z1122⟩,⟨Z1986,(R Z6370 u31 31),Z1986,Z1986⟩,⟨(R u62 Z2963 62),(R Z7295 u16 16),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z391,Z4447,Z391,Z391⟩,⟨Z1304,(R Z5287 u112 112),Z1304,Z1304⟩,⟨Z2203,(R Z6616 u31 31),Z2203,Z2203⟩,⟨Z3451,(R (R Z7374 u16 16) u31 31),Z3451,Z3451⟩⟩,⟨⟨(R u107 Z558 107),(R Z4673 u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1497,(R Z5754 u96 96),Z1497,Z1497⟩,⟨(R u45 Z2330 45),(R Z6869 u116 116),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3682,(R Z7595 u92 92),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4016,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z921 84),(R Z4981 u96 96),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1862,(R Z6234 u16 16),Z1862,Z1862⟩,⟨(R u113 Z2714 113),Z7114,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4168 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1139,(R Z5142 u78 78),Z1139,Z1139⟩,⟨Z2035,(R Z6430 u116 116),Z2035,Z2035⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7314 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u1 Z423 1),Z4484,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1340,Z5482,Z1340,Z1340⟩,⟨(R u107 Z2227 107),Z6713,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3495,(R Z7418 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R Z612 u92 92),(R Z4756 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1518,Z5958,Z1518,Z1518⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6919 u16 16),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3760,(R Z7646 u92 92),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R Z7703 u30 30),(R u65 Z26 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z4829,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6056,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6961 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z181 84),Z4079,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),Z5023,(R (R (R u84 Z1039 84) u92 92) u116 116),(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨(R u109 Z1930 109),(R (R Z6276 u16 16) u116 116),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u63 (R u23 Z2802 23) 63),(R (R Z7179 u16 16) u30 30),(R u63 (R u23 Z2802 23) 63),(R u63 (R u23 Z2802 23) 63)⟩⟩,⟨⟨(R Z350 u87 87),Z4220,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1203 23),(R Z5217 u112 112),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2079,Z6518,Z2079,Z2079⟩,⟨Z3321,(R Z7336 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z488,Z4532,Z488,Z488⟩,⟨(R Z1385 u31 31),(R Z5633 u112 112),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u43 Z2251 43),(R (R Z6774 u16 16) u116 116),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3589,(R Z7455 u30 30),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R Z7751 u92 92),(R u1 Z43 1)⟩,⟨Z758,Z4870,Z758,Z758⟩,⟨Z1775,Z6118,Z1775,Z1775⟩,⟨(R u113 Z2553 113),(R Z7005 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4130 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1094 u87 87),(R (R Z5068 u78 78) u112 112),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1969,(R Z6318 u31 31),Z1969,Z1969⟩,⟨(R u120 (R Z2889 u116 116) 120),Z7246,(R u120 (R Z2889 u116 116) 120),(R u120 (R Z2889 u116 116) 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4422,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1281,Z5260,Z1281,Z1281⟩,⟨Z2170,(R Z6580 u30 30),Z2170,Z2170⟩,⟨Z3395,(R (R Z7356 u16 16) u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4572 u96 96) u112 112),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5693 u112 112),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2317 109),Z6837,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3639,Z7567,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3984,(R (R Z7788 u30 30) u116 116),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4927 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1830 107),(R Z6172 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7068,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z272,(R (R Z4152 u78 78) u96 96),Z272,Z272⟩,⟨Z1126,(R (R Z5122 u78 78) u112 112),Z1126,Z1126⟩,⟨Z1990,Z6402,Z1990,Z1990⟩,⟨(R u124 Z2975 124),(R (R Z7299 u16 16) u31 31),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z395,(R Z4452 u112 112),Z395,Z395⟩,⟨Z1309,Z5437,Z1309,Z1309⟩,⟨(R u43 Z2210 43),Z6632,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3456,(R Z7384 u16 16),Z3456,Z3456⟩⟩,⟨⟨(R Z586 u16 16),(R Z4733 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1501,(R Z5762 u96 96),Z1501,Z1501⟩,⟨(R u45 Z2334 45),(R Z6885 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3710,(R (R Z7600 u30 30) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z156,(R Z4029 u112 112),Z156,Z156⟩,⟨Z927,Z4985,Z927,Z927⟩,⟨Z1870,(R Z6242 u16 16),Z1870,Z1870⟩,⟨(R u113 Z2725 113),(R Z7138 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z307,(R (R Z4172 u78 78) u112 112),Z307,Z307⟩,⟨Z1143,(R (R Z5150 u78 78) u96 96),Z1143,Z1143⟩,⟨Z2046,Z6438,Z2046,Z2046⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7318 u16 16),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4491,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1350,Z5589,Z1350,Z1350⟩,⟨(R u107 Z2232 107),Z6725,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3521,(R Z7424 u92 92),Z3521,Z3521⟩⟩,⟨⟨(R Z616 u92 92),(R Z4760 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),Z5984,(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2491 49),(R (R Z6923 u16 16) u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3764,(R (R Z7652 u30 30) u31 31),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,(R Z7657 u30 30),(R u1 Z5 1)⟩,⟨(R u45 Z627 45),Z4772,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1621 u96 96) u127 127),Z6004,(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R u49 Z2502 49),(R Z6928 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4050 u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z960 u20 20),Z4996,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1886 u116 116),(R (R Z6256 u16 16) u92 92),(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨(R u62 Z2754 62),(R Z7143 u30 30),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u23 Z320 23),Z4205,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1149 23),(R Z5159 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2051,(R Z6464 u31 31),Z2051,Z2051⟩,⟨(R (R Z3153 u126 126) u127 127),(R (R Z7324 u16 16) u31 31),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z463,(R Z4496 u112 112),Z463,Z463⟩,⟨(R Z1355 u92 92),(R Z5603 u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2237 107),(R Z6748 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3553,Z7431,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3843,Z7720,(R u65 Z31 65)⟩,⟨(R (R Z697 u16 16) u30 30),Z4841,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1742,Z6076,Z1742,Z1742⟩,⟨Z2522,Z6976,Z2522,Z2522⟩⟩,⟨⟨(R u84 Z187 84),(R Z4084 u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u23 Z1056 23),(R Z5037 u112 112),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1947,(R Z6286 u16 16),Z1947,Z1947⟩,⟨(R u120 Z2819 120),(R Z7186 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z356,Z4232,Z356,Z356⟩,⟨(R u84 Z1239 84),Z5241,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2088,(R (R Z6550 u92 92) u116 116),Z2088,Z2088⟩,⟨Z3328,(R Z7341 u16 16),Z3328,Z3328⟩⟩,⟨⟨Z501,(R Z4558 u96 96),Z501,Z501⟩,⟨Z1404,(R Z5663 u96 96),Z1404,Z1404⟩,⟨(R u107 Z2277 107),Z6787,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3614,Z7471,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R (R Z7770 u30 30) u31 31),(R u65 Z64 65)⟩,⟨Z775,(R Z4908 u78 78),Z775,Z775⟩,⟨Z1782,(R Z6136 u30 30),Z1782,Z1782⟩,⟨(R u113 Z2558 113),(R Z7053 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z244,(R Z4141 u78 78),Z244,Z244⟩,⟨Z1101,(R Z5094 u78 78),Z1101,Z1101⟩,⟨Z1979,Z6338,Z1979,Z1979⟩,⟨(R u113 Z2930 113),(R (R Z7257 u30 30) u31 31),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z383,(R Z4430 u96 96),Z383,Z383⟩,⟨Z1290,(R Z5269 u96 96),Z1290,Z1290⟩,⟨Z2178,(R Z6592 u30 30),Z2178,Z2178⟩,⟨Z3417,(R (R Z7363 u16 16) u30 30),Z3417,Z3417⟩⟩,⟨⟨(R u107 Z545 107),(R Z4604 u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R Z1489 u30 30) u31 31) u61 61),(R (R Z5712 u96 96) u112 112),(R (R (R Z1489 u30 30) u31 31) u61 61),(R (R (R Z1489 u30 30) u31 31) u61 61)⟩,⟨(R u109 Z2322 109),(R Z6850 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3661,(R Z7583 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4004,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z883,Z4954,Z883,Z883⟩,⟨Z1848,(R Z6194 u92 92),Z1848,Z1848⟩,⟨(R u49 Z2682 49),Z7076,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z285,(R Z4158 u78 78),Z285,Z285⟩,⟨Z1131,(R Z5131 u78 78),Z1131,Z1131⟩,⟨Z1995,(R Z6416 u30 30),Z1995,Z1995⟩,⟨(R Z2997 u126 126),(R Z7305 u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z401,(R Z4474 u96 96),Z401,Z401⟩,⟨Z1317,(R Z5454 u96 96),Z1317,Z1317⟩,⟨(R u43 Z2217 43),Z6660,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3464,(R Z7393 u16 16),Z3464,Z3464⟩⟩,⟨⟨Z592,Z4740,Z592,Z592⟩,⟨Z1509,Z5790,Z1509,Z1509⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6895,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3722,(R Z7633 u92 92),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3795,Z7682,(R u65 Z19 65)⟩,⟨(R u45 Z634 45),Z4800,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),Z6032,(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2508 113),Z6935,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z174,Z4055,Z174,Z174⟩,⟨(R u84 Z1016 84),Z5006,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1890,(R (R Z6264 u16 16) u31 31),Z1890,Z1890⟩,⟨Z2770,Z7167,Z2770,Z2770⟩⟩,⟨⟨Z333,Z4209,Z333,Z333⟩,⟨(R u23 Z1155 23),(R (R Z5167 u78 78) u112 112),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2058,Z6480,Z2058,Z2058⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7328 u16 16),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z475,(R Z4516 u96 96),Z475,Z475⟩,⟨(R Z1359 u92 92),(R Z5611 u96 96),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2241 107),(R Z6766 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3560,(R Z7436 u31 31),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3849,Z7730,(R u1 Z36 1)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R Z4849 u96 96),(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1756,Z6092,Z1756,Z1756⟩,⟨(R u49 Z2526 49),(R (R Z6992 u30 30) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4101 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1077,(R Z5061 u78 78),Z1077,Z1077⟩,⟨Z1955,Z6300,Z1955,Z1955⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7200,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z363,(R Z4329 u96 96),Z363,Z363⟩,⟨Z1254,Z5249,Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6570 u30 30) u31 31),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3357,(R Z7347 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R Z508 u78 78),(R Z4563 u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1410 u92 92),(R (R Z5667 u96 96) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2308 45),(R Z6809 u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3618,(R Z7492 u30 30),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R (R Z7777 u30 30) u116 116),(R u65 Z68 65)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z4912 u78 78),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨(R u43 Z1793 43),Z6148,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2586 49),(R (R Z7059 u16 16) u30 30),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z262,(R Z4145 u78 78),Z262,Z262⟩,⟨Z1108,(R Z5115 u78 78),Z1108,Z1108⟩,⟨Z1983,(R Z6362 u92 92),Z1983,Z1983⟩,⟨Z2946,Z7275,Z2946,Z2946⟩⟩,⟨⟨Z387,Z4438,Z387,Z387⟩,⟨Z1299,Z5279,Z1299,Z1299⟩,⟨Z2200,(R (R Z6610 u31 31) u116 116),Z2200,Z2200⟩,⟨Z3433,(R (R Z7367 u16 16) u30 30),Z3433,Z3433⟩⟩,⟨⟨(R u107 Z554 107),(R Z4632 u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1493,(R Z5733 u112 112),Z1493,Z1493⟩,⟨(R u109 Z2326 109),(R Z6854 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3675,(R Z7591 u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4010 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z907 u20 20),(R Z4961 u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1856,Z6222,Z1856,Z1856⟩,⟨(R u113 Z2708 113),(R Z7098 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4165 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1136,(R Z5139 u78 78),Z1136,Z1136⟩,⟨(R Z2020 u47 47),Z6424,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R (R Z7310 u16 16) u92 92),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨Z405,Z4480,Z405,Z405⟩,⟨Z1327,(R Z5467 u96 96),Z1327,Z1327⟩,⟨(R u43 Z2224 43),Z6690,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3489,(R Z7414 u30 30),Z3489,Z3489⟩⟩,⟨⟨Z604,(R Z4751 u78 78),Z604,Z604⟩,⟨Z1515,(R Z5890 u16 16),Z1515,Z1515⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6908 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3756,Z7641,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R (R Z7700 u30 30) u116 116),(R u65 Z23 65)⟩,⟨(R u109 Z660 109),Z4826,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1678,Z6048,Z1678,Z1678⟩,⟨(R u113 Z2513 113),Z6944,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z178,Z4074,Z178,Z178⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z5014 u96 96),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u109 Z1918 109),(R Z6270 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2779,(R Z7176 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R Z347 u87 87),(R Z4214 u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1164 23),Z5210,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2067,(R Z6502 u31 31),Z2067,Z2067⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R (R Z7333 u16 16) u92 92),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨Z480,Z4529,Z480,Z480⟩,⟨(R Z1381 u31 31),Z5626,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u43 Z2246 43),(R (R Z6770 u16 16) u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3581,(R Z7450 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R (R Z7738 u30 30) u92 92),(R u1 Z40 1)⟩,⟨Z753,(R Z4861 u96 96),Z753,Z753⟩,⟨Z1771,Z6112,Z1771,Z1771⟩,⟨(R u49 Z2530 49),(R Z7002 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4121 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1090 u87 87),(R Z5065 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1965,(R Z6310 u92 92),Z1965,Z1965⟩,⟨(R u128 (R u120 Z2881 120) 128),(R Z7229 u30 30),(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩,⟨⟨Z372,(R Z4350 u112 112),Z372,Z372⟩,⟨Z1276,(R Z5253 u112 112),Z1276,Z1276⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6576 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3378,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z512,(R (R Z4569 u96 96) u112 112),Z512,Z512⟩,⟨Z1416,(R Z5682 u112 112),Z1416,Z1416⟩,⟨(R u109 Z2314 109),Z6823,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3633,(R (R Z7534 u30 30) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z87,(R Z3977 u78 78),(R Z7783 u30 30),Z87⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4916 u78 78) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1819 107),Z6158,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),(R (R Z7063 u16 16) u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z268,(R (R Z4149 u78 78) u96 96),Z268,Z268⟩,⟨Z1123,(R Z5119 u78 78),Z1123,Z1123⟩,⟨Z1987,(R Z6372 u31 31),Z1987,Z1987⟩,⟨(R u62 Z2964 62),(R Z7296 u16 16),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z392,(R Z4449 u112 112),Z392,Z392⟩,⟨Z1305,(R Z5298 u112 112),Z1305,Z1305⟩,⟨Z2204,(R Z6618 u31 31),Z2204,Z2204⟩,⟨Z3452,(R (R Z7375 u16 16) u31 31),Z3452,Z3452⟩⟩,⟨⟨Z565,(R Z4674 u112 112),Z565,Z565⟩,⟨Z1498,(R Z5755 u96 96),Z1498,Z1498⟩,⟨(R u45 Z2331 45),Z6870,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3684,(R (R Z7597 u30 30) u31 31),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z139,Z4020,Z139,Z139⟩,⟨(R u84 Z922 84),Z4982,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1863,(R Z6236 u16 16),Z1863,Z1863⟩,⟨(R u113 Z2718 113),Z7126,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4169 u78 78) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1140,(R (R Z5143 u78 78) u112 112),Z1140,Z1140⟩,⟨Z2041,(R Z6432 u116 116),Z2041,Z2041⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7315 u16 16) u116 116),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4488,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z5494 u112 112),Z1341,Z1341⟩,⟨(R u107 Z2228 107),(R Z6715 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3496,Z7420,Z3496,Z3496⟩⟩,⟨⟨Z613,(R Z4757 u78 78),Z613,Z613⟩,⟨Z1550,Z5976,Z1550,Z1550⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6920 u16 16),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3761,(R (R Z7647 u92 92) u116 116),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R Z7710 u31 31),(R u65 Z27 65)⟩,⟨(R Z693 u16 16),(R Z4833 u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6066 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6962 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z182,Z4080,Z182,Z182⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R Z5024 u112 112),(R (R (R u84 Z1040 84) u92 92) u116 116),(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨(R u109 Z1931 109),(R Z6278 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u63 Z2804 63),(R (R Z7180 u16 16) u31 31),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z351 u87 87),Z4224,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1204 23),Z5235,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u120 Z2081 120),Z6522,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z3322,(R Z7337 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z489,(R Z4534 u112 112),Z489,Z489⟩,⟨(R Z1386 u31 31),(R Z5638 u112 112),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u107 Z2270 107),(R Z6775 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3591,(R (R Z7456 u30 30) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R (R Z7754 u92 92) u116 116),(R u1 Z44 1)⟩,⟨Z764,(R Z4884 u112 112),Z764,Z764⟩,⟨Z1778,Z6120,Z1778,Z1778⟩,⟨(R u113 Z2554 113),(R Z7007 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4132 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1095,(R Z5089 u78 78),Z1095,Z1095⟩,⟨Z1970,(R Z6320 u31 31),Z1970,Z1970⟩,⟨(R u49 Z2902 49),(R (R Z7248 u30 30) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z379 u16 16),Z4423,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1283,Z5261,Z1283,Z1283⟩,⟨Z2174,(R (R Z6582 u30 30) u116 116),Z2174,Z2174⟩,⟨Z3397,(R (R (R Z7357 u16 16) u92 92) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u43 Z522 43),Z4592,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5708 u96 96),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2318 109),(R (R Z6839 u30 30) u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3641,(R Z7568 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4000,(R Z7791 u30 30),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4928,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,Z6174,Z1833,Z1833⟩,⟨(R (R Z2652 u20 20) u60 60),Z7071,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z273,(R Z4153 u78 78),Z273,Z273⟩,⟨Z1127,(R Z5127 u78 78),Z1127,Z1127⟩,⟨Z1991,Z6404,Z1991,Z1991⟩,⟨(R u124 Z2976 124),(R Z7300 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z396,Z4469,Z396,Z396⟩,⟨Z1310,(R Z5438 u112 112),Z1310,Z1310⟩,⟨(R u43 Z2212 43),(R Z6636 u116 116),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3458,(R Z7386 u16 16),Z3458,Z3458⟩⟩,⟨⟨(R Z587 u16 16),Z4734,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1503,(R (R Z5763 u96 96) u112 112),Z1503,Z1503⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6886,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3712,(R Z7601 u30 30),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z159,(R Z4030 u112 112),Z159,Z159⟩,⟨Z934,(R Z4986 u112 112),Z934,Z934⟩,⟨Z1876,(R Z6244 u16 16),Z1876,Z1876⟩,⟨(R u113 Z2726 113),(R Z7139 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u23 Z308 23),Z4193,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1144,(R (R Z5151 u78 78) u96 96),Z1144,Z1144⟩,⟨Z2047,Z6440,Z2047,Z2047⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7320 u16 16),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4492,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1351,Z5590,Z1351,Z1351⟩,⟨(R u107 Z2233 107),(R Z6732 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3522,(R Z7425 u30 30),Z3522,Z3522⟩⟩,⟨⟨(R Z617 u92 92),(R Z4761 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z5990 u92 92),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2492 49),(R (R Z6924 u16 16) u31 31),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3765,(R Z7653 u30 30),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3774,(R Z7658 u30 30),(R u1 Z8 1)⟩,⟨(R u45 Z628 45),Z4773,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R Z1622 u87 87) u96 96) u127 127),Z6006,(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (R Z1622 u87 87) u96 96) u127 127)⟩,⟨(R u49 Z2505 49),(R Z6930 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z167 u20 20),(R Z4051 u78 78),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z970 84),(R Z4997 u112 112),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1887 u116 116),(R (R Z6257 u16 16) u30 30),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨(R Z2757 u56 56),Z7152,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z328,Z4206,Z328,Z328⟩,⟨(R u23 Z1151 23),(R (R Z5160 u78 78) u112 112),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2053,Z6466,Z2053,Z2053⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7325 u16 16),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z466,(R Z4513 u96 96),Z466,Z466⟩,⟨(R Z1356 u92 92),(R Z5608 u96 96),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2238 107),Z6758,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3555,Z7432,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3845,Z7721,(R u65 Z32 65)⟩,⟨Z724,Z4842,Z724,Z724⟩,⟨Z1745,Z6080,Z1745,Z1745⟩,⟨(R u49 Z2523 49),(R Z6982 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z189,Z4088,Z189,Z189⟩,⟨(R u23 Z1057 23),(R Z5042 u112 112),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1949,Z6294,Z1949,Z1949⟩,⟨(R (R Z2839 u87 87) u127 127),Z7191,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z357,(R Z4236 u112 112),Z357,Z357⟩,⟨(R u120 (R u84 Z1240 84) 120),(R Z5242 u112 112),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R u120 Z2091 120),(R Z6554 u92 92),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z3339,(R (R Z7343 u16 16) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z505,(R Z4560 u96 96),Z505,Z505⟩,⟨(R Z1407 u92 92),(R Z5664 u96 96),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6797 u30 30),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3615,Z7476,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R (R (R Z7771 u30 30) u31 31) u116 116),(R u65 Z65 65)⟩,⟨Z776,(R Z4909 u78 78),Z776,Z776⟩,⟨Z1784,(R Z6138 u31 31),Z1784,Z1784⟩,⟨Z2575,(R Z7054 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z247,(R Z4142 u78 78),Z247,Z247⟩,⟨Z1102,(R Z5095 u78 78),Z1102,Z1102⟩,⟨Z1980,Z6340,Z1980,Z1980⟩,⟨(R u113 Z2934 113),(R Z7259 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z384,(R Z4431 u96 96),Z384,Z384⟩,⟨Z1292,(R Z5270 u96 96),Z1292,Z1292⟩,⟨Z2193,(R Z6602 u31 31),Z2193,Z2193⟩,⟨Z3418,(R (R Z7364 u16 16) u30 30),Z3418,Z3418⟩⟩,⟨⟨(R u107 Z547 107),Z4624,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1490 u30 30) u31 31) u61 61),(R Z5720 u112 112),(R (R (R Z1490 u30 30) u31 31) u61 61),(R (R (R Z1490 u30 30) u31 31) u61 61)⟩,⟨(R u109 Z2323 109),(R (R Z6851 u30 30) u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3665,Z7586,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4005,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z904 u20 20),(R Z4956 u96 96),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1849,(R Z6198 u30 30),Z1849,Z1849⟩,⟨(R u49 Z2687 49),(R Z7077 u116 116),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z286,(R Z4161 u78 78),Z286,Z286⟩,⟨Z1132,(R Z5132 u78 78),Z1132,Z1132⟩,⟨Z2006,(R Z6418 u31 31),Z2006,Z2006⟩,⟨Z2999,(R Z7307 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z402,(R Z4475 u96 96),Z402,Z402⟩,⟨Z1321,(R Z5464 u96 96),Z1321,Z1321⟩,⟨(R u43 Z2218 43),Z6664,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3465,Z7400,Z3465,Z3465⟩⟩,⟨⟨Z593,(R Z4741 u96 96),Z593,Z593⟩,⟨Z1510,(R Z5802 u112 112),Z1510,Z1510⟩,⟨(R u109 Z2360 109),(R Z6896 u116 116),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3733,(R Z7634 u30 30),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3797,(R (R Z7688 u30 30) u92 92),(R u65 Z20 65)⟩,⟨(R u45 Z637 45),Z4801,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R Z6038 u16 16),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2510 113),(R Z6936 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z175 84),Z4056,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1018 84),(R Z5007 u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u45 Z1892 45),(R Z6266 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2772 120),(R Z7173 u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z335,Z4211,Z335,Z335⟩,⟨(R u23 Z1158 23),(R Z5172 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2060,Z6484,Z2060,Z2060⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R Z7329 u16 16),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z476,Z4520,Z476,Z476⟩,⟨Z1360,(R (R Z5612 u96 96) u112 112),Z1360,Z1360⟩,⟨Z2242,(R Z6767 u16 16),Z2242,Z2242⟩,⟨Z3561,Z7441,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R (R (R Z7733 u30 30) u31 31) u92 92),(R u1 Z37 1)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R Z4854 u112 112),(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨Z1768,Z6102,Z1768,Z1768⟩,⟨(R u49 Z2527 49),(R (R Z6996 u92 92) u116 116),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4102 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1078,(R Z5062 u78 78),Z1078,Z1078⟩,⟨Z1956,Z6304,Z1956,Z1956⟩,⟨(R u128 (R u120 Z2875 120) 128),(R Z7217 u92 92),(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩,⟨⟨Z365,(R Z4330 u96 96),Z365,Z365⟩,⟨Z1255,Z5250,Z1255,Z1255⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6572 u30 30) u31 31),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3359,(R (R Z7348 u16 16) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z509,(R Z4564 u96 96),Z509,Z509⟩,⟨(R Z1411 u92 92),Z5674,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2310 45),Z6812,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3619,(R Z7503 u30 30),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R Z7778 u30 30),(R u65 Z69 65)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z4913 u78 78),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1807,(R Z6150 u116 116),Z1807,Z1807⟩,⟨(R u113 Z2612 113),(R (R Z7060 u16 16) u31 31),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z263,(R Z4146 u78 78),Z263,Z263⟩,⟨Z1111,(R Z5116 u78 78),Z1111,Z1111⟩,⟨Z1984,(R Z6366 u30 30),Z1984,Z1984⟩,⟨(R u62 Z2952 62),(R Z7293 u16 16),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z388,Z4444,Z388,Z388⟩,⟨Z1301,(R Z5280 u112 112),Z1301,Z1301⟩,⟨Z2201,(R (R Z6612 u31 31) u116 116),Z2201,Z2201⟩,⟨Z3434,(R (R Z7368 u16 16) u30 30),Z3434,Z3434⟩⟩,⟨⟨(R u107 Z556 107),Z4652,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1494,(R Z5738 u112 112),Z1494,Z1494⟩,⟨(R u109 Z2327 109),(R Z6857 u31 31),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3677,(R (R Z7592 u92 92) u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4011 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z908,Z4979,Z908,Z908⟩,⟨Z1858,Z6226,Z1858,Z1858⟩,⟨(R u113 Z2712 113),(R Z7109 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4166 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1137,(R Z5140 u78 78),Z1137,Z1137⟩,⟨(R Z2021 u47 47),Z6426,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R Z7311 u16 16) u30 30),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z406,Z4481,Z406,Z406⟩,⟨Z1338,(R (R Z5468 u96 96) u112 112),Z1338,Z1338⟩,⟨(R (R u43 Z2225 43) u47 47),Z6692,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3491,Z7416,Z3491,Z3491⟩⟩,⟨⟨Z606,(R Z4753 u78 78),Z606,Z606⟩,⟨Z1516,(R Z5918 u30 30),Z1516,Z1516⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6917 u16 16),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3758,(R (R Z7643 u30 30) u92 92),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,(R Z7701 u30 30),(R u65 Z24 65)⟩,⟨(R u109 Z663 109),Z4827,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6050,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),Z6956,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u84 Z179 84),Z4076,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R Z5015 u96 96),(R (R (R u84 Z1037 84) u92 92) u116 116),(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨(R u109 Z1924 109),(R Z6272 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2785 u126 126),(R Z7177 u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z348,(R Z4215 u96 96),Z348,Z348⟩,⟨(R u23 Z1167 23),(R Z5212 u96 96),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2076,Z6506,Z2076,Z2076⟩,⟨Z3317,(R (R Z7334 u16 16) u30 30),Z3317,Z3317⟩⟩,⟨⟨Z483,Z4530,Z483,Z483⟩,⟨(R Z1382 u31 31),(R Z5627 u112 112),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u43 Z2247 43),(R (R Z6771 u16 16) u31 31),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3582,(R Z7451 u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R (R Z7739 u30 30) u92 92),(R u1 Z41 1)⟩,⟨Z755,(R Z4862 u96 96),Z755,Z755⟩,⟨Z1772,Z6114,Z1772,Z1772⟩,⟨(R u49 Z2531 49),(R Z7003 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4123 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1091 u87 87),(R Z5066 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1967,(R Z6314 u30 30),Z1967,Z1967⟩,⟨(R u120 Z2882 120),(R Z7238 u92 92),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4352 u112 112),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1278,(R Z5258 u96 96),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6577 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3380,(R (R (R Z7354 u16 16) u31 31) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4570 u96 96) u112 112),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1419,Z5687,Z1419,Z1419⟩,⟨(R u109 Z2315 109),(R Z6830 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3635,(R Z7535 u30 30),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,(R Z3979 u78 78),(R Z7784 u30 30),Z88⟩,⟨(R u49 (R u1 Z846 1) 49),Z4924,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1827 107),Z6160,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2626 u116 116),(R Z7064 u16 16),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z270,(R (R Z4150 u78 78) u96 96),Z270,Z270⟩,⟨Z1124,(R Z5120 u78 78),Z1124,Z1124⟩,⟨Z1988,Z6386,Z1988,Z1988⟩,⟨(R u62 Z2965 62),(R (R Z7297 u16 16) u92 92),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z393,(R Z4450 u112 112),Z393,Z393⟩,⟨Z1306,(R Z5433 u96 96),Z1306,Z1306⟩,⟨Z2205,(R Z6620 u31 31),Z2205,Z2205⟩,⟨Z3454,(R Z7379 u16 16),Z3454,Z3454⟩⟩,⟨⟨Z573,(R Z4675 u112 112),Z573,Z573⟩,⟨Z1499,(R (R Z5756 u96 96) u112 112),Z1499,Z1499⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6871,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3707,(R Z7598 u30 30),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z141,Z4025,Z141,Z141⟩,⟨(R u84 Z923 84),Z4983,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1864,(R Z6238 u16 16),Z1864,Z1864⟩,⟨(R u113 Z2719 113),(R (R Z7128 u30 30) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4170 u78 78) u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1141,(R (R Z5148 u78 78) u96 96),Z1141,Z1141⟩,⟨Z2043,Z6434,Z2043,Z2043⟩,⟨(R u107 Z3041 107),(R Z7316 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u65 Z437 65),Z4489,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1342,Z5587,Z1342,Z1342⟩,⟨(R u107 Z2229 107),Z6719,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3498,Z7421,Z3498,Z3498⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4758 u78 78) u96 96),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1566 u78 78) u96 96),Z5978,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6921 u16 16),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3762,(R Z7648 u92 92),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R Z7713 u116 116),(R u65 Z28 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z4838,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6068 u30 30),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),Z6971,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4081 u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),Z5030,(R (R (R u84 Z1041 84) u92 92) u116 116),(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨(R u109 Z1936 109),(R Z6280 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u63 (R u23 Z2805 23) 63),(R Z7182 u16 16),(R u63 (R u23 Z2805 23) 63),(R u63 (R u23 Z2805 23) 63)⟩⟩,⟨⟨(R Z352 u87 87),Z4228,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1209 23),(R Z5237 u96 96),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2082,(R (R Z6534 u30 30) u92 92),Z2082,Z2082⟩,⟨Z3324,(R (R Z7338 u16 16) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z495,(R Z4536 u112 112),Z495,Z495⟩,⟨Z1397,(R Z5653 u96 96),Z1397,Z1397⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6776 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3595,(R Z7457 u30 30),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R Z7756 u92 92),(R u1 Z45 1)⟩,⟨Z772,(R Z4889 u112 112),Z772,Z772⟩,⟨Z1779,Z6124,Z1779,Z1779⟩,⟨(R u113 Z2555 113),Z7019,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4138 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1096,(R Z5090 u78 78),Z1096,Z1096⟩,⟨Z1973,Z6322,Z1973,Z1973⟩,⟨(R u113 Z2921 113),(R (R Z7249 u31 31) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z380,Z4424,Z380,Z380⟩,⟨Z1284,Z5262,Z1284,Z1284⟩,⟨Z2175,(R Z6586 u30 30),Z2175,Z2175⟩,⟨Z3399,(R (R Z7358 u16 16) u92 92),Z3399,Z3399⟩⟩,⟨⟨(R u43 Z531 43),Z4596,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1466,(R Z5709 u96 96),Z1466,Z1466⟩,⟨(R u109 Z2319 109),(R Z6842 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3649,(R Z7569 u30 30),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4001,(R Z7818 u116 116),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4929,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1837,Z6178,Z1837,Z1837⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z7073 u30 30),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z276,(R Z4154 u78 78),Z276,Z276⟩,⟨Z1128,(R (R Z5128 u78 78) u96 96),Z1128,Z1128⟩,⟨Z1992,Z6406,Z1992,Z1992⟩,⟨(R u124 Z2986 124),(R Z7301 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z397,Z4471,Z397,Z397⟩,⟨Z1311,(R Z5444 u96 96),Z1311,Z1311⟩,⟨(R u43 Z2213 43),Z6642,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3460,(R (R Z7388 u16 16) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R Z588 u16 16),Z4736,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1505,(R Z5768 u96 96),Z1505,Z1505⟩,⟨(R u45 Z2336 45),Z6887,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3713,(R Z7602 u30 30),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4031 u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z936,Z4991,Z936,Z936⟩,⟨Z1878,(R Z6246 u16 16),Z1878,Z1878⟩,⟨Z2731,(R (R Z7140 u30 30) u116 116),Z2731,Z2731⟩⟩,⟨⟨Z309,Z4201,Z309,Z309⟩,⟨Z1145,(R (R (R Z5152 u78 78) u96 96) u112 112),Z1145,Z1145⟩,⟨Z2048,Z6442,Z2048,Z2048⟩,⟨(R u124 (R (R Z3102 u92 92) u116 116) 124),(R Z7321 u16 16),(R u124 (R (R Z3102 u92 92) u116 116) 124),(R u124 (R (R Z3102 u92 92) u116 116) 124)⟩⟩,⟨⟨Z455,(R Z4493 u112 112),Z455,Z455⟩,⟨Z1352,Z5592,Z1352,Z1352⟩,⟨(R u107 Z2234 107),Z6736,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3546,Z7427,Z3546,Z3546⟩⟩,⟨⟨Z618,(R (R Z4763 u78 78) u112 112),Z618,Z618⟩,⟨Z1610,(R Z5994 u30 30),Z1610,Z1610⟩,⟨(R u49 Z2495 49),(R Z6925 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3767,(R Z7654 u30 30),Z3767,Z3767⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35500 ok35500)
