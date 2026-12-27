import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s35439 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 114361557975096) (lf 57349)) (node (lf 1466531) (lf 107214598537270) (lf 1466531) (lf 1466531)) (node (lf 102816351084699) (lf 92367030173736) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368585) (lf 950356289538883622) (lf 14564368585) (lf 14564368585))) (node (node (lf 79791760605869319544422404) (lf 3277119) (lf 8707691955289546227748) (lf 79791760605869319544422404)) (node (lf 101716168319113) (lf 774698305845559312) (lf 101716168319113) (lf 101716168319113)) (node (lf 869299194305118384) (lf 94566322470956) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925351) (lf 8560136001704948105224) (lf 1925351) (lf 1925351))) (node (node (lf 711647915559436422) (lf 3359083) (lf 8560118009296671146032) (lf 711647915559436422)) (node (lf 1062952877763674276) (lf 774702707113295896) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262142083443769480) (lf 12885884992) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 140749434142732) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282224791) (lf 819744752982736926) (lf 9003074060844199149628) (lf 12282224791)) (node (lf 34638307680295) (lf 774706002426953758) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573321) (lf 954865383637680186) (lf 123709085573321) (lf 123709085573321)) (node (lf 134706416615636) (lf 9003056021156922195982) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 1335435) (lf 3375385) (lf 129755123646526) (lf 1335435)) (node (lf 56628540203047) (lf 954873085252239432) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559227) (lf 7379535391378320605224) (lf 12953559227) (lf 12953559227)) (node (lf 1810643) (lf 6051171642093026263048) (lf 1810643) (lf 1810643))) (node (node (lf 110511187435657) (lf 3211591) (lf 1153049058962374692) (lf 110511187435657)) (node (lf 32438747488267) (lf 113259361976336) (lf 32438747488267) (lf 32438747488267)) (node (lf 46734412128261) (lf 100063611633710) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 1153055654153191432) (lf 7315693605) (lf 7315693605))) (node (node (lf 44533509398537) (lf 3449251) (lf 8707800048277673082928) (lf 44533509398537)) (node (lf 34637770711055) (lf 113259898847256) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 13825441870) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 1044949469739221004) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 101715094446217) (lf 107213926809644) (lf 1153049061109858372) (lf 101715094446217)) (node (lf 105015642742935) (lf 116558836432926) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 927847084408291392) (lf 1744981) (lf 1744981)) (node (lf 13872496543863466164280) (lf 107763145932836) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 134155988795496) (lf 10000343173)) (node (lf 31338833174565) (lf 5829855753602429288464) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691405495) (lf 1008898683561574440) (lf 106115691405495) (lf 106115691405495)) (node (lf 8389369941) (lf 17180983304) (lf 8389369941) (lf 8389369941))) (node (node (lf 13624270987) (lf 3490127) (lf 9002866883166711824422) (lf 13624270987)) (node (lf 33538393350187) (lf 900799095412162576) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893181639) (lf 109959216431150) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 15570108428) (lf 7047274535) (lf 7047274535))) (node (node (lf 3422724115) (lf 878288798419763216) (lf 1153025970157371442) (lf 3422724115)) (node (lf 3288703017) (lf 8264979098121896673304) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300559) (lf 7600923349557583544374) (lf 114912858300559) (lf 114912858300559)) (node (lf 131407344877774) (lf 93468018163726) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10671579283) (lf 12215148598) (lf 1153052362329145452) (lf 10671579283)) (node (lf 66524816023577) (lf 837756400163045406) (lf 66524816023577) (lf 66524816023577)) (node (lf 729159) (lf 954873080487510088) (lf 729159) (lf 729159)) (node (lf 14020088513050675347516) (lf 17181229094) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11208302727) (lf 3195187) (lf 6936741473815424745508) (lf 11208302727)) (node (lf 57728186064937) (lf 6715326490739862650896) (lf 57728186064937) (lf 57728186064937)) (node (lf 11806208975238779568176) (lf 7379517379178834346028) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1153045214430691536) (lf 1153012773199069192) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 43432789811215) (lf 3318163) (lf 1153019372550635562) (lf 43432789811215)) (node (lf 59927477723173) (lf 7084261376612771282968) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455614661) (lf 123157516910646) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047028777) (lf 1044926379994693644) (lf 7047028777) (lf 7047028777))) (node (node (lf 117108257235077) (lf 107212048400400) (lf 9003056044246666379320) (lf 117108257235077)) (node (lf 105564995911824) (lf 83571205832728) (lf 105564995911824) (lf 105564995911824)) (node (lf 53331750412361) (lf 100063880609846) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679219) (lf 8781388847497343172622) (lf 7852679219) (lf 7852679219))) (node (node (lf 10551960982613777367054) (lf 14228414548) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 34638710399027) (lf 1008893184392658974) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023623) (lf 950356287525617672) (lf 2023623) (lf 2023623)) (node (lf 17248821441) (lf 104465416306736) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 155659) (lf 3293453) (lf 134152767569976) (lf 155659)) (node (lf 88255274378863047984037892) (lf 107214866939962) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9224227824150619963546) (lf 105564391079976) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564270233) (lf 1062957271447396420) (lf 14564270233) (lf 14564270233))) (node (node (lf 92918464454791) (lf 3440961) (lf 8707709969688055742500) (lf 92918464454791)) (node (lf 128105521225897) (lf 819734300642885648) (lf 128105521225897) (lf 128105521225897)) (node (lf 1153027620231119024) (lf 13422362670) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990891) (lf 8560172030501967134728) (lf 1990891) (lf 1990891))) (node (node (lf 927828394321764486) (lf 3375473) (lf 8560136023695180660784) (lf 927828394321764486)) (node (lf 61026184060971) (lf 864774695634190360) (lf 61026184060971) (lf 61026184060971)) (node (lf 7181279307) (lf 116561655005256) (lf 7181279307) (lf 7181279307)) (node (lf 16846282987) (lf 882808885621522444) (lf 16846282987) (lf 16846282987))) (node (node (lf 13745439023113) (lf 954870333990141982) (lf 8707908142365311565886) (lf 13745439023113)) (node (lf 93696104703966975552176150) (lf 837756396002197534) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159329751240) (lf 102262903865402) (lf 123159329751240) (lf 123159329751240)) (node (lf 8121147507) (lf 1153055654555844622) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 7158066364012550996100) (lf 3490073) (lf 114362363281476) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 113262784528460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564735) (lf 7379562412976084877352) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 93467615510536) (lf 1728715) (lf 1728715))) (node (node (lf 7379382255801213173892) (lf 3424585) (lf 1153055656032239652) (lf 7379382255801213173892)) (node (lf 90068884478223274941366282) (lf 9664692240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125908377215173) (lf 954865381221548078) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 846754799297871884) (lf 15906709733) (lf 15906709733))) (node (node (lf 97316511015049) (lf 3187075) (lf 8707908134668730171440) (lf 97316511015049)) (node (lf 91277957943850287122169870) (lf 10201563160) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947140) (lf 15033368672) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307833233580) (lf 140751447654412) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 972878684850667668) (lf 107213927055404) (lf 1153055658179723332) (lf 972878684850667668)) (node (lf 9076626847213796245654) (lf 6863008537417445982238) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632900) (lf 954868682440998976) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056315) (lf 130852890460196) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 17181802604) (lf 13221666949)) (node (lf 26940786663433) (lf 6715299469142098378768) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575607) (lf 94566053429292) (lf 12953575607) (lf 12953575607)) (node (lf 1810645) (lf 6936714436824497684488) (lf 1810645) (lf 1810645))) (node (node (lf 42334217674763) (lf 3424597) (lf 8560226090190170095654) (lf 42334217674763)) (node (lf 24741897609229) (lf 900799098633388048) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486430125394151096454) (lf 113258019799086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 2097164) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013723795) (lf 107212047761424) (lf 8560136028093227171896) (lf 12013723795)) (node (lf 35737416572945) (lf 7600923333064909127704) (lf 35737416572945) (lf 35737416572945)) (node (lf 131405532717255) (lf 900819989085880374) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449944145) (lf 103363622961166) (lf 7449944145) (lf 7449944145))) (node (node (lf 12550627467) (lf 13087752250) (lf 12550627467) (lf 12550627467)) (node (lf 11511308765289750265880) (lf 7600923336363444011038) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 974931) (lf 1008922871206674508) (lf 974931) (lf 974931)) (node (lf 17249034487) (lf 103365502009386) (lf 17249034487) (lf 17249034487)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 1153014974101405732) (lf 13355835527)) (node (lf 101716168335525) (lf 711647914015047696) (lf 101716168335525) (lf 101716168335525)) (node (lf 1441187619047669808) (lf 8264979109117012951084) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 140752589619408) (lf 8560081958509419560968) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 43432789794823) (lf 3473761) (lf 8560136020396645777450) (lf 43432789794823)) (node (lf 103915728511147) (lf 711652312061558808) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311039013061) (lf 109963645616186) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108541542600) (lf 828755793682972684) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2080579607) (lf 13087473688) (lf 9003083065844430651448) (lf 2080579607)) (node (lf 11289920813158002606098) (lf 954846691940007960) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53331750412305) (lf 7822284280641524072506) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 8707655914397899292686) (lf 16577880243) (lf 16577880243))) (node (node (lf 87421510402190) (lf 15033172035) (lf 87421510402190) (lf 87421510402190)) (node (lf 67624059232307) (lf 8265096195010743402526) (lf 67624059232307) (lf 67624059232307)) (node (lf 1777753) (lf 11811840048) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 129754184122416) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204357) (lf 3375377) (lf 127555966140476) (lf 1204357)) (node (lf 125905692598437) (lf 954870336271843392) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222026797) (lf 116559507521576) (lf 35738222026797) (lf 35738222026797)) (node (lf 761883) (lf 639585914816921608) (lf 761883) (lf 761883))) (node (node (lf 110512261111943) (lf 3547567) (lf 1153025969217847332) (lf 110512261111943)) (node (lf 8560118009301034123428) (lf 1008885487811018768) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 581699) (lf 15033172014) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1153035862943596552) (lf 1990819) (lf 1990819))) (node (node (lf 26939175854093) (lf 3482023) (lf 8707718983484380266544) (lf 26939175854093)) (node (lf 34637904994319) (lf 1008889885857529880) (lf 34637904994319) (lf 34637904994319)) (node (lf 15772278987) (lf 13825065036) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 1071960072789655564) (lf 15772246187) (lf 15772246187))) (node (node (lf 10330573011789929414664) (lf 107212987924510) (lf 8781713133058793504830) (lf 10330573011789929414664)) (node (lf 101717107957911) (lf 86869472034846) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159329702032) (lf 900825486644019264) (lf 123159329702032) (lf 123159329702032)) (node (lf 2023667) (lf 7674638249566820237332) (lf 2023667) (lf 2023667)))) (node (node (node (lf 2483101701) (lf 3440927) (lf 17181474884) (lf 2483101701)) (node (lf 127005875298439) (lf 13087244364) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738356211759) (lf 900812289551695912) (lf 35738356211759) (lf 35738356211759)) (node (lf 1663131) (lf 103363220307976) (lf 1663131) (lf 1663131))) (node (node (lf 7379454317793767399556) (lf 3391821) (lf 9002803832771928522790) (lf 7379454317793767399556)) (node (lf 129205167038635) (lf 819734305072136208) (lf 129205167038635) (lf 129205167038635)) (node (lf 954873085387358340) (lf 105558217064494) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443613413) (lf 11140382732) (lf 16443613413) (lf 16443613413))) (node (node (lf 96766755192968) (lf 3416479) (lf 9003074054247129382960) (lf 96766755192968)) (node (lf 26941189365777) (lf 7822239225953552613400) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827939109294114897932) (lf 7379535399074901999670) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 1099008059235991564) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 548910) (lf 9003074071839315427408) (lf 1269787)) (node (lf 35737953558569) (lf 7822239229252087496734) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704738771093) (lf 927851479636213832) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056427) (lf 96768163708966) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1006706695) (lf 3195179) (lf 6789149506826970382372) (lf 1006706695)) (node (lf 57727112241161) (lf 684626313297985552) (lf 57727112241161) (lf 57727112241161)) (node (lf 12819325087) (lf 105564659515436) (lf 12819325087) (lf 12819325087)) (node (lf 1843297) (lf 8707601867903835865096) (lf 1843297) (lf 1843297))) (node (node (lf 9887797105876965343236) (lf 3359063) (lf 6567833617236861780010) (lf 9887797105876965343236)) (node (lf 59926403964941) (lf 79173159321616) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874309) (lf 123153356161070) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 846766893925957644) (lf 16040911015) (lf 16040911015))) (node (node (lf 46730922074131) (lf 13087408144) (lf 8707746009480191049784) (lf 46730922074131)) (node (lf 91880723694654925561987088) (lf 900803493458673688) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1071971074416656526) (lf 100063880249398) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7315726385) (lf 129751902421006) (lf 7315726385) (lf 7315726385))) (node (node (lf 120958896783508) (lf 13423108168) (lf 120958896783508) (lf 120958896783508)) (node (lf 106115288604825) (lf 864777998195752990) (lf 106115288604825) (lf 106115288604825)) (node (lf 974871) (lf 8322482252) (lf 974871) (lf 974871)) (node (lf 17249001663) (lf 127554758180906) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 1122313) (lf 3211577) (lf 7010555471708161441828) (lf 1122313)) (node (lf 97318121824393) (lf 6862945479326081286160) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197744829) (lf 7600959372857044434988) (lf 141300197744829) (lf 141300197744829)) (node (lf 942183) (lf 6936804508817045258248) (lf 942183) (lf 942183))) (node (node (lf 81605370723245044590043142) (lf 3162467) (lf 1153029268155433002) (lf 81605370723245044590043142)) (node (lf 103915728511141) (lf 94568200896536) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595131529) (lf 123157785346106) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541313192) (lf 1062942977795899404) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 3691241495) (lf 107212584878104) (lf 8707746011679214305340) (lf 3691241495)) (node (lf 1089973376620322978) (lf 92369580261406) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 44535388905489) (lf 900822188109135930) (lf 44535388905489) (lf 44535388905489)) (node (lf 66528306159701) (lf 7231970431693979353102) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 855771350710796430) (lf 1015843) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 94905178124558541550600218) (lf 1008893186271871006) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385241) (lf 12751364158) (lf 5973385241) (lf 5973385241)) (node (lf 3293443) (lf 103366038880306) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3522833) (lf 17181409340) (lf 1204359)) (node (lf 1026913085091496068) (lf 107215269593152) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1423172670715281452) (lf 8264961092519480180776) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1007691) (lf 882780298318807048) (lf 1007691) (lf 1007691))) (node (node (lf 92919001325701) (lf 3260741) (lf 8560226089090658467876) (lf 92919001325701)) (node (lf 8560118009301034107016) (lf 102264245534736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1663171) (lf 864791188308672558) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1153049057083326472) (lf 7852597349) (lf 7852597349))) (node (node (lf 44533509398543) (lf 3252619) (lf 8560172052492199690288) (lf 44533509398543)) (node (lf 61026049810471) (lf 102264782405656) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388921869) (lf 1015884) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501029) (lf 140750239547404) (lf 8389501029) (lf 8389501029))) (node (node (lf 10330573028832560971784) (lf 13087604776) (lf 8560226106682844512324) (lf 10330573028832560971784)) (node (lf 135802505339063) (lf 105563719991326) (lf 135802505339063) (lf 135802505339063)) (node (lf 1745107) (lf 1008911876090331200) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 96768029491236) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 134154378182736) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 123158389522528) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638576148511) (lf 1008898681950797864) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321749) (lf 127552476479496) (lf 6510321749) (lf 6510321749))) (node (node (lf 2885804043) (lf 3359055) (lf 8560118003799113007142) (lf 2885804043)) (node (lf 8633913990596238000266) (lf 837748703850086416) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302198343) (lf 105561169854510) (lf 5302198343) (lf 5302198343)) (node (lf 16443547813) (lf 12616957964) (lf 16443547813) (lf 16443547813))) (node (node (lf 936845489248256136) (lf 3539325) (lf 6936804531906789441586) (lf 936845489248256136)) (node (lf 3288719401) (lf 7379535382582227583000) (lf 3288719401) (lf 3288719401)) (node (lf 100948774286038799349235726) (lf 837769594302578742) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449927727) (lf 81373390077966) (lf 7449927727) (lf 7449927727))) (node (node (lf 1302683) (lf 116561319460910) (lf 9003074085033454960744) (lf 1302683)) (node (lf 66524279136297) (lf 7084387480700872769566) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003002018649834406036) (lf 109959484899400) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727732084797) (lf 127554489745446) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 4764852231) (lf 3359023) (lf 1153012775078117412) (lf 4764852231)) (node (lf 31338833158153) (lf 684626316519211024) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738356260921) (lf 123156845821996) (lf 35738356260921) (lf 35738356260921)) (node (lf 1585320401457348688) (lf 6789149491433807593480) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1171471) (lf 3359067) (lf 8560081977201117233194) (lf 1171471)) (node (lf 33538393350157) (lf 79173159682064) (lf 33538393350157) (lf 33538393350157)) (node (lf 99135754527527676485877828) (lf 109963377180726) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8121032807) (lf 1062939679260966924) (lf 8121032807) (lf 8121032807))) (node (node (lf 10268876947) (lf 107212048007184) (lf 8707800052675719594040) (lf 10268876947)) (node (lf 106114751733905) (lf 900803496411463704) (lf 106114751733905) (lf 106114751733905)) (node (lf 44535523156041) (lf 8265096208204882935862) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657385143260282928) (lf 6125057700878335901710) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1302559) (lf 1597516) (lf 1302559) (lf 1302559)) (node (lf 101717040758936) (lf 900806794946347038) (lf 101717040758936) (lf 101717040758936)) (node (lf 2023641) (lf 113258020143182) (lf 2023641) (lf 2023641)) (node (lf 140754267586750) (lf 17181261866) (lf 140754267586750) (lf 140754267586750)))) (node (node (node (lf 40134926016521) (lf 3178813) (lf 8707664933691781955620) (lf 40134926016521)) (node (lf 128104447402121) (lf 756683910557270032) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115557171377) (lf 94566053675052) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925349) (lf 8707691939896383438856) (lf 1925349) (lf 1925349))) (node (node (lf 113809185431687) (lf 3211625) (lf 1153055656434892842) (lf 113809185431687)) (node (lf 846773498580123812) (lf 7600833261072361553944) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8560262142083443769540) (lf 12885524544) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742795) (lf 1062946276330831884) (lf 7315742795) (lf 7315742795))) (node (node (lf 12282175639) (lf 107212585271320) (lf 8707908141265799938108) (lf 12282175639)) (node (lf 1499191) (lf 756691606870229022) (lf 1499191) (lf 1499191)) (node (lf 6510223433) (lf 102262903504954) (lf 6510223433) (lf 6510223433)) (node (lf 13724918087124272316500) (lf 1153029266276384782) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 417827) (lf 878304194132918326) (lf 417827) (lf 417827)) (node (lf 138001394393259) (lf 11274666024) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901705) (lf 16376291444) (lf 8120901705) (lf 8120901705)) (node (lf 3178761) (lf 17181327410) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90117) (lf 3178765) (lf 127555697705016) (lf 90117)) (node (lf 1351717) (lf 900827140340645946) (lf 1351717) (lf 1351717)) (node (lf 7010609527555859234970) (lf 92367298609192) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14564368537) (lf 950357389721616432) (lf 14564368537) (lf 14564368537))) (node (node (lf 79791760605869320014209030) (lf 3350935) (lf 9002839860469435924516) (lf 79791760605869320014209030)) (node (lf 128105521160357) (lf 774698308798349328) (lf 128105521160357) (lf 128105521160357)) (node (lf 9445602264933595545776) (lf 12214255662) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990887) (lf 1153024867827154952) (lf 1990887) (lf 1990887))) (node (node (lf 7600770206283894702214) (lf 3244397) (lf 8707691961886615994416) (lf 7600770206283894702214)) (node (lf 1062952877965025444) (lf 10200924184) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8560262142083443753096) (lf 12885917760) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 1044936275599491084) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282159239) (lf 878301993499017246) (lf 1153051259596275772) (lf 12282159239)) (node (lf 93694038668630720082395158) (lf 774706005648179230) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912858284177) (lf 954865383906115642) (lf 114912858284177) (lf 114912858284177)) (node (lf 134706416615636) (lf 1153049057485979662) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 1597579) (lf 3408153) (lf 130854635290686) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 1008916280780783688) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12685107373) (lf 7822257249148155150376) (lf 12685107373) (lf 12685107373)) (node (lf 1810635) (lf 6493893499862860808200) (lf 1810635) (lf 1810635))) (node (node (lf 110512261177481) (lf 3293511) (lf 8781713118765142343716) (lf 110512261177481)) (node (lf 58827831894059) (lf 116557896908816) (lf 58827831894059) (lf 58827831894059)) (node (lf 97926681079912863791333380) (lf 100063880069166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 9529573388) (lf 7852564549) (lf 7852564549))) (node (node (lf 10035389090457605750796) (lf 3473785) (lf 8781587024572645507120) (lf 10035389090457605750796)) (node (lf 61027123585063) (lf 116558433779736) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928820162573) (lf 123159530176596) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824868412175078228012) (lf 1062963868517138444) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 119309428007061) (lf 11544059948) (lf 8781713136357328388164) (lf 119309428007061)) (node (lf 7010591510958326464662) (lf 123155906297886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327403610133) (lf 927847084676726848) (lf 64327403610133) (lf 64327403610133)) (node (lf 13872496543863466033208) (lf 114360215797796) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 11074084997) (lf 3326245) (lf 17181769832) (lf 11074084997)) (node (lf 22542605918217) (lf 6346364587667236257808) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691405471) (lf 1008898683830009896) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389369933) (lf 6125057697579801018376) (lf 8389369933) (lf 8389369933))) (node (node (lf 11476885643) (lf 3539279) (lf 1153025969352065062) (lf 11476885643)) (node (lf 26941055131661) (lf 7600959357463881646096) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503794375) (lf 109959484866606) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 15838576652) (lf 7449927719) (lf 7449927719))) (node (node (lf 10134659219) (lf 756683904920084496) (lf 8560226096787239862322) (lf 10134659219)) (node (lf 35737416605713) (lf 837753101896597528) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405666967751) (lf 864791192066850870) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449976937) (lf 96766553096206) (lf 7449976937) (lf 7449976937))) (node (node (lf 10671579275) (lf 12214362166) (lf 1153055660864077932) (lf 10671579275)) (node (lf 66524279021593) (lf 837756400431480862) (lf 66524279021593) (lf 66524279021593)) (node (lf 974937) (lf 109959485259848) (lf 974937) (lf 974937)) (node (lf 14020088513050675216444) (lf 96768432144426) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13355786375) (lf 3227955) (lf 7010528450110397169700) (lf 13355786375)) (node (lf 57727649128457) (lf 7084261372214724771856) (lf 57727649128457) (lf 57727649128457)) (node (lf 11806208975238779568176) (lf 819749698234925100) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709823844560) (lf 6789194527430081380360) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 43433863553039) (lf 3375457) (lf 7010591503803715354666) (lf 43433863553039)) (node (lf 59926403915789) (lf 7379409281792660979736) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 12214796342) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 1062940778772611084) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14295408773) (lf 878288798956634136) (lf 1153049060304551992) (lf 14295408773)) (node (lf 864788446778294416) (lf 7822347312344609701912) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5436465225) (lf 7379562422871689527354) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 1153011674090078222) (lf 16577896691) (lf 16577896691))) (node (node (lf 86441664369572064459407374) (lf 14227767363) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638710399019) (lf 86869740716062) (lf 34638710399019) (lf 34638710399019)) (node (lf 1630359) (lf 140751649439752) (lf 1630359) (lf 1630359)) (node (lf 17248813248) (lf 107763951239216) (lf 17248813248) (lf 17248813248))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162383) (lf 17181376568) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 107214866972730) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9224218816401005428890) (lf 109962437656616) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1008925627771322520) (lf 140753058463827) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 110510650499207) (lf 3473729) (lf 1153024869706203172) (lf 110510650499207)) (node (lf 128104984289417) (lf 864770297587679248) (lf 128104984289417) (lf 128104984289417)) (node (lf 1153027620096901296) (lf 622638) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925315) (lf 8707745983091911983112) (lf 1925315) (lf 1925315))) (node (node (lf 927828394254614662) (lf 3408241) (lf 8707709976285125509168) (lf 927828394254614662)) (node (lf 34637904994343) (lf 900803493190025240) (lf 34637904994343) (lf 34637904994343)) (node (lf 5167996939) (lf 123158724870216) (lf 5167996939) (lf 5167996939)) (node (lf 16040943819) (lf 936852081955274764) (lf 16040943819) (lf 16040943819))) (node (node (lf 31337759301641) (lf 1008913529518686238) (lf 8781695118660283990078) (lf 31337759301641)) (node (lf 93696104730989123407757334) (lf 864777994169073694) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 114912791167120) (lf 900825483691229248) (lf 114912791167120) (lf 114912791167120)) (node (lf 8121147447) (lf 93468420816916) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1089541) (lf 3522841) (lf 127556503011396) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 116561319460940) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356244535) (lf 7600923341861002149928) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056403) (lf 96766150443016) (lf 2056403) (lf 2056403))) (node (node (lf 7379454313395251101828) (lf 3457353) (lf 6789194543922755797030) (lf 7379454313395251101828)) (node (lf 90068884532266470469812234) (lf 6863008529720864587792) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 117111478853765) (lf 1008908577555300398) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 936826793187459084) (lf 16443580645) (lf 16443580645))) (node (node (lf 114908697059465) (lf 3219847) (lf 9003056039848619868208) (lf 114908697059465)) (node (lf 91277957943850287122137102) (lf 6863008534118911098904) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344237589254090412032012) (lf 15033401440) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906717868) (lf 1062977062656868364) (lf 15906717868) (lf 15906717868))) (node (node (lf 7969822186296669536392) (lf 107213927448620) (lf 8707908152260916215888) (lf 7969822186296669536392)) (node (lf 9076653869361651826838) (lf 7084369466302363254814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762089264516544363790356) (lf 1008911877701107776) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389615723) (lf 134151425392676) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 13221798021) (lf 3260711) (lf 17181818990) (lf 13221798021)) (node (lf 57727649128487) (lf 6862873421732043227152) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953575583) (lf 94566321864748) (lf 12953575583) (lf 12953575583)) (node (lf 794719) (lf 7010501413119470108680) (lf 794719) (lf 794719))) (node (node (lf 42332338626565) (lf 3473749) (lf 1153049059096592422) (lf 42332338626565)) (node (lf 59926403964965) (lf 927820693310636048) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 1008922871206674478) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 747687700647411724) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013756563) (lf 9663963152) (lf 9002866893062316474424) (lf 12013756563)) (node (lf 4362477609) (lf 7822284261949826400280) (lf 4362477609) (lf 4362477609)) (node (lf 131405532717199) (lf 900819989354315830) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449944113) (lf 104463134605326) (lf 7449944113) (lf 7449944113))) (node (node (lf 12684845205) (lf 12886237248) (lf 12684845205) (lf 12684845205)) (node (lf 106115288719529) (lf 7822284265248361283614) (lf 106115288719529) (lf 106115288719529)) (node (lf 679959) (lf 116556286296140) (lf 679959) (lf 679959)) (node (lf 17249034479) (lf 104465013653546) (lf 17249034479) (lf 17249034479)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 6567833613938326896676) (lf 11208417415)) (node (lf 92919941079177) (lf 711647914283483152) (lf 92919941079177) (lf 92919941079177)) (node (lf 1441187618913452080) (lf 837764096744439852) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 843877) (lf 9002803816279254106120) (lf 843877) (lf 843877))) (node (node (lf 43433863667727) (lf 3490145) (lf 8707709972986590625834) (lf 43433863667727)) (node (lf 130304007577771) (lf 711652312329994264) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035269) (lf 12482871354) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108541542568) (lf 846770192460890124) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3691192343) (lf 878301993096364056) (lf 1153052358839484472) (lf 3691192343)) (node (lf 11289920815357025861650) (lf 1008889887468552216) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5436465169) (lf 8265006138411358617658) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 6936777490517815869454) (lf 16846315699) (lf 16846315699))) (node (node (lf 104464276209814) (lf 15033983072) (lf 104464276209814) (lf 104464276209814)) (node (lf 33539064422427) (lf 954849990474891294) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510288981) (lf 14161412144) (lf 6510288981) (lf 6510288981)) (node (lf 3252619) (lf 130853695766576) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3408145) (lf 129754989428796) (lf 1335429)) (node (lf 774711505958748292) (lf 1008913531800387648) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 68723839311931) (lf 123156577386536) (lf 68723839311931) (lf 68723839311931)) (node (lf 778315) (lf 9126903816) (lf 778315) (lf 778315))) (node (node (lf 84122371432581) (lf 3178821) (lf 7674728330355460833316) (lf 84122371432581)) (node (lf 8560081976655523119240) (lf 79172890640400) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 614467) (lf 983086) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 8707908112678497615880) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361898509) (lf 3506545) (lf 8781505959779352690736) (lf 44531361898509)) (node (lf 61026184060943) (lf 83570937151512) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893197963) (lf 14227767372) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023324234301610) (lf 140750105313292) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10330573028832560988180) (lf 11274616867) (lf 1153051259730493502) (lf 10330573028832560988180)) (node (lf 135802102669491) (lf 86869740470302) (lf 135802102669491) (lf 135802102669491)) (node (lf 696403) (lf 900825486912454720) (lf 696403) (lf 696403)) (node (lf 16577880247) (lf 1153018271562596372) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630585349) (lf 3473695) (lf 127557308317776) (lf 4630585349)) (node (lf 819747502366670982) (lf 1008922877850550356) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 35738356211743) (lf 7822320299542938452008) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056347) (lf 104462731952136) (lf 2056347) (lf 2056347))) (node (node (lf 1138699) (lf 3440973) (lf 1153018272770555942) (lf 1138699)) (node (lf 837764100167843978) (lf 819734305340571664) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1026930679425286276) (lf 927847081589604398) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 11408850956) (lf 15906676933) (lf 15906676933))) (node (node (lf 114358941237384) (lf 3441021) (lf 1153051258790969392) (lf 114358941237384)) (node (lf 3288719405) (lf 8264961083723387158552) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 837769591349788726) (lf 1695823) (lf 1695823)) (node (lf 7449960527) (lf 140753326931980) (lf 7449960527) (lf 7449960527))) (node (node (lf 2080595987) (lf 1597486) (lf 1153051260938453072) (lf 2080595987)) (node (lf 35737953558553) (lf 8264961087021922041886) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470204565) (lf 954873077803089992) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056379) (lf 101166210285606) (lf 2056379) (lf 2056379)))) (node (node (node (lf 2617319431) (lf 3244331) (lf 6936723459416915230756) (lf 2617319431)) (node (lf 31339370061861) (lf 7822104113566684741648) (lf 31339370061861) (lf 31339370061861)) (node (lf 12819292319) (lf 109962706092076) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 8781388844198808289288) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9887797121270329483274) (lf 3408215) (lf 6789194546121779052586) (lf 9887797121270329483274)) (node (lf 33538393350181) (lf 8265069165716397735952) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120437257) (lf 8322482222) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 855774093314916364) (lf 16577781927) (lf 16577781927))) (node (node (lf 46730922074117) (lf 878301992559493136) (lf 9002893914660080746552) (lf 46730922074117)) (node (lf 106114751766697) (lf 7600959361861928157208) (lf 106114751766697) (lf 106114751766697)) (node (lf 1071971074416623758) (lf 7822347328837284118582) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7315529777) (lf 130851414065166) (lf 7315529777) (lf 7315529777))) (node (node (lf 14765490330) (lf 13422362691) (lf 14765490330) (lf 14765490330)) (node (lf 864792845495894168) (lf 900806791993557022) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 103367511432038938879508502) (lf 954876378753957966) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17248936127) (lf 129753781469226) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 13745036271621) (lf 3277113) (lf 8560081973902582349860) (lf 13745036271621)) (node (lf 128104984289447) (lf 7379454313390888255504) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691389105) (lf 900814491527741484) (lf 106115691389105) (lf 106115691389105)) (node (lf 942115) (lf 7231952413996934955016) (lf 942115) (lf 942115))) (node (node (lf 87420906365067) (lf 3228003) (lf 8707800044979138199594) (lf 87420906365067)) (node (lf 130304007577765) (lf 6715389545532692463640) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668971721) (lf 12483231802) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108407095464) (lf 140748897206284) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10268893331) (lf 954870333587488792) (lf 1153029269363392572) (lf 10268893331)) (node (lf 1089971177395601554) (lf 756691603917439006) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510223437) (lf 954865381221695546) (lf 6510223437) (lf 6510223437)) (node (lf 68727597867109) (lf 9002857862773317533710) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 303139) (lf 1335420) (lf 303139) (lf 303139)) (node (lf 94905178124557991190806554) (lf 86869741076510) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288969) (lf 12751462462) (lf 6510288969) (lf 6510288969)) (node (lf 3326211) (lf 104465550524466) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335431) (lf 3178773) (lf 107764890763326) (lf 1335431)) (node (lf 1026915284114751620) (lf 107215269625920) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11658900736126696767532) (lf 819747499211669544) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 614427) (lf 1062924286097981448) (lf 614427) (lf 614427))) (node (node (lf 110511187370117) (lf 3293509) (lf 8707800041680603316260) (lf 110511187370117)) (node (lf 1400875) (lf 105562780467216) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 900819985864507438) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 8781713103371979554824) (lf 7047258181) (lf 7047258181))) (node (node (lf 26939175837705) (lf 3375481) (lf 8707746005082144538672) (lf 26939175837705)) (node (lf 34637770743823) (lf 105563317338136) (lf 34637770743823) (lf 34637770743823)) (node (lf 59928551710789) (lf 116562057658446) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389501005) (lf 1062957271447273484) (lf 8389501005) (lf 8389501005))) (node (node (lf 84122774184073) (lf 900827139132686376) (lf 1153035866970128452) (lf 84122774184073)) (node (lf 101717107859607) (lf 109961766567966) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728707) (lf 105561169952832) (lf 1728707) (lf 1728707)) (node (lf 66528306077785) (lf 101166076067876) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 17181573200) (lf 2483200005)) (node (lf 1035927981061849222) (lf 123158389555296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 34638576082975) (lf 92367298854952) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321741) (lf 129751499767816) (lf 6510321741) (lf 6510321741))) (node (node (lf 5033517067) (lf 3408207) (lf 8707691956389057855526) (lf 5033517067)) (node (lf 1053944578863022218) (lf 864770298393133072) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6912860231) (lf 105561438289966) (lf 6912860231) (lf 6912860231)) (node (lf 15369543845) (lf 12751192076) (lf 15369543845) (lf 15369543845))) (node (node (lf 114361021636744) (lf 3383707) (lf 7010591508201761865778) (lf 114361021636744)) (node (lf 35737416622097) (lf 837753098675372056) (lf 35737416622097) (lf 35737416622097)) (node (lf 100949364644900102929465358) (lf 837769594571014198) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 6936642382528994508814) (lf 7449731119) (lf 7449731119))) (node (node (lf 1269907) (lf 10939760686) (lf 1153051262549065832) (lf 1269907)) (node (lf 66524279136281) (lf 837756397210255390) (lf 66524279136281) (lf 66524279136281)) (node (lf 9002984002601856041108) (lf 8265069196502723313736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329366077) (lf 129753513033766) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4765048839) (lf 3457327) (lf 6494019616045590200356) (lf 4765048839)) (node (lf 57728185999397) (lf 6198817656675055681552) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356260913) (lf 11543707692) (lf 35738356260913) (lf 35738356260913)) (node (lf 1585320401457315920) (lf 6936723444023752441864) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 17043571204107) (lf 3391835) (lf 8707655929791062081578) (lf 17043571204107)) (node (lf 59927477755949) (lf 6346391613663047041048) (lf 59927477755949) (lf 59927477755949)) (node (lf 99135164195684672269221896) (lf 12214435894) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8121032805) (lf 1071946878649925644) (lf 8121032805) (lf 8121032805))) (node (node (lf 14295408787) (lf 1008913528579162128) (lf 1153035866164822072) (lf 14295408787)) (node (lf 105564995944616) (lf 900803496679899160) (lf 105564995944616) (lf 105564995944616)) (node (lf 53331750412365) (lf 954863184614424630) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657385142991847472) (lf 7010501416418004992014) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10551960965571011592206) (lf 13825761358) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864792845495894168) (lf 900806795214782494) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777815) (lf 1008922872817385556) (lf 1777815) (lf 1777815)) (node (lf 140754267521214) (lf 97868346441776) (lf 140754267521214) (lf 140754267521214)))) (node (node (node (lf 40134926082057) (lf 3244349) (lf 6936804524210208047140) (lf 40134926082057)) (node (lf 101716705222821) (lf 774698303832293392) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197728441) (lf 927836089292013612) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990885) (lf 9002839845076273135624) (lf 1990885) (lf 1990885))) (node (node (lf 113810124972175) (lf 3228009) (lf 7674647272159237783600) (lf 113810124972175)) (node (lf 8707709976289488486564) (lf 7822194189957278826520) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7969930299079227113608) (lf 113262583201856) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742763) (lf 1071953475719790604) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671546515) (lf 107212987285534) (lf 9003056046445689634876) (lf 10671546515)) (node (lf 34638441930803) (lf 756691607138664478) (lf 34638441930803) (lf 34638441930803)) (node (lf 53331750363153) (lf 927843785873408058) (lf 53331750363153) (lf 53331750363153)) (node (lf 134706416615636) (lf 8560226076996030562318) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1351843) (lf 107214598144054) (lf 1351843) (lf 1351843)) (node (lf 105015911276715) (lf 819747494782418984) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973286937) (lf 2097235) (lf 5973286937) (lf 5973286937)) (node (lf 3211529) (lf 103366441533496) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90119) (lf 3195149) (lf 129754720993336) (lf 90119)) (node (lf 10773096719422698307588) (lf 107214866579514) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 9224227824150620029098) (lf 100066832859176) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272265) (lf 950360688256548912) (lf 15101272265) (lf 15101272265))) (node (node (lf 79791760605869320014209028) (lf 3375425) (lf 1153022670682914852) (lf 79791760605869320014209028)) (node (lf 128104447385737) (lf 774698309066784784) (lf 128104447385737) (lf 128104447385737)) (node (lf 1153027620231151800) (lf 12482723886) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 8560145008904202862600) (lf 1892547) (lf 1892547))) (node (node (lf 927820697673220230) (lf 3309933) (lf 9002839867066505691184) (lf 927820697673220230)) (node (lf 26941189349415) (lf 819738698689396760) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663051) (lf 13422395464) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 140749836845068) (lf 15906726091) (lf 15906726091))) (node (node (lf 6715326495144419672198) (lf 900827138461597726) (lf 1153052359107919932) (lf 6715326495144419672198)) (node (lf 93696104730989123407855654) (lf 10603577374) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085573265) (lf 1008908579166224442) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443539668) (lf 8781713106670514438158) (lf 16443539668) (lf 16443539668)))) (node (node (node (lf 1335443) (lf 3424537) (lf 134153170223166) (lf 1335443)) (node (lf 88859811120685952419553314) (lf 109964249989192) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953559213) (lf 8264979106917989695528) (lf 12953559213) (lf 12953559213)) (node (lf 2056413) (lf 90169080578056) (lf 2056413) (lf 2056413))) (node (node (lf 110512261243017) (lf 3342663) (lf 1153051257985663012) (lf 110512261243017)) (node (lf 90067113590792198824411146) (lf 123154966773776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 97926681115941660810297348) (lf 864793387331960878) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 738668406630367244) (lf 7852564517) (lf 7852564517))) (node (node (lf 10035389090457605750792) (lf 3506553) (lf 9002947953457562779696) (lf 10035389090457605750792)) (node (lf 61026049777679) (lf 123155503644696) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132458639373) (lf 14228062292) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906717924) (lf 1071971067906097164) (lf 15906717924) (lf 15906717924))) (node (node (lf 828746454143238280) (lf 13087637548) (lf 1153051260133146692) (lf 828746454143238280)) (node (lf 9076653869361651925158) (lf 10604183582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327672045589) (lf 8265096213702441074752) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872496543862660726840) (lf 127554355527716) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 13221568645) (lf 3162407) (lf 130857722298476) (lf 13221568645)) (node (lf 57727112241189) (lf 684626311284719632) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575611) (lf 92367299215400) (lf 12953575611) (lf 12953575611)) (node (lf 15101305045) (lf 6493992579054663139336) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624500363) (lf 3375445) (lf 8707745999584586399782) (lf 13624500363)) (node (lf 59926672416811) (lf 8265042144118633463824) (lf 59926672416811) (lf 59926672416811)) (node (lf 13490512007) (lf 123151745384494) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 15972810764) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403094675) (lf 756683906732064784) (lf 1153055656971763762) (lf 10403094675)) (node (lf 4362477613) (lf 7379562404179991855128) (lf 4362477613) (lf 4362477613)) (node (lf 114912858267791) (lf 864791192335286326) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449976913) (lf 97866064740366) (lf 7449976913) (lf 7449976913))) (node (node (lf 12550660251) (lf 13087719478) (lf 1153055660998295662) (lf 12550660251)) (node (lf 11511056563710617518104) (lf 7379562407478526738462) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 729111) (lf 1008919572671742028) (lf 729111) (lf 729111)) (node (lf 14020088513050138345532) (lf 97867943788586) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10134610055) (lf 3277107) (lf 8560054952304818077732) (lf 10134610055)) (node (lf 57728185999369) (lf 7379409277394614468624) (lf 57728185999369) (lf 57728185999369)) (node (lf 1441187619047702584) (lf 819749698503360556) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589652184) (lf 7231916385199915925512) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 43432789794827) (lf 3408225) (lf 8560118005998136262698) (lf 43432789794827)) (node (lf 59927477723149) (lf 711652309108768792) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107132035271) (lf 12214829110) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751456828358694338600) (lf 140748628738060) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 954846693886673028) (lf 107212584632344) (lf 8781713129760258621496) (lf 954846693886673028)) (node (lf 1466419) (lf 927825094444171288) (lf 1466419) (lf 1466419)) (node (lf 44535523123217) (lf 864793388137316410) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846332147) (lf 7231916388498450808846) (lf 16846332147) (lf 16846332147))) (node (node (lf 105014032031887) (lf 14228676692) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064487979) (lf 927828392710619166) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023575) (lf 17181597708) (lf 2023575) (lf 2023575)) (node (lf 3162371) (lf 114361021104176) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3244303) (lf 104466221613116) (lf 1106053)) (node (lf 10773348923200854310916) (lf 900827140743299136) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9224227823600260169882) (lf 11274911784) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761931) (lf 140753058463839) (lf 761931) (lf 761931))) (node (node (lf 92919001325703) (lf 3506497) (lf 8560145024297365651492) (lf 92919001325703)) (node (lf 128105521160329) (lf 900799095143514128) (lf 128105521160329) (lf 128105521160329)) (node (lf 1597507) (lf 13825065006) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 1153029265873731592) (lf 1925283) (lf 1925283))) (node (node (lf 1187857) (lf 3441009) (lf 1153024870511509552) (lf 1187857)) (node (lf 26941189316623) (lf 83567984361496) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302214667) (lf 13422755912) (lf 5302214667) (lf 5302214667)) (node (lf 16040943787) (lf 1044938474622779404) (lf 16040943787) (lf 16040943787))) (node (node (lf 31337759285257) (lf 107212987891742) (lf 9003056047545201262654) (lf 31337759285257)) (node (lf 105015777091763) (lf 900806791724908574) (lf 105015777091763) (lf 105015777091763)) (node (lf 123159329751184) (lf 7600959383852160712768) (lf 123159329751184) (lf 123159329751184)) (node (lf 7986896951) (lf 96766955749396) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 872488965) (lf 3359007) (lf 129755526299716) (lf 872488965)) (node (lf 100616656707719) (lf 123158389325900) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356244527) (lf 864783495485456424) (lf 35738356244527) (lf 35738356244527)) (node (lf 1728667) (lf 97865662087176) (lf 1728667) (lf 1728667))) (node (node (lf 7379454317793297612932) (lf 3490121) (lf 7010555472807673069606) (lf 7379454317793297612932)) (node (lf 90068884532267569981440010) (lf 819734302119346192) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 125907571875973) (lf 102262634922030) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241477) (lf 9932275724) (lf 15638241477) (lf 15638241477))) (node (node (lf 114910844559503) (lf 3375485) (lf 1153049059767681072) (lf 114910844559503)) (node (lf 1450033) (lf 7379517368183718068248) (lf 1450033) (lf 1450033)) (node (lf 100344827885064449117683724) (lf 1015928) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307833233580) (lf 140753058463756) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 972878684850667656) (lf 376867) (lf 9003056057440805912656) (lf 972878684850667656)) (node (lf 9076653868811560468630) (lf 7379517371482252951582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632852) (lf 1008911877969543232) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389615675) (lf 17181212708) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 882795696851320965) (lf 3309863) (lf 17181868148) (lf 882795696851320965)) (node (lf 31338833174537) (lf 7084234350616960499728) (lf 31338833174537) (lf 31338833174537)) (node (lf 105015911309471) (lf 100067101294636) (lf 105015911309471) (lf 105015911309471)) (node (lf 778319) (lf 7231862342004387381256) (lf 778319) (lf 778319))) (node (node (lf 42334217707533) (lf 3490133) (lf 1153051258119880742) (lf 42334217707533)) (node (lf 33538124898317) (lf 1008885487811264528) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729796874311) (lf 116556286296110) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 765702099425329164) (lf 15638257831) (lf 15638257831))) (node (node (lf 7748434236364146507923) (lf 10939924496) (lf 7674728341350577111096) (lf 7748434236364146507923)) (node (lf 3288670225) (lf 864774699392434200) (lf 3288670225) (lf 3288670225)) (node (lf 1071971074416656582) (lf 1008906378532192310) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7449747505) (lf 114358739402766) (lf 7449747505) (lf 7449747505))) (node (node (lf 12617728148) (lf 13087801408) (lf 12617728148) (lf 12617728148)) (node (lf 106115288719513) (lf 8265006123018195828766) (lf 106115288719513) (lf 106115288719513)) (node (lf 974919) (lf 123153356161100) (lf 974919) (lf 974919)) (node (lf 17249034431) (lf 107763548586026) (lf 17249034431) (lf 17249034431)))) (node (node (node (lf 13356032135) (lf 3506487) (lf 6789194542823244169252) (lf 13356032135)) (node (lf 128104447402149) (lf 92368640737296) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691421881) (lf 837764097012875308) (lf 106115691421881) (lf 106115691421881)) (node (lf 876645) (lf 1153018270757289992) (lf 876645) (lf 876645))) (node (node (lf 81605370723237347941498886) (lf 3514795) (lf 8707718980185845383210) (lf 81605370723237347941498886)) (node (lf 130303739125925) (lf 92369177608216) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 113262180548666) (lf 114912455598217) (lf 114912455598217)) (node (lf 1049465172316979368) (lf 855777391849848844) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2080563219) (lf 878304192119652376) (lf 1153055657374416952) (lf 2080563219)) (node (lf 102816619585683) (lf 83571206193176) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750395977) (lf 864793391090106426) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 1153019370671587342) (lf 2007157) (lf 2007157))) (node (node (lf 104464276209806) (lf 1335416) (lf 104464276209806) (lf 104464276209806)) (node (lf 34638576115755) (lf 954849990743326750) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385289) (lf 11811938352) (lf 5973385289) (lf 5973385289)) (node (lf 3260675) (lf 134152230699056) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3440913) (lf 130854501072956) (lf 1597573)) (node (lf 1026915284316102818) (lf 105561169854499) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 68723570860077) (lf 11275272232) (lf 68723570860077) (lf 68723570860077)) (node (lf 680011) (lf 738665108095467528) (lf 680011) (lf 680011))) (node (node (lf 92918464454789) (lf 3195205) (lf 8707745998485074772004) (lf 92918464454789)) (node (lf 8560118005452542083208) (lf 79173159075856) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1614019) (lf 1015854) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 8781695088973470040072) (lf 1876069) (lf 1876069))) (node (node (lf 26939175854089) (lf 3539313) (lf 9002866888664269963312) (lf 26939175854089)) (node (lf 34637770743847) (lf 83571205586968) (lf 34637770743847) (lf 34637770743847)) (node (lf 1053955576127045770) (lf 15033172044) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 882809985133166604) (lf 1941613) (lf 1941613))) (node (node (lf 84628054252196339615170568) (lf 11275624488) (lf 1153052359242137662) (lf 84628054252196339615170568)) (node (lf 105015777091751) (lf 100066161770526) (lf 105015777091751) (lf 105015777091751)) (node (lf 942163) (lf 927847081589702720) (lf 942163) (lf 942163)) (node (lf 2023655) (lf 91270471270436) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 129756331606096) (lf 1409392645)) (node (lf 1035927981128999074) (lf 116561319755860) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 35738356146207) (lf 8265042157312772997160) (lf 35738356146207) (lf 35738356146207)) (node (lf 1126020867216195738) (lf 107761266884616) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 1006739467) (lf 3457357) (lf 6936804525309719674918) (lf 1006739467)) (node (lf 1053944578930204834) (lf 7084387473004291375120) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1026937276495052932) (lf 954868679756480558) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676901) (lf 11811553292) (lf 15906676901) (lf 15906676901))) (node (node (lf 936845489248256136) (lf 3473789) (lf 1153052358302613552) (lf 936845489248256136)) (node (lf 35737416622121) (lf 819738703118647320) (lf 35737416622121) (lf 35737416622121)) (node (lf 61028331806735) (lf 7822257256844736544822) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449960495) (lf 140753461166092) (lf 7449960495) (lf 7449960495))) (node (node (lf 2080595979) (lf 102259078152238) (lf 1153052360450097232) (lf 2080595979)) (node (lf 66524816023607) (lf 819742001653530654) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002018649834406084) (lf 1008916274136842312) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846315707) (lf 104464745218086) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4764803079) (lf 3260715) (lf 8560036937906308562980) (lf 4764803079)) (node (lf 26940786647049) (lf 8264825971336519286800) (lf 26940786647049) (lf 26940786647049)) (node (lf 864796144299327646) (lf 11543347244) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 12986944728738600517712) (lf 1153011673687425032) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9887797121270128132100) (lf 3424599) (lf 6936768498711723900970) (lf 9887797121270128132100)) (node (lf 26941055082509) (lf 1008885489422041104) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259970569) (lf 102266795671606) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 882795691481792524) (lf 15503777959) (lf 15503777959))) (node (node (lf 1243006692703223812) (lf 878307490117713936) (lf 1153029269094957112) (lf 1243006692703223812)) (node (lf 97318390276241) (lf 7822320290746845429784) (lf 97318390276241) (lf 97318390276241)) (node (lf 1071970524325265550) (lf 927841586850152502) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7047094321) (lf 134149948997646) (lf 7047094321) (lf 7047094321))) (node (node (lf 120958896783508) (lf 13423370312) (lf 120958896783508) (lf 120958896783508)) (node (lf 105565532897448) (lf 7600959365160463040542) (lf 105565532897448) (lf 105565532897448)) (node (lf 1777875) (lf 954876379022393422) (lf 1777875) (lf 1777875)) (node (lf 16846282943) (lf 130853293113386) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 22541666230281) (lf 3359035) (lf 8707655926492527198244) (lf 22541666230281)) (node (lf 101716168335497) (lf 756683907336044560) (lf 101716168335497) (lf 101716168335497)) (node (lf 141300197744825) (lf 900814491796176940) (lf 141300197744825) (lf 141300197744825)) (node (lf 106994141370981130044981282) (lf 7674674271766769500168) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113809185431691) (lf 3260771) (lf 1153049059365027882) (lf 113809185431691)) (node (lf 130304812916909) (lf 7379472332187444281368) (lf 130304812916909) (lf 130304812916909)) (node (lf 119311039013001) (lf 12483264570) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925227) (lf 846773490995822604) (lf 1925227) (lf 1925227))) (node (node (lf 10671562903) (lf 107212585238552) (lf 8560226102284798001212) (lf 10671562903)) (node (lf 1089973376418857106) (lf 7600815249972386922526) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53331750395921) (lf 1008908577555447866) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727597867093) (lf 1153025967741452302) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 319523) (lf 1015875) (lf 319523) (lf 319523)) (node (lf 105016045559987) (lf 94569274638376) (lf 105016045559987) (lf 105016045559987)) (node (lf 8120967257) (lf 15838576723) (lf 8120967257) (lf 8120967257)) (node (lf 3514795) (lf 114361155321906) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3195157) (lf 114361960628286) (lf 1597575)) (node (lf 30239724216359) (lf 109964249628744) (lf 30239724216359) (lf 30239724216359)) (node (lf 1423205656064114732) (lf 819747499480105000) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1007643) (lf 140746615259144) (lf 1007643) (lf 1007643))) (node (node (lf 110512261111941) (lf 3342661) (lf 8781587017975575740452) (lf 110512261111941)) (node (lf 32438747504683) (lf 109960827043856) (lf 32438747504683) (lf 32438747504683)) (node (lf 46734412161093) (lf 954863182198259758) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1153051256106614792) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361882121) (lf 3408249) (lf 1153029268558086192) (lf 44531361882121)) (node (lf 61027123585067) (lf 109961363914776) (lf 61027123585067) (lf 61027123585067)) (node (lf 42336231399437) (lf 123159127523406) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389500973) (lf 1098986069003108364) (lf 8389500973) (lf 8389500973))) (node (node (lf 101715094462613) (lf 1008913530189774888) (lf 8707908145663846449220) (lf 101715094462613)) (node (lf 135802102669479) (lf 10603823134) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990867) (lf 105561438388288) (lf 1990867) (lf 1990867)) (node (lf 66528306077753) (lf 103365099356196) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630683653) (lf 3227941) (lf 129757942218856) (lf 4630683653)) (node (lf 1384489) (lf 10939760760) (lf 1384489) (lf 1384489)) (node (lf 34638307647519) (lf 8265096200508301541416) (lf 34638307647519) (lf 34638307647519)) (node (lf 8389402717) (lf 130851011411976) (lf 8389402717) (lf 8389402717))) (node (node (lf 10403045515) (lf 3440975) (lf 9002839861568947552294) (lf 10403045515)) (node (lf 1417261) (lf 7600923328666862616592) (lf 1417261) (lf 1417261)) (node (lf 5302181895) (lf 109956263641134) (lf 5302181895) (lf 5302181895)) (node (lf 7449944167) (lf 13153894412) (lf 7449944167) (lf 7449944167))) (node (node (lf 1204243) (lf 107214597963811) (lf 8707709977384637136946) (lf 1204243)) (node (lf 4362477615) (lf 7600896311467144855576) (lf 4362477615) (lf 4362477615)) (node (lf 100949364644900102929432590) (lf 7379562420672666271798) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943823) (lf 90169483231246) (lf 16040943823) (lf 16040943823))) (node (node (lf 1269899) (lf 13087244334) (lf 1153052362060709992) (lf 1269899)) (node (lf 35737953443865) (lf 7822257243650597011486) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002017000365523092) (lf 8265096218100487585864) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329235005) (lf 130853024677926) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 9597689991) (lf 3211569) (lf 6567806592340562624548) (lf 9597689991)) (node (lf 57727112224777) (lf 6346391609265000529936) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738356228145) (lf 11543740460) (lf 35738356228145) (lf 35738356228145)) (node (lf 141302345474257) (lf 8560036922513145774088) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 17043571204103) (lf 3440987) (lf 1153018273038991402) (lf 17043571204103)) (node (lf 59926672416781) (lf 86871619387416) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527527676485877768) (lf 113261912113206) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8121032777) (lf 140748494503948) (lf 8121032777) (lf 8121032777))) (node (node (lf 10268876933) (lf 107212048367632) (lf 8707908139066776682552) (lf 10268876933)) (node (lf 97318323159184) (lf 1008889885857775640) (lf 97318323159184) (lf 97318323159184)) (node (lf 5436465229) (lf 954863184882860086) (lf 5436465229) (lf 5436465229)) (node (lf 1657384043480219696) (lf 7231862345302922264590) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10551960982613777399830) (lf 13826023502) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105565532782744) (lf 927828389892030494) (lf 105565532782744) (lf 105565532782744)) (node (lf 1728711) (lf 116556555026516) (lf 1728711) (lf 1728711)) (node (lf 140753999085758) (lf 101166881374256) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 79790579942186610048679940) (lf 3277117) (lf 7010591500505180471332) (lf 79790579942186610048679940)) (node (lf 97318121808009) (lf 94567664025616) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197728433) (lf 927836089560449068) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876163) (lf 1153022668803866632) (lf 1876163) (lf 1876163))) (node (node (lf 113810124955787) (lf 3309929) (lf 8707664940288851722288) (lf 113810124955787)) (node (lf 1062946280693907620) (lf 8264916047727113371672) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560226109437932765320) (lf 116561118134336) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960491) (lf 1098975073886666764) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282159251) (lf 10940039198) (lf 1153049060572987452) (lf 12282159251)) (node (lf 31339772796967) (lf 94568603549726) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436416017) (lf 927843786141843514) (lf 5436416017) (lf 5436416017)) (node (lf 16443654372) (lf 8707800029585975410702) (lf 16443654372) (lf 16443654372))) (node (node (lf 1368227) (lf 954870335600754742) (lf 1368227) (lf 1368227)) (node (lf 105015911211163) (lf 864783491727212584) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901657) (lf 2097363) (lf 8120901657) (lf 8120901657)) (node (lf 3227913) (lf 104465953177656) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 548871) (lf 3244301) (lf 130854232637496) (lf 548871)) (node (lf 10773348923201055662114) (lf 954870335869190202) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 9224227824150620029082) (lf 102265856147496) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272217) (lf 1044951123838697520) (lf 15101272217) (lf 15101272217))) (node (node (lf 84122371432583) (lf 3408193) (lf 8560136017098110894116) (lf 84122371432583)) (node (lf 101716705222793) (lf 9664053264) (lf 101716705222793) (lf 101716705222793)) (node (lf 1153027620231151792) (lf 12885426222) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892515) (lf 1153025967338799112) (lf 1892515) (lf 1892515))) (node (node (lf 927828394321764490) (lf 3285391) (lf 1153022671488221232) (lf 927828394321764490)) (node (lf 26941189349391) (lf 837753097467314200) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302231115) (lf 113263120072776) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 855787287454646284) (lf 15906726059) (lf 15906726059))) (node (node (lf 1253401) (lf 107212987531294) (lf 8560226103384309628990) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 819741997224280094) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085524113) (lf 1008908579434659898) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 1153051256509267982) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597587) (lf 3473689) (lf 17181425726) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 109964250021960) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105565801365676) (lf 837761897989619752) (lf 105565801365676) (lf 105565801365676)) (node (lf 1810587) (lf 91268592222216) (lf 1810587) (lf 1810587))) (node (node (lf 6198790635083801870468) (lf 3408201) (lf 1153052357497307172) (lf 6198790635083801870468)) (node (lf 90068884532267570048622626) (lf 9664659472) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 97926681115943859833552900) (lf 900822184887795758) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 792711602964119564) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035389090457605734408) (lf 3539321) (lf 1153035865627951152) (lf 10035389090457605734408)) (node (lf 91276186993368266130636814) (lf 10201530392) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 14228095060) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833233580) (lf 1098992666072973324) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 972861642219094152) (lf 837764099630121004) (lf 1153052359644790852) (lf 972861642219094152)) (node (lf 9076653869361651925142) (lf 10604216350) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 954868682172563520) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872496542763149099064) (lf 129753378816036) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 134156257230956) (lf 11074183301)) (node (lf 31339370061863) (lf 83572547584016) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691372703) (lf 11543101484) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843421) (lf 6789140484234552836104) (lf 1843421) (lf 1843421))) (node (node (lf 909820593553129611) (lf 3391829) (lf 1153029267886997542) (lf 909820593553129611)) (node (lf 33538124898341) (lf 900799098364952592) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893165191) (lf 8322121774) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 16375513100) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013707411) (lf 774708755769425936) (lf 7010609525898806263864) (lf 12013707411)) (node (lf 3288702993) (lf 864774696439644184) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967695) (lf 7600959378354602573878) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976881) (lf 101164599672846) (lf 7449976881) (lf 7449976881))) (node (node (lf 12550627475) (lf 12483584058) (lf 12550627475) (lf 12550627475)) (node (lf 11511308769138242404392) (lf 864777994974527518) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 680007) (lf 113258019799116) (lf 680007) (lf 680007)) (node (lf 14020088509751603462204) (lf 101166478721066) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 11208351879) (lf 3309875) (lf 8707628904894762926116) (lf 11208351879)) (node (lf 97318121824421) (lf 8264852992934283558928) (lf 97318121824421) (lf 97318121824421)) (node (lf 1441187619047702576) (lf 7379535393577343860780) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 140752589652176) (lf 7674638242969750470664) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 25840603750407) (lf 3440993) (lf 8707691958588081111082) (lf 25840603750407)) (node (lf 97318390292645) (lf 8264852997332330070040) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614601) (lf 105565599039546) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608430249) (lf 792726996127137804) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1237015) (lf 10939990040) (lf 1153051259327840312) (lf 1237015)) (node (lf 63225610002451) (lf 8265096191712208519192) (lf 63225610002451) (lf 63225610002451)) (node (lf 6510223439) (lf 7600923351756606799930) (lf 6510223439) (lf 6510223439)) (node (lf 16443662515) (lf 7674638246268285353998) (lf 16443662515) (lf 16443662515))) (node (node (lf 105014031999119) (lf 15033720928) (lf 105014031999119) (lf 105014031999119)) (node (lf 33539064487963) (lf 927828392979054622) (lf 33539064487963) (lf 33539064487963)) (node (lf 1108004269683425430) (lf 140751649488910) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3195139) (lf 127555160834096) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3293455) (lf 114361826410556) (lf 1138821)) (node (lf 95119098552453) (lf 107215269232704) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548349) (lf 113260972589096) (lf 1548349) (lf 1548349)) (node (lf 1007709) (lf 1099008065611399276) (lf 1007709) (lf 1007709))) (node (node (lf 110511187370119) (lf 3522881) (lf 8707718976887310499876) (lf 110511187370119)) (node (lf 6789194545579406164104) (lf 954842291477266448) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 565315) (lf 14227767342) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 8560226073697495678984) (lf 1990851) (lf 1990851))) (node (node (lf 9346855575561) (lf 3457393) (lf 8560145030894435418160) (lf 9346855575561)) (node (lf 61026184060967) (lf 954846689523777560) (lf 61026184060967) (lf 61026184060967)) (node (lf 7181262859) (lf 13422788680) (lf 7181262859) (lf 7181262859)) (node (lf 16846250155) (lf 1062952873400696844) (lf 16846250155) (lf 16846250155))) (node (node (lf 10330428896601853558792) (lf 89620801880094) (lf 1153049060707205182) (lf 10330428896601853558792)) (node (lf 101717107957927) (lf 1008893184392413214) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229322158224) (lf 7822320312737077985344) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986798647) (lf 129752305074196) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1409359877) (lf 3408159) (lf 134153572876356) (lf 1409359877)) (node (lf 127005875314855) (lf 13087211596) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356244511) (lf 864783495753891880) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056395) (lf 101164197019656) (lf 2056395) (lf 2056395))) (node (node (lf 7379454317793767399558) (lf 3375437) (lf 8560081975002093977638) (lf 7379454317793767399558)) (node (lf 102815948431499) (lf 7600878292670588829712) (lf 102815948431499) (lf 102815948431499)) (node (lf 1026937276696404162) (lf 102262903357486) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638241445) (lf 11006148620) (lf 15638241445) (lf 15638241445))) (node (node (lf 114910844559497) (lf 3391869) (lf 8781713125362212110384) (lf 114910844559497)) (node (lf 35737416622125) (lf 819738700165857304) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947084) (lf 7084387493895012302902) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906668716) (lf 1071986461069115404) (lf 15906668716) (lf 15906668716))) (node (node (lf 972878684850651272) (lf 1335342) (lf 1153049061915164752) (lf 972878684850651272)) (node (lf 1515577) (lf 819741998700740638) (lf 1515577) (lf 1515577)) (node (lf 119311307415701) (lf 105561438748736) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056435) (lf 93469628776486) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1105927) (lf 3162411) (lf 6494001601647080685604) (lf 1105927)) (node (lf 57728185999399) (lf 7379382255796850196496) (lf 57728185999399) (lf 57728185999399)) (node (lf 12819325111) (lf 102266124582956) (lf 12819325111) (lf 12819325111)) (node (lf 778271) (lf 8560027915313891016712) (lf 778271) (lf 778271))) (node (node (lf 9887652990688889487364) (lf 3539285) (lf 1153055656166457382) (lf 9887652990688889487364)) (node (lf 59927477723179) (lf 79172890886160) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729259986953) (lf 116556554731566) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 792723697592205324) (lf 16040911047) (lf 16040911047))) (node (node (lf 1220629) (lf 9664225296) (lf 8560172056890246201400) (lf 1220629)) (node (lf 4362477585) (lf 864774699660869656) (lf 4362477585) (lf 4362477585)) (node (lf 936862535504150670) (lf 100063611813942) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7315726417) (lf 127552879132686) (lf 7315726417) (lf 7315726417))) (node (node (lf 14765211796) (lf 13422362659) (lf 14765211796) (lf 14765211796)) (node (lf 101717107875993) (lf 864777997927317534) (lf 101717107875993) (lf 101717107875993)) (node (lf 581655) (lf 123153624596556) (lf 581655) (lf 581655)) (node (lf 17249001711) (lf 114360618450986) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 7305658333200028598407) (lf 3178809) (lf 6936768495413189017636) (lf 7305658333200028598407)) (node (lf 101716705222823) (lf 6715371526736136437776) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115691421873) (lf 900814488574951468) (lf 106115691421873) (lf 106115691421873)) (node (lf 876647) (lf 1153019370268934152) (lf 876647) (lf 876647))) (node (node (lf 81605370723245044590043146) (lf 3539297) (lf 1153025969620500522) (lf 81605370723245044590043146)) (node (lf 130304812884139) (lf 756688308603781144) (lf 130304812884139) (lf 130304812884139)) (node (lf 128107668906181) (lf 116560715481146) (lf 128107668906181) (lf 128107668906181)) (node (lf 1049465172316979368) (lf 1044928579017981964) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2080563207) (lf 900827138058944536) (lf 8707718990081450033212) (lf 2080563207)) (node (lf 837769598262853778) (lf 756691601904173086) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5436448841) (lf 8265042167208377647162) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867123) (lf 8560117990604973473806) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 104464276177038) (lf 1597560) (lf 104464276177038) (lf 104464276177038)) (node (lf 94905178124558541550665754) (lf 1008893186003435550) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901717) (lf 14161477688) (lf 8120901717) (lf 8120901717)) (node (lf 3285391) (lf 17181311024) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 134153036005436) (lf 1138823)) (node (lf 8412490009117514285188) (lf 105561169879104) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723839311917) (lf 11275305000) (lf 68723839311917) (lf 68723839311917)) (node (lf 679963) (lf 792708304429219848) (lf 679963) (lf 679963))) (node (node (lf 110510650499205) (lf 3227973) (lf 8781532974780047196196) (lf 110510650499205)) (node (lf 8560118009301034123400) (lf 100065222246416) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1630403) (lf 837769590141796398) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 9003056017858387312648) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361898505) (lf 3228021) (lf 7674728336952530599984) (lf 44531361898505)) (node (lf 25841409253391) (lf 100065759117336) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162635) (lf 983116) (lf 59928820162635) (lf 59928820162635)) (node (lf 8389501035) (lf 936853181466918924) (lf 8389501035) (lf 8389501035))) (node (node (lf 10330573028832560988168) (lf 11274838056) (lf 1153055657777070142) (lf 10330573028832560988168)) (node (lf 105015777091735) (lf 102265185058846) (lf 105015777091735) (lf 105015777091735)) (node (lf 679955) (lf 954868679756578880) (lf 679955) (lf 679955)) (node (lf 2023607) (lf 93469494558756) (lf 2023607) (lf 2023607)))) (node (node (node (lf 2483134469) (lf 3522847) (lf 130855843250256) (lf 2483134469)) (node (lf 1035920284480454790) (lf 116561319788628) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 34638576148527) (lf 900812292772921384) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810525) (lf 114358336749576) (lf 1810525) (lf 1810525))) (node (node (lf 2885787659) (lf 3490125) (lf 7674674288259443916838) (lf 2885787659)) (node (lf 1053936882281627786) (lf 8264979093723850162192) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1630279) (lf 1008911876090232878) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 12348489740) (lf 16443547845) (lf 16443547845))) (node (node (lf 114361021636750) (lf 3506557) (lf 1153055656837546032) (lf 114361021636750)) (node (lf 26941189333009) (lf 819738703387082776) (lf 26941189333009) (lf 26941189333009)) (node (lf 100949364644900102929465414) (lf 8264979114614571089974) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927759) (lf 140753863868428) (lf 7449927759) (lf 7449927759))) (node (node (lf 3959676955) (lf 107215269134382) (lf 1153055658985029712) (lf 3959676955)) (node (lf 31339772715033) (lf 819742001921966110) (lf 31339772715033) (lf 31339772715033)) (node (lf 8117540287063797563540) (lf 109959216463944) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846250171) (lf 114360350015526) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617368583) (lf 3309867) (lf 8707610890496253411364) (lf 2617368583)) (node (lf 57727649128485) (lf 684626316250775568) (lf 57727649128485) (lf 57727649128485)) (node (lf 1581121) (lf 116559775957036) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 6494001586253917896712) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9887797121270329483268) (lf 3490135) (lf 7010555475006696325162) (lf 9887797121270329483268)) (node (lf 59926672416805) (lf 1008885489690476560) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 105565330604086) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 1044925280483049484) (lf 1908841) (lf 1908841))) (node (node (lf 1243039678052057092) (lf 900827137522073616) (lf 8560226100085774745656) (lf 1243039678052057092)) (node (lf 106114751766673) (lf 8265042148516679974936) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712209) (lf 927841587118587958) (lf 1712209) (lf 1712209)) (node (lf 1657385143260479568) (lf 17181032462) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 14765490324) (lf 1335372) (lf 14765490324) (lf 14765490324)) (node (lf 105565532897432) (lf 7822320294045380313118) (lf 105565532897432) (lf 105565532897432)) (node (lf 1777863) (lf 1008919574282502222) (lf 1777863) (lf 1777863)) (node (lf 140754267586798) (lf 134151828045866) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 40133852274697) (lf 3522875) (lf 1153018272636338212) (lf 40133852274697)) (node (lf 128105521160359) (lf 7600815242275805528080) (lf 128105521160359) (lf 128105521160359)) (node (lf 141300197744817) (lf 1008900880974053420) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892581) (lf 8560117987306438590472) (lf 1892581) (lf 1892581))) (node (node (lf 87420906365063) (lf 3309923) (lf 1153052357899960362) (lf 87420906365063)) (node (lf 130304812884133) (lf 774702703892070424) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035209) (lf 109964048269376) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 936845484885409804) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268893319) (lf 89620399226904) (lf 1153035866433257532) (lf 10268893319)) (node (lf 8929061901273685835922) (lf 8264898036627138740254) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436448785) (lf 102262635069498) (lf 5436448785) (lf 5436448785)) (node (lf 66528306045013) (lf 8707745986390446866446) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 352291) (lf 1597564) (lf 352291) (lf 352291)) (node (lf 103916399648939) (lf 774711502937882664) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288921) (lf 15839420524) (lf 6510288921) (lf 6510288921)) (node (lf 3547567) (lf 129754318340146) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 127556100358206) (lf 1204363)) (node (lf 30239724199943) (lf 927851487487967304) (lf 30239724199943) (lf 30239724199943)) (node (lf 106115557187757) (lf 7084387486198430908456) (lf 106115557187757) (lf 106115557187757)) (node (lf 104576584825608356753915930) (lf 78074452492296) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 92919001391241) (lf 3162439) (lf 8707908128071660404772) (lf 92919001391241)) (node (lf 25841543503883) (lf 9664299024) (lf 25841543503883) (lf 25841543503883)) (node (lf 42336097181701) (lf 1008906378532012078) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315693637) (lf 1153052355618258952) (lf 7315693637) (lf 7315693637))) (node (node (lf 44533509398541) (lf 3424633) (lf 8560226095687728234544) (lf 44533509398541)) (node (lf 61026049810447) (lf 10201169944) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162629) (lf 13825409102) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 140750642249740) (lf 7315497005) (lf 7315497005))) (node (node (lf 101715094462601) (lf 107213658980392) (lf 9003056050843736145988) (lf 101715094462601)) (node (lf 105015642841255) (lf 113260301500446) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728659) (lf 7822347334334842257472) (lf 1728659) (lf 1728659)) (node (lf 13872496543863466164312) (lf 104464611000356) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 4630814725) (lf 3260709) (lf 130857453863016) (lf 4630814725)) (node (lf 26940786663461) (lf 13087244408) (lf 26940786663461) (lf 26940786663461)) (node (lf 11732417495893935570990) (lf 954855488301465640) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 6241820749) (lf 134149546344456) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476787339) (lf 3457359) (lf 1153022670817132582) (lf 11476787339)) (node (lf 26941055131685) (lf 864770301345923088) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217785703672605851654) (lf 927851479636181038) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 13959299084) (lf 7047274567) (lf 7047274567))) (node (node (lf 1812111379) (lf 878285499884830736) (lf 8707718984583891894322) (lf 1812111379)) (node (lf 3288719377) (lf 7822257240352062128152) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300615) (lf 864791189114060854) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911055) (lf 91268994875406) (lf 16040911055) (lf 16040911055))) (node (node (lf 1532059) (lf 12214255651) (lf 1153055660595642472) (lf 1532059)) (node (lf 66524816023593) (lf 8264979101420431556638) (lf 66524816023593) (lf 66524816023593)) (node (lf 729171) (lf 954873080219074632) (lf 729171) (lf 729171)) (node (lf 14020088513050675347548) (lf 134151559610406) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10134560903) (lf 3162419) (lf 6789167521225479897124) (lf 10134560903)) (node (lf 31339370061833) (lf 86871082516496) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738222010417) (lf 6863008545114027376684) (lf 35738222010417) (lf 35738222010417)) (node (lf 141302345441489) (lf 8707610875103090622472) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 25840603766799) (lf 3490139) (lf 8707664936990316838954) (lf 25840603766799)) (node (lf 33538124849165) (lf 6715326495137909162008) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135754527527676485861384) (lf 116560447045686) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8121032745) (lf 846767993437601804) (lf 8121032745) (lf 8121032745))) (node (node (lf 14295441557) (lf 89619862355984) (lf 8781695115361749106744) (lf 14295441557)) (node (lf 105564995944592) (lf 83570937397272) (lf 105564995944592) (lf 105564995944592)) (node (lf 44535523155985) (lf 1008906380142968886) (lf 44535523155985) (lf 44535523155985)) (node (lf 1990771) (lf 8707601871202370748430) (lf 1990771) (lf 1990771))) (node (node (lf 10551960982613777399822) (lf 14227767331) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1531963) (lf 954849988058906654) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 123153624793184) (lf 1728663) (lf 1728663)) (node (lf 137455464202430) (lf 103365904662576) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 79791760605864921497911300) (lf 3244351) (lf 8560118002699601379364) (lf 79791760605864921497911300)) (node (lf 128104984289445) (lf 7379472327789397770256) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197695665) (lf 954857687324721196) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876131) (lf 7231970428395444469768) (lf 1876131) (lf 1876131))) (node (node (lf 113810124955783) (lf 3342697) (lf 7674674293757002055728) (lf 113810124955783)) (node (lf 1062952877965025450) (lf 774702706844860440) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 8560262138234951729288) (lf 123158187999296) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 109412288176133265261412394) (lf 140749299908620) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10671546503) (lf 13087522846) (lf 8781713131959281877052) (lf 10671546503)) (node (lf 34638441930791) (lf 7379472335485979164702) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510223377) (lf 8265096210403906191418) (lf 6510223377) (lf 6510223377)) (node (lf 16443654356) (lf 8781587005880947834894) (lf 16443654356) (lf 16443654356))) (node (node (lf 1400995) (lf 1008913531129298998) (lf 1400995) (lf 1400995)) (node (lf 138001528610987) (lf 1008898681950552104) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272277) (lf 950356289404665892) (lf 15101272277) (lf 15101272277)) (node (lf 3293449) (lf 107764488110136) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p35439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x192c2b68654906b20d497e8466a6531ecc22887dea64f03ec2a745b98b3216e2992cfeb1f860c647d8532382e24b92990c63d0c962214471892d08ce19643a987c4a63f223496981dea63b3ff422f8fe0a63706048ec5319829e064a2dac5990b694c5e47688eaa62b1c049545313828e0dba988c40503254c3e0b492e4816313142f340af815e0034058530d876611a2985c5c50cad4c2619e8468a60f1eb420987c2a60b24ec4714447888e4c0e0c081ea8de705fc37941c3838603cc0f452dd8be2164c96e5301a3b6119497fc8eb25fb23b444652fb829e074297cc1c523ca101c0bd818106e54bde0af81d0a5eb11340c091e4a5e717dc32b52f19276221423252ef82ba056401452ed8c8e1992975c4c10a014ba68fb87c2a5cf24c449752e58c9e10bc0db81dca5c7233447689370f854b8626f88c7918e229e49888a69193248446452df8b2617ac2d691fd23b54b762d68193118e24c441152db918e24c441752d982ea06a296bc7c30cae47de8fb892ea5ab038409252d391da20d2968c8eb11da2492967c465259b20b449d8884a59705e43cb83a6a59305d48f252c7838607aa104c03f04114b1630086490b6d4b0e1e085fd032d211603f884512521fe236ac6d50da6179a960c7b3257f1e5c3ec528583fa1b5494252ab83fa0f541ce85e70daa4aaa0a5c6890d1a052c1ba52bd924a4aee4768828a5731aa437552b78d561baa954c6a90e5149e693c883aa5070dfc36192a8a3971b349414881818618d242ac881120e215241ed1cb1079493e368870d249e08ea95ac6a90d9a09cc37552b388fa109a920c20124814ac61ef841890a31bf418f80b9055119b6366827324f519ae02b831703e619b4113866b0cde081c94f92ac8cdb07cc4228847125224ac41c8851040e19b495652af80ca179a20dc83f083621f6483887ca55b02e418b82a8a55701b411b52a983e609041918224a54f116420c52a582ca4a8e32481d2a54302fc15b529f909e20e294ec2010ed60dca44dc8e111354a6e93a8838841b07cc1065299840219ec1b95297907a246443d841ca52b13140145293816e0352948c48f0b4e1292947c20100320dca946c1f30d4a081a945c0b50222033a944c83d123221ec20c52878c02179a942c06d047116ce02485b291f7246447d41c78392071c014528380ce08ea402c92b10094a0649d891a8fcb1f9400547e78fce002a8e5c91910f5240e48c890290bf07ec8e5482b9252217a3fbc1970fee20aa431c8631232214a10cc1fb0d5e086293fc6b524fb07ec10c44b5892a12d243cc879083549ee0338236a4f324ac42e52778d7208560fd8214a483051c920527592522112939c1fb00961aec10c48498d8e1baa3f5c7eb10910a9e37d82a6a4e31c94937c7030e0a18d2118c693005208c434980290f3249b60c183aa843707ec35c8767043600441b9526b8ece1df2934c0b705860a92933c84724cb24ac428525184ce07ec93282170cee19e49285265801a003c11b8681056d498e40d8156a4c31c1c15b486583f6003c10d47ef8fde219292fc1bf080d497605b82cd08320a9443cc84f10f1496e0fd821a90df217c494886ea4b3213c4015257892a012c35d84b2a4ab07ec3578214909f24a442752538e0e1ca2430c84712562182928c237249f005c15b524d8bb60eaa925d20103a9241639180d5120a20264708808a4931804923c6490b71491640392439232225a920c76706e9084e0fd8212a47f07ec02586bb042d48f648c883c91e71fac4798674a47702fc91cc70d056d1cbe32285ff0cc51cae39586790e5d48de0fb8057062e089a917c811021324ec4164107820e005c0844ac3958615f42b7922e958748dc917855d158548de2bb856b1b6148d610081bb037e0dd2915d22b237d48ce2b786dd235548c65538b2700ee3432917cacb0ac62b02916c0530d82089a5fbcbf70dc231ca915d1c30e864712914c297051e1abc37452278dd209fc3548300a44b1754911c1bd2443031431a521f817e1c1c15d521d8f4a486e2349219923e248444452179246485648888aaa42718142c38662a4232e6c907c6dd17491bce07b84ee8de31bcc33b86f0a41b16642ff85e6a417092c11f8e4e89df06e40f444e389de138c2f352098e1a1d02903c3fb06ee1a2415d5205a40a1d543a9915ca40b44043a791028f6b102c3db87b50d2547a68f481f10a07070c01444fd8a06175c27e45b3892a16cc35b84b48e1707ec35d821a8e131c2c3848634a40718240d55201837606f401451ff8c1206b28fec8e523f724c446351f98386031a8fbc93111c9230628985548f93179c3e486348feb1fd446045538982154a8fac4c10b02153a3edc7b30fb538b67178e2706fa38b28f9c7b30ed60dd28f8ce571cc6093c73451ef8e1a0aea8f6c6830d121dac3a087dea3d7065c202c82d127620820d7c2b3056e06fc38787110c6906960d785db0349100e2028633080547a60bd81c103e1479e35586e8a3cb07140f551e3891e15e42b984a2a3c327bc4f68692a3bf17f41dd87a2a3bb10cc8ea51db8c9617ac31c8656a3b306e40f551d7964e34041d98ce2a3ab05c40ee51d38c7615d429551d18c9615fc2fb865aa39f18ec3258575239b17dc32951cb808e086a8e4c14706e5471e0f982089dab3b5401b80311c313b5676a802d1c99) (ReplayFast.packedGroup 6 0x2386124920a91bf0944916489183ee49a2153c1f7054d077e32781de844707d4111465b8c96196a1b4c1f906d10dae0fc836a844f07d4113422b83ea08aa112c1f504490aa60fb82a8854b07dc15242ab83ee0aaa156c1f70559128e24784a2894b123c25244a7891e129a103c1f3040d14e632685388b5b164c2d645a98b2616a232cc64b0cb1078e32781e283b7193c0ed41e18c9e078229ec64d0a7914de32685368a77193429d420b83e6082a102c1f3040921de448887691af23b446b48a591da2292456c8ed11591fa648c87e88ffb24643fe47e792561f9a44ac92b11292076495881c907724ac41d48b5922222d240bc911102d174e49085d291ab248448f48d39262234a458c93111611bfe49d86fe910724ec46a4875927621d242cc93b10b11fce44187f291bb220c47f489d91062272451c8e11145203e470880e8fff23843ff4873920e21ca40fc907103d236e49488da897f24a425f47e592521f92405c92910151bfe48086fe8ceb23d433a48db91e219d246cc8f70ce9187e46e861e91af237c30f48d591b2187a469c8db0c3d174e46a85d2914b235c2e9489f91a6174a25fc89f097d228e45184be9143228425f47f3914a12fa005c7f300151fb63f6800a8fd31fa400553fb8d8208a60fa82288ca7192c32953f98d561df29fbc17103bb193c0ee46558c9619529fac1b902ea07aa8efc78b23bd477632791dca77f18249df531384024c4a962c5992589472e0fe91ca90a307dc42852a183fe4a8293dc1fd24f5487e0ff921ea70f1b4490451f3840247ca8f7c1ff23dd12be24a84ae829b167c0a6421783f6085a11cc1fd047108ee0fe823a856707fc159423783fa08da11ac1fd046908ce0fe82328b7b16642de45b78b3216da2ddc5990b75145624c85148963125425844b3892a12ca264c49709910aee0ff82ba856b07fc15a42b983fe0ae215bc1ff056d0dd6100837486ef08041bb437384020dca1b7c20106dd0dc61008370a39308048e4444d889a4e1a336c1fd0cd949461739250a7e700a49778173034d4fc60a781cea7df130c2f353ed8ae61c6c8d953eb83b6186c29c53e98982160c28053e7803205928e6c5f70c96065c9a191cca7cb17dc8ed87f78fee23ba9f1c45326354c0e2299302a7c31aac3bd93df8d061baa9eec16b07154f6e3248163039d4f6626085e6a7af1c6c9eb4903869a1d6a44bc903112d22de47688b6919b233449b48a7914e22c29ebc7310ead4f5635786eca7a7231c26c48ab9222173445584dc81ef03cc07b8028a76717f41e1807b0dc64eca9e8c17526a9195e3258656a79317d49e453cf87721e2c3d153cd8f5a4b5a9e5c197257a1e929e4c92f0f854f1e327816903b94f1690c8462a787053c2dc482d8b8a20b2454c92111514f069a1818e904b2094490888908c94ece9d98196a77f05d405081a6a77b4b443d253278982160c99353bb87724ee63c587a4a76f0cdc10e8fb0a76b114c95f45ab8b2616aa9b9c64f26e520b63278469110a222449d8921105a247c0ee93b38ba21e929d8c49d23414ebe25c84dca75b1d749d5c91f124224329d4c82d1276246c3d253a790ce1fc600588e10fe1312621a8c48906f193c41b523983fe48e29d2c16903254e8e03a8196a743099472a539f834a4e760d3817907a94756327843d23a94e6e2f181a6a733485441348cd91da233240cc891103149860348104917324ec45c419983fe49820c7c1990b8a063a9cbc86911094e569a08888a72723bc9c8c88f08d5243e488890ea4771e5c91d9328a3e342bc13291f0a71f223c234538d843a0e2a42dc91110b54b3e32792ce925f1e8c1d2c3a5125d4b36217816908ca4b34972531f8c9e0cec06f931f08cd4e2e9738886a4771ecc22781c524764e1a9bfc5fd26fd4e269b387a2a70f06040e281f0a70b1b7426e53838bc617841d353818a0a18d29bfc193257a1e8a1d2c93112390e8e1d185e507494df60b492dca69b4d343cf537b82be05e430181a8a6f318943138406a6ef164c3ba85aca6eb104c23252c1889e4b029b9c1dd26e34b34234536f8dba1c6c81e536d8a8e041a981c62726054dae05091fea6d348040e75367a3f624729b2c093010e00a29b1c1b903d21bcc079812b25de069a96bc64b0bea18f496b52498b324922434c93b10d14d8648e87a2a5ef192497b48298c96246c48f892512762484476882d11ce20a40f0865b022e065a940d28110d1234649d88d10ba54d7e3c887950d254d76999844b264717943ec52f188664bc4991535ba5fe11a2923c599248d4bf63b687a2a5e320b420992f0911f224444752fb881e4bea475c8eb08264bf245fc911117d4d6603b8196a47748ec20453578dba1c6c8bc535588a247929a9c5f926a31b743d2534f8882108424044478372111a329c5f30af2194a9a6c5cd09b94d2e03b8190a69312dc26e53478bca4c2e22191e4a5e72214446893b11da20b4475930b03b920de979816911de0774448883690d72484435534583264d0e47393419242209299fc71b23854cf632385b8a59f4b3c0ee52fda5fa119299dc931125e1f1299cc885111a24ec476882d11d607743088656922f246448b5337889607ac99ac6330fb14cc60b5843926614cce22591d8a60b4c1441653318bee192c0db931103b94cbe2a38740a65b1ec43d78692a657)) (q (ReplayFast.packedGroup 6 0xf44a97814f075e1eb46928ae90c82112c0dc933303da05ec0b280472ac2316c20a951b126e345cab1c7210f89546e6928b270be205ac0a783af2a353bb621b829d20c6435c16a8eec95d32ba45938d25174a19040db8439266234a432387e12a32558c41881dcaac7343459385f1119216ac24e8d16aac30d4c212955f85f2487c181553ba42654eaaaec7751a4506160c2955f2aba435416f8ee6aabf0afc16a82d31dd5557616382c91de906160c2906f1d9e0b3482d4185830a3b3416c9060aab70afc16b82d321d5556616382cb2215061616182c11da1050e0a18184a7cf00349f35557808e555635c925aaaa706e40e95551801e007c0b2554f8c724df2aa6cb2319be2e849988ceeaa8f17d4aa3554b82d24c449e35549809212d2574c17102d62ba2aa3c5ef0bfa2d9aaa2c63f0b59139627984e50bcd1b2e36586c90bcd550e31c85acaa832da42fb8ddaaa7f22c4297483d907a081aa9ec16b032554ee36e8d08aa7312742d555378c82190c6e55535a62e1952a99c7a32a634b4432a552f87a210840df83cb088a1ecca8684092392051c3b4867b0d1205943ec800f008e11fc3928303056d54b67f681111d8d54ae2fe88d526821e942e88192aa531da48e455278ece4722a92c00f056d548e0b48bb4aa4317bca8fc7750c8251c29bfc16b26fd547624e902eaa374aec0c955198c0a1992a8bcce30eea3392932d26510b954567518e1f02363d0aa89c57f0cb15446219817112321192a87c0a5079e05e48ff550d837e5342a85c4ab02c64b12a79d4f309f1542698294e6aa0f1dd43d155058d9a08eaa81d2e7105d540600780a8a9f31b74a7c54ff8bda50ba005c89d001553f605f8028a9f71a8ca0154f9865a1d72a7bc33f024953d6a2b853ca7470f0c9d154f3808a12d2a78c4990c6953be97994eda5a2476aa75c0df188d53a647788190249539e31c8654a9cb4c148ed54e3867e037c092544d80ee1b74a2654e1887a537e06f81e0a9bb10e4a6dc1b711c604249fb54d98e22031415b54d78876077aa6ac07507864732a69c8d91136128aa68c7b3080d511645892e72889533e03a94c90786249495d8196a99b491425154cba3b6239c46a87a30ba24f92a64c3c30dbe1e9aa3dc0e128f614eaa22c71b0f8e1efc30e86190f5a076c2978419016a0374a2254c781c2076aa62c71b18a9530e44e8842a9831acc25954bf8e761d62a5ec92d0f7d22d62d488b50a6152ee9b3879ea9731eb444154b7914a2492264c069099152d635591e729671a0c3be487790ee24e2a58d3170cad1d963b2877ca95f1ecc3ef54ad82f206b2a55c08d02ee069aa54c6190a5d529e46a88a92565529631e85730caa239445892e728bf1c6ca2f8528a94724dc98b8658a94302840d24fff893a3ffaa4fc507110552762ec85e5034d526e25c922ca93318e42f5856d093a50a2a4bc0f9005150c6a1885aca92b019c11d54938f3a4012a48c6e32775523e9828654a91b027c0d2548b82ea070c37992eea8231874a0854898d7612d2a43d0331f6e09147d154858bca06b2a41c8bf11d152060ba81aca8ff10e40db93f6a8fb05dc9f9547b8c36076aa3cc4c10b194d8e0ba9362a8ef126c3b685b4a8eb114c0f554738d8e1d02970c49d0c7e4b842d55471a71216b2a37c8cd0f7d51b68fd93f10b5551ae07f84eea8d3239c45484dea8cf191c0e954658bca07aaa23c4b901c25184a235463830213baa30c8a909b9517e30c87bea88b21f43f644db8bf61db42de849b09be511426d492181c22482a2ec45128b71ecc3ec54598b421274a1e91a4a8af22fc41940b180ca02c2a2ac5470fbd514e2e887a2a8a31b5c27f544f813a12ac27d544da8824af49dc544b808202a2463c8c70b51512605f9238a88f20c445e8920a88b173c3ce8196a7871db49e1454b8e12152c28a53b987764ee2a21c4c10a9d51060b583bb032d50fe25c8538a87b0114258543b8d621c9a0bec18302f950e608488e30cad50de31c877523b647f68fe85a8a86b04240ed54338b5650c68fd88e50cad50be24e85ab285b14a445ac8b5119550a6a1485aaa8571e2c48f5429a3f6239432a53d38c7e12749e985aaa84f14dc3ab94258fea244a453c4d9114e14a2a11c64726d150860bd8028a83f1c6c3ac541d8bee196aa0dc49d205921c64028870a83324cc3e153618d6e12ca3c2d3670b511dfe3c2867b0efd4b762f887750c8216b496e91fb0ba24d82a0bc6470cc550562838538a827186c29c541181b2076aa07c69d238d503631c8775281719548fe85aca81305ec0a654078da208eaa02c7090e810fa61f48882a8071fc446c54018d5a12ca9ffc7430a6d49b6116926ca5674acc3cf53fd8dba137a9f5c8d5249e4ab424d876d0b794f263f192c0a6731f9440d52f38eea477a385c04b0e154b7e968865aa567173426c52ad8dba1e9a934c8e70cb5497608488e30cb5493e45488d50dba13642e687a4a45b141c29b5227809212ca905c6ad095d1f9e017815100fe1f9c3fd5207808201142db51ed830624ee03185e682fb05f401449318aba1c6c2948537125722e44574929a44e1bc2490c64d27d5247e31e93c89233192c99c49118c964bca483c1f724b924063b491ec835f07fc0d748ff8c724b7a47bc201240d0826353820891eb07d495648f185ea4aca476c1ff249d) (q (ReplayFast.packedGroup 6 0x1fcc42154ed861e0c348118f4b03c2151c41994ed1a3955d62dd835907a22c941e58ce102d60154214846d2ae937b66f6958308962e8aac1cded08da16ec1ac8d2907960f4459289eb13ce0154ac1813901125192ac1c42919c205ac2fe83af01b2560c0f04ded8b760f2c67089eb13ce03dc5d1843d1bda0f4459283cb19c205ac694878b0bfa0ebcac481931042042443481e1061a0e2aac4c3af07a22c941e58ce11a5217f41ac958900aa56860a7958f8c924512ac4c16b19e251fcac1c8312682065c038813a9bdb0d641e88b251a520f2c670813b1bda3f92a65c4751fdd37b66f48ded02d61e2c2fe8071051a028ca208fe71a16208426688d08b7702541ac83d1164a0f2c6708d290b76015297ec6a7094a530c10548bd861a3ef22ddc00f001a05ac3c585fd075e04c409d80d90b762e8c085843d0b06078468588310dba55c22ddc13101b204ec0b5878b0bfa0ebc07d8d1d1a2a141ca6588bd11aa4d040c9814f2b06180425592fd0b75560e326816b0f1617f468581d7097211ec23685d3266a37c20ebc64902c6075aabac9eb13ce1924a3281d30de602240d88ba3026204ec06c80f903c63474648883329db22fca6585071a29532e2ab873b0a7503de0bd80f6a8cb480495140f781ee140e0bd81ef03da05fc2815335886e560c6784ae98c9206e40e74777837a06ec04a8089005107360e6862703ad015699a80551a460f2c6708d291a561dd43bb8ba30efe413423a9025087a32423bbd33500aa2ba4a768d291a460f2c6708d2b0c821dd43bb8d1493eb1eb43e14777a66617940dc91df123a4b9c28787a92aea11ec0e6450f8e361efa02ad4ed079601546718d2515d2143c23d88a30c7217dc32a88e3021250dc5d2947f19e606fc0e6450f93ea01543bb8aa71a4a0f2c67194ed0bee2ba42878ba529ce238c084947f19e61114a22c421090d27d602a88a38ae6345a3bbc0550eee1eae2ba8d168eef53b402a8d250796338c0b585f715d2539c4718109192653843bb8ba508f206e4a3281d08eef0cfc7f7450f837256220c4c7430a7501560c483af29da1eac1e58ce502d61e2c4f889f50c72164c2fb864b047a563c8ed93e50ee21ddc47188e511ce22e446888b111aa4d0402a93b926a2064c36c81530b4e228c03f87e70ff2236c25f850f0e66159c29d80b50a563462451c7ab0312476c471810915d2228c5d3943708f6109462e834708f23fbaa1bc1b90399228ea7683cb19ca05aca708c9483131eac31c94ed0bee0f2c1d784570eea563c8ed92dd286e532c4df89c311c62394473815302a2126c0388189021222e445892e711aa4ab43d187a719b2173436b84fd2b22155c9998b9511462a5c66d871b288a278e3df80cd2951228e2ab877f07960d642c18fed19b633743a5922c8f5753b42fb8d270c7a195ca7683cb19be05ac3c58d2713c6277c2fb83af11c6239447388d526824d448ef93b90ede1dcc36c81970326344c09fc02f116218f4325871b0ae6185429484a51126226446d881f0f56055c2cb813f11a5185630a85070a12234446c80551145567e2fb8656ab3b19ec1b854eda66a0f441e583af164e2c945918b171652551c3c5877529da1e8aacdc573163d56668ea8b02ab2f08ec14955959fb63f7c1f28fc2ab2707140f655918bb6178c27f54e5a9ca4fda831c2d720c5563ea7691deab1b2e742ad8b9e890f0d64243558b8626078aa18c63928615626a3281cea813530c25141c183825022ac3c7a3074a1f1a0bdc17b23b156160dc81d0ab071ecc9a387d8ab03151c2c6557f8a0e14eaa91c16b02d22e52a17c16b2a4550860bf9420a7ff15bc28393ff285d55f639591c2aaf7161433355798bde17e45aa53378fc24cdaabbc3530e554cdea3286650bb2176c99b54b7a96e1e92a32c6270c4a112ca32957588961f629c4c775271119a630285870cd155ce28388d2aae323543d2556f8e361eb43e253358fc22ba432386650bb255bc2369335039d55be32381d6aadb12749c4d3890b5155ae3ba954f8fc24132aa6c1bb2a77145431a552fa5a621b2a7ac0eb19254df6a7a81e2a6631cec6495145837e10840e848b58c7e127445a4ae9a6fa45141e58ae9172a0f2c1e88ae919be053c1d78ce1162e545caa74ae987a22ba48a283cb2a5e053c1d7953b2662553469153318f160f441d795211a5633d49988b28aa772e84ab48ba691af235c49b537d8fc20f4432386650bd24514a97814f07960ebc9be8ba719ea33945949311836e10e40b8931127ed4df63f083d10c8e19942f486670aae54648a28ae9029e0f2c1d7956b0b0a4df46848d1b2a76344c64784b90e761c6c2839426aad719942f495192ad64df632087750b5a47ec48e87a724224df436e8b1caad7337c5918d09289a2a8aab0c6410eea4b8e97185aca6bb042c2c28100a28b0f449ae952f2aa2112c0dc81ed266605ec0b280472ac20acc574814f07960ebc776914518ae55a4626514587960f44a978ae90372112c0f6933302f6059402395612aa20acc9ae8eed26261dfc0a783af030a11ec8a255698f1654828a2d56919aa337c3ba9145232e0fb487c55698f1654846778c8f086e0a748774eed99ea33947768c5ca6bb11fc23c935d0c4a554aab3c7b10fbd3bb62258eed192955961598184aa3748f44034ae98796338ca978cf31a5a) (ReplayFast.packedGroup 6 0x4e42dd8eed974a4ce45ca45bb80aa19246f8820b02720ebc0dc8eed0b76176c8ec846d03a53bb602a86491be2082c09c85f707960ebc9eb865b11ce4d0499985db02ce4c642db45bb82d617dc2db85b5029e1db40c985bb26821eac9344139827e37c4105805507a20f2c1d78649265616dc2da816302b61db409c8a97154e297c3c581b9254a103c2108aa92b322a6209cc0550c924cac2da876d0b6e058c6f8820b0bee04fc2cc83d107960d64a9181671dda5294ad28b950286477c0448065124a04e498b8557173a569e31d8654ab4b112cad080f72b4719fc348877cab4319f4347877c9ddb1db40a783af081e11b421084250396555cad081ed01e606bcad18eed0f1627144e080f6ab4727bc4f680f69ddb17dc1d787a3124a4c5c95d819500e204ec2ab86550c7a3bb2a91c0550c924cac2da876d027e37c410583cb075e548c207846d08424764ad0cba7172e2e9495695998f5a247aa91c3cb00aa04fca918649265616d43b685b702c637c410585f7294a477c4929317266656265ce95838c7655d62b98654a94b27bc4f68ba50de65192995c13f00aa176c99594a517494cae1e58055027e176ca9180550c02176c6f8820b0bee04fca6593332656239c46a921127714cae5ce863b2655548ea528b94a99718042ed8b9b294b47640dc846d2545511607f80fd00514f5e2ba8cdaa6734d445cd864926714d462fb857b00ee196c9a19440a67305ac30086bf173a239c8e7400b8016129296fc1fd03f60a4a956cba50f162e526f4c047009616da4dfc6850d161d02451c6790e8104fe1e88de91be2082c4df863d114604fc3c585f500aa0ebc32b92df11c623944738b1d021222c446a86010f461db458f871b0ae6566430d85290936493e32485b49bd337a402a85a11be2082c32588a30bea04fc3c58171075e26fc31e865711ce4d040cb88e3021221a41c48df3090e10a4a3f92ad249e1afa956c5d90c021f643d992df19d1493e3248054937f37c410588a3027e0f4459485f50c9601541d789bf1387513c32b49bf93e205c43c585a111c6239c08493411be6065c243843d1929121e01793c703c2185c0da81b300a2174c0ab8491267104fe6f488a31be2082c02a83d107962c5c2438cdb03b2548c2fa83af0c76339432b88e311ce04249a08df3032e053c927863b0bea195c47388d511ca238c08489c3137e16849568cd50f661f643c387a30f4a1dcc3b786d9027d4ab60db81dd0876320a243c3cb19b637c410583d107962c5c0ec95231bd2228c2fa8055075e18ec2b68657239a238c47288e700ee04249739341152e37cc0a7924f1be2082c31d83cb090e5114207842519ca335462687ad2ac5493e214846d278e06c432481d09bd337c410588a30bea01541e883cb075e11d46f48b1726a233642bc86dd25be196c3c388e711d22354927952b121e4ab424d814f19ca1db42de86250fbe4f5c66d535187960f446f48b171be2082c4518055075e336c30081d92a4617d431d865711ce4d046f9814f0c9216e42db876d093652946724de988fe11d46f8820b114617d402a83af02e2532c6f493510c02513c32b88e70c921afaa27c63d0c7634629a8c78b289e51fc96f81710bea343c674863d0cae239c9a095a11be537a60b88fe1087a37a235fc8d526821afa96fc5f50af24b7c9a84de99bd21e2c2fa864b0b42325431e865711c62394473886911a223549a0849123be4ee49a98df3032e1dcc3b786d9071204fc645438983ea07e41c4553f921e1d62a62d53f0e3a5312a9fcd1929db1c7c62e54cb914611fc23d84751be2082c1e883af299610f458154cb82e21e2c2fa8fe1289e51fc0ee8b190362184432b88e310d20e1c1b294d0a89f17d4418810911aa238c3d287550cb550bea9f88e4914737c410583d1164e17dc1e581d9285e338c02a83af1146196c47188e702124d04a3f81932b4233ca9e1c43d19254dfe31e8654a66b207c0ab52638bfa1b7403b81972732137a6f9c5fd032537c602a8ded8bfe19143f0866493d317f4a2647f3837e074a35fc5fd0d7e477a3b5c49b09bd1afe9e181928b771e2c9bf44cf8d621df2105c20b192113361b8876b0ed21f6225fc77d0d6e16da255c6250c4e1022105c20b154a0cfc2558473299512ae1058aa507a22c941e58ce102d634a43c585fd099e37c46f984ab1a1601dca208e3310420a1c13a828d11a23f847da901f09720c3c18684cd1a3a408c7a58547203912ae267820b154a0f4459283cb19c205ac694878b0bfa27ac4f38055075e12fc0bd84ab0c9247640dc8ae92a1605fc0a78029032602fc41081d31f9621a423c838b060a3f82255c5031e9607bc255809d2b2238cc14481151fc112fe2658df31be22a940b589e90b422e8c06f94e11e9620c4083934110d6174c2998193032e0e2c1c3805b028201cc11084bf24c5133e1e58ce1086e33c43d9843d174607141058aa507a22c9469485fd13d6279c02a933502f64c2c9a381ed08f6176c2f1817f2652101c20492f9017e2404a2680290a8e513c685420b879633844f589e70b7655d4105843d01ee2e8a105d5751bda16ec1ac83d1164a0f2c670816b1a521e2c2fe89e913d6279c1d7823d01ee3f846f88df3174653b41c58fb510da09a413b827525a622947cf901f1c66078402c80310d3a082c35f84cf01d6)))) (q (q (ReplayFast.packedGroup 6 0x7492d91b9013e52341ac828f25c64d3c11d51b98cfa1a2c24a95af0d1e1a14b2e91e10cfa1a3c3c1965f237126ae4d489ab0e3e28c28dcc68b0cfa1cb44fb899913521b7c8dc565f93ca1dd44fb565d8d0a19f4375565b813e1bb2971d65b029e1254ad7868b0d1e1a1433e89c913ca27dc20a87ad0c8247843ba85ef25c554d6a9a8936aac317acab0565b934a1a2c33e87250d16008c1ab842505760bfa3e3c6430f8e596620781cc93531c6c38e89a8acaf10840df844529a1595697387beab5f1924ad756538bfe19142da5651892a125c342867d0c0a161cb27c4f909f6028c375564d8eea46fab25c4950d1e19f430196498efa16d2b23c5ed0bf228d2b22c77528dd590e33e868f0d161a148f0558984fa085a4b7c9750dba25ba857c63b2b11238672b90af11c2415412a8e5cac83125424b860909fd58feac891feac7b0d5c24551cd80ea4732101c20326720b84ac643fd87fa18d2873d63b21ce0b5c869563b857e0b2c88156358b36125c514c7972c69287e514855b0ada287a514ca290ac22872ad7c6032b5d58e624a84970142182427d50af9cae39a48398243215d58de0db94a4a99715fca65563582f2179aa52d4a503b958ce1e08df2ac6303d4289854ea7ff4f4c46288b927fd51be320946f0b59507e2bb941eac5f19142db562d868e58b23e0c7c10c1e1f1ab16c71d0eb1392e3238e4aa81b17d4a0649bd8d6612d24ddc00d001e042a349c9bb137a1a4ab12c2b3056a003cb12562b81c62f9ab14c20103fe102a46fc1f511bd589e48c8468ac4b19e410b56238d9a08d2b10c76106d5587e01b960eac3b005c15b561b8d9a0e5411a5619836e4f1ab0bc07f2c2b1ffc42056138d021ca2b08c037016a583eafd820cac1b00e4945560b8ec205041b456098df60aa29e5c1692795581e3688234ac0b019c1194a8b996603845455603808202aab00c061046d57fe0308232abfb0184366823687d3043c06743e787ce0fa2afdc8411012033aaf4c0532bd157e633c82baabef09c403095f58da208daaf9c31b01720aa2af8c053045157be0868106abdb1bf415455eb8fd6089aaf4c6c3044d579e02b95e58d82089aaf1c0bf23dd578632c865b0c1a170429c54e78bd6539a932c0b9060e49941a855df8da249eaaeec0370409423605f806702153a1636f833907724402725c6070cc90e161c2825b04b23a121c2d08d04ca392a1c1c3850ba20e0aaedc25704ba398aaecc19b0285575e01c84a3248a0342aeac031238d574e35a82ed0e59574638382eb2541573e38086d1265d573601b91c6a4cb499415455cb8972158429c453b8e76159c29d55c98c0e06a21d0c5e50fae1f6436883a1047536c62b98db0ab8f15742b18db49b63159c2bc8db0ab8b1c0439255c38a9a15540958590ab83017c0cd80aca3f303f48fc48b58bda22d2adfc5f30ac219520a2c145017a00a2adec5f326fd56ee2f9865aab7317e436e94a6ab6f180c0498161034d56d60af95b38c92073aad8cef520de0b8c8855159808a1ab427884b2a1ff456487f875122ad411636f86dd186940fe8228feb0ea240faad7c15f0b6d56b615d82f8ab5756a483f9055049a393aad4d5a90482096472e55a99cee090c85c553f8bea54fc32d55a5921e23a2a9fd53f11d1442626586e8a09f1b746054e579cae095c12582631c85395e827825d048a395a874d0e922124432827d04f1c89442683b82df1dfd43a6874908b05aa3c4a874c2d305b23b7286cd0d921d2421c15f9108a1b3436416082d320c9436683982c721b12fde5fa86df17ed02b602080acab373b2416f8faca673566c99c8eeb05963b4299cc2d12671566e7879089059243aaac6d58d059a0b7c833558d9de20b1c76c55898bea15cca99552394721b74511499f8dae007400a8495133e029c27f86dd133543be1f290eea81717aca055509903223baa65d47f294b17aca8453e999c61b7c60253d7877241aa99cc2e320c14cae02a83d8a63304e41ec526988724c622ddc7010d6a16ec92d520fa0920b447ec50fd87da3f62868d5310f4941e638682b4a09f0944827506b8bea1b7c9de8656a0bb09f41094eed9dda417487e82bf20f1417616282cb20d53bb686f90d105ae4172335c2450cd537c664183bb16052ba635a885e8f571ad410a45bb802600549af420b8c8a17fc332413f8afe15cc528413980aa192409f83d102722b746f8820b16522c9c1e58b170f1601541d7863d0bea16ec47288e711624b9c46a87a326a61db458e86010b6a2c7c24d85730e3614a430c87c5081e554a2ddd59b0ca9062629d860d0ca904e66f8820b0bee04fc02a83cb075e04e424a818913822e549348a9727ae196c47393412666059c5744189827e16ec5d28df1041617dc09c83af079601547768a5f0f56239c46a93b90dae239445888e311720d6424d8b9d0c76483c5cd94cb01464fa45cf958d0a0e14a409880d90311483e6f8820b0b7604fc5d285f70f56239c46a920f27714c6621b8b848f5704fc6f89589041516ee0b58055027212546f8820b0bee0ebc2dd89ed24d22a9c3d5865b11ce4d04574cae9032549a60dc93db0de649a2574c14f15d149a607b846d28c916ee02a81390b7605ac3248df1041617dc1d786bf11ce270a2ddc1b90c92176c2d791d908da074209ccdf1041604fc02a83cb075e) (ReplayFast.packedGroup 6 0xd64ba2c44909015d0e38d9723081e33c462c8d0b2ade1b742b78935121e1d741998c90ae830eec67054b98c9e52e26dec5ef0bf236f2b9fc2d318b15cf623687d8ae77156cad356ab82e25bb41dd93431be5525e35a925aa6234c4467845178bea18ec28b461fad561e8a07ac0f5292d145e2c9940d26ee260c28b88c90c3d5ce658c970f15e15cde1578408ae6b1ae493e5733802e5192b98c3c3182558deb1b8cf0ae5f10dc5c7572d8c925bd692496f48d8b1ac43bd4085870e0e2c1b586c501095cae9a093a2898f131c2aa57298c9218d2b93cd6f0dc63092b92c8e1182512fe32484bf248d58de21d8c90903b1b8c31f849d0f09124622287da80b7164caa285a911a20504250805b0d8a055440e8490960f10e4b1b4a4b960e51fc5254b07a88251fc5835723884a0732b90cd1b29363422b8fc43b2c315c7621292e29a97352c03b8ab2ae375a643ec57198eea33bab8bc77519bd5c46b878415053a5c42b8ac56d2a6a5c3e3d6970ea49b17649265713888a1212b88c87707e11fb699a87ecae1f1054ab149e38eea278ab86c7212d015c2e222945aa9bf05a4a6f570982ea4ccab83c0fb09dd4e76a87939ca8f313fca3c84fcae0b1764a2d57038d665522b80c15f0399231e260963080c30184055451ba5ce47ec32185ef0eea16a428d88c6a3fb15b424e91fd0ca95bfe35c877c8aa315442aa84c10b21559eae295670e495bf63d9922108115bee39091c2a3cf1c84823422f845e479a28dc51b0f7d5be61dd93a4adef018411d49e3a5ce22c4321872113c55bd692b85bcade71db4b78c6032d055bbe14e83f0addb18ecacf56eb87960d649a756e98bee18ecb73d3a52dcb4d0cacf568d875e06b40d48d2700e2053cb4656e382be5a84b70d207034d5b7e0df96dd8846074ab6dc3a50b855b6619e842d0e76118c3ad96d7921e222ab6acb5b16a62c2c38d80eb2d955b4e3ba9644ada30f0458e4a738dba1b7c539531f836e104c98f56cf88264b32195c0df0aee0cf421a96bd08d217142e8817102de2214444888b0212216446a881703be1e949a98123024a06d436f86d9019a032c04087f924ea213caf8832b064e1cd415556cd88c64e2c3e056cb8e765b1ca128758ad9315dc39d96c7284a507ab63c73b2afd5b1632184132cc65b0e9c58466ad8300340078100ad7f18142c092eaad7b037c21a937103c120b60db842f105a52a2b5dc50701c2076ca2b8538ad734eb43d256b786960d145fa5397a72e0e1ab5ac4132ade4e2c23554a9836e10bc9b9460f8c1e52a2b59c15b02c600a2b58c71b0f814f2e2fe93caad5f15dc066871f0a621d7445b8912ad5b1e7cb55c3a50f7d5aa60ff9422a2df41d4aa090daa27f340c3ba8cfca27b06f40e950dfa1be43b489f83e522dd437e89e90eb07c2437a89ec3ed07c644f2b53c4970b36179aaa6c01f0b3e5532b52c67f0d0e1ba496f47858bde1e12b51d2b90d52584ab50d5af0c064d84b41547d8bb651f2b4fc4c70b115a768aa91670a4e3c120a6c17302995a6e0bb806ea73b1824050939d29415a663128633039d4246743918f04ba4242b4bc1bd0a26031ab4ac20103fa0ea29cdc5d727355906050965d2c815a4e28084fb0d5a12d2b48c609034e06a405283d4ad1f1824ad7815f09da069a569c5770ae6157456948c78b2618fc46947efaafe50943ad47a18bf2190c24e87750ceb231c26c40858fde19d2041c083000202122e1c7a10b861e9ab46c56f0dba4b82b22c63f0bde5912b45c78b076a4bee3ba92faac8b1b7424e87858f0a1e9aa5cc1b7297156dead796832b6e4d82557c179013e0f3c0d649838bde59124c0c981130600a2555c64f15562abc55996630f5a06dc28388d6931f263c4c88028ad1305dc04781a6ad0f057c0e756858126021ca11568382be491ab40c6430bea1954472967fa5ce1dd4a06814f0f8d510e2c19442acfb1574283871b0dba59c23c8c7970f220dcab3dcb5516c659e638d86dd0ade141c25c9426a5f717bcac392fb2a4159de30285810cc559d63219673893a4e22a9dc08b098a13f427f85830baa54eab38c5f90c861dd424e94a7116614a2466c6430eea127498388cd0b51485e2dc962f0eda126c3d3921709b159be2c286630bae176c2a7863103d14f5e31f9538a40b1e2c9eb50ffa40a43faab7c6432add4e8e2fe93a2a99317f4a64454b8c46152a970c5ed25c14f4e2f693d2a63f10d498f55c78ace571aaedc6ab1091574e12d95daa81718e4a0555598e0e574aaa0c2bf2ab15386aa39540a88305c4a7053b98bfa4ee2450c5fd2881124624888a0aaf7191cabd43a180d60e82aecc05f2bb147e628991f8a0bb010c82e55798bfa55e2b36c0bf056551d60c09474841307cc10454298bd618e4a14566b82ea4c2ab34c647242558be2ff962eab930f340bc95c8a50f20d40ef520d8ca615e4474890f0eb91b3e2cc92868a6f12e429b45498f9e483436785490e81599e084864f0f5a4b940db85cb1105599631a854b8182152a498c5070c8624c2495c92b0a5153de03b94f6ac931254347867d0c925922ae5c5072b9559861ab9660acc7104cab7531da63a116422d8fdcacc3109417f564f826e04c40518588ac7b125424b86850cfa1804b2752e386ae0c0a8f0c4252c7946e68dc842506ae12040e6844525c546e633e80150d0a)) (q (ReplayFast.packedGroup 6 0x305aaedd2572ca556b6119823500d61b52abec7a9296a594aabbc5ff267a4d84b17556789da481c259554f8e3e0d1c0668ef895fb111421081bf0f6610242cc86492dfa2bf2a2ac473204d50062fe816903294b8e06282baa57f13143674e798e0e0ae2306c1fb03fe0be2298c4250e5514b6296860d0a612d9e1178d2a89071b748d7422f845e120c5b38e78a1771f8422297050cc941163f0971296cf1c6c5b3975098671b7c6194b678e5610943238b6726564afc31981d296cf1dd45918b6718220f0c3f0900a96cf5d4c02a872b084a2d9a73cc4832aba08ba634c4450901120e6f684828f6f2ccc35986350f6e1c923d4c4eb2801120e32485990f5210840df844509052bf6b6f81ae8f532bf41178b2502c61db438d87a918265cc436f90bb1826192473c83d9089231a4822847f28a941166098cf113ce27acaa79465002e411462c92e32cc257e493e554f884a11ec62c8341226531a6224872b084a0d5c6344e798c92553c73c50bb98261b7c0b49747154a15dc9d1875d121e209a73cd15d0de218042da9273095213c484086eb1cf2090c36690baaa9f1cac93f8425227a0d5cbb35455ac6e464a988d1f30c691ea657e8cf10f5a190c3d48c59082a5c3c496887519e206dc64896372ddd45a635d885e8f5304e459285fd029e10941a9848108925d049888ce0845f08bc8b487a8a6cf17f40b494cea2d31dfcaa74b6786a65d325a0c5ef26ed1ea638d9455208e190c57e814f045e45a438d8b670f5a2d040df87a90e56109422284092a1a0bac1768707028e1c940b293e70cee1aa402082372e492d06aa38d7f168230949bb936729912d9e4c187bf16ce30f449988d5299154ee3549769257149060df87b3081145a61178afd0e36053c32194552a764fe402a9547084a0d4c2408449088a1f4c920910522d21d2c2e1891d23f64b9c9bb87bf0f5a35faa9dc0552afa122cabb91c2a8ab08bc3bf5241ae7e49043d689831ab14906b9f83bb0f5a260c5b3422f9bda08ba5abc5410c692cce35987050e4909e636e88d50f4d08be38d822f209a5d54824422f84f208bc23a847f08f619242cc8b3307b22d5c324871b208e31a63cb872b2ace44f433c86b52b592d5e0df8483adbe1ecc20496fd035d09e6117847f0e365d5413c81392e8e3fa213ccafd0b625924bae97550b6608bc23a847b02b6058c32485990e362ccc1ec879716ae5cd49718483037e1ecca5796fd04f2576ca9d448382c6490467890df03fe120a5abc71b16ad2cce09c822e89075ccc15c422f8e36190c1178c692e825cc4a2a91c30e5610941a98b3309055156baa871b045e4122634d1672eaa45b213cd50d2dfa0804014422f8e365dacba084492e6208bc13c848106a64fe213cc42527f108be1178afd2ed65cc4ba087970892058c32485990e3616cc2d896492ede09e42408c6907460eac10092410ece48d4b7e817c98d309c4139947884f316c4b24975d2eaa16ccb9897410f2e11240b1840f0842109423e87c12482555c496938307460e9c08481fd02ce05f415a945504f213e42c6969701b25dc46348fe8aee306dcb1b81e2a8ab0a6427d86ab0b1a1d94a2a9696aedf5d542c88d0b296a48ca117cafd2ed65cc4ba084490e360d642408425045e4fe63959046845f5d04224973106b212040e596eb0f2e058c32485990b6616c4b24924107460e9c0fe817d045e028cac8813127f203043d78634845f5cc4ba08d0b0e360d64240840f084a1f04aab8937126608bc45688d500e24d362fc86dd0ade4d32bb5d0090e365daa97ec03f25f95db63838724aed75d5480257698d021c92bb3c2f92ecb1c1c15d5763808e0592bb0c7bb23755d7e3909004845f0a3c1178298aebb19e4344877caeb71a2415d5755a252133a57ed75515f95d6602e80a6aeaf1b7c8275755839a109439597538e365d463f09048ae9f1c6c82352bf8fc2112495f574d8fc2122aba4d74920095d2e8ae908104ba39e2ba4cf8f031a38eaba3caa5069a304aba1c2f30e552cce2208b32ae635cc45925741ae822c928b2d10322ba1d2c8b2557d884a5574abe46c5a2521b1257ecafd0e361dfcb91872b2aba411a57ecded15f9531e0b494c6966710a4224973f0f5a1efc49681092c3251fc599573f96820eec69b54bd8f5a52e4a5e52c5a20e45ac3a5916298d331a41a38ab6a4db1d9cb7f51458d6616f2894c67b0d121c9260cc33f19212bf60e6871b084a1cac8248425081e2bf423e847b164a1cac38d864922524924962950b09521db424a877d24b61f043488763039e24cc90088d5098a477ca6486cf030601ac02f828f183144a62c88aa50aee40d2822c4150682442a5abc6f1208a40f2588c0f9098d2bf66f697230e561c6c82486490b322bf492492c50c02542c25484950efa1d9434186910d121d8c588847b08ea0744a3287df0c6202c4a21874096232bf492492c509521df43b18691092a542c38d97230e562c44a3284c50d9e060c6708b2507764012588cafd24924b14254877d0ec61a44a8584950eda1c6c324840f08e21f0449988d5164a477ca648ce1182649b49b44afd8e365c8c3958649228a2bf423d847f03ae04e43789045042644a48bc973f213d2bf638d97230e56190cba18b572e722bf436e856f126a243c3ae833316215d0e38d9743200a0eec1e18c1319c2) (q (ReplayFast.packedGroup 6 0x235445487a728ee136213cc279115637cc67a4ca7878205a46534df3878205a496692e510624d046f98d8d829e5962653c78b08665e64459c88908d122ae13c83c12d9e05a445588b32cd22a64bc58c8491670f04b6783c119d25b4c67748ab84f222ac1e0816911665e2cb678c84916759a445948ab84f20f04b67816911562a64bc585772802329a459c3c12d9e2a62455c5ff04f20f04b6785fd0c8e1cbc2ab858529821c6c80283dd11560d547f4833d11661b5cabe816319d233b425c9216916740f436e8ca69157109cbd48417189d209e814920b2065187e9e588ab104d157e459893328bd137e32784de8a371e5c3eb44df8a0e03842af96bb03b6171c469882e84f3340c327827909be339c67e81b70f5a146c4178d8c89bf191c2ff861f15361c6c2bb8ce70f5a190c0b485fd09be33dc8fa882f106220cc45892e72682243c3df876d0f3a16d4924875d0936053c296811b032147d6bd58ce69b1b5e9c9e344df8bfa01dc36e8d8d0eda16d4923849b029e137c9cc81909b1b1efcb5689370b9a22b426e461f8e36191c2ff864302d2339c54d81b70aee500467b861f0eda16d4924849b029e37cc4108823021222c40ed852901b2038428291f519f5187e3d681b70c8605a42fe87bf0c3e363449685c919f60424a5c81db0a0a03648fa5401a4c635a48d8c49b1e631db4b294d8f893614a26c6c64302d217f40708d8d0b9a187c3d1861d286a246a6c6c0e10a0e190cb5d85390c3a595445d4d698bfa01dc36e8197257a170a13cd7ad2cd235a43bf913f0e3609e41d783c3181233dc67e83552ed654726b4c71b2f6514662c2872e84f359a432185fd1ac61eb430f87bf04f21724499814f297a23540e685070f4e50046c68f310b0a14648d84d639ad25b4c6b142798f7e260c49982791b1d5006b3481690bfa191c20782f52f5e1f042c2892d126e04ec09b8109257601c406c9401029e073c0d897a703c55eceb34872f0b0a155cbd8ccf719f61b7428384b9284e1cec64357af8c86561c3e085c9126623543d38d8d0a0e52f436e8d629b1b1b746c654c1aeaa16d4923804929815eb66818c5119ce5e6c49681092f575e9cb0c57a98e56404abd3cce70876321a910d221035d5e961da9520af471e2c1da87a2af431b74b5c579f8d521ba2bcec6df10595e6e321970eaf330f0446a934110d64ee48ef963325860e1c1c5876102825e62422c8df00a62112bccc36b10c2237abcbc7750f855e56443861d26755e463ca87deae231eb43219710ae835d04592578f8e420cbcb665741af1e5d0411783d72eee33841178cff086605a40df8d2b2f223244695878b045e33fc0b497952c66053c0ea86490efe55743f1916caf2b10cc4109341021221a4444979383c20e2c1868468af23190c207842308ca4b3c62c88870c3a1c8499d578faeee5e3611793c8af170cecb5e57898dba15bc3ad5787867a3242bc2c55d01d65b1abc1c55d01d6078ca2b96c6af0347bc97181bd0c6955c63ab9427121a1734ab853ab8b864eac3ab577f8a0e22e444185c724595dde1179776aefb04ec2a381309ad735ac21a842f195535ae6b5843b196d5dee15d82fca96719dca59577982fa4afabbbccff1a562c94678936987825b3a117c22f26d21f8472557698cee5da2bbac67d0d0a1ba2289c4990a264bbabb9c28f23960a62bb8c1bd0c5a05e4b4a96a723da4bbabb7d4c520795cf633b9548852319fc34381fd03f61ba414856af87723382b4ec5ef28e14da669593690efe5a74b57571b87720cdc882569d9a565a749b4822f2e7a0f3423a877f2aba5c6c38d950d039a47248949046aea305e41d5573f8c9e06dc3d6851aae7b5a749b4877f2aba1c6cb8d81bf18d211143d98409208e0bac395571b8e364da4b4e8d2319e21eb44c196ef829e0732b57d55d20991e4e1d583a30f260dd2b4ecd2b26d21dfcaae85312e9d4da61179701045e5a74ad786032d061adc3be87650ec65cf4ad786032d061adc324964b02be06940d4804502ee4da2b4ed5af0c065a0c35b815f0c92592c9d89489aa165a249b4c6490efa1a449b453b182be56bcb509701008a11ec0d24b6782be56bc1e881a5014a0114b50434180aa0d4c245422f845e5bbc5b38b290682191c9d887e12a32522419683531a4e18fc6878aa92d5e3172b1bc71f18e94ec61a086470fc254649d89489815e1bc4ba853b180aa5cfa5fbc1071e851996025948886830d04b34835906ae191c3958bf7220e1f8433285d903a618cc9d884730fb14ec6378969d078630fc8158c3697ef1cac378847908fa58dc8b191670e3e2fda1a0d6692ee21bc41a091070fc25dbc9d88c370dbe5c6c89653b18dba4ec2bb7c6f1187e1b7c8968339199d5c6e19c8cc2a0571b7424e902aa20f12c402481cc868359a4bb886f10c8e109429896370fc219942ec910708da0d04bb784b100925c6a1a0cc3f18fe1b7c1a0912ca20f458c883875122cd5dc6b3480552ed61f8424591e10a62349cbb7cd0f093a53148d2576b896212bc92b80450d5a0a62bb3c0791d315d46bb39751159201d4720576794f230dcba9c0771c815d46371807b1d315d1e0578e40ae7f1224224900b2e670eec67257318cf21a043755725808e49f2b57c6dd093a5abab89c4f70de10fce0fb81f907e55c160a38374addf37b45b356378786) (ReplayFast.packedGroup 6 0x33823c2c16f014218241178afb0f0a053c0ae8d2b1a464d343218b412a42164c68e88c50f16141c67094b9279233c23c2c16f15f6348c2f7863f0c1202840d381791a563384aae878b26e207322a4d21b02de24bc2a483af077e304ca46815d1a56342c3bf8d2309625574a8e454982de15240a78d2b0efe348caae95210f0a1e2c9c08ce08a931524919cd230eea34aa5b1d38b08c515266de816f1a4615243c24b3d8f16561a3c2c63f1a16304c24e87848a9348cc6958d0b0a923382497c6032d062cf43b68d2b1a1633845b185f90f160ed44978c4aa7030f3c80453718e36103cac3536f884607329a6c4c10b065a4a901c179014a0f3c90152b3a52a13fa931c40f08c548ce1e7948ca43b4804ada521b845e33fa879c643082e558a625c643260d2d8e6788b53837e56d259ec6030c9205e4b714afbab5e1924301815f2d06592c35b94888f0b1b8c3c2416f845e05bcba04af98866487257ac34f0dba20b2529c7eb100d23661a296b891a706dc217937103bd198630285810cc105be0ea816f1651232e2d488cb23f6485448e92b2916f1b7c2e143f3a4361e8a0b7cc4b07e607540b78b2101c222da466c413085e4c1c9c58464916f0d3cb648b02915b1eccb7e84090db71c4428a45c9869e11aa0b7c16f0c8e59da2afc55d0e36141c321864f036e1eb498394bd125a24dc49985bf0b8e17242ca859711725dfc45b88d50f3e14e439b87330a5214bc36d80e501d2236401c87f087e705bc0ea9669148d05be62581d50abe05bc1f98b1c904f03743f245d786760ed40b896bc87e70fcc3ba8b228b97038428386430c9e06dc21787ad03be137c41785cb11a514b646a945282df07540b78b1c893f10bcb62416f8b32312c2af864303aa191c2b8834f0e361b740b7875d121622c41f9876d1632594c0df849b0a521ecc9c043f3869e15c438d86dd0eba243446a8913115a242c97388b1121204242fc86430f821efc9a687a70c3a183c087845903bd05be98f87ad082610bc0db85710c861f1449689371272042443a9667116e223c0ee81df07e60fc424985090a16119c0b6816f06860444154852d10a6127c3f4455f8c86312c0ea871b24c6157c2eb882716aa2d4c2c987750a0e1574a5e8b392ed62bd41a296d4904f55e438d86430dba15bc41388cd2ed6294cb3e849d0eea59c457c94a70c32105ca0c4a5396c659ec39d8b0e919b2cfcb3e8b3c904f1b7438d86432cc623349058b628abf55e43218a53149e12743ba86dd0ade529c2af45d7a4c6312c0ea86470b0a198c2eb963126de209c5aa8b3916161dd4bb5843515ea105cb68978e904f191c33185d50e36190c36e856f104e2c3c59f833d037e5dac3d9875d0c6a1cac57d81af12161414890923321e622c4297835b059209fc84d48278ade1b7424e8826a6df55e438d842f08264dbc5aa8b0b0eea0cf4b6896cca6df190cb318935121e1c6c36e856f119a1d7419e8b0ea4c7312c0ea8a470e5e498c58c81bf2ed64f6c395957d26de2c72a26c6dd2079500625c88a6a4c714643219663125a22e49318b532f0a2c2a931c6432cc6146438d85f90dba2c84905c4b90a0e15bc4968937126a22e4456890f0a724ebc3ae80d900e20cb40984c4b83aa2c6a13cc33d150d0756931920b069e0f040b4978b03aa09e43239669037e5b74395835f18963fa2905c27924c6075490583d70c8e59a41e081bf02d22a1c21a833d08d222249a09633029e485c1e094c50e56440e1af9102a417482cb348a86a417113c3239669078206fc0b48435067a11a444493412c66053c905921788460742905c72b150a0d7c888488b8dba4ee22a4c78b2ce9075693183c104f205a42fe92172f1607542bb8c8924165134a008c9c83ab1ecc1e081bf0c8e1e5c22792c10fbe1cc42bb834f111658a4204870d03aa0abc2a48c89241635a4910d7ab199d152632385990bfe59242a4945e83ab1c3491082b70b3255440ea488b881e108c235888b121e5e24b1b87588a9318d40b1817d0a91485e9318279242e0f5cbb59476af532aa4bd3c77515455dae32396dea8ef0f0439594c52009485e13c926328ee1ecc22787970fbe1cc41e0840f08465dac90b8a8687230e442f34a858e361c7c54252178f66113c3cb87df037e5ea4bd34c7f98fe37546e0871f0dba15bc90b57a98eda5ea4bd6cc952f571dd464757a98c8e16649ed872f2ca61c242c284b30cee1d02bd3c3c10e565e9c3bf904718971c6c38f8c4aaf4f1ecc22787970fbe4b040df86470b321cbc31a8709244216142a4840d0e820e44a599008aed71cac21a833d08ca222c4879789204258de38d9636ada71dfc80456bf8bfe4cf2b56c14f2cab191c0e755718c0a13042c084faa52b125c94a4d419932350406f94c0aa730eec66b54f390220492a60c577067e5b2a9e9c63f0dba54e49e991fb0b9a24749a9526384f2498ca3bc1bf28cd517e32381d4a4c7498cb34827908461cac628871f153650d61a393cb86be3fa2931c2790846314438f840f0f66498c1dd8d0319ee335c32186dd0ade1e5c22787df0e621d5c48588b125ce1f043e2876d227e18646c79652a4c709e42118c510e3e05a46818cf72da615bc67e926328022a6a931c72f0b0a5ec2923c58109821814a7996bea41715dc90552178a0e55c2905c49d24c537ce40287fa9157))))) (q (q (q (ReplayFast.packedGroup 6 0x5ad4677436382de06ac30386470cc60d2411781792dc61dfc02d818707be0d8c1959220869305bc0bc805b0356181c32386632a1e5a3c1a48549877e30421a4c16f0356181c323866302f25a3c909805b154605bc0d586070c8e198c0bc968f2a1e59dc02d8349093e346c2e58cee893f30fc24f8d82869305bc0d587970c0e191c33181792d1e543cb3b805b0aae113ca5787310692346c070957f117224241a7941e86c71e5c6fc83630bcd0d2661f8dd50692558a28ac6df0dba30a224fc34f2f39016e11785a1035605bc24f913f00b6181c32386630aae2a6c2c387a719ed127e02d81ab02de181c3238663093e14543ba85ef0b26193ca8b8aa90f160ed40b885870b0a343c69086dd097252da28ac16f0356181c32386630aae1e9c24f805b0a2a0ed454b858719b114560d5816f0c0e191c33185570f4e127c02d85490b522a742c2851519d2274c68389cf0abd145638d87a70c7e191c0df976b2d1631846a384170a2a1cec64d45a98a921c6c24f805b035618fc2f785930c8e484cb3b85a915561e2cac38413153116a638d863f037e5a2c54b454982de06ac30386470cc6155c3d3805b1552161c687449f80b606ac0b785ef0b42181c32386630aae05e4b1a849f0eea2aa44f985871a1e5a349e9814f2d0a069a24fc797035605bc0bc805b0c7e17bc3038647093e1c6c2a483af035206b40a797710b5a232449987088a9315240b781ab0c8e016c24f85a10efe181c33193810aae1c6c2f7876b0f4e302a2a4c16f0356181c32386630aae17bc02d849f0e361dac909950f2cee15242d4476b86961b7c9d645a992862514538855f14ed152638d8797089e52bc39893ab0dbe29b228ac63f25f61f042e6892d117248b224fc5a10efe181c33185570f4e127c5648aaf0de2145461b449fa4262aa202dc5a1045e016c89f805b035605bc31f85930c0e191c3318557045e340c38d87a7093e339c67b94bd2cee141c67d449f82de06ac30386470cc6155c117805b093e1e9c681871b0c7e17bc2c9864f0a9224743b5878b02e24dc43cf8cf7113e302436b9677096e029427f8cfb0936141ca1685a88ed71dac69e47a78c7e127436e88ca8ed759dc6a0449f80b606ac0b7863f0bde16843038647045e05e43cb913f093e0ebc0d481ad029e5dc42d688c91266340c38d87098f82103c0e94549837e17bc8fd89e32a8a31440a79216893f08bc2d081ab02de016c89f877f0f2e05e42f786070c8e198c2ab8df92012179c1e784b706c6127c2a481b72e7e24742e187a30ba25aecb2286df185259dc61545499bf2358c60f84e50a2b1b7c820449f9bf230bcb2286df1b261394820405b835605bc02d83bf076a1454a8b816f0356016c1df8515076a1684323877f19ca0d3c24f871b19aa411c0df96dd0e5514561d785a10c0e191c331855702f206a40d6877f029e057403885150eea1e7460b92e12a1e343a28ac79702f204342d08df90bce139c2c584b10a8a40bc7aa849d01be322202dc51500b615243ba951719ea05c41a794a88a93016c3ba854880b714540b7863f030e016c3848cd5119a3392384c16f030e016c28a816f07be061c1958c828a2b06ac0b786470a2a1dd41a7854919ea2bd441688d31a1e1b7c070950f2cee303a2a4c16f030e0f7c1958c948a2b16840d5816f0efe1e5c0bc863f0c0e191c331822f201237e41e785e706c6145437890410a921b8c82745498a92233468745498dbe308228ac4b70c7e17bc30386630aae59dc27381a7029e16b4a3888c50ba2042445c92e5124233b21b1cdf90f2e04340df87b3089e18d4a57854b0a7e3d54456842306c654b20d5c16f291214542a4921b02de061c0d5878b076a10cc02d8d0b0bf21e8c48d89271a46042444793f708ca06c420792f680b710cc1da878b0bde18fcab6805a8357338428a816f02f21c241d781ab1a461454bc68549045e35ac6788c911a1606dc06f849d03be4b6c2d44709af1a05bc28a854924361dac497978d0a2a152490d822f24061c246b7849d0b5235ac9c788ce8ed714542a4921b02de08f41a487091ade5c9c2b885f9103a01e43d3876b1afd24be497833b28ee2ffa497cc35125e36f461e8cca986b30d45ff85f91879145690d851527164f622d4c5ef0c7e16a202dc1710f16193c2f7863f0f46246c48e810910d247ec0f0838b070e038402d53d98a2a152490d8ce102e25e2c64853ada75a1e9a28ac549243614546488cf1263e34aa901c33b19211c2638485c5295130f621a94192d791c26217945e8a2b1e5c0b781790c12486c0df87b3089e52bc9018c3d0b3256bc324815f24924f6431a870909521454062877d0ece1032901c3bf2a1e304a61ed23302de486c2a492032a3a543c61e551daa3a10d466555638dbe03843f7520382de152490d85ef0c7e558c6099203029e3244a38833b0ba25af2ab1d21b0a92547421a8c90aa3b0d24234888911aa22daa53c8ad0c6906ae0af81aaa9131db4b789232a8ef24bc665545fa95250662e883f2a7df1e649f7538b876a33829b8c78b069a1b7c1dc96b88357192430196a1240e06aa3b5c9232b5e48543b5521d8f2e113ca57492f8c92180c0af96a1240e24ba2a4c5491549232e2fc88ca925f05e41e781aa8f0b18240af950b2d1256bc24a921c8a9305bc90d85490f0a0ebc1da936b02f2) (ReplayFast.packedGroup 6 0x1e6c490805908ae336c68983b502e216642ff86452ca606fcb4187b7163e0f5c35f900511121eec232482d8f36248402c8c8b19b61e2c1da81712f162a7c416833d07e520b62f785f91a2634142c3872e8f37248402c844f105a1dd43b68c8b1a260cf439785ff267a594c0a780490f52407c3ce879b0dbe3ff42348c0d11120f3c9a093a5163d20b62278797295e248402c90250efe52ccbae872f0e8216142a38c8b105a2a7a490c43500b2322a46cd50b2ef25aca467c78b02e20e1c436931725a6233a469d7a3123624940849317119f47743088656919b18f432b48cb8c7a22b62fa9532913f10d42198ca28e132b44bc58cc68a874e44493452d88d6223c467450b8e8252ba250c90d0eb5127e2e29452890f14b4967432b8a86179a02cc49f00b20cac67a8aa9036e10bc44f8d2b0bea18ec32b88e30212077c06f8c9480b3127c02c889f065633d469585f50c76195c4718109090e4b94a3f86030ba2339455784a08657190c19585f50cae238c47288ef021221d4973888f0e1206dc21784130f5a599c972947f260e5e6c0ef846707de0fc4284850b02da1dbc1b483071157218c15447098c860cac2fa865711ce4d0424f80590e12103c0e6814f02be2c641e093a48e13127c321832b0bea195c477888f00b206ac66a8709075e0f049bd8b188e131194382c4351909183e39080cd0c1e43ca24fc49f081e01640df92a2893f0cac0d587090c8617d432b88e72682239497387b300b2166424f88ab037e1924ada96df0e2a18d458b87c10e0a0f049d2876d0e5a053c8a248ab88ae06fc32495b52dbe0f5c58b8c4d07825d7a24fc49f113f1944195482d81be3d2a40ec6430f8a186429447f5921e24d2296c8890b8a14b2384c3df00b20cac2fa863b0cae238c47388ef021221a444787f50e1233923fac78b076a10cc0b881ab27ee0e2c23481e1081e06c418692f72f322ca22d5c6dd0bf2235445585cd26a50d263fa888c80b30d2402c85ab0c860cac2fa865711c623bc0848875111e33bc0db842f08261eb40ef846707e20c1c6474349865617d431d865711c623bc0848869111e0164384876b0692337a2d5cd2700b30cac3bf84570b56016224fc45727910166195865108ae0164687849d0fc640c436e84af0d5a410a1b1c56f0f4d016602d863b0bea195c471810906c6016424f8cef085e5864591449f80b60d8c02c877f0c7617d432b88e30212115c328849f090f2ca49878cf480b31dfc31d85f50cae239c9a088e30212115c32780591a4e1c241eb876b20125c5c4ef8b230f1610cc0b588a1090e5aaa3b5c3b519bd1c2622b86512791174e1da83c1162d16ae328849f8eea1f8c826405987be1dfc31d85f50cae23bc44788e523f622c447188690212239c22b86510fc641342b992c100b10d8e3bf805b0c7617d432b88e525ce238c08484570ca20d8c3f1904d093e349cb318cee893f1dd467a849f25ca543c2e884a1982e0efc835449f99ea51fca8b43638efe016c31d85f50cae23bc44788e711ca47ec45888e310d2042422b865107be1f8c826857320764b0402c83631a4e5c5c1a4c78b086605c41c581e108d20c34647405991aa01642d395170f160ed421991dd0f4a11a430d87510a5108be2ad941480b3193c2c985ad168216ac3b8848f094233944f8878b076a10cc0b891dd070e174c0f081b3036a0dac02c93a6835717d41da951082df06fc0e7405b82de06ac303805b02be56bc3238663267a1db424d832b0aae08bc1a49687039a06fc2078ce719ee56e4499956f1a050d26303815f2b5e191c331933d0d6e559c24a950b0c0e069c0bb870880b70cac02d822f19f90cae02d816f0356181c323866306920cac1b1c3af076a337cad7815f093e1522195c3490356191c0b7860706560d8c0af96872dc607340d881bf02ce103c96785a9885e10cc66a455f86aa565a1b1c32b0692016c0b781ab0c0e191c331855706c616142d496df1a4e342468d8cef0c861c6c2fc86dd0abd16a666f8d0918ae53143c585f90dba23621b1c32b02de06ac1a4805b0c0e191c33185570b520d8c38d8cdf1a121e2c254c5f92f410d8e6e08d5d0bf21b743c58af886570d8c0b781ab0c0e191c195950b2b5e057c99e964b095252ac384c77d0b971a44a11432b8692016c1958cdf1a4e4bc4677432b80b605bc0d5864724260f7c0c38aa30656323a2d4c34f067a2a3a1b1c34900b605bc11783d506c61bc42a4853f20051526ad796a102be01140d24363845e0d241ea816f0356181c323866324260d8cad7815f093f13b40d24363845e0d241ea805b18220d2c1b08fdc869306ac323816f0c0e05e41a496e300b6198c2ab8363075e15240d68d271a122abc038871b0dba323c55180df067604943ae881912290d8e0d5864702de181c0bc83492dc6016c1b1849f155e2a8a24fc3630356191c0b7860702f20d24b71805b0cc6127c2c28aa2893f0d240b781ab0c0e191c33181792dc6016c2ab858b093e349c321871b1a3614fc6848cef0bf2157e90596628a7f1b74619449f8f2e113cbb594af0e625adc24f871b0eb2242445c9720893f37042fc8c7e86c705bc0d58e4b0f2e0d240bc86070c8e198c086858b06c60f3c6f781a9035a179c0ac97710a7e18d43e691f325950d8e0d5864702de181c0bc83492dc6016c1b1849f069e)) (q (ReplayFast.packedGroup 6 0x4e649d745c78ac612e40758c3c8a2f10e441b408b80b2022c57e429d836e1eb414e408b96a617d40458a71029e057c0ae85c70c1202849a68afb183e022c5a98a7102be057428b85c7014218249a68afb084218f42fa8d131a36156c32a8c3311ce4dac46a817919be31a49e7835918212bee31e85f50eea344c68d855b0caa238c45c97852f55171e538814f0b8e50342b98c7e8b8f2bec5a985170842022c538815f0c7a17d46848d130ada195461988e9121e171a57dcb530a2e10840458a7102be18f42fa87751a12344c2b6865511ce23a446a890f15f6171e634871b29f1145e0458a7102ba057c0a78b530bea145c30480a1269a171c3ba8c1fa81a250c2ab91fb2d2624742f1936b075e0f343d1878b19b6156c66e45c78c7a33bc6898d1b0ab6141c32a88e311ca22e4a5c92e70b8e5e6c29c8c5701b20d5c0984517811629c40af814f183e30d4a06851718ff15e468245178c7a17d432791fd19d206dc3d68516986b18f42fa8cef1a12344c3d6856d0caa2394973850e98670ebc1e688ad0f16337a60fc08b14e2057c5a9863d0bea1dd46a08cef1a12344c1ab8425036e15b432a88e311ce23a408488d5121e2bec240974508525c5c38d86dd0eba05c4647958b0ead2bee3ba83cd07a25c5c60f8c1094e32d4c63f8b532e4617d40458a7129420ebc1e683d115f630d46198d471ade07346758cdb081e1eb4a154d4798aa313c5fa8c4d2e7e24749e74c3399de315c6198cde986b52841e697230eea5c5c6778c571a2610e40db97112f5529c65a997230c7a17d40458d471ac635ac6b78d0519d630d45384d6f8ae65c326b5cc5523fa314a6b1cd632e4617d46a04d638c0656d4b808549276256dc319846d2645351eb9185f50eda1dd4b788d418c7a33bc62b8d132e2a342269ec71d23852d4e31e85f50116016469e8b5319f21dfc89f8cfd23fa33dc30480a11a82053c0ae940d269a156c67d4d41a6de31443f1872b2df534f631e85f50116016469e8cf919ce33f4b9f88e52ae934f631e96f10c061db467c8afb2b6e33dc2a481790ada0ebc66b8ced8f1622b2045c05901162bf690d8d148117022c57e8ced037e108458f871b0ae65a049518b2299db2bf402c8b1a98c324dc98b894495fb022c63084210c7a567c47291fb0bea31fc0a78c3112860ebc1e18c6906b22bf46084c7f88420732630c5f5011601643f18c61029e30c4960953898c34dbc3958b11a98a4122045cb1101162c7a43bc63103a50a7621d829d082a1c741f888770f8930f621d873b26f92c46588808b1a29308e0b491eb03b52c46045863d2b3e238c0848ceb2c3210ec6454a718f5a531462a87c7882a1f12045d777187a15cc38d96810f8e2c8c61e97770bea190c2b9865511ca4b9c3e39739084a5c8c1ab88e3117219240b181d30c62022c1d791e12e8a12043e98df12f0a25a44b38b2116225192045cc3d2eee17d432185730caa239497387c72e72109432481d303625c8c0b1835711d2243c47388d511c6042438d8a7116322c5c4b489670f1605c421c946526a6078c58e80d9011604c2538d74507962bb436f875d06722c0a3e3c5f50c8615cc32a88e72682239497388e302121c6cb4081690f8e29c40a796ab186206441d783c300e2337c6118c6094e35c8c677979b18ad1f1e0b485f50c8615cc32a88e72682239497388e302121c6c53883af07861f1c0a7819100e231fc1dd8c6119aa5864ab78429081e120263fc64306ae0d645fa970f180d3186ba2840f0f8a504409847c7875e1924b9187c70e561db43ce97490b7a456481e4a718c9217d432185730caa239497388e70e3630c40a7972314e21f1c3b6924919d25e6c6294c3d80b22c6cbbb80592dda238c08491f4986f01a49574c35926e4c5c32948378c7a20da611c64306ae0d645fa970f184530ce3d6878b082a247a618c63d2dcd30ae2b793d2985317bca8343638eea0d8a610c5ef0c821dd4bd183a5260d307e2fc949097ff16ac4864b4182d205c459b4af9813e0d540d68299051e05dca824af5886605c49b948d38512407a467d22f0249218632087b78eea4c1a243c48708c91be637c85f5119a23bc44788e711aa238c43481090f160ed42198171119e234c8ee838b0f4a11a40f0876f0366015c360824b061a0dac43082268df31edc37c4aab86760492547c67d00511be62fa88cd11de223c47292e711c621d4084863d036e10bc20986f894ef104c9e64a718af24faa455c14f2a551be63d693072cce4b941f881df08ce0fbc3e2876f0df205b405c830706d20b14455481b911e119a0aac81b02a927c620b834308cd278e353820c93bf4e542354835829e54820eec83503b9274e2ac949a939f06fc97b49458bea23324a1c641168124e63c583b5296d24be9e285c29243190498347058dbe1b74618405980b21c1468c479b87824b32382c7050f36016468a8ceb0bea513c46681b7085e104c3d688e31222042443a846703be0fc41838c8a8f6f0ed4978470580b21e6c38287b719d6344c20987ad0c821dd43e189391916223c19e84668f6f1cbc02c879b0e0a1eda416c34f01c24a1a3dbcceb036e104c645931f067a2a7c943858501d63442382c42f0e091e6e02c89210f36115c68a85f5119a238c477810910d2223c64593c919b61e2c1da81712f251e6e41687750eda) (q (ReplayFast.packedGroup 6 0x18240d383572e3a59840ac81312e7202fc94a4b7396f61c6c5b952b3a5661abc354971ca567028430481a70d0e552495984c309fe1b2c31084252d794ace05083570c12069c34395492e8210940ac813129761bac05f92b2ae830d5c0fd81ff084a0be2343c78503f607f4343867f01420d5c99e83d10dd623844ca5615ac2a0822868c5f521a15ce6939927d0d5e13fab93d2e72add5c860db9782acfb2e745c29505173d59d620f8c68a85f141c2ad871b285e1962a84c575019a598ca848122a8b759d4b3e41f188a20714a2d87db0bca51240f85717854a499c11257158046008400b9464ae2349fc17f8212ae1f17bc2fa8d22a15b0ce4856479f8bea1b7432992d10f3d2a3e0fd8a8f24f95c36a46809f10be0a3ab70d6e1225a1d2489356e18e9a1d2c8d741618c060584b7056fb8ece0dc2b73cfeb0fa63fbab6ec1b702e210e40f156d5a6720c045fa48df8d36237c2518895108d5b1eaaf804724fe49f417f86792b6302fc15d4ed1ab623b42a53c7b3294d13762e285cf09b9062e2fd85cf03161372b62d6770de14ea60d281ad02ba177c0bb93a8ad7b1a1c34281d3039a18b40de92ef02ee1b2ab5dc1b927995ade0ae81ccad5717d432d568d8bfa0f043d1568b879a4deab44c6d106ae0d6491c8017046d5a160218218806b00d4067568384ae5732b40c057061a089ab3ecf991f3609847d2567b837207b2ad8d67b2b620b4c16a8f0eab6359ec77c82df2b6159ee17082e305ae3bd2768d67b1da23b3c17295b09da30b6c768567ba0ea3b6416c9088aceb59d412b8253200559d67f3825b1fb959c622b85d323ad1c3e38782b4acdf05d48ff56638c7615d432c549f8c9a18eca4f47838b3216743c154f78afa53dab22c457011558de2189308a91f15d4a479440ac631e2c1dc8afcac534c641eb55eb8f2e1f7aacbc36d071e00a41078292ab174b043cb82bb0e1e1f5aabfc0fb2cde188c313854f0bc607a2377c6a90ddd55f61e6936aaaf305d40f755758f661f5aab6c6ab29661bbaab1c1bf25491a5e01686970a4e551626a84a2aa870fec8f7553985da525aa99c06500d2179c0d183d6aa5b0dbc1b880190d0608ea9bac42b26e94e4e1a793932a2554ae38392a0aa3b51fc9828944aa2f1f842425511836e10bc0ef537383c2077c2e293728a7b22e4084853caa0f18f432c47c78c7a1f1a92ed25d2c314cae99583d6aa0b1574b63454b8c62152a9ebc5eb2a8536f62fa8dbca5c717b49eb47118c125a2230ac71125c5184e3098614a8db18fca3646bf87761afa4cfc497133d533e2fe94cea8b3132ca2c482982d220a2a32c1d728c94be66a092f8904f190cb3140db81b6209aa7cc63d1a1d53d61d7846894f70cf41a28a7a9037206c47754f18ad2504aa6bc57b2b7552f6370920ca9770bfc93f82f89da30b7476854b7a8824c1432c54b1828e5d8a9a2d34523a152a6357885e9ecf4d0c0c84eab9d56046c7b3549b8b3e16741b95287882e4a1aa48c3b108d15226a7a8d1ea90b4c5c466547190424d0408488e728e1520ea4185388313159c075873b03120782a3dc355053151de31e86391bb9514e03a9452a5a74c5c9699471ab3e18449e3545f80ee3422618c5f71861514e1db8196a873007401184970202153aa09c8b9021203840f081df0b9e504aa16c16903c150ae2fb88cca833053c92451ed8c76195c471810923d95056a9c8b1aa8230f0458f5401a2aa13548b148c78b06231a9fec49d27f93a1e0878e869a5f10ec69753eb8c7650e49b853d98eda5bc489f53d3876a10cc23453cf878222aa9bbc5f5195e32a431e9376a79b166ca7853c582d20f04a5453b194da038460753af877e22da9d6cd2101c203ac54a53ab8afe196a9d4d2010c691e0633e868f0f0147b69b88c86815747b4055487ba3be2c6a3d2c3b50bea05c4219891908d206ac37c878b187a0d2c1a287a50cae196c3088755275247723d2c78b02e2238c473810910d22354a3f81e107161e9420e80570d8257ac43d5217837e485a9d3c7ad0c7a23348fb87c491335c5c672481f903e22623e3c7ad0e3a1f1a9ccc343082e11aa9c8d6490c0227529c7cc032e56239a901c43b0872320a455c5f50dba480c2bc88e711564faa2f0c5e100dd4e3644a88f88a7b038429e538b878641aa9c0c71b153d14f6a3d85cf0a794dc60db9370992f037c64b53738c2219520c4c833021222fc4718188a6e3037ca6b5099939627349004e8f9d1e426412190c8a6c31b7490645ada97616b299ec15f03494c8e2ec9484a5f71b7c9dd52db837e58a2967cb1b07863022957cfad047e3f028f0d1e120154a8e2ab8136845b08b40375287868a119a910c2e31fd1486e44693172b75482e4888466a40715e432d51e19fde117c80c5145aa964e9430896e48b6f16dc9b085b89873016c61c50f3a9622232827c047042537e61df83c115d937c67208fad04863f026eac1310276160c0854dc182e210cc0f04d9380b634526c1c3b519b135fe098813b01b2155c29c4d6fab4a1d6a22ec05b16a1116622c845d1fbd35ae08492e49ac740ec3e9901c9a8f4c748064d41840207fc2014c7f808e5cd261ec4352611022e02c808b1a0530d602d8d9c986701c40a781a48117016467c808b183f194402d4b538dba141ca004afd82e210f49c64afb8d661ac42da4a71832a) (ReplayFast.packedGroup 6 0x129a05ec6071c961f84047939f02be1dfc7f68607011e392c3f0939f02be59a46f58a29098a505c27081790f2e13940e594750b020564323967d1d6a3f9c7f18f991c561a6424781f304ba043c7a18103017e03047e1863505921f2c8f982091fd63f6c41c86bd0dfa1d8446d408f8c8e0c4c0a781cf0c0e0c4c0a7941702c2160404d808f09ce59a472597130fc218b40de81b9037602f45478f4314525a441ea866b12fa25fcb37466ba8b64ec2177c05b0e090586189814f0c8e073c0dc81bd282e05847a1805d26b90586189814f0c8e073c0df81cd1c961f840b096e7282e5c4c7f38e05084e1dfc15e8fed0e8638047f483d505de0bdc1ca8fc31f3219ac7d841619c961f84189814f0c8e073c0df81b91fc238143bf8fed227e05845de43138626380c702c6470c0e481cb504e039f1a1dfc7f68313282e5c4c0d08e019fce3f743ce87cf982a1b846864313a82e392c3f0860709ce13b4ad7877f06263fb4316913f1f1a066c0d081cb0f9d0c4e303941709da56bc04784e71c02392c32381cf0efe05640cd81a106263fb23e7c4590fa2179a189cdeb0bce1e543e887970f9e1e4411c8fdd1fc20c4c7ed837b2a813806a0b8e4b2e26181c323805d0256580c2738581017a073c0cd8e01020603046f587c89c0306840cd93d128ea476498987d12bfe179c7018e011c0e38141be93e8ac070174b018f8c817b02f40dc8102ad1f5a3c7cc560f85c61a84b07569385a2416ab09c6772c255a3e7e182c91d6959f6bd48aa6a27f44fc680566f82ee508ab0ac775174102ae0af84bf0d2202aa5decbbd2f5632b42178b90977b32bc2178b9282c3058421a842d17862f043ba8bbc82c344fcb0a40ab82f25a3c9bd815f160e05841e780ab034d58565e7843b1ad932666528b8b08723262aa0c8991941422683784ef08a941be0bc817508a92d5e0d080a5011a0a44289858a83cb07945ab46c988d204540cb44e38d92138c3785061a0c2556caa090d4a0c341bc84482c520c147ae03a85f123d65862af9d761237d414e12c824d20a555e623b916ca6fb09fc92a41c78052071cb9b486f89721594070937c87930f24437953ca71b4e34372534f83424d3a94dc0312be24a6c8e3533584f64cd2a42c2f120b94d3e020828702525d62955d2ab2b594c0e35082e32b9947de1e6934ea1e715cc32c4937a90a24da452c5f30ada5e6c3b9d1f72b4d1cd687984668e2f4bfcb1b46ff876a10c42324617882610b4232408582d217f41e0864f08661e2c9e98af507e62214444888d0c2e186c30e81b32f321dcc3b7810910d2229404281e107161cd438b83170dfd4b1e2f2967b2cca1f7a930c60703021e5c2299475260655e4963862d0cc6179c2a2926080db01b411b53598c7a17dc8799358ab1b0cf42168466aaff51fc3d6841302124c82a0bc607282d534e0bb808f23fd064e0b583bb032516de90385b6a63b191490395769a8f123ca6944599a8e4c7422c8ffaaae71becaf953398a3e134c25143ed917a40341f083ed1f914aae1cd92aaa66b0bc410a48bd87c20f947e543258df60aaa189c3131fd622f47a94313a66a0c4c1928fb0a66b3d0c1878f3e8fdb044c75a415782ae4ce2253cbf52daa080c0abd58d05ca0b3c76640c98b4e07cc351848f266a08343f680c9094e055a99ac5a7266a20faa9ec76106d14efe019961500fd02e605c885101da203c42b539b844e00141545377a032409c2378feea6b30ecc9ba534d876654f2959c0eb250b05c40f050fd8bf64d626ebc10d00ee5d1a6e6c14f27ad372e38d833d2d9537262c2957e9afb5bc4ad786b702be192430181a52ace1cba583c6030f0a56da57cc15f2b1d207e81390fd1ff1129e40f84a68d0f3a0c26a91728a2314442aa45ad8e961d448e04173814218241ab86872e8216b41e881732cd6107c0988af91baa003403481772d7a54ec4de84fe95f3003cbaf453b89fe49cc470417381420d5c09d8587026216b41e89641079a14ecba0860915f24efc388939b034e05cc6098b072e72003c6ea4b07960e08cc4704b0789d654ec02694fd05f92be62d683d12e8206741ab80a1026210940ae96bd243e52ea2dfc2392e7a4a122d6c0a123fe5d040bb85ad2c8218246e545ad814206940a791ff02f205dc2f181672cde14ecba0868706ae182457c8211041e55249a696932b22161c21291b92402074c36b84810c6e59d421485ad17de375c6e68cd12e4236122d6d2330b5a2fa402d8dc88b5b17bc2d6878b19c114ee95980a106ae1a1c02a91ff02ee059cb3786092e8204ec2c185bf0bea0d5c09d8557026203640d2814f2cea2c1c21291b902ba48040e984810c6e10a432a88e311ca042445c91fb03c6186c0db93770a765034677453b8a7635f2583c5f501b210948dc815d2402074c31b865511c622e4b3e45bf80aa2abc5d2816728ee0d5cb3a813b0aae04c406c842509022c1c21495731af616fc6aa557399e616fc0db8d4f2f063282959d74101421824b2092b302ee372e1ab81312e4610940ae975f27e5192e283859311ad16fe3d6864b036e5b74417810911c61954a7385bf1b9655cc6e94b079b1235845838ddca567028430481a702ba4aca942d28504721b3427f52b3ac825d0434380a106ae18249599745137a13fc262842527e604c4bafc0bf29755d16ba096bd8142)))) (q (q (ReplayFast.packedGroup 6 0x155c026808f025e59a42c2812d0b4a066c68b84d9075e06940a785ca84f359a4b50801304f113660bc8177065a13640a7815d0b7e28fc6e18a3d1bba480497181d3081e14b226cc32d039e07340d881bf081e1b2c6ec8dc31bba2fcc6b085070bda127425c863f0866118c4428887111222e445888a913a614a43a184d88d970cb445386cb17d6356c3e48d80914f2f946aa8d7b0f9310cc5b188268d97164c321864d0a0e1b2c44187c90f5a2f023e4c8b90a0e164c32194b92f0a32b2365c6430e3622bc4968529104e12746b8419bab6e069c0a7819b1a2e172e2df8dd91b86377425c85ed0c7e4ffc97145bf9a1a1c6c692864329fe141c68f419b81162e745d3832d0e36066c485875d0eb21b745ea873b1719066e8fd89431741023e02694171c961f84047812d033616960ba84ee8337066c680408f9c961f840478d00828b1c4430396492a16172c25f408f8ca2392ca0b87e1009a023c2c081450b4a016c2d4969102ea2e622d4d50f06c1169672587e119f105160a7815f1a0233e4681805b0b4a05145e48d9f0e364f444c187ad1acd16965318aa30e364f444c187ad15690516196814502ea13bc64384a181b25b220a2c05b1731023e3038e4b0fc20304a0b85570c8e19442c589cb0abe3404250814502be023a0a2ce4b0fc2505c2ab8d010ca212840608145011f023c3d38cf88b471bc4144828b034912866c5805b1789051630386471c961f84a0b85571a020304026832d2b5e5b8c7029687093605e40df8455028a1cc467b86dd2b721282060c76d2de244fa04cc17503d101360608099009a392c3f08a9b067e321a2afc1b927ea05d40f480fd0fa203fcb5392ef039d030604c804d1c961f843038647282e272c06096691396505c2c285570336366c6d78d911b421c6c3218507097209e46d385ed093a229c3a5893084f359a4323860702be56d45838e05039a06fc0bb8179273e157c213419b81162e6204cc099033619fc0fd81ff0d1a1c9417e89a2833701340cd834f04f1066e0268e4b0fc2181c32394170182066a2afd6f12d4237a4a5994b50abd067e19e8c4683370cf45c280d18116324a060c1b927ea4d8c3e693cc81330d14026408f9b2e016c5e5404d811e0134060877f137a023c02680c10efe3fb4a0b8e4b01a20134047809f16ae056405281a10522026404692010336181c0608647033e37ac29dc6350f921f348f99382833f067ca4d9310833f067c3e68deb0c6912be9988d1e833f3f747f08fdb06f6226467140d18c0e392c047804d0182026404687e10c8e073c0e681bf084e0344a1196a90cfe07ec346872505f903460df81b90efe026404696350cd60344882819f2d4e1f4488a90990b5225fa068c9c513de0ed484c40c1814a3812026c08f1c961f843038647009a59240af96f1097e52ac0e781cd2eba5d5434881bd037e48042138de92ef5013604794170aae392c3f08607018216fc0268585155e14ec03e80d11a2d0d261a4846281a3343468f8d2d1a4a141c25c95370e3612744958d7e80fb44fc045889909ca0ed43c58ba71742169c2d285a327110136047877f047a061c0268f43099259f477e8e6b016a00b4028807d0ff6201406780d1057a1cac38f9130894f58545d342f794c6016c55d4145a93a5a643ef404d8efe3fb4303808f1bd6505c2df8e4b0b161514514854101821f84323913f05ee12bc35686af009a52ac0bb814f0bce1f2427287d1037e16a47f0404d811e181c72587e1227e16fca0b858b151e37ac2a28a290a825a940608647009a05740a284a70f9101360269422895f023c3038e4b0fc244fc2df94170b162a3c6f5854514521504b5280c10c8e12bc37486cb02ee129c0d2942305060132253c19d27521f343d984a685ef16fca0b8e4b0b16151c04786071fd61f8489f8a8f1bd6151451485412d4a03043238fe70e863fa43959769170e1ad417b932d039a074c9d4819d037e179c3e884a6970f52541494a8f8efe26f67f6866bacbe27ba2dfd669282e16040608bf70efe1324b3e8fec8183023c72587e10c0e191ca0b81b927ea05d40f481cf28ea1f443e681ad2d4e16fcb3485811bd654cc31a80c1020916fe0ba81b903d24fd4b5293631bd607942c5453b8efe3fb2272cb95255a2e9c5d297a51741132675a810f1c55129e7f083138b5205845d4842d170d05862158431171102f688791130e864442047c08f1c961f8405e860707aa06b40bb939f02be1dfc0ac815d282e3fb40b085bf1c5606b42f181612e720c4c275953b1d6a3e647ee8fe31fd209642938c0c862706b42f197392c7e14ec7f389bd096a1a6433d83731d6a3e647ee8fe91fb63ec417186c106fa4a6a0b0c6f11c0102f672587e10c0e023c9cf815d017a084c0ac81fb02c25ce494a80b3057a49fc93982191fce3ad47158fe31fd200b42938697248a03520b0ce4b0fc2181c047939f02ba02f43238161227a49f433c81d32e2206fc15d41619c961f84303808f273e057405e927d0cee057c3bf9417039651d41898deb145205847f64313811e505c3038585026213246f58a2882c359f475a8e2b021e3d0c2a28106817b02f43788fe70de25d5c60a8d0d0dc23f9a05ec6071c961f84047939f02ba191ca0b80bd2c6a1e5c0bc8deb03a628a427281bd098a4fcc33f81fd03fe1a3447082f90e4a) (ReplayFast.packedGroup 6 0x26c0ba84ef01b206e426585f3039e18dc32488af123e195447188e511724b9c49589032b9614e2481d3d1120524ae68f95cb1a2d247e2b0856d1a2114e68fe85391a41240e67588611a3122be32484cb1a4a346c6898d270ac222ba38bc04d02ea06e469493e32d223384685878b076a1c5c0e748f58d120dc238bc5f90c6e192468a8d2b2ce6348a250cd292e1e5574bd143f593e627dc97743b187ea2aa20a6c63d1a4d026eb8493e3013623d40ba84ef120603f425089cb25de5a4204dc8f502ea13bc48180fd0942013422b809b13ce4bbc052d3e32d21026e22b88f50c1205d4277890301fa12849fa81b9014a4bbc96c81a7013600a40a6838d2d21029622b88f50c1205d427780fb129a26bc9f189c10762029448f81a702be278431c87172a25247e0d09690814b07f430481ad1f66029410e8994876318241d783b1035a02944ca48f582ea13bc07d8903009a4fd421488f513ce27444a689af08964f8c2bd89cb13820cec49589ec920701349fa849513d656bc22589ef27a227dc33589cd14ee272247ad3e327a24fd4225817509de03f425092ef12064f8c9e893f5089605d427780fb125e18f447a8a9b19ee335c68080c10be615ec3c588cb075e4b643018cfd23fa33e247ac17509de03ec9fa8429123e324c5538d0d0be6233497f88f4925f112c6818d2d01f62aa49f1842907eb343c64a83f529ae0cec9ad492b876a486c234491f82ea13bc07d93f5085224ac54c8a9708261eb43c583b5123e1db4b78967c92572514477888f11ea32146418921876a4dd2481c17509de03ec02693f50852342c6488aa519fe33c46708d291a5617e419d84130f160ed4231888911aa1e8c3b696f12ab923d619d965908cd22ce277801d00460412457c5391a36342425c85f9009a348cad388e311ca239c45c92e711aa48b445797a30e6233bc90e8cde8a73190c3ba8d1b1a12141c25c80592c2a05d427780d90a7222e447195bf009a5572457cc4b1242344a453c8c51172274a41ad35508a21ecc96344db86ae12020c8d395031d062e26d814f031e06443ce818a905f4d0445947c9836e20da3d3d47d03591b2e3c296a08d6f1ae493584028ce31e44b8545cb840207f41d145bf8d3655121b4c1c50f6611442044229801200141be83690ce208a22d4c6c30dfa0c649cd45a3a4ea213c91b866f11e916762b7855d197d157e74f91bd09aa469a29dc0331da914b611a96072f21144e354872489cb104cac644a182ee51aa1d4d3c10cad02ae36f8902811f10b4623407d8826105c635404d8156345c2508ba51a5a392c03e8aa7011e013419687e10c8e505c1af8c93263e33cc1d4815f242d128605586071a5a27b4725807d154e013419687e10c8e4f449fa92610abe422464984a11a3d136638f9046875306fc3238d251a2e34b41d48d1f0b0234342f6849d28da20bc485941f0e624874671944119250ea607096c9192509e62098d2c835340843a19022828b2e9c2098b96815712a40d480ab27a22e72055c145095206a4047804d065a02ac1d44145895206a403e808f076a2e749308cda8157191ca0b86070b32057cb7884bf028a1db40e78763037202ac13c43a989b212a40d4808f009a0cb41d48413173a344c9fa87750c8210a45b193068753136425481a900fa013472587e10c0e2eec6b9926106c234cc1d4878b106913660d48d188953016404743f5876a339213ccbbb17c62ebc5e9842b08260ed436e892e8353023c02681a902be181cad78647282e5bc435b9567034e05e40ba8d7d075e1db4328805b065a05140e781cd037e103c1899211125d06a6725865100b601f4047804d282e1f84303864704f2160426c81a906c107965cd849d174106a63bf835f03ca168c90b83a9035205e483783132c2a48448c641a9834e0a1c0d443a982ea4b6414381a683cb1dfc2ab814f07520fd49fa81750abe13bc3e681e50cfe1a3439289e10eea1c6c70743f589ca12a21d4c15902ba05e43cb9635079e5a540d69771011a09c4014851307520eac89e853b07ea16741ba44e586f2139226cc2791c96194402d86070c8e27cc2af8ba684f3392c328805b00fa023c02687e10c8e505c2c5827909b20de41da878b0b525a44693814f065a14b42728d2127ea13bc21497ad01b2541446181b9111e498c0e945a9811e13643c583b50336392ca0b87e1009a023c03e865100b609e426c858b15460de41969691029e16a42728d1b09de1284bd645a98e360ed41968ba127a24fd421496cd082633ba296c63f2d391366026808f00fa09e4328805b065a1364551852d174206e42779475193a0364b648d528a5b2fb49f18d5c89b3194402d84d9174e06e4a3a8ce489b317bc72587e1011e01f413c94170b161c6c3ba84d927a206e4a3a9691029e51bc3d68cd489b3392c3f0804d00fa505c2c5865100b616a45ca42798ca2016c0ba8179172a05d4328805b17421e2c1da817500b62e9c0cdc63f0bde16fa03ec08f009a0cb4a0b85571c961f84303812d025e59a42c285a50336059c0bc827909b2022c29684a9076a1e2c03e44a997622eb45db87750f4d01f6045807d17da2f5c38d84a880fb022c2f7863f00fa2f6c2dfc71b0eea54846c6958680fb01f43d3452d97a62f745ef8baf0bf21b7425c864d0b2624e226cc6071c961f8413c8647282e)) (q (ReplayFast.packedGroup 6 0x50414fc2d11d5d048e1338eb0810302040c6814105a20b1410d8122810308f40a082d10df60b140fb821b053e0c5c18a80810247384c75a827d1d5d020604088f9112a1c7c2df408180a61a7c24786e50e9e1c7c2df8d47112622743c492750fca2004af8808100fe05ac1b383bb02460e1c435881484731c542d7418d89aa00cc38f88de828306347e389d71f9a169c10d8f970e2a0af40a0823904f6253211ccfd70d3e132c1098215001a011c0218eb30cee1abc7c58e290a4e3f444f0889310563f5c60682511f5e08e41bc838f2c163f120c6c9d70b4e086c7cb82bd075e24e41098215008e010c3578f8b1c5258fc7e88265031a2bb249cc21b1f2e1c540a0821b1f2e24e47e482db1f8609fc7e88fd70f761e746964939847a275c7e6869f04363e5c38a82bd127205049be948504ce3f5c7e88e290f3a28f475949e1807a4a424ebc21b1f2e1cb615e870a8b4f086c7cb82bd0b4e1c2c7e645a784363e5c396893913c209ec13f8fd11c52135424d89d70b4e3aca4f0c93904363e5c15e89e126fa3f424f0c72d1c52086c7cb82bd247e3f3426a8eb30a4e34124ebcf8b1c523f1c0d2818d163924e638a894c8e5b1c54396894c91fb010c109472d84363e5c15e905c84370b2c1718eb282830af493b95572aaa08f4015804b00861cb449c88fd26fa099c13d89d71fa63e3c8168aa1207a5d247dd81f7016e123c360805301021fe493a87e52be205041bc821b1fed275e1688f8b1f9a3f447e38faf09aa1a5c0c68053113a2004040472d847a0af4756892f1d863af4709937d04ce09ec34f8ec11d623adc26a8053031a02043fd88950e3e128a2d7c9d71d723acc1678ec282df0af40b7872d059216ba0b7c16f135e0af44c1905d11fb38ec1688e288fff010cac4472d9f2e0af416887fe82df0af40b7872d05a20b243ffc72b1f4d1cb60b782bd1f2e16be171872b1fa5169e15e955710be1a5435a87fe82df260c4d7816f0efe275c03882bd26fa1cb434a86bb0ffe16bc13d847907ba4e7c30488fd05a23e2c7eb8fd11f9a169c29384d51b6523f6823902d15423e3c2d38db3019a2a8a3ffc2bd26fa00b402389e1042608f41338a3d05a240f48168aa11f761b0402986e511f223f444a87ff0946033403f4a3d9fa63f447e68faf0d2e1354360938c8b5f01c40d285ae8e5b0af49be89d700e2217c99a925b034a012c2d7c5af05a23e2c7eb8fd11f8e06343ce8b268b5f06944ed90472e9240b47c785a716d105be4d782bd0b5e555c39689d7241e11f4213864902dd1cb635c82bd0e5916be51e89af057a29dc56786492e5a2a3c574937d0c0216bc5638aa105a2149c7e64aa1a07a13548164a77857a033453b4a8fadea45a42da4a778c925bd442f86bb0b6a56bc3008b5f00ee36da51ec9af2e5a278615e89e1008e217c35786b5042609ec4ed49e1808e0af41688fd710be1abc1098fd104f61e747e349dba08e524c81e49d793ae3f4c166901293af0b941688fc893a34134821879d20151cb6bae872c937b26f475982bf1d5d26f616a82c31f2d26be4a68983857a1caa4a6c92f127324e416e82d11f8524e67e982c31fd124be75a8ec3058a3aca30fc1690bfa0f0436e857d00ee187c87e492b8f165e6226ec4dd21f9247e2f7877526ea4864bd146bf82d61afa481d39508c122beb5084b0914f1a9c25294c304111dae0e6969908f61f6238bd44b039d14e645392e289433f8423e900c88cf50842f343b1879a0eae3cb83aa81830d6404f8130814b05d4026809b014a4ccc67f40a581360134052815f029e34ac9f18ce10182247425040c19a4647ec4a18d28813702940af93f508520ec404d970927a21c5c0608cf719122744684853919d2522ca738a9d11de0cec44784670826343a060c717013602940af814f0182323c4d7948b150e15a41fad40b2f5a324a060c71727a25c24052815f029e030400d8021139627841fa89c708261eb4ab089ec8e2f4f8cb8480a502be053c00e802313ca27344f789c507ea17ac3c583b52a3d0306b84809b014a057c0ba84ef01b24fd4214948b018233f4551833b0ad21c5c46188ef2bc10306052948b013603043b5855b153d1dae052814f29ce23948fd93d7291603040af967c81835c240ba93f5085213bc06c809b0ad2539c477876b014a053c47291fb01824f5a3b5c33b0e2f20644478469024a0ebc03891fe8137026c05289dd13b6522c55087170aea344238bc09b13ba05d427780a513b63234a458aa127ea112c67d833b02be346c1d88d0701b210a4a7388ef111e2064555807129ea47fa1d8c09b076202940af8d1b029e526468843b182ea4ccc052815f029a56fc477888f02ea13bc06c88e31172572c1d88d2d13ae27bc9e880a527ea10a4a458c931a0233cc55384130c2f0cec23343b1814a057c0a695bf11de223c2b084cb27ea10a422593d127c6185c68189f313ee522c1d84617814a057c0a7940d19fa323c3b5861719dd02960ba9333014914e62ad8d04829b18e40a640a582ea13bc06c80a5013633ec0268cff27c65a4467b85391172238c2b095bd1a0514e6ae58cf8814b05d49fa8539014a240c0dc95b31a11029638b8539115e05d40528d0c915f4fd431c88af123e341468793e30ab61dd46c18ced19b1247e0ba890388a65a42457c09b02ea029468345398e2e) (q (ReplayFast.packedGroup 6 0xe24b218563139a00540138023003a06a44c089ff2ca222cc4a9896b069e27ec1e096b5140106a64e685632c860e241f3810d08560ed43c5864d069e222446a9341097a06a451d896f185217a4b248a3283530ed430292ed1166191cb5d868b0cfa1f2c3e687251ffa3f840d488d307b512f624a849713161814026896327721e8445043e787ce221c97384bd1556258225ed651145a209c51d43e792420ed44dc89492ca228ea1c4d6430ac627344ee8015004e008c00e85f50b360f9c2b383891166196c47188ef111e12f44bd898112820d3c286c3b508d112f6084842f28fe53c44a943898ace17d432d88ef111e0e2425e83c10a1a2804215864d869e11a2286c4130c7a4e4a25ec96b124225e21f3c59b2c8627342b189dd021a022c4c683890ace5aaa1c4c4cb07122b6c580438991ca4b9c24686390f6e25e450083c10c72164c477888f11ce4d0446a88e310d217d4326878b08564ee40b588a1269a2344980846907120e1c13184bd07ce14343f34b0193fa25cc9ac8a3695fb569ca738a2a931b02944bf497b802a009c011801d085210ac9fa89808b37158c2cd898d12f2590c2fa89cd13ba159c32d88e302120f0498796430bea27344ee85670cb623bc44793e312f626e62169308931b590c4e6856300b2104c3d6849525ae1db43ba881727c626222cdc59b092e1824514496f8f161254490888911aa5e8c614876d1466205e300924e82eb05d49b547a180e25142325c42b155d15964c5805b1459158e4f7868f0cfa158c4e687e30aca1decbba864b2a4628ecb268a328c971a3c33e8563139a1f8c2b2877b2eea192c51386dd0cd646fa325c9dd139a158c2b285671b7a104c31e865511ca23bc973888f260e1dd44dc456593ba159451c8a25147e159cade88e525ce209c51745658c921594b2589688acb19241e089eb115627520eac7ad0c9a141c0ea456393aa27344ee84b90aca205c39985630c96022c36e899113121e844c3464b8c9a28fc4c68a35145e1eb43218827036e192a437c68b0cfa1c9240bc04d0e66191cb5d8015004e0594b4c45658c8e008c00e85652d760414277967b0bb61f349764565809a005400e80a92eea277434780230cfa040c39996470ef625bc2b2898d132225044c480770dba1dd474b45658aca25749b489608acb4c3c419881702d206dc217856500ee038443794470e9604924b7c68f0cfa1decbba893f12f225d44b1897301c225bc3ba8f8095ef0b0c76449a58cfa005492d8157134908e62fe83c304712b6e3009648917b1dd45084737ac5e555cb2945c7836e171a399c5ff2c91165e80688bd1fe516560db94c681d35c7c4a440e58e36042431e87ad0ace19340db81db01ca03a4a4f977f285e16542cb8e090e661cdc01c94fa959f40647ec83e51ff122ce0ba88b29577539455144df82d2137a55ac18111652abe0db94e49557209c4ac49b9ab1a26e250fc7b30c8e06fc9e64203850a5a120abc20302ad21562ab9639143d0ab621f885505592a3e25c849d12612a1614097349507044470946678c8e199a540c5bf039d29feace927c94ef1a1411d922894870eccb1b482f82d620ba51ec3b3076a2bfa4ebd6d70eb124ae4958888905f01dc2fd83b3105e065a49cc3c1124705a4bc544dd80ee1b742be93531246249490a92bb09b924be1e08c5a92070f34a5648df8c8e42ea46bc4b90ab20cf439d9789284a48b244eca5d1502016c54141d591ae55ba0cfc04d033e31bc0cf889d18a231d438d81d512062dfc6e48c710aba311c39d833d11be1d6448592e7104e319c2289592920707540cf889d011631ca0eac19f18ea1c6c395889d18a229fc1a793ca833f22740cf81d491f317bc3ba8b3c91bf157406c96cb188d075657b8c512cd2290c1a7872b16021c6c57f88df27c62bcc1da83d72205067e44e96690e5607545408c51033e2a149e541d58e56181432396772cd231441a78c55120623e46288c7d125e31949f18b8303aa3202497c34f0c8e198c2ab83b308d222144449413170606e4640934102d64fc4b1949038c8e315462886510852240c640805b170606e49f1967b03d631942ef85e5085631b43d99665295d240eb348c5518a20d3c39588f98e364f2a46fc05915b5227662986050fc24bb244ac5fb2695078e0b480df112a078a3cccde92aa919d62f6849d0ab212e433a43a79f72096c7ca43758d061e641ba83a6912b48bca7b48938c76523a435c90321f9205609d81310a8e042a400d0531cb51f9621e92b28f1318b40e945bf809212c22d3c16b28a514f657e952f28810d9e0d1819d0bcd0c7611a960504661a14006850286371274744429f81c214f4a79423980ea06dc611421b829e4d320c6d34326990506105805482471c04a1d4081843605041688eaf01020504168872d1d7902060a082d104363abc040814105a23b040a082d10e2a0af49be892e8103086c0a0829f0102135411c814105a20b1475a94851c2502060a082d1058a3ad4040823902820d9c16882bd0246084ca428215001a384c33b8237031a3ac2091c2d1057a048c75d846f06b5048e18a831d06363ac476295df1d4502060a082d1043602040198eaf02460b4413e8e1282470b441628eb48103086c0a082c505a2020475a8eaf0d82048a040c14105a20b1475a808102820b4409183678436) (ReplayFast.packedGroup 6 0x1c043a049e580a2045403f49e18b3212c2407c84d101e03b24eec2c11e1d0b464ee82d11dce0b3c77a42d185ca0b4486a49dd9df2436c166910a939b273416a82dd0586419a4e6c9cd1db20afc77849cd858a0b5c76649bfa4ae31fc2da49bd877a30524dcc5992e5126de00e802302012696a4c8d0c934326842bb857315892686560857f1b69147e28f8f1f2336148c8d2451f8a3e46cc2908f328a3f147c2938f28933f23549a093b29247248c660451b8a3611524ced2331a51266e00c801f02012646693849d1a1d263658f8add00b62c9a4c5c6c32535261e41d8205806208124c0c79708a90a9e1119267054d0ffe37e831907fd25ee37e8319016e0ffeaf4926705510ff61ff83fc92ab26f4b474949838a534218fc31f136e0cfc4aa431f867a0d3c4a440b9863e02e24b9c3131931032601d80c892e300dcb0749418ade25024b7c5fd2df124f619f893c8f0300fc3c041938bfa064a453c03f114d0ec60bc83b092db17fc98e496b8d3e4ce20b0c43302c1259616a968292b70bd4395453b80e214ea416c6a313c109de13b961a8c531264416454b8c52152a36dc0431509031606286da86630cec1988c508c2749ec34092a08927124c30942318b9608c243dd7a310f525662fd8a7092a71c34bc049418bde4ff249fc5ef185524f607196c88fdf15743f748298bee20a2490c5f72289234e07194c091670724b7e48558c7e53fa416d43900a9205e2fb93a48fcf37e496747b78eb65694a7347a1836e18f4209920a8f27192425a47818d4e50241044729a0fe0944828470585ae0b747574247848e1c148f8826104be3972382c2471cb242ac13190b8848f091c3828249049639da382c2471cc609448804247848e093c1268e688d2739f4121908483d718d42ef81ea827f04fc52a857716b9140e0ff800f004602fc2814675a06a149c814459b8d4257522c7d03f0ad315a43a3874b207915a67f487431fcd15860c08792861f0c3c7de83091f5d0c3e18783051fa9142e825903b0e8a4122254c67b27bd110e9aa85e5265106a60bd836f1fe50506210950c81cb050451d4055888601540d48421002a009cab181cc80ab142c0d489ef13ba2be407291b900aa5904b2f84a9147628cc516899d1446190c3718674895306a457c89ef0a1603948dc80552c8236f4b2f83af10aa2bf447388d50b1e170a072c1a915f2142c21080e503b227bc4ee8023003a040c254896112b62a8c2b4869289531a3c33e8af90ef6597c254450b943e06a2221c0e513de142c221805b141d142e4f7865101ca1a2c33e87e30886286c0458725141e16349f6444381ca01644f743e78c0a4bb2072c0e51392287c4f5897f0b365c244f780e513ba0f9c221896d1406111c4fc878b07761584505863d0dba4342221c443268e1a2c342850a87cf27bc1f38adb2cbd15a62b4855b12b10f9e56d81a913de277421083e712f225cc4b8855b0d275bbca0643e7888e27bc4ee869313fa28dc3c583bb0c7a0f9c4564693835227bc21085f52dde50c22cdc97f01ca166c4e444bd897a28822cdc65126aa1794287c7e328b912362fb8a4325fe560a1edc26104b63912177c431261906a64e480e581ca590a0a0c775146503a60b491ea81cb0bbc1ed89dd0b3603a42b38495091a1a2c33e8725028205a4b5588e311ca0424973947f127a27ec500863b01ca1eb42874141836e25c44b5843902e25e0c4b240e981d227742cd856707b60504177868b0cfa5aac47188e502124b9c0d489710a0e18ec4bc872529721c6c6fa41a993ba159c0db81a9092a1a2c33e81692c325c7c0ed842901b21c142c487250d2610944d595a1208e205c335469387be1a2c34786850cfa1ca4240869306ae1f1c4d04729802a1a2c011867d079649f4b8e82b913491c16345867d0e0a1ca44d590348e0b0d5c09b40e993ba166c2b383db02820bbc0ec8023003a040c2c68f4d01c224fc2b396ab11c604242ca80e88b3705044f5458f8dba1b7c4cd414183520f6c328805b0fc205022b1c9730eea25e20a0c7330d1e19f43bd86472a325dd44e8904302821c1225ec775144d0bbe1ed81a9092a1a1433e95af097a46e41e886eb2c821e042b186510cd60bbc8204563892a56bc0d484bd23720f341d789dd13d619ac4f28639138a159c67644bd87b607644ee8023003a040c24a95af0f0219ac4a884a981c23d521f3c55b14550f6e0d483db266e0f9c1edc97f0352008c00e8447131a0f6c22596492cf612a402a84bd09020d6408244bd881e19ac4e289eb12d227dc3c583bb2b3112a60d493330bca112c25489bf0fb912a633e86850dd606a4437844b26660f6c1ef80270d1e111c1bb8495002a007425480a72b22163c56184bd230e46ac8a183e1135610948ba44bd8dbe267a254c1a910de0f6cb24844b07be009c347844706ee1a2c01182bb0cfa1a14375868f0ef606a4b3089ab21be11ec4ed43db83520e262ed933283530e24b2189cd07b606a44f5805b069e12a49e2897083530f6c08681a9156a25fa1f3c9870d161a3c33e873313221dec39289890eea5d3a1edc1a90712590c2b183db07ce4f8c4c543e7aca22ad44a043db80b628b4b28895883530e24b218563139a27740d483db00b628b4b288953076a4bc4b28896087b70384a888109110a06dc217882d069e104c9e98a008353)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ad22cbc9cd0b2d1e56159966d018607a23bec5f50ca91ade021826b042518ae15a82b30cf221922ddc7990b690afe15f82d51de5165e44b859705c65a4a2cbcecf05963b9a248c49120e11586873905f058a4202250c0b714424c0a248d1110596435a20dc41b211e0afc876441b858a418a1fbc26d24a90ec6b1d90d285af0ec416b82dd1c290ec672882d51c3509861968121022a3aaa0a0cc5d068e2aa2091d04908fa3fa201dc44507ee408401d900d083e531201dc445007608f41fb90210246103c0a0826084430df47f94141888a08847cf926d02810c963c5879e8443111411084212019098681287bb0272317412ac0110901088622283f720421a8401d823d0246088201dc44507ee40841928fe100761d4480f403b8246111401d8f9f064a3f8412a8bf5083e40341fb902108ae0f7c2b086ad0d56406c81282090f76106a12ac23f04ae09541304325888a00ec7cf8123076211fc7fe832500222fd2192c25b04820964130d01f1f6a57f4719403b888a0fdc810812308ae0f7c01d832d076211f4250826105ce3f2c35b8ebb016e409419287bb10f1098601d83b1088a0cb425083f72042048c62e87bb092100ee09184451fc200ec7fe8481083e2fd492a8261203d00ee222803b08f6409a248d277204900ee222900d1fc20fdc8108491204a1b6c35c877d29665d74719856100761d0480f977d1d76098c08d8a6c89231eec60b833919290fde222872b083e0fdc7cf82ed24810fde39583b1088a107c1fb901f0d52124424081390ac3111437588490f2a52ba248c01108fe4ad47fe82411f690fde222872b083e403409183f708fe3f8412b869d0443115c1ef822087ef3ff4240825b0021048e22285612042048caac8123088a158481082bd1f963aec16182cd09425c2c2dd8490824711147cf81231f960afc16384a10761048e2228f9f0ac2408415e8ebb05aa0b7c7f084a1201a1244960847907ee048c98a88ed1ffa3fcc4e88fb506fa338a2b0c4450ac23f842cb900d05ca3aea2cbc44508fa409a2b0c2dd1d750ec62229026874f1abc3754375837e102210fc6cd2c02087a191c4490761077e21d81de85470a8c1d38fb285470a8c80182411f490a8e122824f1f350a862bf94e923a108869448206843f05e48ff86f0835318acaf5417f8afe1d7201dc7af0ec61f7a008c17f088a06a40bf846f08ee0c8c1ab8353065a10a45368bf9180e2dc49b880df106220cc9a0885b08923014008803b2d82266c10f81cd029e08841508aed12de3052150cb71180a05c460381b70852304ca529701182108861058e4b02c9087e2bb8c0c80773d147a38f4907ca0df4193401194da2fe46038b710892301406f899713260dd41b783712a5a5bec00f8011027a266c344875f05763d047aa8f3f1e720a84151821f044200ec53f8f3c80771a9401d940286eb112498941a9889605fe191835706a60cb41ba847d035229b45fc856116e205ec96481c52b264bd49858aed01b20fb42ed817f17ee4114609857f23a223bc40c812529ee01c460587b308864be42a384a925d515861a98bf906ae29b40d4837508fa0c8c1968c0d182e1c6c2bb9045182630542fa953f11261cc490e8c0487db100c94e8408863b15fc2b98a7483530dd4191835706a606a20f7c59707da2ea41f18fc4835329b45fc8995180e15840f78c050f622dc418e8ffd177a06a20f7c561180e2fe40f78b710f631f846098c150afe077a2b0cc0717f210dc21d8c0503de2dc2266c57f2a69077e06f81b703be4c14b5543758646109424241ef82f606040f7856106ea49ea191c7d508e611fc23c83530f620f3480c84cd0f6614b419144cd899a3fe41f08c068f630d4c1ec835308f211fc2398c670f2e1f6431286330f621ebc89e81d105765c145678c0698cf4b041ec47d588fe5152191c35317f211cc23f8479057a115c80c90271f820c5419183211fb2412c7ab82eb05ce578c8248fad1d920f7c94493028127024c0d2462f8c5e1f542aa425f98ce096412f907298cf440412a907e98cb18f44138573294530ce04f83592e1a0a3c3578296984716ac4994a3d81f659ea4b9c1b927b525066198940912f273483a90db05923be2391c69f1846225c3914313862625cc51e8437087a2ee251ecd2f175528ae5158a3d18c522ce15a88b3056d31563f187da922306dc217891108c9312eb2992272d7d30ae4ef8196929311444a44c238d3e00e42514bf7817e04125f5cfe51c6e046c75f4be58a8e162a18cc69d04ba471a154c6fd06320aa25efc251063221121ffc0b704860b241ff4845805a21125ebc0811d863f4c1648fa6872f0e5c2f346758cea3afa5ead4e12a8e17ac2f88b6a978349a49018b94977b0df47da4bbb96062fe41db8c8297530fb47f847738ae61dccab74b878876324a5c1cafb0e492dfeb7f95da96af4a04b184517836e145a59ec6ad0d5616d24acc6dd12b12c062bf8ab283c710ec0f14afd82f255f2579c3c116512b16b6187c4958710b42188cd4956b10b45814aab886a10b45cb4a85808e0862538c435085a2f0a52ac431195d294e3168621039d28ce1ef921e94570f0451e8af293fb092c4fe48738496294c4fe484b90e6212a511c01723dd288694f960894171a941064309861257b24ffc283043127f6360968093f3316c3ba8c5693d7) (ReplayFast.packedGroup 6 0x1e6c5d34d8182d2360280dcba700b63462806c6431a2507960f2902e9fef022c5d34e118232047c7084ea7823a3a9a7f9c081208d3fc65cc8fdb80b633e27ebc64723b2176c3314fd18c825e5a61acc3517a13ace7598ae0985717f41e0816918553ab60408e3a80f33ab403a807916b13ab6563807b14ad29067568a40863300c412e84d72c2e0c626d8c70705d63f4439343c590960f121cec2ed2a550e6e1cd839c86df17d4449414982920dba531cdb114c52786021927c89e3005ca8044e389e2011437689e12b82138a053c041014d3f561718f129fa709b43578fd28ec71d8cb7f4fd38d9a1baa7e8c6770cf2587411b45e18bca17822cdc59b00a6585a55ec4cb0b2124ee3638abc80bf017c49d4fcd8002089a7e5c0531f3908567188eb9023a403a109c215042619e4a924fc58fe63f127e4c6d12c0e08dc00b92c123dd3f1689e91ee9ce3134c4d04e498afa2682400ce49100242d2724ce490486414c83d4e499c9209047384fbda10e3924132907a9f73413c0e64fb38fae55d43874fafa75a2e4a7d2c70d28e53e7e2ff899689eb55448f744e7a84213ba06bc4e709ea179a069c8050007034c00180d6814f4f9c0534f9d805a01fa7cbc11f1c6d0ff62a083fd2b613e3e0dd81649f1b392c1f380ae9f17213c2d4458b8996162a259c4cb09653d26086810085930b247a44f819e92546cae64f49806e4a4a778c4f71de13d160d080ac9e8300c4afd83189e735694ac1439d873a179a2bcc57f0af13cae1f48df313c93c3e13e92728fff1ad417987fe9dab02d476a4efda99a035a76ac1131da93bd62d1883904113bce08e85212bad203e15e949680af02d44fe8057101d3bc6363828527a915e62b9857890ef188c43b4eeb8342073276ac4d11da93b9e09785909dab148434d95d68af315e456043e9816a0fa2767c37f27f536ce6d98ba488bb11745714df58d8237d26ddcb250766338255ec54724112a2e33c97249447288ca034a63ab8e36ec2b78dc488bb11745ac40e381c62a2c06f80eb1579038e5318bc901c62e2a61ccc39188135366a6805b1abd3af602d8acc9b0306dc6c04eb3968e016c5a64ead94ae016c5284e8985923c4a735c7071103185444082ba9cc70cb43ae86df002139763ba96da9cb7209ca81930e9cb32f1c38d8bd098ef31dca768dce861349641844b5d8e363662573cb5d15ce016c5b54c778e3a1c6c63b4d6d9ada022c5dc4e459b5e022c5e84d738102404a16ac2d51f391b5680986d51f390d7e15e835e95f72bec6b94e0f91fa084c02381a49c130af47044d9d8e3a1c7c6ce4e099da2061457d9252928325049714e058e3633e26b4c4dd0ba235a2701c47f2031380638d8d9a9b07360c5db4b3d8b324afcb4f85e68f472cf437545ab8afa16aa1d0c3a105290fce3c583b507e5150e3c583b50a861e8a2acc559106520d61e088349bf3119490c968c9b9715746e547a1885e1e826fac2432535375e2538ba4912f115c42d44a183f6225a165c2cb0941326609695808f1318843c4496b88923262206c7b308190c660188318806700cc4b549658d3a25926dbc12d26d917e696f9596831717e40c54085a6d202126dac4cb1bad23e632088f896cb2bf49ce4a8396ca235c58a44c9984655ba08ad515099204545414db387822b726cfc45707ae174c7fd4559917e15626cbc3b51729360e2188b9297eb33a49b48b9a8e6f1c2c39b48358d7e2224b1b41c5838a20d22acc5070ab1126624b849917e9360621781dc9aff46c4b58475786aa04c22acc559287d18663ab94271216186499d4d7d8b322bec9384d118ace3442677c71b19dd35ee2fd88249ae749bc3934735886a0cbc39a46d585c63ae20f2c1e5173901b62f386d500d935ae38f871d1ba10cd621883352921359e6b38d39086232b24efc3b313be4d326b3c42d085632826aac79708a61f763f187dc8fb711443ed440d88a207142064d53a5d22332344c6830d110e0689c90b50702451a699c5c51ad51fd63fa87589a5f4ed431994748d131a243a04cef8ae61d62412c3b3104a4d32562c33d0e362b12676c3b52c6d32fe6b190368b9b1734a3041ad843a43020bbc177035932661e692ca83c706dc0f14c818ea240ca2a8c5510b1931f62e894d498eb05c42e34c71a9ba4eaa637c57f296d185e21686169037206ca894c6d8142596a633c11b1fb92fdea20930527552fd62aa8054977b0cfc7f64ba9815e39f2567d3a30ba24e2a53fd3550bca517253ad11d09aa39b240dc34f1035288697f91d093bb2774510908705ca3b5a510c2e105c63c324eecf2b213e0b7c8bc49cd848a39624dfc30305f22becbb649bd8c8a17fca5a8b3d1895266e0628634932f37a44df97352de9264e33f95a3189525be2ff975515f6312a476c73b2cf1225e0ff818505f2268a43cc56d2b7521961de8b16875317dc1d447e78fce475a42dc7e7164e26f468046278c4e102a424c3d129191ec63118627018d0b4624b84990a9a0152160d06105a21ec416082db20cd1ec683a82cf20b50b46830955b05c245ba162c2d1058a1ec416189dc8f630b1487582d91de10b1616d82dd058a3baa3cfd2af1fdd1586109804302610ec62b083b08923020480243b1876241b220dc41b0921024e109904f01251e660408fd28e0b1e643828fa705aa3b0a3cccf992442)) (q (ReplayFast.packedGroup 6 0xd8c5e541079fb6340207bc7e101c60ebc0b7810701ee4f8c1744107926a1f84323816f0ca2013417b8c351d662e6470289731c76041c03b96771b16016c2a5497385ea25cc2ff8d5692e75d5417a8c231aad041e71d8ec3021e041c7a844df8c8606dc26f49358e5605bc3f08c511b3a1944a1a82f691e306c49f848d395ba016c58f475799b6016c5ca4515953e016c52f44c980b62e9a178c60729590ba6a0a91d681ef181ca4040e381c659a402687e10c8e05bc46985ff2c9213240dc86f327c625cc0f58d7d2b660f5c2138993137a5acc07b80f30fa604c43ab82e905e208cc49a851511e236ba49ace7722be3c0c872907f07fe42e2478ce012e9630b2264d6690a3201343238e4502022afc38d896f099206fc2118bd718a11326722872f0aae59a428c85ff0c8e103c6b687c101161322469c04d0fc205bc46993e307ae2d8a469c16f0fc2038c3bf913f081e391455f871b11a6108c9fc48d39ada34043d688d2895f369c6c88cb91b4212bc6cd48d3acd2022c5e28d0717951f065e78d911b4205a42e38cb882032d340458ae081c71f840b78d0301c64f8c0dc804d0fc2191c0b783d716c617fc6be8e052009038e0b787e1153605bc3f080e3084631440df88d30e3a191c08085ff15f650d2080c0e3037e191c0e7816f0fc2108c628804d11a61c74207913f2aa24f9c3e08935121e04045fa8d6507ae4874398962d022e044c70948d38ca230d238ccff11a01038e3f0816f0ca230d4026816f0fc2346c1eb837907ba109c15e86470ca2103c58d82f717ca23c4178828904de359c2ff872f0aae038c5e78bb9178e39645c584c911a659dc5e440e38ca20bdc3238d7f2cee041c0718f511e7a387c79f8f4f0e3237d26bfcfdb0a9738042a58d909acf44fc3bf8e3f1f563efc82390410d4237d25f2c65105ee191c08a8d5717ca59dc0834be58e5e04544b789bd17ca163a6b2d13f0efe3d526abd13f0efe38fc763811b1fd9346e3f0816f0ca2346c61acc351b5d346e3f0816f084e0af402686511a360bdc5c08bf511e20ba417880d9200a1c6c38c8e591c02359411c8eb71f363e047e34d1b8ca23aca683c6dd1cba3f425ebc73717ad319ea1091d897af2f5c6fb83f89847191cb5f81cb1af92ffe7f08ebb023638ca5face2f1d6e043c7a34abf9b36022c5e342f785ee2afa5c0ce2f18ce3ada57dc59915f52d8e89f96d2967f5124ac945158dae51ec28a44c9978a13245e348bb93a6207445d4af38f164f720eec71d068a4a1c0ee86112f29207638d92e71afe20723fac7751a25157659c8363167d12be39d8a8e838b1c6c38e8b8100b231e20b7c1c502de079e02696690c8e103c0f38b27163e0bf458e856f037251d46e481eb0dba59c45908b032db22c620f3c457009a59a4323840f15e606e4a3a8dc903d659c4213834903ce34146748c891a0e1c6c2ae8827067a1cec3fa41e78372191c0e7814f08ae01341eb96711b921b740f384af06c6346c46b8c8e895f344cab48cda83cf191c6e480552cd217fc4b9872f132625bc4de81c301ee457473b81e70e3601ec3ab8c0c8693343468b8d1f095e324c6b3856f097248b419e834895e759a43238af3133620d45fa964507820d8c2b78b971742209c2ff8c2295e70134b348647037e108ca62872b039e053c5798ba51b662e6c9088b9d16fa24fc2b7834517421d742ff8bfe95e759a422b808b1a1a345c62d856f068a40d47f48585025a52247a84a95acd2115c0458d0d1a2e506c69249df974a3604679483599d64da45ce416f838a0134207816f13be06e4a3a9671106a291c58f8b19162e0d3c541d56f08562d8a41ac457038a0134207816f13be06e4a3a83d72ce2191c207895b15322a7c54b883526e9256e207834f0b923f74444895b268240140e7871b029e345c0c98cda94ab1dfc7179009246259f43ba945e93bf0bf44cd80590782297c5ce8b97106a17224cdcd17174a396c679416f921a01340b782fd95ba0164593416f88465314026872b1bee38ec0df864705fa132cb3b819f07f205bc76142fda462016452f80771735070e0dc81cf0de607a40e1812d05f9249e0dc9654921b191c0f5481d91624b9c40e43f987f2266a41ad727110d0bf66be96b303f607fc17e41c5809a0712384c2bd084d07160e28d2c8a9701dc71d439787320e5a26cc90d0eb90b2eb34865116c22a0c6a541c58c8e2bcc59484d927c60714b3481eb059633920f5c1b90f66114422181eb0a9659ea165c40f1a1e222c493888f0596118c19e8c94859710ac52a41c588ae13649f183d703722bcc2078b290bfa191c30f8599038a0b2c0e7814f13bd0b2e22b86470b32071421393e303721814b3b8d7d081e38bc8028709069e01d42358fdd110a222417482f111721afc75b8fc71f3635446ab810f2a0a0b2a384cab3106a2a5230fc45727c60f5c2fe8af31bde07140dc840f27e2408a26cc4571fee2ca430f840f1652191c302967709b21c240df87b3084635f44dc8c5d0e6e03145eb470995e619445d3805b259a35e226ccaf3081e2ca43bf901f08463174395870917c6129c26c4a839b922a0c5ad47098ca2016c0b487089a972d8402d8aea8c3f2aa45d3861f1a1d277e7178eb71a96277c412811b08562ae2811c45707ae1dfc579900911322ca44ef8825067a10ac657501f99ea) (q (ReplayFast.packedGroup 6 0x1dfc39580cd18ba27e4a6291c2819b006c212872b1bda1dfc0628421081e0334093818f038a479c99b8ded1c961944b3e8dd72af6016c67981af16d237b41f38dbf2af6374c0b485c7199906be0db859303aa347a0c7c0c5003610946f6877f0e56049c0c781af1ad6470a0d7c01b0ca24cdc2648126831f34b499b8ded183e375a093c0cd0036109406281271bda1cac3bf8ded02de34f2093c01b018a4cdc21083e71c962f8c5b08db91af22b440b4957b1b8e171c66340cd803610943958127019a063c3908ec2831f049c06680c500360f9c33385571bda4cdc3288d2d00b6375c5f68bdb0e3e22d2093c647018a006c9768421084a0f9c0c7872b1bda1dfc99b8e4b024e05bc7f9418f8baa06bc387922482df344c3ba8d16824f331c5f18b611b72078c6bc401b824e063c0f5818f024e006cb34865103ce30d4045816e83cf063c06281270efe01646eb904c831f0314093801b2af659a432381b9039e053c0c781e7095e049c00d9669018a55ec0c78e4b1a5e475c53f840f0691079e6e18dd91ba23774669873b0a71063e093801b018a199c97685db09de04ac7258d2f07ae59a432381b915021dfc0c780c52cd2049c72585d303ce45540cdc9911a31006e00d819b03d703147258d2d1a022c9c0f5899a8337006c3288515033607ae3bf80c51c964b040c784230e56031472592c107ae59c4a62916683370314328901b0efe392c21382d700b6375c5cc834f0e363fb417a91c28037191c0628e4b1a5e0f9c00d83d70336475c9188e7c8337191c0f581b9018a0f9c5408e4b003634bc17b819b07f1063e89f818e83370f5c1d2819a87f30f5c1748b62874b174c1d28b29162e2c6448f8b22874b0e9424e975315450e963bf8e7322a601dcb3e419b87ae33dcb688d0f14aa066a17bcd05153e5d4c58f42d79a2e33e468c8835163d079677f81e522650b2e4eb846a85233a3470e85271d390796293911c8397091473041c38e3e2d4a0cdcb5b16b22cb459c8c2116a9063e99582e922d9059e3ba864118520e944fa40e380ee17ec1e080e2824f0314105410782d22252080c3b302d610ac43540e38afa172426e86dd0b9a2222062c0e30fc20314080804d2cd22d145a386511d662d346e48b49169e23b458440e38202031432387e101c619440268b4f1d6629345a3801b2cee2d2449e8b08820303143f08107031e03143f08b99024e1f84071810703361cbc09796690a3225b40e5864712de0794213814f0aae26f40c385ff2c920314038810127c6070c3e982e907ae059c8b28e010e36362c4ac8d9483cb031432387e108460fe4628418f81163402083c0c50fc2194408380c50fc2066c5cc86470bfe038c2d08127030e03143f0807103724f8c0f5801b0e5e35f417483d7084e132cb3b892709da13dc15e814f2ca61db4bae94b30e82063c38d915122ca52141b09081047a229a0c7c18705d2366c0c78d3e8337049c06287e11732061c9f182e91a0233f467c8cd70f16066a0e2c641201906562ca922f05ad049e3f08d03018b031402682fd0fc2071402680e3024e0314b348647037204043798dc927c61f4c22887cd07ae59c421381cf015a0d540ca896f137a459438d8b1e838b049c06281e5009a07120f2c0c5024e038c25c82cb16d90716575964516d9065637980ad0522010402a81b92aa20594273859f2a9a04ac33c868124de1ba487f418f82d6061c2fe8195257a21ea062c2f70a96049cb34864701c6103c0c781c50bfe14644b7872f0b6e26f42ab812f0396163c2b487cb137203144a6899b084631cc63d88bb18f107160c7854b05ee049cb3480e3287a266c2118ba50e56071454a418f8fc2152c17b81272cd2191c0718071081e022c1e081e50b3217fc28c896f0e5e16dc4de8557025e053c0e5858f0ad2063c3e58821104618d445c881d0a0a2f4c29b8bdc83cb1dfca1e84a703c90bde0c381270c8e038c038840f0372040421493e32ce20bda2a5cd2d01c61f84093840f01162e9c1e0864700e206e4080842905ef1194444934127e2063a093c04d024e291c17b8127154d0bde20781270a960bdc3cd8a9885ef0bdc0938a5e8a97103c071807105ee049c2118a5f14f630aa093c04d024e2c9c328804d05ee234c093c34f05ee038c038840f0a961694093842313bd049e20780e300e20bdc2a585a5069e345c0938c5a8b4b0d3c1e08c2b0b92221c44488d526824b0c5ce849f0aee2074b0a41278aee0334093881311624b9c307454b869e0bdc0718071081e34b46158ba685ef038c323804d0036181433184ed27c61f8420783d72ce20bdc5238aa927022a9c54f8a9711f217f4321878b15463cc4ac342f7a7c659c40f581b9081e0d3c17b895b163e2c5c5418b1885ef4f8cb38840f1652339469685c905ee187a278cd3312590fe62cc873707f2165a25cd4170256169200dc1b90036007438b401b83721c5c278800d0036017427342f78d7e222216bc56b25a905be17b8bc6820359ec0958fd681ef5ccc59440e381ee59a43f080e302de194402682e927c62afc5cc8fdb1a1a15bc08085190b0a1dfc89f90388203013417493e3157e59a4328810117323f6c686856f1c8a190c702840f1b4212e42a58423243a3144395873113a62a3c49886191172369c26a89090e6e0b5c3ac454b8f8235b217bcbc5179e) (ReplayFast.packedGroup 6 0xf341d785c3079a2c922e1caed16461b7c3ba85c323b5175667a8bd516322e5c0b485d5156e48cca678c248bab18f446688e72682175454c43d9a3a227a4473842717b5068609c81a107b111d656a8b6b1bb631046c2847517dd1a0e49f8bda8b3f47ec48e88b688eb10e40744473836e10e46388aba83431094b8081a086db1c4490041a187a2109401d81a106da11cc0268ce088e70db4239804d1a5111ce1b6877f007611d42cf847308fe392c9349233232d167e3bf804d07a2304c5d18aa524660d3421c87ce88eb01342cf436d87a2109401d81a1029a0ebc1b68a9710f630121b6c14d0b9a0db45538d2529962e921b6c14d0b9a0ebc2fa878b071e10e43ea836d18e22aa21c7c14d14be129c1c7436d8f1617d40a683af08720db44568c712cf90db623a857f154629b4341836c88eb11d43bf857f14da59f488a868386722a1a2e6ccf3180e481466a41a186ae5c8c0d0861e8b3f2efc6c2805b1ae9157659d855d168514b62968bb30876327a296c4392e5d12ae57683cd1809107e877914087db17d436f93bd27550e3e2bf88ac86db08f43ba86df226e4f848964337a3a24d0c56742b1a502167a04bc097026204ec2c189ba81570ce41a68a908077237c01d401f8392007c1f6403b815600ec0df8139083e0cdc1ab97232dbe0db422083cd26f212ac0a3838f05624a941508041008e0c0c28988e086db0cdcb91841f06ae04e4b2b91c907b219ecb5b927d0f8d0cde222803b0272304c19b83cd06da192401d8ae7093f2e8c0b48d2900b648cca678acc866f00ec09c82a106da1924312803b027214b41d7888b093e2e3c5338bf117662f845f483370f1617bc36f871b0aee5ae224fc05b1a9a21ac662436f846a08cc341928e86db107c3f9431d97e2373c02d8dde854330e45bb403b815600ea0d6cf330f763cda055c4472cd64c6201dc03b174e02ac1d7836e833b05a40d688b5198d00ee3b580ab033a0f342208139083e0ebc3d996572582487444a836d071e11fc39885cd00762de452d8b6f16e60c7419f953e8077127c5c88a69067e00ec15083211f61127e31e85f714be01d446683a911ce053c46a93412b1e065c6eb849e8ed702ac0ce8441075e1e5c618814f0ed502ae0ce83cd01562ca22e9c5f5243a1cc419c86df2b0615cc6b740ab883e067422083cd02721eccb2b92c1243a22541b6847f01561736b919563001a010440a40ab8e622bb409f85cd2a0e23a448780ab1175173652b8a4514a217d42e995a6835b18ec0d6436fae465b7c0a7863703475b9440b419d833a061c98c419d833a04e40d18c1d166e35446b0863b15f20ebc2b988228347067409c841f2cae068c1ab9723239219ecb9287c6834711143d981390a5a068c5358b9315d62dec5f9821d15f2129c9db877f08fe433a0d1c139034631146018a7906de30ea0d1c4450f6614b41ec8af9192a10f410e85cd0efe4edcb3e81a2835b15d48e641a3887a06b20cec19d0272068c1ec46718c7a54c497d41a388fe068a29ec41f0399068e20f96570ce205640e6419d827214f41ec9723083e1834b5b8173033a06840d18159027604c4b2b87910b125a9c07a47cfa22a11d489b453d82720ebc1ec8af90efe14f431e87cf0bea0c7432a88e711aa232c5378bfb11322ef2465c78b1852304229ec63d083e11143d9852d0a7a169c43dc57f19c6208e2fa88990dbe19542e1d2d10b85169e41a877f15622a24b3e8aad10f61c6ca9d91308a7b169c29e93b7192514f63c5853d2f5a15fc465453d8efe087419b853d1bae42c22d3caa30b4e2a4c4118a688b4f1e2cb779520880b17dca2084050b4d22ee5b68b5f16260ce467748b581be0a8244ac023002e003c00f81c68f9f2de460087cf1835222e6208bef1abe21ac668487b8dbe0ce4895486b887a08742e68822908b2d5c97d43f987f2410a41ac339069a2a22411c43d043a42b240eca6100b62ab2409cd6119a61f3e21e803a80db05e43cb806d06451f36bab87ce838f35040e347cb8bee05a43fb959e8f8f0be418182b10e491f062fb81691ece567a3dbcd5115664fac6514795887610e4651476f95ca1b6457147379ade195a391d37119411c5e64192fb17f11c3e36f83b922c51b662b695bc86fb402c7fc837d1f810c3e18793248c6b1d0c891461fad8e04c230cce411fde046c764449380e2477c3b793b90d321b5c3c5816b129617dc328888b0db22a743008a9f28f21c6c2b984931b1d183e679935119d117566798acf180d0a8603a834d05410fb615783ec8ba723a419c890f19dd173623f90c28b933cb4782879d1e6d07c62218b3f06d106be0f881ae8b8b134c77940578222015a2d2c01b1ff5167e1dd8af285d359c41744595821a39222b4c6451f3d0fa601683e8845b060c116454b8036073229cc643158914de0b5892a8a3319144b7421f843e588a282c1871b69137600d8fde899b094442244c98a4e1c8a25cc3d1186512be121898a82ff0cfc0bf44278c021afa1fcc47f1fcd0f260409020874b0af44aa8e790e090d261f785c502da0f2416b42f78c7a354a16bc63d05ad0bd62b3873b0f6d0b5e49b89f483d7114c9fa41e780ee062a0f1c42b076a11920eac94525fe4e620d7d0790f2a17947d9418f8eda5062093c63d099a1f1a066c5f70ee5031663087c68037031400d84251bda)))) (q (q (ReplayFast.packedGroup 6 0x239c9a088e3021205a4212803b152e4e8c008848118d205da0edc1050bea029c32480ab084a2b7c5248b37119a2c14471810926e21fcc5954105814e04140ed838f0c920f64535438f8c92297c2fa9351119a239c2138b9a83b7029c1dd803b20160e3c21280ab155206740ed80111fba120421487d31052401c3a593b8871f0eec2fa86490c7a145c4668c310f96238c47288e7029e22c446a86bf2b1e124c300860e820b02ac56e80ab165217d4466930502090dbe85b915704a239d20d4c7231a7106760d4819d002105de214942d2c32325a082ca4b035204fc3388010814f02ac212803b06de0d4c00880a7090a1114225810502ee173423a8d5e820b109401d80a7090a112c222838e814f0dbc1a980ab084a07349f38233014e5544008803b08ee11cc296967b266605ecaa981050bb6178c2f281650c4a1f7c02380490e7e47bc2a384fb12521f34ad48e8f20fe15e40bb452d88e60dbc23b80110076167c29681771ff9167e239838f86de00441a980ab029a1e1c1c787110baa1dac2e1447386de11dc1a980ab084a07349f38233002200ecb2b859f24810e3e1e183b9162d0dbe0558425007612040d4844b06de2b9c55283cb1a521dfc91983bb183244121b7c14d0f0e05345ea85a715521c5c07b83f90f1611cc1c740ab81562d9c1b741a19a5202940d0436f86de34a4b8481a086df5c241b794770f0f2a9c5d2879519c50dbeb84836f0bea169c55487171a322e9c4498c948e2f2edc3db8d3a8b4f05342fa85a70afe1954472871719be2e5466d973f19a91c5e0a6857f0caa239497383f90f5a31c46eb87c68b4f17d45518a9f14be2a64ac1973f11c90fe66428c6f172d02ae055801106de109401d85a72e120fe469485cd82ee14b43bf92332af2452a1fcd709007610942d380ab00220dbc0a683f90b9a2e946718d2517822aba388c5f5029a2aa468c85cd174e4fac64a43f98bea05342e683f90afe195447388d525f61c5c0ef8b9487f359f43888a968157109401d836f0b4e1dfc240844b07f20a840bb80ab133a44122d3d6f10a924bdcad195a101d10fe60a683f91552169c3ea8d608b4f3394240844b155205343c38ba687f305342d383f919c61f56240844b174a1e566378c9287f3169c3bf879511320fe47f647958902112c2d3814d0efe1e1c6eb8b712e362e123c3c5f518e217322d3d67d14da169c553871187721e2c8578a9e86df0dbc1a981a886df0dbc0d4453d972a0ee45d2436f802200ec0df84252cae1ecc222836f081214f42cfc2e7239212a41514177ad5e34a2046c08d02ed14b62968bbf0a5a32ac21e8d368a2b090472a44bfa142458c12c8e98880b006ca8b41a9807659d2036c32329a61824afa81a900d90c6e5af8b6916b21b8418d43f9906a0cfc5fd43ed9746364c69443cb9a9a2eca1b6cebd14cd08e621296b683b72d040ed81b70f2a2ca403a93c710624d040cb85f71a55076e5a18d871a76101465741a19b262e8a074c15f2a160db201dc03b014a111cb14403b847206841e58c1503b608e40d083cb079a00ec07484250c8e44f41ab97231bda59a41fc40e9879a2c9c6f683af19e62e945538d25170e03a20edc23903420f2c1e683ed17e6377c5b68c450bee00ec6c481b702d20ebc25f8ad906ae5c8c0a7881710424d0408488e703b6196c06c92a2897f17dc03a87f723a10fb611c83af2e46053c1f68d2918622e921f6c1a1079a2c9c11cc23907da5c8c0a781a1079a0ebc59485d1174e5ba468c423984725c8c1ab81a107960f3425f43ed84725c8c1ab842503421e241e5803b07da19240eb971503a652ec3198515079657e4b9245159cd65c721f6c3ed2e46053c1d7851517462e845ce8573281914566188d92897f37b4b34955107f34f9c7a2813126ba04ea1f6c1a107960f3457682392e46053c1ab842503420f2c01d83ed03ae52ec32481d30c661e2422489532bd50fb61e683af16461dd42cf89428473068425f83cb182e06841f684bf0a2a191c01d8aa919ea2e9c1e5823901c21b7c1a683f92d8a348228ac3cd0ca2352a25fc3ed1bda0fb40d083cb0efe12fcab58c10897f00ec0d083cb097e1c441f685150f5a1e1c25394c9123a4b9c5d086410f8f1efc38d8b9c8f0f19440b4805b02de533a28ac6510a291c465cb8c0702d25c64a678a98897f0fb40d08651079a234a1f6c4bf0f0e1c440d083cb084a00ec1d783ed0ba32fc402d8dce87db1f1c5358b7b23a20fb447385d12e551f1e3248169227a1f1c0b4864911561f542bf91d103be4e3a3eac64912c2257c564950b0f2e05f446c92bf24951f1e55c87c7184d12fe3c387110c9206841e583cd084a2964577897712f21b7c1a683f9227a1e5c25f478783421e1c1d7842507961f545d183af084a0f2c6c987d58c7a1f5452f8b7107da15fc63e47d5adde30c23c3c1a1079a2c941d781a1079a0f2c31e87110c92109489e8aed12ce25a452386df069a41ac1fc8787097f12a4378860111b212fa388c1a107960f341d7871116521f3c56b923317e24d9c62147cf974e05a43e793e5182e01d455447cf954630fc3e3d3a326864742388c03b03420f341e583af0baa1c443b59233174605a460994cf15491dae3b584a714be2dc41c785d1299d1dae31e959f0f9623943b5807518225cfc606476b95465cfc54f47118796) (ReplayFast.packedGroup 6 0x31ac631807d085635ec57f40e398ba038c4a195691192317c49988608497316462e8ded0fc2092a12acf890f763e1a125c77f13f2413211fc43b188d07c631e84131221038e62b81f101c6372402a819f0996006c4c982398de65192071c0e314f907c662b80e30ca222746f6808b16f9038e00d9701033e37b45788c510bfe191462e83c10dba15f4071834f1ad216ac3dd84d883bf006c0edc45103e10716a6994a1118e4bba0d4c15f2b09066e74c8243219505deb709135237a1d548da417382e61d3c3a4912e82e718d489041439c3a3b7412e8f2c827f04fc17082df1d8504fe75782e51f4d042e7668ee904b63bba082caf71fb103de7d682bf26ed03d6172913281af3ad475c82d31d5d02c6b0986a918d902be38585ba815b3eb482482e31d91029e0a787c080c742f4882823f0492092c8418e7b0406458201dc97d12fe00a2008c425002200ec031844b09b5025e2fb937e80c702b4031801106ae00ec24084290162025c32481d3036234a45d28d2d106e2c9a04bc01106ae00ec24084490162025c03180a72e46053c5d28d291a5a02bc06b40b1812e018cb91815f029e34a468b80af9a1a5264692409780220d5c01d848109161f4422480a72e4605cc04b80af27ce5544082409780220d5c01d8481012e122c3e884490c1a5c8c2cc97150161035e5af8d4f0a2e35da057c78927ce050c06b406380c602b601d801106ae5d32031c0af00220d5c01d848109161f443e98449014e5c8c306878901ee19240eb971502b6074c0588063015a04c409d858901f229dc07a40ad8c621ddc24b95c300a9018eb63861f297604dc05682bb0b12018c28840b182b6180494a96490d9e5accaec80b1026103de07b8011015e1e241ab803b0902122c3e88449014e5c8caa393e72aa2348c0a180d7020a182c68985e70ae612dcac188e71152042c03893851a11042e098813b0a8a042a07bc011015e1e241ab803b0902122c3e88449014e5c8c0a785a127ce55440a180d7020a04fc6eb817701ee1a0c5f141778c82250c8fd891d11ca2e8c3b7865323be2eb209fc01106ae00ec240848b089202bc2d09723014e1f443c493e70286035caa881050852053c09f80f70ba22484594413f9b260044b91814f128647ec47288c5021219042d083572b3e50342ab813701b21574b6e8b16820b028c6ea40d7ad8e187c09b80d7015902beb91815f015e349c008803b06ae122c053848108925c8c0af80af1a4605cc3e9863d020a375c5d8832517350416008972302be056401d91b92d6e0d5c3068d09020a057c6de81590c1a5b1c30f8d13026e01c49b2805b2b0615cc2c4853f11ce23044549348815f0044b918159007646e40b996b706ae120422480a70c1a02bc09f80c101ea33d45d38d21192a343c63a8ce4827f1bc460b8c951d0a3392057c0112e46057c0b98dbd06ae00ec2408449014e053c3ba894323f6247447280af027e027c09d855726fe2e8a09fcb710a7a22da057c0112e46057c6de8159007646e4b5b83570c1a02bc082c09f018204ec07a8588815f5b1c09b855726fe364a053c01106ae00ec634408d8b0658f203cc5950af22a9203ac9b709310186467942c802300ec030801108921012036c607011a4bba030c0610022111c5d2806d00c234a2036c06d00c21094008844902ee2a9c45a8c9280db0184008803b00da4dec593406d884a0044224803b09020d4c0308b27039a01b468b8d25029e2692030c011088e01842e8842500761124240817706a61b7c03c85910af21bc48ab83c300ea08e4457968b0336466203cc425002211240bb86df007612041a985cb088e01842e8806d00ea0f0c8018def00f25974324950b0c021e8c89e817d27dd01e61e187ce80eb2bac58a8a5916c204fc0ef85d31685018603c85910022109401d8449090205dc19683530dbe1bc403080af00ea0f0c8ab8e7700f62682030c6f1002211243cb8591084a00ec11c88af2d160c8c96581cd038a36f43bf8061028e47cc3ef8731014e48cc8d6919f1ce23a5a053c5790e6d01e600884250076111c3cb84490b9612040bb835300da01d4b9180790c92180489e964911b101e60e28079066e127a03cc1c515461dd4a648925262e567c1b64075884a004422481770dbe00ec240832d088e2b9c09f85f526fe23a44878e630eb61c6c3988a5115ca2c3490e81df1675004605393370022029c03a8079156210946f687e107ce0d042828d4880f3029c03a86510ead0046053807500f210940268ded0fc22cd41f3801106823e3459686df0de25d9a03cc651103a2ac203ac0a7266e029c08280790fc2061c212803b07ce01d40084079814e00ec212804d1bda1f841f3801106823e3488386f10e1e01e418d4105814e19440d48a41084a37b43f083e700220edc1a086f1007604148b18a73158d06a602680a682a7054c0a887e8833b15cca7341778076095203ac23d076e01d45d44105807600441a083b700f62ea2008c03b0022122a055d0bf1cc2096482c40a7814e05dc0828d29020a34b40558105033a2c9c2fb88cd11c604240ed8ab103522ed20edc0ab020a06745938cf30a2e2e920cec19d10262fca0cec63d0f0d0416053810502ef19242129552820b04145d18d93020b04145ca810503b602ac0bb80f715662c04651819d03be34ea0bbc5f5119a)) (q (ReplayFast.packedGroup 6 0x19f43928015003a1ba401d8a0d1436283c2b786dd0e3646ac01391ba8077005400e802313de01d402a84952b5e592432487330bb65c1c0f1808b12c64f3c4c240278b0a1f8a00ec075011a015200ac075092a56bc03a87330cfa008c4f780750d0a1f8c01396490c02005403c86e90b22120c513401580ea125400a86850cfa00742f48601015201e43748591235e466c74882d12a4613543988957143a0d3c180402780461f8c33e868b0e4a01d450d8a13141e4fb456d85908047008c03a873301ca078a011c075092a56bc4b480e500ea192424a8015004e008c00e81ab11ce4d040cf82bf2b4216f40a78951020e00ea15fd39100e9067e03a96490c0227544f781ab11ce004403e8075033e267c9a08649092a56842de814f032627644cc89c5114a5bac4e441ab833e25144f7419f80ea59243008a27002201f44f7868b00461a1433e82b701021c9c374944c815b004403e81ab08fa02b2072c0750712592203ac05500ea0394abd8e4b002a00743238661015219f434286e9033e0afc17182ff00ee0b4c74c82c5147d0bfe072805500ea191c33084bd14490b4e0cf82e3057e01dc16942e381ca01d4725856312e90b4e0cf805500ea0394abd8e4b002a007432386610152006c345867d1d061eec3928e9c857f015403a80e52af60afc4b0419f81ca19f4347877b20990396437807500aa0394bba96510b0218a416887d31fad03960cf807500361a3c33e877b00aa491c07282d3144a289c38d84bd143e46042098a0285a701d40728495143e0b4c51f902b146d0b4e0cf80750036125416984130e364d5c8b8849d14690b4e5048363140d039633e807500aa491c0cf801b0d1e1dec51880e5145e287436e917b0826287c50242bfaf4e25720cfc075033e286c3f0819f14360044345867d0e4e26ac15f419f833e0b4c008807d0e3a1a2c33e8727057d0b4e3f08074833f067c45e8a18833f067c1698a0e833f19f4345872500ea1a3c3bd8055092a0b4c0cf871b2ca255c4923831f2cba0a2c89842d38cfa1a2c39280750d1e1dec00889a90fc2470a0cfca1914220d8c5064075833e01d450d8a1914221dd41698a0e80eb01d44d940e58fea28ba03ac9f705c61cc40cf87e301ca0bfc03a43019e7233ba17fc33d0bea233447788e9111e243c2728ced19de281496089fa85c7039403a85f505c6067c16884990aae1954477888f05fe0c044db8d5519da2802180c055002a009c011801d01f6022c4c742ff89320b440cf87e30cfa1a2c39280750d1e1dec02a868505fe03ec2c186e9011648ac3ba898885ff067c07282e300ea17d416885570caa23bc44788e525ce1f8c33e868b0e4a1a3c3bd82ff1a26209c6768a072582271217fc499136e17d416885570caa2394973877510c2470c38d87db140901d6072819f00aa1254345867d146a28fc51785eb0e4a1f8c9f695830e360cf447288e9234a4b9c487849d104e33bc5128a090e62160c3ed807485c718e431e8a3681cb28b451c80e51476067c169c68f0cfa1dec34587250fc64cfa162c6dd0979067e00880230d1619f4393819f00221a2c33e8727004627dc4d482bf00fa11f415b85ae857f1a3c33e877b0cd6470a124c2bb011d08fe0dc815083f310a43ec87970625078e2b28a3883570044382807c833f0adc008807d002a19f492d859682a3006ca334127858a0bfc03e40e38bd6049a047c30102ae01f662d808f01c631340a880a516fa103c03e81ab18a2108462e951d189d038e62e808f02a20294207807d01c6316c62885f508425a2c62789f905ad05460cf807d15e2313c62d85f702a2314462e88cd11c604240f18c4d088e0c6c5be41e398ba01f428b82e282a301f40478af10bee316c0cf8c4f081e1e6c4978151189a10ac0f1878b26022094444888d1bf2315c0a788d526824c5c3b692492772228432d84d718a5067e0cf807d011e31742108c51081e2bc42fb892f119a23bc44782bf08d5067e0cf8af1011e317403e85f7119a23bc447842118a2023c207815118b6313437f8c46833f023c210807d0116317431e8c51081e2bc4acf88ef111e24bc6248464811f31740cf8c57011e268c0a9419f833e01f4b7788fe833f16844fc415383ae1b2a047caf102a6023c0df83df05a6113c90e833724825124386923b03f216640cf41f998ba1dfc4fc8f5529d62df20cfc6491165054e62d8153033e022c0a882d2833f054c628808f05a6251c91d805914b9054e04781bf05a6061c220921d0f664904a6c9239137255440e6408f811e08fc627408f85a6023c0cf8c50811f313c04782d300fa31743e48151a7c62df2076c8eb1199023e0478c4e80a307d40fc8382805f01440a8802f10d2164c0b581530fe2203443380ed061a0cc41c540ed909a014443480ed068223441c584bb04910d06433884d0f1a1e3c1b58383049309241134337840207fc4d387b308150cc61c1878d06d50c96b77934c86375c7c623423f98ba01f411f87c885c72df403e85f72666176c62e88cd29de239c62b86490d7d0b4e62e8c5b00fa17dc46688e7268207340a7819318990afe53e8331188d092e0af88492de2180c32487850d9615242db81d708f611b4ab69090833f111c5be407d98b2092c628807d01c7316c02c8b7c80fb01343238c5d0036077c0dc93e3033e0744515814f01c6) (q (ReplayFast.packedGroup 6 0x21c0c3801100fa009c1d78013095601b4049871d182223e46c695688127010c0a94027802a021c008807d0162009c0ac815d0026522c02180932402074c31b872b01820d640368c0716e20a745fc40c18022030403e40938086024c00b802702ba02c400882b3024e004403e94972ac9024e00b8043016200441ac82b31c1e024a013c1cd010e009a058c421039a10840df815902161fcc31280110e560d64707807d024600441ac8e0f01621cac03e8477080e1e44a5792392d120c8c1b984a91202277446387cc81833b440938e0f01520302085c42118d102c600880938e56023a043c043010e042c701810b0162010c043823d0022383c049847702ae3ef409c914904b23a0209cc011047a383c0ba410b834a042c0588043010e08f4008807d039204e423f847702eb1f34058823d00222bf40ba93e90e56531436f974b174a4f0c1c241c9847a050e0088fb8827308f40a1813902460b7c72a906904a236c482c41a58086021c11e801100fa4df4b9881572552048a0abc23d0de22bf4b9884a9010e00449be80b1008601f423f8477034a4dac8e485df03c6055c95094d9056a0adca2181c926f2529a0f1c0112551042e0588043010e08f4008807d03c611fc70789dd02160b3416f90651c9e41fc6d8824d20a9078e008807d1e5a0b9416f91bb0f564282058c0431dd6021c11e801104021ffc058961303c502c610080110161042e11e8f0d1dae3c0c1638241021636c47704201802201f402180e9010e004482e41e3ac020a8a049c23d0156087c25f809304b6097473e4093a7424212043c043047a004404396a3002208f4043925503c5021e043823d0022084c0438093047a004477588e10c2604c2043c093079a08f4008808d0042021cb098234810f004411e808d00425a8c11e8011011a01f404388e0812708f40088e0f0126004403e8ed1015b00443954093847a004404980ac83c73b4403e41c589961bb20d5c01b133905060bd92f506e61032082c1051fdd04fe00a8c66806300c4121859a815702ac349824d0a2904e609c82c71d1104e684582cd1db9048e091908b1dba0b94852412382463f548c1412385c20b7c79940e9827e1b52066d00f05ca3afa02bc4d50999010e008807d298a02b4298805724ee555caaa81390086033419981a501d1033600894c50245015e2988011298a06ac7f48531015a050423d801100fa0ccc02b80cd03c6080c0e241e380225dba0e2c011298a02b429883f72952495425c80e9ae922c0a02bc01100fa14c4a6281ab129a14c402b8011298a3b0a066c01100fa0d1c00d8aa5084203a406640578eaa1b5c008807d068e0ccc29880ad028211eca6281ab0b1e276c81a9449154e3d4400d81310ac21adc0518fbb0b1214cc02b414180222c42056c531015903a600a8013081e2aa454f8a99114a1dcc54e85eb154619240af80e9039d033600d840f02822a9454f8a99019a291a013c01100fa009c210801b294221246058c13181a229460341ab865a048a0cfcad3033e159c2b58acc833f2b4c56581978afe3712012c0812069004e00989cb004a271c0cb81c512fa067c05289c112ce4d644f94025835600920e2c05913d906ae0ff82010819065e0cb89e6833f1e5c0fe820108a606041d641978036067c026819712ce27cc4e389ed08264da44be93e31b3d067e3d992da832f004c4e540f78c8e006c3f9402593da01644be402185f60b0403e40138d1a19fc0088727002a1a34012819701ee11ec00980210cfe1a44238823108fa004403e81ff03f608041d88eed08360dec4e040f7802a1a34012819701ee11e400980210cfe1a442378231033e270207bc1fb03fa03dc3cf899481ef04e40088197091210a40fd840f00fa07fc07b419f83fa08041be4197802201f434681ff03f619fc3938156820f19dc451402f805e370203ad645020e304c5d180750dbe2c942fe93e319c232449dd8431043a0ac2083c107014a115c1ee889701c9041eb228b710dbe0efc1a58457020e065c3f1801512fa458c37881c50f0a2e145cf82f51741065eb228b710dbe041c4be845707aa05e45838ba10fc6129c3bf93af237e247437891fb1b9a2d92083d64516e20efc22b83dd01cb1f8c80540a9802a07fca7e408d8f56049a043c0a1013e23f43e686f121b101d6b2280a5174501b60138d03014a2e9cb228d2c80ab108c03e403ba6de01f2013c027007634ac69685f5079a33941e88c170dbe4eec48d8869014a2e9cb188c948077009c1e8801100fa006c6f696691a321cac69387cd0de2343c38f849d233a1c2c4ee4027802200ec7078c1713e602945d38c95004e339421e824b1a4e34b42f78844804f4dec6938afd1a1e17b401d8c1700aa57240d28d2b004e34b202ac01515fa01b49bd89f3029e057490081511a560154693406da6f6021c0d282f1029e34ac6938afd00ab01d4687403b802201f41ac8849013e00ec036829900aa1b348fb8afd018259b4bcf859680db027c008870b06b2212401d83f72c7e343c42f867b0cee01b411d91f72e0a25aa036c0151092057c693814f13e6005c0368d2b00eb526468c4055813e0d64bb980c080770a5ca54828e804f01c40508d0f0dc6346443c849d0ada51a2011c5f702d210cc1d99471032d00760b4843307661b246e04015804627bc02a868b0d0a) (ReplayFast.packedGroup 6 0x3ce07f80f284a7301c5768c15182e30249b48b7081af094c06b82d905a9094e06b8fdf05be3e62117c28b02520d820f3c1e704c238da0f3c2611c21075635684e2839f403c75f82df1f45070608488e3106622fcb9d85c1045d06ae8f7958a831f063c3a687532381063e8d987472369062e84b84d51ca505b626a84d11ce9059e1298e68828316c43bf41118236033a080c1190226385a07fc11706a903ce75581211d4d03b6afd91c68177097c05d825d20d9038e3cb83ac8177098c12f40559fca3afc0888f4c808702ec00d8d290176006c0218cff00aa01645d14055803602ec0218cff014a2c940718aa527c60af4670816b081e03b402a8d1d19220cec218846111124d0487e8d0b01fa03fc0098d290326053c44288690f160e1c1b281c10052542c2fe81ab0a85015600d80bb1a56006c05d80e3154a010c67f834f00aa33c469487e31a5e03ca02ac01b0176010c67f80551a561c740718aa50ad60d3c0528b25081e34a43f183c105961cc43ed40f3881e02ec00d804319fe029459280e3154a338421582bd08c222249a081011a1617f43c5816703260fcc0c78d2281db02ec00d804319fe59ec2778181081e02940718aa508520d3c15e846108a233c444392e71a2a209c69540e3803602ec0218cff014a06e420780e300aa33c46958c912f0e10b4a3a82bd08c6221c97388271a29038e02181410e1102ee05d80f302da2a6c076801b190e062c0718d011a06251447181090689062e07980ed0036143c07684510bca47620b6c0ed00aa05b407181418282110a0b6c0f3017603b4681863d037e05b4acf91db163656d467e416d81e603b405d80551a060ccc643871d0c7a103c47188e511d20424973890f0f8a18748ea8cd7243a1cc46778cf881e71084076c0430176339c07680e30e1202ec6808d03014a2c6c2fa840f128a0b5c473913f11524d040b68cf7133e3024079856d19f103ce32480a5163606e4009818b03ce01c454d82b50de6073c09880f302e905b632480a51636180435f93e319ad03b605d8d0101162a6c67385f523da33e2072c5f724b902ee05d805501ca34b431e80ed01c6103c0b68d250bd607520b6c0e51a5a03b407180bb00aa103c31e81d5002617cc2fb8d0d0f0a2c9a05dc0e51a5a18f407680e308ae103c3848cf3085e1eb43e48b2701763494b78876d05ee13c43e140bb8f5a1e840db842f0c7a17ac8ed864b274e0b5c471810910ea599c972951107de0fc405d816d060e54f4431960883ab1cd464940ed814a115c9f182e92c520d7480540e5865e07541b7836d06ae103c076942b11de223c235833b01ca32121b7c36d06ae103c07681d5285623bc447846b0676119421493592636320a0eac0e5081e0db467a81d511de223c30b8c9483ab17d44e140ed86da0d5c19780a501da2c6402a81d5165103b619780a506ae17d45948ab501d90db61ab8457081e03941b680e301162a6421792cd036e4c0452384872de62a8a1b6c0a527c658a41ab900b08ae0d7600d87e286b74f8c54b40e580b2038c052835708ae006c97a962901c90d5e1978457014a4f8c174432f80b2038a0cec5eb0bee2c8a0a0c4512b260bd407d814081c7038c00d819d065e4f24384432f80aa2e9c5cb87ad065e006c5d1840f174a0d6c96b432f81c6006c1978ba281c7067400d8ba308422e5c0088ba706ae5a2c0138ba101c6297a1abc01b17462b742fb8421172e00445d3840f0e3a4e9a197c32f1749067600d8ba3173a18ec5ca840f06ae00445cc8055174e2e5c9ac8add033a239497389f506b71db4b788dd6833b006c5d18ba700261b645cd8785033a2e821abc043173a0d5c3908ba686af2e645ca801b1746103c5d28d97174e1c2419788f9037e56d45d0432f865e340c5d38b290782022c0b48aa92f163252197c32f05fa2c6a197c94511c6042400d832f1732022c54d91f5190e0d16a2093c919ad0cbe02c894511de223c20783c108d60d1402a832f17090d1602c894511de223c20783c108ca2aac5c2433386660d14643435584c23aac0878ef686a737cc7e543478eba569432d42bd803636ec67f408d857a02320edc2bd03b5077e15e81de815f0af4057407daabe01f200fc01f00f9071e0e3807c8023004403e41af857a06ba1a0c2bd18ed066615e8198866f0af43154331857a413a191c2bd2a5505f60be807c863f5b1c03e431b857a5362186d21700f90c0e15e8ae885ff5b7c03e42fb857a589217cc2bd20f10bd615e944885e70af4a6242f1857a59b2176c2bd2aad0bae15e885e85cf0af491f42e385e601f2107c20f00f90b86176807c85a70b9c03e42d185d601f210bc2bd042d0b1615e835a85830af41ae42b3857a0aca15cc2bd05710afe181807c8423084403e42b785f201f215ac35500f90abe157807c856338244df807c82831a240a0429d809a1f8a126c343082211aa125c4310a1908e600d970084633ad416d8ec2843f0dbc12682652191084e93a8f8a811b084c0464015802a08e2101c0152889071e00a81c68403005423341e3802a139a0e4c0150f4d069600a942082fb00542fc4175802a5aca0abc01502f904e600a946482470054a45410b802a4bba060c01526bd02c600a924a812700549004087802a47a2036c0150f6900a600a8028804f01b41e8802680db01b40438c1480db))))) (q (q (q (ReplayFast.packedGroup 6 0x4d64665424f849e0d6205dc0bb05b50d66ad58359139a391a1acc25d0e51044605b811086af0a044f04355816a03b20a5c355237a46ec3a3912c81db00dc07640c38186052a1aac5ad22661d0c3a89134868b335c60483b91a010d0e02389fe866f504468b418f839a3e3c0e940f5831e03d210fc21f1c6d0b768d28751234103c667384151a0503be077800501e1009e0218011004e02b4118c23120263fa416c8ec284630b74172823085bb3f7c16e8eb8856f48d40e940bd817a0adc3a8874723150ade15b918886671884955424fab56096c127432f9e463c843a18f24864b3d3c7a987431ea10c6e2fb934485b739dcae98e46856f1d2c8c8418183021d3c3a490a28303426c3a1909c810f501c2298181010d078e0dc81e30f62074a153c2bf2939052e0a582ba8493114c124425380721a7c2938904822300b408842498302038a11cc315054d08de19e801c831f063c16e82d90086460a0c7cf3305b6055e0218f12815f063c89991350e8a449a015c1570759006e323801b05fe074c3168633005603dc18380ae83af10a4af5831281ef0adc7358260805702bc323801b047e44f417f854b24260134006802b060e010402482b50de21f3415a885b07ba3c0c8a780f721ca0aec34082372b56094a07bd07f0d4e39dc15a810d016e033c2e288071006455c91e884f025a57347b795ab10a257d48af40af8036191c0e981bb0a9601340b280430c8a484c0eb80130272005c28c80af003255dc11c85ff2ac60ac4093975b16fd02be2ff864501ee02bcb298c4b24ae19e412440afaeba0aec04780af056a265a15cc67905710bee7ab81131d910be672f82451d250bb6850905904a23952127c24f04ca390a175d057213e094472842d5859a3f62160c043221908ae316805f0125067e2cc8664818f031c01441438086074a074c2892571020684290a90f3a428203cc26507b5009e0568011004e11f407440278022009c03c827d02863ab423e847f08ee009c03c81430456099c13e827f047a004416082d5059e12447dd80110792014c00884570102067a16ac143002211f40138d728583009c0a18799002108ae13f80110f3200446b98011059e40f20b6c4d702da45320cfc37f078a0b520a1c47d060e203c008408182860bb40088457010240141e48ead1f761e6481e89db06fe014c3608315078e212c115414381025d2203cc47d0285009e23b847d002201e4013835905f60734192950c80f35564928847708fe11f400882c104fa0734197807902b20cdc17592992a1901e60cf81cd06360c94a8682f905e2154403c80cd033e0bc418d82f900f2154481a419f8c8e067c0a8432f80220e8c9268903064b011c0a39563066d0ace8f285030349067e3f981bd056501e62ab819f0aa601e2163cfcf201e0b1c7d14307808e0732110c37f04410c0e35a8047042d0936797917f05be428a10dc0430399074600e8bc1172e10f466a4199808603a2007c199001e54e206bc04301ad03d688680f51dfd06362fb818d2855070e02181d082ab105c2088cf481a30cec00e40c587664d6a01ec41319a9007600e8a87007a2c0c0138c87014a031201ec03d1922007454380d1190e37b464787e1191618fc3348c89093a17c4008957b0b3a324c0e18c8c81a300f4648823f003a2a1c062cb852c8a324a01ec0c5190e00745438c952856238c0848c8b01a24c3c9ac8b8527c6320a00ec01d190a00f40088c87049a32446458c651929007610d8c83049a32440aa801d25ea2e1210dc24d1922055401e8011190e17dc0218c952856239c9a0832483bf1cc4180401d849a007464840db991608fc10d8b84807b0434645824d192200f48e788e311de04244478345170a077c06d8c84849b08fc5c286511916086e02d8c9283bf086c0ef8c90843703146438343014a2c0c64596632a1223bc06c888f089a0ccc64140d18c7603146438c8502aa17dc021865711ce4d040688b8525ea50dc10d8c8281a303140684155818a2c0c0528b8519160cbc01ec0c5160602946438b852cc600f447181091b82055206dca87018a321c0528b03049a0f04649403d960600f41818575060e057c06d4307818a06dc64283070aea0d5424d9429191e192418643558aea56bc06dc3f5191d00f6b3188e5116226c44d683030c3606cc06d80cb007a474a181c0c5190e598c471810923ba055664180c50606321a06dc0db02a900760628c8719165bb4477888f11ce4d0447181090bee00741818c82868b03146438307261e3212199cc87076611ac20b8c94818b324c0088333190a031464a43338022010c0df87b3088a102464a898305e60c6c4dc877f2f56411a183c307065f03445434307990e0c0c6418433060e27c464a430782e2321c2198043111a246496985eb1606273c6474303992a19441a7845700b21e849e48cf283c3010c80c41c18a0e156c21a80eb038207849b985cf2905092e4a292ff04950bde31d90f283230644234421f80e2087a16bd71103090b561278ece859700fc4f141a98c9206a20c2c185056d0afe1c9952883bb105c0ee42bd8ab250b2130ced1057d079e3128626823f004c0dc80992aa2078a080c10d02023eba08cc12706060612080d3ad2c5503fe7418ea10f763a7202ac05501fe3a8c08f8f4281ff04643f640f381e638dc0f381011c45) (ReplayFast.packedGroup 6 0x11de0088bc888eb00445a5447380223692238c0111b4d11be00887e288db00446d1446b802236b2233c0111b5111960088dae88c700446044461802230ba22ec011168d11660088b4c88af00445a744438022339a1eec01107b910460088a9a880f004468143f3802233f21f7c01116350f5e0088cba87a7004465243cb802232c21dec01117f90ea60088cb6870f0044584436580222f3a1b1c01117990d2e0088bca869300445c5433b80222f42198c01117310bbe0088d4285ab00446d541df8f7641220eec2d51d9106de4c180110c8e0bcc3f190488143028400a419389fa00520b8d04320761344818414d802232e2062c127030a006e35a8724802b004400a80c5069205340b88d0b0bee006c0c98cbd18aa077c6614193867605340b88d0b0bee0ea4062848d1486223498b93ab1581006e19d814d02e2342c1d483b3002a03141a4801b085211442348a2114c905c600a801b02e211445cd417187520cec0a683b3002a006c1f88365047e2e345ec878b05dd053600a814d08a24fd458e40c5802a006c0458b9a802b33a41d480151a1601340b8814d124e053c1ef833b018a104c1b18b5b198658dc9ca819282e30cec1da8330818b0054685834b070e004402683d681370314a0e40159a1e0cec0a68015075210ac31e93590826206c04d8a4e829b006c5cd401580362e6c009833b075200540b883b3047e342c0a685f726b2195c477888f2c6e330a0b8c171047e342a0b8c01502e2048c10d417186762d445aa8b5b0bd6104c3b9408b8f6611442038a3d12020fba00dc34b19b20cec00d87a51a190216219957e8037342c026833b086606dc0ec845d0766022c61e833d110a21a4028801b158e253c0428ac88037004419d843302e2006cb2281dd1b85022e0db80111982022c54641b7867606dc1d483bd1a1601345ac85d716150ef61d48c8929f231ba1d4c34b19b10d7e21a94de836f0cec1a7834b06be0ea46b88d49036e0ecc57a43a986760d3c1a593c51272329c698435f86760d2c1ef835f078224e41d4864d0a6e326a1d4c33b06be24e41a5843319350d7e19d834b1a920ecc491434b8676343402c83a886930d7c19d41f18f4210bc0db84130f5a07c41a587c92642042443a834925c90ea69f18b9a86c70cec6e184131ae10d7e1a78a9c8677004467b424b8676092a198c3b316b10bfe00893c8856300441af4219802234020d1c1710bee0eccb1340ab867a52fa03dd0cb09aa431a03ac307043101b60df806c807b004467f403b802201d41e9803d172a01d458b84550076192403d8c05077a0e1c6708ce503e2105c17f8cd48077115403d803d00ea301401d8bb717622b7c1de821b029e4b745da403b99ca00ec58b8641077a086c0a781a3079500ee6ac8d5d166218f41de81a32d9e0e1c0a78d35082e00ea03dc03d00ea191cb34807b01560fcc1588331176e2ebc5d88bad06c62ed2198d64500221f9c6a48d5b1ffe353a158c01108ae2eaa055c72f0bfe15a409782b080f70044b34807519ae2c5c60283bd1c5e01ec66c403d802601d4602803d10ca115201ec03d084e18dc10d8071029e01d458b83a9047e338201ec21b0de6301420d84112cf613bc2f18331046602ac3e9855500790b1600882c48663104410d8131060e078c19882d28823301410d823f01f6581401e9273150a091c096821f09fa298a01ec411007a4c4c8e48689088500f6008840719ae00f467243d580220f5203ac04d0022335c03a8ce288af022c6a144558022335a226c01107a5112e008845484631894319814283cf079c2044043808608c215bc043056d063e021818e83c7010c0f144498086478207bc04301ed111e0219700888b010c92f424d808609320e7c043039d11060218eea81ff010c07f411980860462213c0432aa50c1e021830683cf010c0f3437580860dd2212c04322790236021808c819b010c0664423808656520a9c04302a5108602184a0802b010c00a441b808621da0d4c04303511046021880080fb010c03e401f8086007a0e3c043038d076e02181da881f010c7e2421580860852206c043294d102e0218d728703010c1c042b180860ac2204c0430fe50b5e02182d6824f010c0934407808625220f7c04303dd0da60218368880b010c92044038086558a1fbc0430d0d0c7e021831e84c3010c13043f5808611621f9c043220d04e60218138830b010c0c243f1808654321f7c04325f10f9e02192a48163010c058406d808601b21edc0431dbd0f660218f0687a3010c78443cd80863dc21e4c04322e50f160218e7e8787010c78843bf808646121ddc04320290ee6021908a811f010c0474021808600821dbc0431e750ec60219016875b010c785438f80863ae21c5c0431fbd0e260218e30870f010c7fd438580863daa1c1c0431ee50df60218ea886f7010c205436f8086100a056c04322ed009e021917c8023009c00880ad05e641221b6c043201d0c4e021842908060c4a11cc3e306fe08e21b3c6c1247a1fac7e6940e859b010c87442519d3a46ec12890cc83a73c7c16690f0839b23d4ad84113808607340e9862106cd02e64c388468003214442b8809016a14d408980cf000202e21aec0432025034e06987fa85df05ac19e82ef08624e5a163c043058d0d66021901081eb010c07a42db995232d46678b0f193a)) (q (ReplayFast.packedGroup 6 0x88e18a822284730b3c11c408783fa021a1a9c353078907760ee81e0834710cc0d141d383a60f2219bc337090506b60d6815683574b040d543038bd60c0a161c24506cd04461618110856707fc15940c38802030a1b4c4cb09610cbe26586f0802b140400a432989f20052193c4eb00290c7e276801485fb160c00a42f989c20052051c0a30029027604e801485e31b9c00a42ed895a0052174c4f300290b3627b8014856313a400a42a78c020052127c4c50029091e2618014845f0bf41f741c9802607220c6c433031a23c441b41cb882e05620cec19d1d21066e176819b04ba072a10fc0150b0e0d6a04fc09f06b5087678c8e871ee904d610e8fea81e703cc09a835a843b38f408d8ec483db0e4c1c841e39c562fac08e8eb483b713f400a81db03c6091c73341e389a2135c73241db89fa005488f8e6909a644620d7c4cd1c6506768d784d5233505b674e84d52349048e087832e823f0434158411989fa1302089d387024d03ee2c08014811709a41ee40479dae3a944fe8eca80774f8c0dc81430c92086c0a886f3008e03ec01d81fb0cca048c0458113025a04a4ba18119056a08cc2268a8509fa00545318e37043e07340b6411985e203c420541138436011c045811305e20462089c0630076084401d81fb0436011c09181b90286192407d80d927c618dc0a8811306ae04ec2ab811f03b60072089c03b043606e40a1864903f6048c9f1815108de0ba42248112823f007408f88e311de22e4447819d2a0a120c66d8a43163d067623d8b211486337201dc047033a00ec045807c8077011c0ce80fb01b24f8c0dc81430c9218dc0a8821b065a0ad401d81af03fe0a6c091808b003a08bc0ed81ed023e238c42c83270652087439d8c0e835f4f8c3798047033a0ad41198129025a0cb407d80d90372050c324863702a2086c04783690e2a5c0c18f8123003a06bc36b81db03c607b62b98d1083c71d74ad2811e83b7347401e8d151b9634aa0d7c01d045e113412784fd14c607342318c13097a2bb20cec1db13060bc4047411f833a1952023c1b902a208c427785e5008e026623787d6808f047c17c81b903da114404c81430c92086c3e98107008e571427a808e823f06e40f684ef0bc6106c2aa87d3023e0a9c023c21b03f6011c0f181af05a50a9e0dc815103da106c27785e30aaa1f4c2a781430c9210fc08f8ee70e7a1cfc10d85bf08a202649f18345056a0a9c047955105750a9e00a86ef09721134153411f883613bc2f1854f023e0452007c2cd001e03d217cc1b902a2593c03142eb8996162208fc1b90286192410d80410256047a12fc6090029059e17c82ea81773fbc81d8755208501e605d807904be059c727437b837e0dea1ccce9309a646721a9ce1905ca3a2a1a2d59b03c10c7e33f868d0e490c0e31c943285af104c60b42b9888600f41f780e5066101ee03d8e60854f500473e4247a22e135488f4221860a007210bc33d083105761a9800282b3260c179835c826313fc00a40f789ba046c1c7406380c6086c07b846f089204c40af877f09224132098c063096e402a089c77f092245b2046c2610d62024202ac13700aa0d6a031c06300d311041ee406380c60f7408a821b02b2057409880a900d2023410b81bf02260a9c1f8839907a9085e03e8a8b2b61018e08a821b0262018c10b408d811a0c8c130421785e20c7a031c06300ea54ec130406380c6045407b821708de112210bc463048e113cb0241cd980a2eec2318c0d15da1234609406380c6086c0e6815d096d07360988115017e018c210821b027e073408584b682630b5c183818480c7018c210813907ea12a2031cb8106b6086c00680190de604c4031840305ae030c1f34063822a019c00b800d07ea108410d933d0392050424890bd220a018c8a5830b077907361fa811500ce005c00684210436073499e81c926465d4414e814109220d148b641cd8262003410d811500ca019c00c83ab0806073416b418f84c2487c0c24131822a019c1f883a302620d6c0e88bfe8263045403383a307e200ec0e88ffd04423ed208ac131022903de0a8862d042e06fc3238633031e03da08ac11506b5063e10d830718fe49f4183804d0c8e1aecb29818e842f06fc0de821b074a0c1c18182170572049a0aac45d0e36115a078c15501e110fe20d9326855b1cbc3324223887e21fc3f58225044619bc00282ac899b3d2c0878eba8983135400a4411a60a5bb2048c2612eda0612017c0910029008e1d984330be2193ca7291db03464b4c0c68023036a238c436810900a200ba1adcaa70822016452f8411047e2a9455480a5148e0d6ca1588ef111e290c00e44bf88261eb42168538897b4d6ca0e44558982005221bd2f52c5107c63028014810b02140f8422f9586115421b844282db05b48ab4011802208ba16dc01105b50c4e00883128667004419940f1802203c21a2c0110689075e00881d68977004438c44b980221f9a25bc01110b50a76008829c83f300440fc42e980220ba2255c0111d6512a60088b62894f004472c44a180222d7224fc0111b39126600887dc892f00446aa44958022146a249c01113011246008913e891700449ec44898022285a243c01114290d860088360890b00446a24483802233e2240c011178d11fe0088d9888fb00446d0447b802233ea23cc0111965) (q (ReplayFast.packedGroup 6 0x3f3c01080a50142035441c884f02ea40040e794872bee40dc10d8851269e3d320e7c021047a0cbc0e1c1a708dd05d606a8839109e028401080a500aa00941638fa31f9e096c12090331f6e57dc336903710a23d3206ac0251f4605d48148055058e0b2a050c021014a08f40128fa302ea40a401f8055058e3f3c71b80d50486092412c8fb71e9a400436692b9256e40d481c8a0b1072213cab982772039008602a8fcf06da03340108fe5203a02843e99036814300947d181752052015416382091072213c7e7821310a23edc7a6866d01aa09c41ad81288043070c819874b206e009402a832d004211bc89487d30c8e0adc05041c3804a015419680210d5211bcbb49109034d05d602a8025011e05d48ac8e370d5a015401282c71f463f3c1b681c31d7e02dc0f78f4d049219b41028fb710720ffc427903702320f8c6b141c380aa00940c24175804a015404786b302ea0696aa4821a82eb01541b68fcf004a0b1c0478ebf016e3e8c819869d006e083441c884f023206948948649056d046615586f50e490336214807587c61014005402580aa033403a9743004901d6066807504fa01547e782e3206a1bec75f80b706da086c63f90390f76094c939902880eb0334171903500aa3f3c1b68e370232400403a903301aa099493982671f6e1d0c02990370472358a03ac0cd04fe01d209fc1e70015046608c80d50686086a08cc0cd04f649ca06ad0331c6e046481440cd83c63f9403180551f9e09ac1108fb680ab3afc0668fa3039e035416880a51fca015403e95dd107e21f41ef836d042e007206ac0cd1f463afc81a8261038638dc0f78f4d04924c0c41f887d1d7e070c71b81ef1e9a033481a81cf06da086c06a86750e3610741ef95e32b62142c33c95490e5e11ba06ac21b046e210444d8809107e21f441c882b24ea03347d18261038638dc75f81ef1e9a092405f90350d4200dc0e780d502ea3edc09f9033051240041148ff5028e09cc81b84af25060de447b901c84e70db406681cf23de550c1ef92a7203904fe420889b046e05d47db8809019a073c75f8fa3006e0354002821b107249d413081c31c6e07bc7a68249017e40d40ff836d0e86579434b93fb206e40ec81485b300921f4c81c813f203a1eec21e8be282eb086c0a780cd039e098415a8ebf038638dc0f78f4d017e40d40ff806704e63d240ba9033047e344c34b83031a2908de4208809107e21f406682611d7e073c1ad823700050926121825d1f6e19b48194237819a073c13082b51d7e070c71b81ef1e9a40d47d1836d0cea1c6c10d8049083a0f7cad886790d0212cc93d80311f6d07be06c810f0265070e0668261206a3afc7d18037039e070c1ad81291e9a02d4afd80cd1f461a8475f8037039e08320e1c0cd04c240d47d18ebf047a0a2c138930320663edc41c927503863d340f795e6838740d40668261051640cc81d8743206e3e8c75f823d260620fc43e836d039e0ad405f805d2bc63d241ef92f5083a1eec81c821b04621f4ca938444819b033416982e11fca078c81a8063050a070a0f7cf4d00aa07bc16980cd819a556481a41ef9d7e02d47d181cf006e0b4481a89710d42043c1068e371082202406a867522b240cc1ad82711f6e1d0c1908cbe83c72fac09d41c38ea632020d8c043135e0c8c02a41a78c8e07c433141a59f9e0f947fa41a3a43a002a0c8ce131c563e5c09d418dadfe3fb20b5c1e30275058682481178f764132052c23d00c502860f7809b86de002a011c647022d002e05284430046002c04d40238046026e0508cd48047110c011823f172d002e04d80230ca2002c05240a199e6110c05080a5078217f40b08d791786016cac188ef111e30f4657416199d6029411f8cf10bee560c474890f047e00ec221834f092e11bc9da86250f5e0582050c16b0142110a0b5c797014a00ec229823f093233c423785f7119a4ed447486250f5e243c0b0833f069e0f4a0b0c03b047e33c42bf94632bc61cc40dc875903861c54093808f2e0a06941ad4159808a0da208bc1f102c1037610f872e814b2c6422180a5014333cc02c8b9680e703c40ac402399ea008c01d8cf1172e1be4679402399ea008c678863d014a0fe2028c25f0142069a011c0231631002e1d9816b2f1632ac219834f076611a44428109285a0374434805111124d0444388b102d65e2c29b8af5036a06cc30d8611036220bcb5693a5032217c40398117021e35dc297852b0d3e123c005409b8766026c2198023031a053c10d418d8c8e0634aa581b102a106362f485fb02c3087c3314023804633c204dc03b172d008e0b0809b0046068c124402382c2026c1d9942b11de223cb1b803b0ca20de40c389b51712008c0c6864905b5026e04d81a3846e068a04dc161007608dc9ac842b013615cc5f1424980762f0a0b0c34f0afe026c0b0857f069e026c21583b302d60c6c0a781b90862070c32491d111ce23546578ca925e632b20d2c2670491027604e81a4872711542a743918f5a137a086c10d0b150d9e0868abc86c304342c64103821a040a1adc10d06c104ee09d835a826704cc1ad4137826e0d6a17ec2fd06b5028e051835a814302841ad42cf8b0a0d6a096c12d06b504ae095835a825f04bc1ad4095812a0d6a15ac2b506b50226044835a81f303e41ad412982520d6a01dc03b06b5) (ReplayFast.packedGroup 6 0x3a41c040c78526018a054c01104360124063808f015203763248368818f1acc25940c3837e03063248142817718cc0df81b9092902c66f28de3021e379a057cf2d1f06043c74c40a9884a102410d82bb009219e4259407d80220982032c743077500be3cb9628805b151c1b040118d76012c259802d05c600bc1939159002100be03e802d05c655640fd804b0d761e4c33280b109660a9c93991292b8a2e0c599870300ca02bc127802f045a1554079837306c20dec01d800b089602a2057c093018d01968948139054e093c0178065002a10240a182b7001606e459e8493015311bc40f407d8cca1aec02584b301ba08fc01682e324e607ec09c82ad005e03ecaf78114805b1aec02584b30cca00b406e9273005a0ad4093812103f6012c35d87930cca02c425982a7033e02ec05480f9049e0194033807d05e20c9c2379209015d01f609380bf00760a5c204814300fa030c1cb80e2817749cc090802d014b0ad408a402d824207ec02586bb0f26199405884b3054e49cc0cf812305a609fc133813b018200b4b4b8455005208b42f08201026d00b60fd8361017600540168e37049e024ca0280a48183030421395ee818302c41538455040600546db8541027208c438980c08277012c35d879303f649cc33284b30242048c13f80b1084a04ea058c01902b602c209dc23f054e00a4127801501f657bc1168137881204d622581d1035d048e00381218cca1aec02584b324e607ec08ec02f027103060608c36822f112c0d74113828a0cc2052c123014903a607490e2821b045c0f0410388de0cbc82140e9853603a207bc44f001503a61b7800b07ca0f8c89d406d80da002a06ac1e1043a0f847b68f01021e39ba04dc0d501350096012819281ab035420f40d7867e007206ac3e307c2438205ed16722c61d0c8b540bb8aee15ac0cb40b984f20862052cf7f1ef61d0c7be407d889607448f780bc8087423408a403f9d361d3c74a4033801612ec00e841304f2051449c8b28805b091c00a40258afa067200fc1310afa0d9c0ce400780fa018c00380110c3203dc32e80b9007e04d4012801f022a00cc09380430b1e08441078283014a3ec475a8fe903ea1b0c01686f70f523f8c293869f017613246a387bb0ebe063205dcdeb021a442434094b307fa3fb42da83f50921029608d87471d8500ce0319559135e083c03a811b069e00cc3d497551d8e594c2484075935e029403a40b9802201f432f861880fb11bc30c40759f863ec44bd8eb4807f007c01f86b52b8900fe00881150a8e007c03181270086578c10795ef05661f4c30c40258022045401285472b9e044a012c063003e09b40038135004a00cc08a839d07163f0c03a803f084604fa03ac07517fd00fe033839f2ed208ea019c11b0e963b02012c063003e09b42c7401f822a035c0c280bf003e019c03e8f4925ea08ec33b8090803f04540c28011014a018c149893b026a007c7d886c31f320e2c130828f075e1b5c38a80d7000e155c3ae8915111e009441c883f24ea21f4af495f12c6e4ac403e4025814a081200fc115030a00440528063052624ec09a80d7000e046c19f8eaf1d6202e4af44007800e009408a8063000e061405f82611c560e2470982d90022573c033813500fa3d2497a91cb0e9638e2003ce2b0712384c16c8011022a083c01980071c72007c71395cf0e9604d2003ce131c560e2416c803305c238a405b81f7041e0044052828304da2e04713845f060a186401f81350d861bf415488530fd6089c112800706f238b43d48e3501761d7c3b388f30d4638fa05dc38906e20f7c483403f8fa62ffc1f1837f044500ce71d81271c56004408a803312761d1c09a40339c7638ac3a88e38803f38e471583891c260b6400880a505c238a47208305016e1b0416c811508421d2c09a85470fa62ffc1f1800b11225c5c42983790fd6007caf2804f005205ec081402580c6389c71583891c260b640088115014a06141498e25127604d419f86c32bba20e493a8227009e018c1478e2b022a061405f821b0712384c16c842102163d2421b807c802300840c8816b024204ea000c0210cce00040d88063002202ec7f781211c820294142828d22b23eb4224903104121a9c01f8841113600942bb84a2804b15c42bd847e8023000403180211d92086c118841b084204ec09b804100ba028c04989b902b240c40b88521051a112424140018022000472080251d9204cc01695d11fb2077405b82b505c6033c7d6880710063d043fe90430d5219b47e08df10426014c7ce904b0d8e0712012c021002241243a79043000239040f08ec9043600b41728523056a000c403923d248600cc81880490b661ab4826927d14163eb2000c0110cce078401081291d92086c7ab80b50002142c824874f05ca148c82182b500061b1c0ea88072062490c34f95d70072478c6e780250389000676481291eae02d43ff8fad068a00dc16880cf1fb2201c4018001209657dc7e083170586168c82182410d8e03a4805401180420354824874f20863b2417d811d0022390206ac0210afa15dc2bf86670ad6371422a80d505c60b447648fad1fb2086c20d82fb023a00dc164854d1c82201cafb8011269e48f4151940f2085035633380210afe260c1a09048814329fc005402583c21aa43558160804340ec02a8025058e)))) (q (q (ReplayFast.packedGroup 6 0x57dc7bb90c5016a0914076404f8e9e155c36b80f31d15011602582b505a600fc3a780e31db2011470d8319009e014cafa8ee2808b012c169803f0aae0114094840f083619243c983690726041a071c04b01c603f434e961081fb012c169874f1f4d038e02582d3007e1d3c07190a51ebe03f40bd846e81c700dc34e804b056a0b4c01f874f041a587c420800510120c64001856f0ae63d443a785570dae04a4aef81670076069c150403f8e921d3c2ab86d71e5e060409d869d2c22587c7c2800502520c6401f404b82761d3c3a4804300960bd4126872d2345012e025874f06ba010c2ab86d7058a038c78d82df212a09f41a980f389ae064a071c55702663c3c0cc404b80861d543a7855702e6446c17a82610d76012c17380f3027612cc05140438eaa1d3c2ab804301c604b40b982f51ed23b5477c412d82761b5c24d855709a2064c07180a30589038e021855709a21a6c3a780e303863cca021c4d10d361d543a4898305a2038c0218efa81c704ec29080391df9010e4c1955905a21b5c24d855709a2064c3aa976901c627ac22a8043025a11bcb7b90b31dfe41dc12285210f01038ebb484d10aae03f44f580e3072505f6359872482f7191c03741758e621d620b8c455026105ae0268d1482cb0d840104149804204ee2ab857f0afa15dc0d38d14820b05241eb40a183c2104c05040e98462086c09d814701d1003e007810482c3016c19d415f82b20d8a0adc43d2509056623f805b05a9052622b833b08225c7a0a2d13705821eec899404383e20ca200cc3df0085002e00c800a8187030c005407387be01ca019c3df006504ee1bd800a826f2434005413587be063a096c2ff001503c61ef80f082470fc4005412186ea002a08bc3df1445044e3ed800a82170f7c53840fd87be578a074c403001503960be800a81c70f7c30a40e1a582002a06fc3df23dd03561ef82ba817706fc00540b1abe6009a032c4d51c39010e00582b90826010c59480e51a55010e1ef811280630abc0054019837e1032006c019047e003200cc043003202a40068647043e03ec193801100620194080806b01be038423c4043801a191c212801108125d94021818480d70d24240893d08ed010e054800d0c8e03ec204821f05f20c7c1ad823f043657bc0359702803302a40068647084a087c07d82f9063e004400c84090016010c1ad823f043657bcb81801302720074116842d022d010ebb28184803302a4006821f0c8e03ec1938011047e010c0328019020202be209806f8812002a032d5ef0649010e3238031881e023a00cc35900ca0d7200bd2f5001500360068031002e00441ad8260801b0044054831f05f20c9c00b8031001a19242cc808f06c2006414a806f018218c431981bf12a6155200cc00d088e003405480110062023c3248599064e0be41589629072e030c03c8231081e075c2378042801b069433d8679002200c4047800d00325a64529830d1101006633d800d002200c433c808f00321024ad840198cf60034204867b0152005c1b08011006209841ad80bb2e0a0352006c0a9002e0d84008803104c20d6c176808f01760be418f86210c46189410d800d0aaa00640d780af08de07e2057c3f1028e071c11691c880330044018808f0efe02ec00b80a9064e0be418f82b10fa602c405783fb0031003605480170d2a19e43bf80bb064e0c7c15880112b6202fc7a48067186e0a5415f8019001a11143e890a0803302ec018801701520c7c008801908de42943a18751214e41dc6db80e880331a74006c0e3015202ec00b95ef0a8e00c400c83270562004404780bf1e92003425a867905760f7c0df83f1011e02fc7a481430c4230dc3e881e12456081c41f887d03be1072071c01706c2005c07e835b017600c4054801101c60356005832705f20c7c158808f0c2a1554058846f01a902c6249844b0fa618bc058832b072e0e82071c01700620064054831f07be11bc0f080e3252e081a07ec03100f902ee00b836101760692074cf631caa043c76e40e381fe06b40878254817711bc0548695063e00c400c801101763eb41038841101239047ab83e91d9102ee2a380fd0cf21f6c15d808e806311bc018406b802604e41168134806300c4b81821a80931c04288403180d6012405482f90061026e7648e41021e3d5a018c0c10c6200c42aa406b80d602a400b835b05a2166418f81e1064e0be41588011193201bc14a8079018206f405d81bf03763d2404d8c370ed207b41bb40798c92109a037c06703fa04e2035c6b300220242024c361002d010e8c791950e86464a018c6b32b89006600b80a9064e0c7c008823d0062005c00c801101520c7c1938079047a005c17c82b1069a01bc7038dff04ba3782018c35b11c1006611e835a802f02a417e82f9063e0ac4008803b043601240188017056a010c0c2401781c6005ca5684b708de402a00bc21b046608d400b801900d61b4c0e48b3d02c9038e19981430c5a01be1cd95ac806302a410d832705f20c7c00880c7056a04b423781e1033601bc04780e901c612dc8b38e2f210a00c485f40e983fe5a6c08582af00160b5c23140e381520c9c008831f018e0ad41ee406f802202a418f8327018e04b415a821b009200ec17c86b305a25c0c3c9815f02b610942048013005201bc0c18149062630140e6844d0896) (ReplayFast.packedGroup 6 0x12c01f801f00aa001c058912d0d6a5564ae283571e5a43d48de8e99016e0c240884007803e00fc02580550022003c35a9559003657141ab86f502ee014c00c9137226a39b400390dd1dfe00ac5ef972504d242ca00cc5570e963cd41df90f71d3e02dc08882630236201c401803b043e1ff442780830556061c1f1801880a729d43a5855e801f0154008800f02da0a04031400f835a00448d2803900aa0514029823d050209a407f90cd0236003c0ae4053835a049c0a581451f9201a412890cd01fe014c08d807f001e034a02ac2e32091013e927965306ce0a9a01fc03f0097007c086403fa092078428987072ed21b5c01f804b0826120c027803d0ae60bdc474890f0eba015414183a680ab0cb40c2404f84161242025d76900261aa4289870700da44a43818121071a472410d403f803e413201ac0b72c3d00ae77f90dd1f26447405b882d248a00d200fc01f0d5600ac14494b30dd500ae00f86ab29661bac141808c803f007c025877f00560ad403980c280571dfc015872f00565d54237808d0db603d4008803e8057004c3bf81530c92012c02a804f08de00ac046404f803e5d74a59804e80ab5d542c7404f859e1d02015c6b904f61e0c3b2975d2c52031491181aa803f007c323804d0096013c0fd86b904f61d8c936808b0f061d943bf975d2c5203142ff92231bd200ac06a80f6809f007c323806f028606f4baa975d01aa023a00fc21b08de012c2d9814100261dfc000836106ce115408e801e80970f74023c4470efd010e1158142808341247f78751208500fe0ed803f03261d543a98398801f003c09382610022079428f804105ba46943a391a712763bc408a4041801e0984008851f03ca049c0208f330ea21d1c7968f350d5e1b1c7d2910905f901062939048807f06740c94031804201c401d812f02561084031821b047a028c04f80950112053c0498151028618dc06e8649006200fc8188041093a12043e0845c808311d43e0834a807f01c4239847f25c2127442a9459000a44747bc81d30a124994878403182aa129c3e084a108d500a625287750dc900164c1803f00121d2c020869d04ae00141aa8047009600a47948f35001a3c7c1048839107649d442e89fd00623b9478c93870da203dc17e96f700c900a600280410012260c0148043001a013a021c03f13060b44aac800900820014025808d00521a7412b83551e4e4a3441d885d0062010a027c98305a25564046804b00821a740048257000a0d543e9804f1e2a3c7401892792519013e34e825706aa082441d885d00623aea025c98300821a740048257000a0d541c740479306010434e800904ae00141aa874b007e012c02383c3075a055c00683d1041220e441d9275101621744fe83db0fa64e1c1ec8533062203bc21783508097260caac82d10119011e4c180410d3a002412b800506aa1b5c02583af08be011c2e482188097012c4c180410d3a002412b800506aa4a340148047107220ec782927510ba27f40188ee51e320e5408b404b9306010434e800904ae00141aa8f37008f260c00280090082095c34e9611040e20ec42e802900621f4c75d40438fa63c5a018c45b06220d42014c9830d3a58443a58ec4800b00243a58043008e04ac7a9804713060b4402180090082095c0318095011204ac006869d2ab207fc0258031005204f4027837d079a2594076808d107200141c1882b01920edc0a396210709013e12b869d13063d5c41e89830832116c3e98f4a8097011c02180090082095c34e812b13063a8c07680b301bd011e4c182d1022a260c16886d700c6260caac82d1052628cc0338299017e5da411d839501ca048a021c03f00a9010602080430146260c1688062808700fc02a80090e9655640218fa8808b12743bc40438e0e05f4aac8fa1008600244c19559008a3e540238eae808b5564020812b1e79010e020898305a2018c04a8089013e04ac383817d00e20024aac938704ea501c16780871f423cf41bc86dd0dc2260caac82d11f5a260c3e983f500860c441e583a9070e0d24757821b0a4a029a021ced320fa583443883c6808300243a589832ab20b4436b8041008600340c581152b9e031a021c0412ab21c1c01f8e3709aa05f484940418e0e1b5c020817d0325010600489832ab20b4436b800d05fa010402193871cae01147108e4d1c2a390c023c03910e64a2a022c6d70a7601147b18ea51eb2011c02b8f5c808f0c2c3e98f5a808b27943fc87fb24ea2014945804680871d2c84b8e531ec23b6c01c82631e5501064c1955905a2010a004c98305a20024aac8f988013260c1688eb513061c1c16886d7001201144c180410166260c1688009001a02d4027804b1fc5013eaac870713060b4436b823d04ba1b844708e2305fa581484680d5002d012e05a80050dae260c168800900961354715404b9306556416882fd277e388c021c063052600ec8464009aab2260c168808d0011010634e961e80131a744c19611007e260c168870702fa010c34e8f43006e260caac82d103fe04ac05f91251416587c41c8005001220ac02e80c91f220104014814721f61d8409a836a8087445c0958f64807f1d54021803f13060b44383817d1fc501160be81da807f1d54021874f007e446c025807c807f04ec021804b05a600fc3a780451e36425434e804f0252)) (q (ReplayFast.packedGroup 6 0x7e0038ba6800300040a4801f004611ba00fc01f0005001e003864700de005c00184bf0039009e07c84c6800f001c00140198006260c00c401b836e01ba00cc11f2a9d005e0018019005219442b9846f0042005c824800d2062149c76440198006086401485730bea569c47181090ca2001c0138019130611bc070848507ae21140ad8bf708c2036401880a48033000c10c8027183e000c00c802703b2001c08281588033000c0138019009a001c0ac802b08aa097c14e801b1bfa28a4242402b8006086436e8027009a05642b9863b0efa239c45488e523f6001c08184470036119c24283cf128100a601381d90975009e0138003000e101a013c23f06610066001802700320134328802b095600a4011802f00b605a423e85c7029900be0018019004600bc013836508ee23b41a44029805e009c0358003005e009c00c8651009a00a4255402f8006009c00c865102c21192015c17b003100a602d839108f9009e11f80198006001401d815f0032001c242846d06760bdc47181090fca0f5a002c005000500660148019004e000c0ac800708ae11bc23283d70bfa05a40c4843b01c100a6001800708d9009e001800727c60cea00cc01903d60cc2012c00305d6007e2b780208033000c0ac85730032000c0ac857302ca000c223815902f2001c028814f08ca119c24588fe8037000c21c94db05ed005600a800d026100661758020802f260c24f90488027000c2b783670041003e1678020800b15dc0b240039a32004c5ce8483000a000c02c808500dd00160078d148007003c2378005030e120c0e58001001a40c40f084130c92086c76480170006201c91e82cb1f5a52c409f955905a601041a18448802f120c0688fef06b600140c3800f090603447f7800106ce072c006903103c2104c11e87811f5a0c1c16980e88027003c241846f0141003e241800f1a2e04dc02c8b9c801f120c0078005030e104c19b85a4800b2c7c0b58651090611bc00281e10826006459780170025006624181cb00020034ad7804702de4132009c48315ca01645af40058ca211bc241800520160ed468b4007800e34a438d846f000a00648b391290026072c00383ed099e00ec8b685772466456c006804e8033001c69480130782001c0d08b24802700f4003c00708de004c05c81e08027001c009857308de190c3be85f511c61dcc20a8643000237ec00694b92062147476440078032001c05d801b01820fca00dc6430ae61df4472871b2cfd001e00c846f000e038417740078032122424380130ae611bc321871b029a31bc21e82f711c6239408488b127ee056c30d81b50366039c294852f00721fa44038007019d006600e8019002611bc00d80e119c5006e38d857305ee23a4487833d0eb21ce43ae843511de223c47292e71162238c08481cb0c8631bc9fb815b066a186c30e81b50366039c294852f0f7e123c01c86a3019e201c47d89170fd21b94339804480330164009c01d0ae611bc0098019174a006c00f809729ce11640d48470803f0cfc2b9871b11ca23a4973890f0eb21cc408980b92add006e19f85730c861c6ca898c6511d2243c3ac873102250066009803b1749004e38d85730c861df4474890f00320014237801300760cfca0f817f26c21cc436b801b13a2030c3bf401b8dae190c2b9877d11ca4b9c38d87ad2f361efc3b687750f3a02f4962915b05c6003404092fd22a9004e2b986430efa2394973846f00260cc4413824b01c22e52009c6430ae61df447292e7000a11bc19888270025006619c86df0eb9004e32185730efa23a448785f50e36072c19e80ab26c20c043ae87310dae1b7c00980e11b2d004e962915b056a0bf45ba4005800a003c2374011809a19444c6400f801e0044026962927c6191c00f83af045e01bcb6784131bae0ec2008c005002217fc2374011801e1924057801f000a003c0e5924f001a19242dc81630022004c00d80430031006e00f924f001a166400880130272017c10a40198b3204e461b813280230a74017400f800a11bc02686512c524f8c25d400580960014003c9832091001600f8007000a0ee400c90a8800b0ebc00f803f0096001c002832d20925da4168800f00221a74013800d004a006c11e826f040e20e493a884f03c2006487c91a9219e16a477a91c51f121c049974027803e003c09d91b7003202b2012c027050e00941fb83670ca2013411f962900660382013c02706ce0002013c04d07b9006600380191f59006e03483dd009a097c0b8836080333b2400c8005009641241688fd8803300dc505884311ba210444d8809107e21f441c884f0f7a0ebc00f803f0096001c002832d20920b440078011016e0b2400c8413065a0d6c00e823d04de006ca0f82131f81006e09d89091226042498b93710cb20cc411f803c80331ef434c813b065a0ebc1558119054a106433785090dfa1acc3ac835b1216245411e828704de22c4447852908d200a418a807a802304ec8df80272142382c7068f2d21ea00443ae87b90f7a00dc0068909122a282c8d0888f107e210443e88090592147444183eb08320334234400f803e001c01f804b000a4124168800f237e428479690f50d4a00d2007c0050096001c82482d11d923eb47ec869d0069001601f8041000e00fc0c2800f000a410a008c13b235d003e06b8fee800f) (q (ReplayFast.packedGroup 5 0x40c40278ec8800f02a40004005807200040028007289e483436b8039009200840068fe9154204bc71d4007800600da002c003006e000c01c80052ed20004024944f0ca648349b094bd11d2002448787590e62001c20d802704760c3c15a8044800f00e400080490006513c32988e9121e1d6439882310f2e0262002c0250001000e026865100020124002800f000e015401e8047008603ac001400780020124002800f005a01640174005800201240088077000a538c00f400590220424031801e8003000400280230276035c0058071000e005402f8019024a204408488b900c601440164015847e0012003c00b00e2001401180d7027601340008041006608fc02f802b053e01840ca87310346001a005c0050ca2036c0058005047e0062005c005047e001401180d703e2191c32880170002017c00d804b00aa00b439d805100a6230c36b888f002a00d42ee842900b6002a00dc00500460004017804700c6515c02840198022001600080050076000400e8037003e017401f400780ae001a00bc98305e60d74078801a8003000417e8019006200a2003c0071b06005a031c35f002d017e003810080070af4001405d8006070400b405b802e001c08540598006235c00b4057802e001c44f405580b6000a029c7ef00050146a828002809f149c001404b8782005a024c56f0005011e0038dd8808b001c6224043800e2db2020c007162900fe0038d20807b10d400b4039867a005a01ac469002d00ce0038cc8805f001c5f9402d800e2f9a015c007172500a600b800105fa03447f7800105fa0d6c001800105fa00ac11e800d005206e4764841b046240c482180cb1372123c293869b20920b8c1688fad23f23f640f9940f114e20e442188dd005a412c2a395c503d2026c33f809c805b1af437e86e511b61dc4362904c8053000417e8019002e000c003800108aa03ec17e802b005200b400680d10aae11bc18e966311de23a440c890f024a036400180010aae106c81885550a4e05d2016c071021e005423785d904623d5c01687d6805700c47648001064e0b3417e80fb005600bc0168033002e000c068846f03c900ce00b80d10a261aa4383809108de39b489a8fd300e900be00b8003005600d4000832705fa034422a8f650a4e00cc7b4402b8006005c00082fd005e00c407d82cd05d20c9c36b80d10aae01e41ad828929022f5401b802b068d00de0038d2a806b000c0008327059a0bf422a80d9021e00c414880338092144a018c00101f611ba017c0010aae03ec17e83270052001c00b80030dae0344237831d0c76544c474890f0eba00ae29390308053000407d846f1d91) (ReplayFast.packedGroup 0 0xe8003047e00ec0098000800700040018013002e000c002800708de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35439 : (runProg 6 (evenMask 217) (s35439,get4 s35439 0) p35439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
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
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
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
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h56 h64 h70 h78 h80 h87 h90 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s35439 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R (R Z7356 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4508 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1509,(R (R Z5337 u87 87) u124 124),Z1509,Z1509⟩,⟨(R u107 Z2270 107),Z6354,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z165,Z3610,Z7449,Z165⟩,⟨Z1029,(R Z4805 u102 102),Z1029,Z1029⟩,⟨(R Z1672 u80 80),(R (R Z5506 u124 124) u126 126),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2511 113),Z6851,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3801,Z7647,(R Z347 u87 87)⟩,⟨(R Z1146 u70 70),(R Z4964 u126 126),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1888,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1888,Z1888⟩,⟨(R u113 Z2708 113),(R (R Z6991 u64 64) u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4206,Z7792,(R u107 Z557 107)⟩,⟨Z1371,(R Z5214 u102 102),Z1371,Z1371⟩,⟨Z2080,(R Z5740 u124 124),Z2080,Z2080⟩,⟨(R (R Z2996 u90 90) u124 124),Z7165,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3432,(R (R Z7373 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z954,Z4600,Z954,Z954⟩,⟨(R u78 Z1548 78),Z5364,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2314 109),Z6733,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z185,Z3644,(R Z7482 u64 64),Z185⟩,⟨Z1056,(R (R Z4831 u26 26) u90 90),Z1056,Z1056⟩,⟨Z1749,(R (R Z5529 u87 87) u124 124),Z1749,Z1749⟩,⟨(R u49 Z2529 49),(R Z6883 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z372,Z3861,Z7674,Z372⟩,⟨Z1165,(R (R Z4984 u26 26) u90 90),Z1165,Z1165⟩,⟨Z1956,(R (R (R Z5636 u26 26) u90 90) u126 126),Z1956,Z1956⟩,⟨Z2754,(R Z7022 u70 70),Z2754,Z2754⟩⟩,⟨⟨Z605,(R Z4316 u87 87),(R Z7826 u64 64),Z605⟩,⟨Z1403,(R (R Z5241 u26 26) u90 90),Z1403,Z1403⟩,⟨Z2155,(R Z5771 u124 124),Z2155,Z2155⟩,⟨(R Z3074 u64 64),(R (R Z7300 u16 16) u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,(R (R Z7390 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z991,Z4734,Z991,Z991⟩,⟨Z1599,(R Z5409 u124 124),Z1599,Z1599⟩,⟨(R u45 Z2335 45),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3686,Z7544,(R u65 Z233 65)⟩,⟨Z1097,(R Z4868 u102 102),Z1097,Z1097⟩,⟨(R u107 Z1815 107),(R (R Z5556 u87 87) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3984,(R Z7711 u64 64),(R u1 Z414 1)⟩,⟨(R u56 Z1214 56),Z5007,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2026,Z5665,Z2026,Z2026⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7055 u16 16) u80 80),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4422 u26 26) u90 90),(R Z7850 u64 64),(R u109 Z657 109)⟩,⟨Z1432,(R Z5265 u124 124),Z1432,Z1432⟩,⟨(R u43 Z2212 43),(R Z5805 u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3180 u64 64),(R (R (R Z7319 u16 16) u64 64) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3555,Z7414,(R u65 Z117 65)⟩,⟨Z1007,Z4772,Z1007,Z1007⟩,⟨(R Z1646 u16 16),Z5445,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2482 u111 111),(R Z6805 u64 64),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z309,Z3756,(R Z7587 u64 64),Z309⟩,⟨Z1113,Z4927,Z1113,Z1113⟩,⟨Z1864,(R (R Z5593 u26 26) u90 90),Z1864,Z1864⟩,⟨(R u56 Z2647 56),(R Z6954 u70 70),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z500,(R Z4044 u126 126),Z7761,Z500⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R Z5034 u102 102) u126 126),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2054,(R (R Z5705 u124 124) u126 126),Z2054,Z2054⟩,⟨(R u49 Z2902 49),Z7079,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4446 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1467,(R Z5287 u102 102),Z1467,Z1467⟩,⟨(R u107 Z2238 107),Z5982,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u127 Z3300 127),(R (R Z7335 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3378,(R (R Z7360 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z906,(R Z4544 u124 124),Z906,Z906⟩,⟨Z1516,(R (R Z5342 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u107 Z2277 107),Z6637,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z173,Z3616,Z7457,Z173⟩,⟨Z1033,(R Z4814 u87 87),Z1033,Z1033⟩,⟨(R Z1676 u80 80),(R (R (R Z5512 u26 26) u87 87) u90 90),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2515 113),Z6864,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3826,Z7655,(R Z351 u87 87)⟩,⟨Z1152,(R Z4969 u87 87),Z1152,Z1152⟩,⟨(R u45 Z1898 45),(R (R Z5619 u26 26) u90 90),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2718 113),(R Z7002 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z567,Z4232,Z7808,Z567⟩,⟨Z1384,(R Z5224 u87 87),Z1384,Z1384⟩,⟨(R (R Z2096 u102 102) u120 120),(R (R Z5750 u124 124) u126 126),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R u43 Z3002 43),(R Z7172 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3437,(R (R Z7377 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z960,(R Z4624 u102 102),Z960,Z960⟩,⟨Z1572,Z5373,Z1572,Z1572⟩,⟨(R u109 Z2322 109),(R (R Z6766 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z189,Z3654,(R Z7488 u64 64),Z189⟩,⟨Z1065,(R (R (R Z4836 u26 26) u90 90) u126 126),Z1065,Z1065⟩,⟨Z1771,(R Z5536 u87 87),Z1771,Z1771⟩,⟨(R u113 Z2549 113),(R Z6892 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z385,Z3866,Z7678,Z385⟩,⟨Z1172,(R (R (R Z4989 u26 26) u90 90) u126 126),Z1172,Z1172⟩,⟨Z1964,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1964,Z1964⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z7026 u64 64) u70 70),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4340 u102 102),(R Z7832 u64 64),(R Z614 u80 80)⟩,⟨Z1410,Z5247,Z1410,Z1410⟩,⟨Z2176,(R Z5777 u126 126),Z2176,Z2176⟩,⟨Z3105,(R (R Z7304 u16 16) u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,(R (R (R Z7394 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨Z995,Z4739,Z995,Z995⟩,⟨(R u127 Z1605 127),(R (R Z5428 u87 87) u124 124),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6784,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z257,Z3710,Z7552,Z257⟩,⟨Z1101,(R Z4874 u126 126),Z1101,Z1101⟩,⟨Z1833,(R (R Z5570 u87 87) u126 126),Z1833,Z1833⟩,⟨(R u113 Z2603 113),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3996 u87 87),Z7736,(R u65 Z446 65)⟩,⟨Z1218,Z5014,Z1218,Z1218⟩,⟨Z2034,(R Z5677 u124 124),Z2034,Z2034⟩,⟨(R u56 Z2846 56),(R (R Z7059 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4428 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1437 u26 26),Z5270,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2217 43),(R Z5823 u102 102),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u127 Z3238 127),(R (R Z7323 u16 16) u80 80),(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R Z7422 u64 64),(R u65 Z127 65)⟩,⟨Z1017,(R Z4781 u124 124),Z1017,Z1017⟩,⟨(R (R Z1650 u16 16) u64 64),Z5459,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2486 u80 80) u111 111),Z6824,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z318,Z3761,Z7600,Z318⟩,⟨Z1123,(R Z4934 u124 124),Z1123,Z1123⟩,⟨Z1874,(R (R Z5599 u26 26) u90 90),Z1874,Z1874⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6961 u70 70),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4072 u26 26) u90 90),Z7766,(R u43 Z519 43)⟩,⟨(R Z1278 u26 26),(R Z5044 u124 124),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2058,Z5711,Z2058,Z2058⟩,⟨(R u113 Z2934 113),Z7114,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z4451 u26 26) u90 90),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1473,Z5298,Z1473,Z1473⟩,⟨Z2242,(R (R Z6245 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3321,(R (R Z7339 u16 16) u80 80),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3392,(R (R Z7365 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z922,Z4568,Z922,Z922⟩,⟨Z1521,(R (R Z5346 u26 26) u90 90),Z1521,Z1521⟩,⟨(R u45 Z2301 45),(R Z6713 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z177,Z3620,(R Z7467 u64 64),Z177⟩,⟨Z1037,(R Z4821 u87 87),Z1037,Z1037⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5516 u26 26) u87 87) u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6873 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z356,Z3830,Z7663,Z356⟩,⟨Z1156,(R Z4974 u87 87),Z1156,Z1156⟩,⟨(R u109 Z1930 109),(R (R (R Z5625 u26 26) u90 90) u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),(R Z7006 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4248 u126 126),Z7812,(R Z587 u16 16)⟩,⟨Z1389,(R (R Z5232 u87 87) u124 124),Z1389,Z1389⟩,⟨(R (R Z2101 u102 102) u120 120),(R Z5758 u124 124),(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7232,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3463,(R (R (R Z7382 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨Z982,(R (R Z4644 u102 102) u126 126),Z982,Z982⟩,⟨Z1577,(R Z5382 u102 102),Z1577,Z1577⟩,⟨(R u109 Z2326 109),(R (R Z6770 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z193,Z3672,Z7510,Z193⟩,⟨Z1077,(R Z4846 u124 124),Z1077,Z1077⟩,⟨(R Z1779 u102 102),(R (R Z5543 u87 87) u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2553 113),(R (R (R Z6918 u16 16) u70 70) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3875,Z7683,(R (R Z400 u70 70) u80 80)⟩,⟨Z1204,Z4996,Z1204,Z1204⟩,⟨Z1969,Z5654,Z1969,Z1969⟩,⟨Z2787,(R Z7032 u70 70),Z2787,Z2787⟩⟩,⟨⟨Z618,(R (R (R Z4371 u26 26) u87 87) u90 90),Z7838,Z618⟩,⟨Z1418,Z5252,Z1418,Z1418⟩,⟨Z2197,(R Z5789 u102 102),Z2197,Z2197⟩,⟨(R u127 (R u109 Z3145 109) 127),(R (R Z7308 u16 16) u80 80),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3519,Z7401,(R u1 Z89 1)⟩,⟨Z999,(R Z4743 u102 102),Z999,Z999⟩,⟨(R u127 Z1614 127),(R (R Z5433 u26 26) u90 90),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨Z2435,Z6789,Z2435,Z2435⟩⟩,⟨⟨(R Z269 u14 14),Z3716,Z7567,(R Z269 u14 14)⟩,⟨Z1105,(R (R Z4881 u102 102) u126 126),Z1105,Z1105⟩,⟨Z1849,(R (R Z5578 u87 87) u124 124),Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R Z6937 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z463,(R (R Z4000 u26 26) u90 90),Z7750,Z463⟩,⟨Z1222,(R Z5021 u102 102),Z1222,Z1222⟩,⟨(R Z2046 u111 111),(R (R Z5685 u102 102) u126 126),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u56 Z2853 56),(R (R Z7064 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z4434 u26 26) u90 90),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1456,(R Z5275 u126 126),Z1456,Z1456⟩,⟨(R u43 Z2224 43),(R (R (R Z5835 u102 102) u124 124) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u127 Z3244 127),(R (R Z7327 u16 16) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨Z141,Z3582,Z7426,Z141⟩,⟨Z1021,Z4788,Z1021,Z1021⟩,⟨Z1655,Z5474,Z1655,Z1655⟩,⟨(R u49 Z2496 49),Z6839,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z325,Z3765,(R Z7617 u64 64),Z325⟩,⟨Z1132,(R (R Z4953 u26 26) u90 90),Z1132,Z1132⟩,⟨Z1879,(R (R Z5603 u26 26) u90 90),Z1879,Z1879⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6967 u70 70),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4092 u102 102),Z7778,(R u43 Z531 43)⟩,⟨(R Z1302 u90 90),(R (R Z5195 u26 26) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2062,(R Z5722 u124 124),Z2062,Z2062⟩,⟨Z2949,Z7138,Z2949,Z2949⟩⟩,⟨⟨(R Z776 u111 111),(R (R (R Z4461 u26 26) u90 90) u126 126),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1490,(R Z5305 u126 126),Z1490,Z1490⟩,⟨(R u43 Z2246 43),(R (R Z6261 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3325,(R (R Z7344 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3399,(R (R (R Z7369 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨(R Z933 u90 90),(R Z4580 u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5358,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2309 45),(R Z6724 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z181,Z3637,Z7474,Z181⟩,⟨Z1041,(R (R Z4827 u26 26) u90 90),Z1041,Z1041⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5522 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6877 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z363,Z3854,Z7668,Z363⟩,⟨Z1161,(R (R Z4980 u26 26) u90 90),Z1161,Z1161⟩,⟨Z1947,(R (R (R (R Z5630 u26 26) u90 90) u102 102) u126 126),Z1947,Z1947⟩,⟨(R u56 Z2745 56),(R (R Z7015 u64 64) u70 70),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4264 u26 26) u90 90),Z7818,(R Z591 u16 16)⟩,⟨Z1393,(R (R Z5237 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5763 u102 102),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3045 107),(R (R Z7295 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,(R (R Z7386 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z986,(R Z4700 u124 124),Z986,Z986⟩,⟨Z1584,(R Z5392 u102 102),Z1584,Z1584⟩,⟨(R u45 Z2330 45),(R (R Z6774 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3680,Z7526,(R u1 Z206 1)⟩,⟨Z1093,(R Z4857 u126 126),Z1093,Z1093⟩,⟨(R u43 Z1789 43),(R (R Z5548 u87 87) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2557 113),(R (R (R Z6923 u16 16) u70 70) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3879,Z7688,(R Z404 u80 80)⟩,⟨(R u56 Z1208 56),Z5003,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2018,(R Z5660 u124 124),Z2018,Z2018⟩,⟨(R u56 Z2794 56),(R (R Z7037 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4400 u87 87),Z7844,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1422,Z5258,Z1422,Z1422⟩,⟨Z2204,(R (R Z5794 u102 102) u126 126),Z2204,Z2204⟩,⟨Z3165,(R (R Z7315 u16 16) u80 80),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3536,(R Z7410 u64 64),(R u1 Z101 1)⟩,⟨Z1003,(R Z4749 u126 126),Z1003,Z1003⟩,⟨Z1626,(R (R Z5438 u26 26) u90 90),Z1626,Z1626⟩,⟨(R (R Z2459 u16 16) u64 64),Z6796,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z300,Z3733,Z7573,Z300⟩,⟨Z1109,(R (R Z4901 u124 124) u126 126),Z1109,Z1109⟩,⟨Z1858,(R (R Z5589 u26 26) u90 90),Z1858,Z1858⟩,⟨(R u56 Z2633 56),(R Z6942 u70 70),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4020 u102 102),Z7755,(R u78 Z486 78)⟩,⟨Z1244,(R Z5026 u124 124),Z1244,Z1244⟩,⟨Z2050,Z5693,Z2050,Z2050⟩,⟨(R (R u56 Z2864 56) u64 64),Z7068,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z724,(R (R (R Z4440 u26 26) u90 90) u102 102),Z724,Z724⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5282 u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2229 107),(R (R Z5850 u124 124) u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u127 (R Z3260 u111 111) 127),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z160,Z3598,Z7440,Z160⟩,⟨Z1025,(R Z4797 u126 126),Z1025,Z1025⟩,⟨Z1662,(R (R Z5485 u102 102) u124 124),Z1662,Z1662⟩,⟨(R u113 Z2507 113),Z6844,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z333,Z3794,(R Z7632 u64 64),Z333⟩,⟨(R Z1142 u70 70),Z4959,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1884,(R (R (R Z5609 u26 26) u90 90) u102 102),Z1884,Z1884⟩,⟨(R u49 Z2687 49),(R Z6978 u70 70),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4116 u126 126),Z7787,(R u107 Z548 107)⟩,⟨Z1360,(R Z5205 u124 124),Z1360,Z1360⟩,⟨(R u56 Z2066 56),(R (R Z5730 u102 102) u126 126),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R Z2970 u26 26),(R Z7157 u64 64),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4472,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1501,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1501,Z1501⟩,⟨(R u43 Z2250 43),(R (R Z6286 u16 16) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3351,(R (R (R Z7352 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,(R (R Z7357 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z883,Z4520,Z883,Z883⟩,⟨Z1513,(R (R Z5338 u87 87) u126 126),Z1513,Z1513⟩,⟨(R u107 Z2272 107),Z6450,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z166,Z3613,Z7451,Z166⟩,⟨Z1030,(R Z4810 u124 124),Z1030,Z1030⟩,⟨Z1673,(R (R (R Z5509 u26 26) u87 87) u90 90),Z1673,Z1673⟩,⟨(R u113 Z2512 113),(R Z6855 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z348,Z3813,Z7648,Z348⟩,⟨(R Z1147 u70 70),(R (R (R Z4966 u26 26) u87 87) u90 90),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1889,(R (R (R Z5615 u26 26) u90 90) u126 126),Z1889,Z1889⟩,⟨(R u113 Z2712 113),(R Z6996 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4208,(R Z7793 u64 64),(R u107 Z558 107)⟩,⟨Z1381,(R Z5220 u126 126),Z1381,Z1381⟩,⟨Z2082,(R Z5741 u126 126),Z2082,Z2082⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7166 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3433,(R (R Z7374 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z957,Z4604,Z957,Z957⟩,⟨(R u78 Z1553 78),Z5367,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2315 109),Z6736,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z186,Z3649,Z7483,Z186⟩,⟨Z1057,(R (R Z4832 u26 26) u90 90),Z1057,Z1057⟩,⟨Z1754,(R (R Z5530 u87 87) u126 126),Z1754,Z1754⟩,⟨(R u49 Z2530 49),(R (R (R Z6885 u16 16) u70 70) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3862,Z7675,(R Z377 u16 16)⟩,⟨Z1166,(R (R Z4985 u26 26) u90 90),Z1166,Z1166⟩,⟨Z1959,(R (R Z5638 u26 26) u90 90),Z1959,Z1959⟩,⟨Z2759,(R Z7023 u70 70),Z2759,Z2759⟩⟩,⟨⟨Z607,(R (R Z4318 u26 26) u90 90),Z7827,Z607⟩,⟨Z1407,(R (R Z5242 u26 26) u90 90),Z1407,Z1407⟩,⟨Z2171,(R Z5772 u126 126),Z2171,Z2171⟩,⟨(R Z3075 u64 64),(R (R Z7301 u16 16) u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3496,(R (R (R Z7391 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨Z992,Z4736,Z992,Z992⟩,⟨Z1601,(R Z5410 u126 126),Z1601,Z1601⟩,⟨(R u45 Z2337 45),Z6779,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3688,(R Z7545 u64 64),(R u65 Z237 65)⟩,⟨Z1098,Z4869,Z1098,Z1098⟩,⟨(R u107 Z1818 107),(R (R Z5557 u87 87) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3985,Z7718,(R u65 Z434 65)⟩,⟨Z1215,(R Z5010 u126 126),Z1215,Z1215⟩,⟨Z2028,(R Z5669 u124 124),Z2028,Z2028⟩,⟨(R u56 Z2841 56),(R (R Z7056 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4423 u26 26) u90 90),(R Z7851 u64 64),(R u109 Z659 109)⟩,⟨Z1433,(R Z5266 u126 126),Z1433,Z1433⟩,⟨(R u43 Z2213 43),(R (R Z5814 u124 124) u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3181 u64 64),(R (R Z7320 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3557,Z7415,(R u65 Z118 65)⟩,⟨Z1008,Z4774,Z1008,Z1008⟩,⟨(R Z1647 u64 64),(R Z5451 u124 124),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R (R Z2483 u80 80) u111 111),Z6819,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z310,Z3758,Z7589,Z310⟩,⟨Z1114,Z4928,Z1114,Z1114⟩,⟨Z1866,(R (R (R Z5595 u26 26) u90 90) u124 124),Z1866,Z1866⟩,⟨Z2648,(R Z6955 u70 70),Z2648,Z2648⟩⟩,⟨⟨(R u78 Z503 78),Z4056,(R Z7762 u64 64),(R u78 Z503 78)⟩,⟨(R Z1253 u120 120),Z5036,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2055 56),Z5708,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u113 Z2921 113),(R Z7081 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z750,(R (R Z4447 u26 26) u90 90),Z750,Z750⟩,⟨Z1468,(R (R Z5290 u102 102) u126 126),Z1468,Z1468⟩,⟨(R u107 Z2239 107),(R Z6026 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7336 u16 16) u80 80),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3382,(R (R (R Z7361 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨(R Z907 u26 26),(R Z4548 u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1517,(R (R Z5343 u26 26) u90 90),Z1517,Z1517⟩,⟨(R Z2294 u124 124),(R Z6685 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z174,Z3617,(R Z7460 u64 64),Z174⟩,⟨Z1034,(R Z4816 u87 87),Z1034,Z1034⟩,⟨(R Z1677 u80 80),(R (R (R (R Z5513 u26 26) u87 87) u90 90) u102 102),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2516 113),Z6865,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3827,Z7656,(R Z352 u87 87)⟩,⟨Z1153,(R Z4970 u87 87),Z1153,Z1153⟩,⟨(R u45 Z1899 45),(R (R Z5620 u26 26) u90 90),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2719 113),(R Z7003 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z573,Z4236,Z7809,Z573⟩,⟨Z1385,(R Z5225 u87 87),Z1385,Z1385⟩,⟨(R (R Z2098 u102 102) u120 120),(R Z5753 u102 102),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R u43 Z3009 43),(R (R Z7175 u16 16) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨Z35,Z3439,(R (R Z7378 u16 16) u80 80),Z35⟩,⟨Z962,(R Z4628 u102 102),Z962,Z962⟩,⟨Z1573,Z5375,Z1573,Z1573⟩,⟨(R u109 Z2323 109),(R (R Z6767 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z190,Z3656,Z7502,Z190⟩,⟨Z1067,Z4838,Z1067,Z1067⟩,⟨Z1772,(R Z5537 u87 87),Z1772,Z1772⟩,⟨(R u113 Z2550 113),(R Z6895 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z386,Z3868,Z7680,Z386⟩,⟨Z1173,Z4991,Z1173,Z1173⟩,⟨Z1965,(R (R (R Z5645 u26 26) u90 90) u126 126),Z1965,Z1965⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z7027 u70 70),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z615,(R Z4364 u126 126),Z7833,Z615⟩,⟨Z1411,Z5248,Z1411,Z1411⟩,⟨Z2177,(R Z5780 u124 124),Z2177,Z2177⟩,⟨(R u45 Z3113 45),(R (R Z7305 u16 16) u80 80),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,(R (R (R Z7396 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨Z996,Z4740,Z996,Z996⟩,⟨(R u127 Z1608 127),(R (R Z5429 u87 87) u126 126),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6785,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z260,Z3712,(R Z7560 u64 64),Z260⟩,⟨Z1102,(R Z4876 u102 102),Z1102,Z1102⟩,⟨Z1837,(R Z5572 u87 87),Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R Z6932 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z3997 u26 26) u90 90),Z7746,(R u65 Z449 65)⟩,⟨(R u56 Z1219 56),Z5015,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2038,(R Z5678 u126 126),Z2038,Z2038⟩,⟨(R u56 Z2847 56),(R (R Z7060 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4430 u26 26) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1444,Z5271,Z1444,Z1444⟩,⟨(R u43 Z2218 43),(R (R Z5825 u102 102) u124 124),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u127 Z3239 127),(R (R Z7324 u16 16) u80 80),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,Z7423,(R u65 Z128 65)⟩,⟨Z1018,(R Z4782 u126 126),Z1018,Z1018⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5461 u124 124),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),Z6827,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z320,Z3762,Z7601,Z320⟩,⟨Z1125,(R Z4935 u126 126),Z1125,Z1125⟩,⟨Z1875,(R (R (R Z5600 u26 26) u90 90) u102 102),Z1875,Z1875⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6962 u70 70),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z522 43),Z4076,(R Z7767 u64 64),(R u43 Z522 43)⟩,⟨(R Z1279 u26 26),(R Z5048 u124 124),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u56 Z2059 56),Z5712,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u113 Z2937 113),Z7119,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z4452 u26 26) u90 90),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1474,(R Z5300 u124 124),Z1474,Z1474⟩,⟨(R u43 Z2243 43),(R (R Z6246 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3322,(R (R Z7340 u16 16) u80 80),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3393,(R (R Z7366 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z930 u90 90),Z4572,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1523,(R (R Z5347 u26 26) u90 90),Z1523,Z1523⟩,⟨(R u45 Z2303 45),(R (R (R Z6715 u16 16) u70 70) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z178,Z3632,Z7468,Z178⟩,⟨Z1038,(R (R Z4823 u87 87) u124 124),Z1038,Z1038⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R (R Z5518 u26 26) u87 87) u90 90) u124 124),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2521 113),Z6874,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z357,Z3831,Z7664,Z357⟩,⟨Z1158,(R (R Z4976 u87 87) u124 124),Z1158,Z1158⟩,⟨(R u109 Z1931 109),(R (R (R Z5626 u26 26) u90 90) u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2731,(R (R Z7008 u64 64) u70 70),Z2731,Z2731⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4261 u26 26) u90 90),(R Z7814 u64 64),(R Z588 u16 16)⟩,⟨Z1390,(R (R Z5233 u87 87) u126 126),Z1390,Z1390⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5759 u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3041 107),(R Z7237 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3464,(R (R Z7383 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z983 u87 87),Z4676,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1578,Z5384,Z1578,Z1578⟩,⟨(R u109 Z2327 109),(R (R Z6771 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z194,Z3674,(R Z7511 u64 64),Z194⟩,⟨(R Z1089 u87 87),(R Z4847 u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1780 u102 102),(R Z5544 u87 87),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2554 113),(R (R (R Z6919 u16 16) u70 70) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3876,(R Z7684 u64 64),(R (R Z401 u70 70) u80 80)⟩,⟨(R u56 Z1205 56),Z4997,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1996,(R Z5655 u102 102),Z1996,Z1996⟩,⟨(R u56 Z2790 56),(R (R Z7033 u64 64) u70 70),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4372 u26 26) u87 87) u90 90),(R Z7839 u64 64),(R u45 Z631 45)⟩,⟨Z1419,Z5253,Z1419,Z1419⟩,⟨Z2201,(R Z5790 u102 102),Z2201,Z2201⟩,⟨(R u127 (R u109 Z3147 109) 127),(R (R Z7310 u16 16) u80 80),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,Z7402,(R u1 Z91 1)⟩,⟨Z1000,Z4745,Z1000,Z1000⟩,⟨(R u127 Z1617 127),(R (R Z5434 u26 26) u90 90),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R Z2456 u64 64),Z6790,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z271 u14 14),Z3718,Z7568,(R Z271 u14 14)⟩,⟨Z1106,Z4884,Z1106,Z1106⟩,⟨Z1850,(R (R (R Z5584 u87 87) u124 124) u126 126),Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R Z6938 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z474,Z4004,Z7752,Z474⟩,⟨Z1238,Z5022,Z1238,Z1238⟩,⟨(R Z2047 u111 111),Z5687,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u56 Z2856 56),(R (R Z7065 u16 16) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R Z4435 u26 26) u90 90),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R Z1460 u90 90),(R Z5277 u102 102),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2225 43),(R Z5840 u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u127 Z3246 127),(R (R Z7328 u16 16) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨Z152,Z3585,Z7429,Z152⟩,⟨Z1022,Z4790,Z1022,Z1022⟩,⟨Z1656,(R Z5478 u124 124),Z1656,Z1656⟩,⟨(R u49 Z2503 49),Z6841,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z328,Z3769,Z7619,Z328⟩,⟨Z1134,Z4954,Z1134,Z1134⟩,⟨Z1880,(R (R (R Z5605 u26 26) u90 90) u124 124),Z1880,Z1880⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z6970 u64 64) u70 70),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z542 107),Z4100,(R Z7781 u64 64),(R u107 Z542 107)⟩,⟨(R Z1304 u90 90),(R Z5200 u102 102),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u56 Z2063 56),(R Z5726 u102 102),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2957,Z7143,Z2957,Z2957⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4462 u26 26) u90 90) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1492,(R (R Z5310 u124 124) u126 126),Z1492,Z1492⟩,⟨(R u43 Z2247 43),(R (R Z6263 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3327,(R (R Z7345 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3412,(R (R Z7370 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z934 u90 90),(R Z4584 u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1541 u26 26),(R Z5360 u124 124),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 Z2310 45),(R Z6727 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z182,Z3639,Z7475,Z182⟩,⟨Z1042,(R (R Z4828 u26 26) u90 90),Z1042,Z1042⟩,⟨Z1731,(R Z5523 u87 87),Z1731,Z1731⟩,⟨(R u49 Z2525 49),Z6878,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z365,Z3858,Z7669,Z365⟩,⟨Z1162,(R (R Z4981 u26 26) u90 90),Z1162,Z1162⟩,⟨Z1949,(R (R Z5632 u26 26) u90 90),Z1949,Z1949⟩,⟨(R u56 Z2748 56),(R Z7018 u70 70),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z593,Z4280,(R Z7822 u64 64),Z593⟩,⟨Z1394,(R (R Z5238 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5765 u102 102) u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3066,(R (R Z7297 u16 16) u80 80),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R (R (R Z7387 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨(R Z988 u87 87),(R Z4704 u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1586,(R (R Z5395 u102 102) u126 126),Z1586,Z1586⟩,⟨(R u45 Z2331 45),(R (R Z6775 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3682,Z7527,(R u1 Z213 1)⟩,⟨(R Z1094 u87 87),(R Z4860 u102 102),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u43 Z1801 43),(R (R Z5549 u87 87) u126 126),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2558 113),(R (R (R Z6924 u16 16) u70 70) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3881,Z7689,(R (R Z405 u70 70) u80 80)⟩,⟨Z1209,(R Z5004 u102 102),Z1209,Z1209⟩,⟨Z2020,(R Z5661 u126 126),Z2020,Z2020⟩,⟨(R u56 Z2797 56),Z7044,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4414 u87 87) u126 126),(R Z7845 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1423,(R Z5260 u102 102),Z1423,Z1423⟩,⟨Z2205,Z5797,Z2205,Z2205⟩,⟨Z3176,(R (R Z7316 u16 16) u80 80),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,Z7411,(R u1 Z104 1)⟩,⟨Z1004,Z4768,Z1004,Z1004⟩,⟨Z1627,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1627,Z1627⟩,⟨(R (R Z2460 u16 16) u64 64),Z6797,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z302,Z3735,Z7574,Z302⟩,⟨Z1110,Z4922,Z1110,Z1110⟩,⟨Z1859,(R (R (R Z5590 u26 26) u90 90) u102 102),Z1859,Z1859⟩,⟨(R u56 Z2639 56),(R Z6943 u70 70),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R u78 Z492 78),Z4032,(R Z7758 u64 64),(R u78 Z492 78)⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5027 u126 126),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2051,(R Z5695 u124 124),Z2051,Z2051⟩,⟨(R (R u56 Z2865 56) u64 64),Z7074,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4442 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1464 u124 124),(R Z5283 u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2230 107),(R Z5854 u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u127 (R Z3261 u111 111) 127),(R (R Z7332 u16 16) u80 80),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z161,Z3601,Z7444,Z161⟩,⟨Z1026,(R Z4799 u87 87),Z1026,Z1026⟩,⟨Z1664,(R Z5491 u124 124),Z1664,Z1664⟩,⟨(R u113 Z2508 113),Z6846,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z335,Z3795,Z7637,Z335⟩,⟨Z1143,Z4960,Z1143,Z1143⟩,⟨Z1885,(R (R Z5610 u26 26) u90 90),Z1885,Z1885⟩,⟨(R u49 Z2688 49),(R Z6979 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4200 u87 87),Z7789,(R u107 Z551 107)⟩,⟨Z1361,(R Z5206 u126 126),Z1361,Z1361⟩,⟨Z2067,(R Z5735 u124 124),Z2067,Z2067⟩,⟨(R (R Z2993 u124 124) u126 126),Z7158,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4484 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1503,(R Z5328 u87 87),Z1503,Z1503⟩,⟨(R u43 Z2251 43),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3352,(R (R Z7353 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3373,(R (R Z7358 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z904 u26 26),(R Z4524 u102 102),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1514,(R (R Z5340 u26 26) u90 90),Z1514,Z1514⟩,⟨(R u107 Z2273 107),Z6454,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z167,Z3614,(R Z7452 u64 64),Z167⟩,⟨Z1031,(R Z4811 u126 126),Z1031,Z1031⟩,⟨(R Z1674 u80 80),(R (R (R Z5510 u26 26) u87 87) u90 90),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2513 113),Z6858,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3816,Z7650,(R Z349 u87 87)⟩,⟨Z1149,(R Z4967 u87 87),Z1149,Z1149⟩,⟨Z1890,(R (R (R Z5617 u26 26) u90 90) u102 102),Z1890,Z1890⟩,⟨(R u113 Z2713 113),(R (R Z7000 u64 64) u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z559,Z4220,(R Z7795 u64 64),Z559⟩,⟨Z1382,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1382,Z1382⟩,⟨Z2084,(R Z5744 u124 124),Z2084,Z2084⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7167,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3434,(R (R Z7375 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z958,(R Z4612 u124 124),Z958,Z958⟩,⟨(R u78 Z1559 78),Z5368,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2316 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z187,Z3651,(R Z7485 u64 64),Z187⟩,⟨Z1063,(R (R Z4833 u26 26) u90 90),Z1063,Z1063⟩,⟨Z1755,(R Z5532 u87 87),Z1755,Z1755⟩,⟨(R u49 Z2531 49),(R Z6886 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3863,Z7676,(R Z378 u16 16)⟩,⟨Z1167,(R (R Z4986 u26 26) u90 90),Z1167,Z1167⟩,⟨Z1961,(R (R (R Z5640 u26 26) u90 90) u124 124),Z1961,Z1961⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z7024 u70 70),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4320 u26 26) u90 90),(R Z7829 u64 64),(R Z612 u80 80)⟩,⟨Z1408,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1408,Z1408⟩,⟨Z2174,Z5774,Z2174,Z2174⟩,⟨(R Z3077 u64 64),(R (R Z7302 u16 16) u80 80),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3498,(R (R Z7392 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z993,(R Z4737 u87 87),Z993,Z993⟩,⟨(R u127 Z1602 127),(R (R Z5415 u124 124) u126 126),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 Z2356 109),Z6781,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3707,Z7548,(R u65 Z239 65)⟩,⟨Z1099,Z4871,Z1099,Z1099⟩,⟨(R u107 Z1819 107),(R (R Z5561 u87 87) u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2591 49),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3987,(R Z7732 u64 64),(R u65 Z437 65)⟩,⟨(R u56 Z1216 56),Z5012,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2029,(R Z5670 u126 126),Z2029,Z2029⟩,⟨(R u56 Z2843 56),(R (R Z7057 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4424 u26 26) u90 90),(R Z7852 u64 64),(R u109 Z660 109)⟩,⟨(R Z1434 u26 26),Z5268,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2214 43),(R Z5818 u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3182 u64 64),(R (R Z7321 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3559,Z7418,(R u65 Z125 65)⟩,⟨Z1009,Z4775,Z1009,Z1009⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5452 u126 126),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6822,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z315,Z3759,Z7592,Z315⟩,⟨Z1115,(R Z4929 u102 102),Z1115,Z1115⟩,⟨Z1869,(R (R (R Z5596 u26 26) u90 90) u126 126),Z1869,Z1869⟩,⟨Z2652,(R (R Z6958 u64 64) u70 70),Z2652,Z2652⟩⟩,⟨⟨(R Z509 u90 90),(R Z4068 u87 87),Z7763,(R Z509 u90 90)⟩,⟨Z1254,(R Z5040 u126 126),Z1254,Z1254⟩,⟨Z2056,(R Z5709 u102 102),Z2056,Z2056⟩,⟨(R u113 Z2924 113),Z7111,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z764,(R (R Z4448 u26 26) u90 90),Z764,Z764⟩,⟨Z1471,(R Z5295 u124 124),Z1471,Z1471⟩,⟨(R u107 Z2240 107),(R (R Z6098 u64 64) u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3317,(R (R Z7337 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3385,(R (R Z7362 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z908 u26 26),Z4556,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1518,(R (R (R Z5344 u26 26) u90 90) u102 102),Z1518,Z1518⟩,⟨(R u45 Z2299 45),(R Z6687 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z175,Z3618,Z7463,Z175⟩,⟨Z1035,(R Z4817 u87 87),Z1035,Z1035⟩,⟨Z1678,(R (R (R Z5514 u26 26) u87 87) u90 90),Z1678,Z1678⟩,⟨(R u113 Z2517 113),(R Z6868 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z353,Z3828,(R Z7659 u64 64),Z353⟩,⟨Z1154,(R (R Z4971 u87 87) u102 102),Z1154,Z1154⟩,⟨(R u45 Z1905 45),(R (R (R Z5622 u26 26) u90 90) u124 124),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2720 113),(R Z7004 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z579,(R Z4244 u124 124),Z7810,Z579⟩,⟨Z1387,(R Z5226 u87 87),Z1387,Z1387⟩,⟨(R (R Z2099 u102 102) u120 120),Z5754,(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨(R u43 Z3015 43),(R (R Z7176 u16 16) u80 80),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,(R (R Z7379 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z970,(R Z4632 u102 102),Z970,Z970⟩,⟨Z1574,(R Z5379 u124 124),Z1574,Z1574⟩,⟨(R u109 Z2324 109),(R (R Z6768 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z191,Z3658,Z7504,Z191⟩,⟨Z1068,(R Z4841 u102 102),Z1068,Z1068⟩,⟨Z1773,(R (R Z5539 u87 87) u124 124),Z1773,Z1773⟩,⟨(R u113 Z2551 113),(R (R (R Z6901 u16 16) u70 70) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z389,Z3873,(R Z7681 u64 64),Z389⟩,⟨Z1201,Z4993,Z1201,Z1201⟩,⟨Z1966,(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),Z1966,Z1966⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7030 u64 64) u70 70),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R Z4369 u26 26) u87 87) u90 90),Z7835,(R Z616 u80 80)⟩,⟨Z1412,Z5249,Z1412,Z1412⟩,⟨Z2178,(R Z5781 u126 126),Z2178,Z2178⟩,⟨(R u45 Z3115 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3505,(R (R (R Z7397 u16 16) u64 64) u80 80),(R Z87 u70 70)⟩,⟨Z997,Z4741,Z997,Z997⟩,⟨Z1610,(R (R Z5431 u26 26) u90 90),Z1610,Z1610⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6786,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z263,Z3713,(R Z7563 u64 64),Z263⟩,⟨Z1103,(R Z4878 u102 102),Z1103,Z1103⟩,⟨Z1843,(R (R Z5574 u87 87) u124 124),Z1843,Z1843⟩,⟨(R u113 Z2605 113),(R Z6933 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z455,(R (R Z3998 u26 26) u90 90),Z7748,Z455⟩,⟨(R u56 Z1220 56),(R Z5018 u124 124),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z2043 u111 111),(R Z5682 u102 102),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u56 Z2850 56),(R (R Z7062 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R Z4432 u26 26) u90 90),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1445,Z5272,Z1445,Z1445⟩,⟨(R u43 Z2222 43),(R (R Z5829 u102 102) u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u127 Z3241 127),(R (R Z7325 u16 16) u80 80),(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,Z7424,(R u65 Z130 65)⟩,⟨Z1019,(R (R Z4786 u26 26) u90 90),Z1019,Z1019⟩,⟨Z1652,(R Z5462 u126 126),Z1652,Z1652⟩,⟨(R u49 Z2491 49),(R Z6828 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z323,Z3763,Z7608,Z323⟩,⟨Z1128,(R (R Z4939 u26 26) u90 90),Z1128,Z1128⟩,⟨Z1876,(R (R Z5601 u26 26) u90 90),Z1876,Z1876⟩,⟨(R Z2677 u120 120),(R Z6963 u70 70),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u43 Z525 43),Z4080,(R Z7768 u64 64),(R u43 Z525 43)⟩,⟨Z1292,(R (R Z5054 u124 124) u126 126),Z1292,Z1292⟩,⟨Z2060,(R Z5714 u124 124),Z2060,Z2060⟩,⟨Z2946,(R Z7127 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R (R Z4458 u26 26) u90 90) u124 124),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1477,(R Z5301 u126 126),Z1477,Z1477⟩,⟨(R u43 Z2244 43),(R (R Z6247 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3323,(R (R Z7341 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3394,(R (R Z7367 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z931 u90 90),(R Z4577 u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1528,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1528,Z1528⟩,⟨(R u45 Z2306 45),(R Z6716 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z179,Z3633,Z7470,Z179⟩,⟨Z1039,(R (R Z4824 u87 87) u126 126),Z1039,Z1039⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R (R Z5519 u26 26) u87 87) u90 90) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,Z6875,Z2522,Z2522⟩⟩,⟨⟨Z359,Z3832,Z7665,Z359⟩,⟨Z1159,(R (R Z4977 u87 87) u126 126),Z1159,Z1159⟩,⟨(R Z1939 u102 102),(R (R (R Z5627 u26 26) u90 90) u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2734,(R Z7009 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z589,(R (R Z4262 u26 26) u90 90),(R Z7816 u64 64),Z589⟩,⟨Z1391,(R (R Z5235 u26 26) u90 90),Z1391,Z1391⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5761 u102 102),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R (R Z7293 u16 16) u80 80),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,(R (R Z7384 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z984 u87 87),(R Z4684 u124 124),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1580,Z5385,Z1580,Z1580⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z6772 u16 16) u80 80),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R u1 Z195 1),Z3675,Z7522,(R u1 Z195 1)⟩,⟨(R Z1090 u87 87),Z4849,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1782 u102 102),(R Z5545 u87 87),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2555 113),(R (R (R Z6920 u16 16) u70 70) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z402 u70 70),Z3877,(R Z7686 u64 64),(R Z402 u70 70)⟩,⟨Z1206,(R Z4999 u124 124),Z1206,Z1206⟩,⟨Z2006,Z5657,Z2006,Z2006⟩,⟨(R u56 Z2791 56),(R (R Z7035 u64 64) u70 70),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4379 u87 87),(R Z7841 u64 64),(R u45 Z633 45)⟩,⟨Z1420,(R Z5255 u124 124),Z1420,Z1420⟩,⟨Z2202,(R Z5791 u102 102),Z2202,Z2202⟩,⟨(R u109 Z3150 109),(R (R Z7312 u16 16) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3522,Z7406,(R u1 Z92 1)⟩,⟨Z1001,Z4746,Z1001,Z1001⟩,⟨(R Z1619 u87 87),(R (R (R Z5435 u26 26) u90 90) u102 102),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R Z2457 u16 16),(R Z6792 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z272 u14 14),Z3719,Z7569,(R Z272 u14 14)⟩,⟨Z1107,(R Z4895 u124 124),Z1107,Z1107⟩,⟨Z1853,(R (R Z5587 u26 26) u90 90),Z1853,Z1853⟩,⟨(R u113 Z2617 113),(R Z6939 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4012,(R Z7753 u64 64),(R (R Z480 u14 14) u26 26)⟩,⟨Z1239,Z5023,Z1239,Z1239⟩,⟨(R Z2048 u111 111),(R Z5690 u124 124),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u56 Z2859 56),(R (R Z7066 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z4436 u26 26) u90 90),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5278,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2226 107),(R Z5841 u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u127 Z3252 127),(R (R Z7329 u16 16) u80 80),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z158,Z3589,Z7430,Z158⟩,⟨Z1023,(R Z4791 u102 102),Z1023,Z1023⟩,⟨Z1658,(R Z5479 u126 126),Z1658,Z1658⟩,⟨(R u49 Z2505 49),Z6842,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z330,Z3771,(R Z7626 u64 64),Z330⟩,⟨Z1136,Z4957,Z1136,Z1136⟩,⟨Z1881,(R (R (R Z5606 u26 26) u90 90) u126 126),Z1881,Z1881⟩,⟨Z2681,(R Z6973 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u107 Z545 107),(R Z4112 u124 124),Z7782,(R u107 Z545 107)⟩,⟨(R Z1305 u90 90),Z5201,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2064,(R Z5727 u102 102),Z2064,Z2064⟩,⟨Z2958,(R Z7151 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4463 u26 26) u90 90) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1493,(R (R Z5314 u26 26) u90 90),Z1493,Z1493⟩,⟨(R u43 Z2248 43),(R (R Z6277 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3337,(R (R Z7347 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3413,(R (R Z7371 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z941,(R Z4592 u102 102),Z941,Z941⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5361 u126 126),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2311 45),(R (R Z6730 u64 64) u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z183,Z3641,Z7476,Z183⟩,⟨Z1044,(R (R Z4829 u26 26) u90 90),Z1044,Z1044⟩,⟨Z1742,(R Z5526 u87 87),Z1742,Z1742⟩,⟨(R u49 Z2526 49),(R Z6880 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z366,Z3859,(R Z7672 u64 64),Z366⟩,⟨Z1163,(R (R Z4982 u26 26) u90 90),Z1163,Z1163⟩,⟨Z1950,(R (R Z5633 u26 26) u90 90),Z1950,Z1950⟩,⟨(R u56 Z2749 56),(R Z7020 u70 70),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z594,Z4296,Z7823,Z594⟩,⟨Z1395,(R (R (R Z5239 u26 26) u90 90) u102 102),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5766 u102 102) u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3067,(R (R Z7298 u16 16) u80 80),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,(R (R Z7388 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z989,(R (R Z4722 u124 124) u126 126),Z989,Z989⟩,⟨Z1589,Z5403,Z1589,Z1589⟩,⟨(R u45 Z2332 45),(R (R Z6776 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3683,Z7529,(R u65 Z231 65)⟩,⟨Z1095,Z4861,Z1095,Z1095⟩,⟨(R u43 Z1802 43),(R (R Z5551 u87 87) u102 102),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2576 49),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z406,Z3926,Z7701,Z406⟩,⟨(R u56 Z1210 56),Z5005,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2021,Z5663,Z2021,Z2021⟩,⟨(R u127 Z2827 127),(R (R Z7053 u16 16) u80 80),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4416 u87 87) u126 126),(R Z7847 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1430,Z5262,Z1430,Z1430⟩,⟨Z2206,Z5802,Z2206,Z2206⟩,⟨Z3177,(R (R Z7317 u16 16) u80 80),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3546,Z7412,(R u65 Z115 65)⟩,⟨Z1005,Z4769,Z1005,Z1005⟩,⟨Z1630,(R (R (R Z5441 u26 26) u90 90) u126 126),Z1630,Z1630⟩,⟨Z2475,Z6801,Z2475,Z2475⟩⟩,⟨⟨Z305,Z3737,(R Z7577 u64 64),Z305⟩,⟨Z1111,(R (R Z4924 u26 26) u90 90),Z1111,Z1111⟩,⟨Z1862,(R (R Z5591 u26 26) u90 90),Z1862,Z1862⟩,⟨(R u56 Z2645 56),(R (R Z6945 u64 64) u70 70),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4040 u124 124),Z7759,(R u78 Z496 78)⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5031 u102 102),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u56 Z2052 56),(R Z5696 u126 126),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7075,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4444 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5285 u102 102),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2232 107),(R (R Z5860 u124 124) u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R (R Z7333 u16 16) u80 80),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z162,Z3602,Z7445,Z162⟩,⟨Z1027,(R (R Z4800 u26 26) u90 90),Z1027,Z1027⟩,⟨Z1666,(R Z5492 u126 126),Z1666,Z1666⟩,⟨(R u113 Z2509 113),(R Z6847 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z341,Z3799,Z7639,Z341⟩,⟨(R Z1144 u70 70),Z4961,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1886,(R (R Z5611 u26 26) u90 90),Z1886,Z1886⟩,⟨(R u49 Z2694 49),(R Z6980 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4202 u26 26) u90 90),(R Z7790 u64 64),(R u107 Z554 107)⟩,⟨Z1362,(R (R Z5209 u26 26) u90 90),Z1362,Z1362⟩,⟨(R u56 Z2068 56),(R Z5736 u126 126),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7159,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4492,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1506,(R Z5330 u87 87),Z1506,Z1506⟩,⟨(R u43 Z2252 43),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3353,(R (R Z7354 u16 16) u80 80),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3375,(R (R Z7359 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z905 u26 26),Z4532,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1515,(R (R Z5341 u26 26) u90 90),Z1515,Z1515⟩,⟨(R u107 Z2275 107),Z6474,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z172,Z3615,Z7456,Z172⟩,⟨Z1032,(R (R (R Z4813 u26 26) u87 87) u90 90),Z1032,Z1032⟩,⟨(R Z1675 u80 80),(R (R (R Z5511 u26 26) u87 87) u90 90),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2514 113),(R Z6862 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3823,(R Z7651 u64 64),(R Z350 u87 87)⟩,⟨Z1151,(R Z4968 u87 87),Z1151,Z1151⟩,⟨(R u45 Z1892 45),(R (R Z5618 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),(R Z7001 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z565,(R Z4224 u102 102),Z7803,Z565⟩,⟨Z1383,(R Z5223 u87 87),Z1383,Z1383⟩,⟨Z2093,(R Z5745 u126 126),Z2093,Z2093⟩,⟨Z2999,(R Z7169 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3436,(R (R (R Z7376 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨Z959,(R Z4616 u126 126),Z959,Z959⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5371 u126 126),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2317 109),(R (R Z6765 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z188,Z3653,(R Z7487 u64 64),Z188⟩,⟨Z1064,(R (R (R Z4835 u26 26) u90 90) u124 124),Z1064,Z1064⟩,⟨Z1756,(R Z5533 u87 87),Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R Z6889 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3864,(R Z7677 u64 64),(R Z379 u16 16)⟩,⟨Z1169,(R (R (R Z4988 u26 26) u90 90) u124 124),Z1169,Z1169⟩,⟨Z1962,(R (R (R Z5641 u26 26) u90 90) u126 126),Z1962,Z1962⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7025 u70 70),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z613 u80 80),Z4326,(R Z7831 u64 64),(R Z613 u80 80)⟩,⟨Z1409,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1409,Z1409⟩,⟨Z2175,(R Z5776 u124 124),Z2175,Z2175⟩,⟨(R Z3078 u64 64),(R (R Z7303 u16 16) u80 80),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R (R Z7393 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z994,(R (R Z4738 u26 26) u90 90),Z994,Z994⟩,⟨Z1604,(R (R (R Z5418 u26 26) u87 87) u90 90),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6783,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R Z244 u70 70),Z3708,(R Z7551 u64 64),(R Z244 u70 70)⟩,⟨Z1100,(R Z4873 u124 124),Z1100,Z1100⟩,⟨(R u107 Z1828 107),(R (R (R Z5564 u87 87) u102 102) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),(R (R (R Z6930 u16 16) u70 70) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3990,Z7733,(R u65 Z440 65)⟩,⟨(R u56 Z1217 56),(R Z5013 u102 102),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2032,Z5673,Z2032,Z2032⟩,⟨(R u56 Z2844 56),(R (R Z7058 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4426 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1435 u26 26),(R Z5269 u102 102),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2216 43),(R (R Z5821 u102 102) u126 126),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3184 u64 64),(R (R Z7322 u16 16) u80 80),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3560,Z7419,(R u65 Z126 65)⟩,⟨Z1016,Z4779,Z1016,Z1016⟩,⟨(R (R Z1649 u16 16) u64 64),Z5455,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R (R Z2485 u80 80) u111 111),Z6823,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z317,Z3760,Z7593,Z317⟩,⟨Z1122,Z4932,Z1122,Z1122⟩,⟨Z1870,(R (R Z5598 u26 26) u90 90),Z1870,Z1870⟩,⟨Z2664,(R Z6959 u70 70),Z2664,Z2664⟩⟩,⟨⟨Z512,(R (R Z4070 u26 26) u90 90),(R Z7765 u64 64),Z512⟩,⟨Z1270,Z5042,Z1270,Z1270⟩,⟨(R u56 Z2057 56),Z5710,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u113 Z2928 113),Z7112,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z767,(R (R Z4450 u26 26) u90 90),Z767,Z767⟩,⟨Z1472,(R Z5296 u126 126),Z1472,Z1472⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6166 u64 64),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3319,(R (R Z7338 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3388,(R (R Z7364 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z921,(R Z4560 u102 102),Z921,Z921⟩,⟨Z1519,(R (R Z5345 u26 26) u90 90),Z1519,Z1519⟩,⟨(R u45 Z2300 45),Z6694,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z176,Z3619,Z7464,Z176⟩,⟨Z1036,(R Z4820 u87 87),Z1036,Z1036⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5515 u26 26) u87 87) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),Z6869,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z354,Z3829,Z7662,Z354⟩,⟨Z1155,(R Z4973 u87 87),Z1155,Z1155⟩,⟨(R u45 Z1910 45),(R (R (R Z5623 u26 26) u90 90) u126 126),(R u45 Z1910 45),(R u45 Z1910 45)⟩,⟨(R u113 Z2725 113),(R Z7005 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4246 u126 126),(R Z7811 u64 64),(R Z586 u16 16)⟩,⟨Z1388,(R Z5230 u87 87),Z1388,Z1388⟩,⟨(R Z2100 u120 120),Z5755,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u43 Z3019 43),(R (R Z7184 u16 16) u80 80),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,(R (R Z7381 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z971,(R (R Z4640 u102 102) u124 124),Z971,Z971⟩,⟨Z1575,(R Z5380 u126 126),Z1575,Z1575⟩,⟨(R u109 Z2325 109),(R (R Z6769 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z192,Z3671,Z7507,Z192⟩,⟨Z1076,Z4842,Z1076,Z1076⟩,⟨(R Z1778 u102 102),(R (R Z5540 u87 87) u126 126),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2552 113),(R (R (R Z6917 u16 16) u70 70) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z398,Z3874,Z7682,Z398⟩,⟨Z1203,(R Z4994 u102 102),Z1203,Z1203⟩,⟨Z1967,Z5653,Z1967,Z1967⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z7031 u70 70),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4370 u26 26) u87 87) u90 90),(R Z7836 u64 64),(R Z617 u80 80)⟩,⟨Z1413,(R Z5250 u102 102),Z1413,Z1413⟩,⟨Z2196,(R (R Z5786 u124 124) u126 126),Z2196,Z2196⟩,⟨(R u127 (R u109 Z3143 109) 127),(R (R Z7307 u16 16) u80 80),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3517,Z7399,Z88⟩,⟨Z998,Z4742,Z998,Z998⟩,⟨(R u127 Z1611 127),(R (R Z5432 u26 26) u90 90),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6788,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z268 u14 14),Z3715,(R Z7566 u64 64),(R Z268 u14 14)⟩,⟨Z1104,(R (R Z4880 u102 102) u124 124),Z1104,Z1104⟩,⟨Z1847,(R (R Z5575 u87 87) u126 126),Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R Z6934 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z459,(R (R Z3999 u26 26) u90 90),Z7749,Z459⟩,⟨(R u56 Z1221 56),(R Z5019 u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z2044 u111 111),(R (R Z5684 u102 102) u124 124),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u56 Z2852 56),(R (R Z7063 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z4433 u26 26) u90 90),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1447,(R Z5274 u124 124),Z1447,Z1447⟩,⟨(R u43 Z2223 43),(R (R Z5830 u102 102) u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u127 Z3242 127),(R (R Z7326 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨Z139,Z3581,Z7425,Z139⟩,⟨Z1020,Z4787,Z1020,Z1020⟩,⟨Z1653,(R Z5473 u102 102),Z1653,Z1653⟩,⟨(R u49 Z2495 49),(R Z6838 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z324,Z3764,(R Z7611 u64 64),Z324⟩,⟨Z1130,(R Z4950 u126 126),Z1130,Z1130⟩,⟨Z1877,(R (R Z5602 u26 26) u90 90),Z1877,Z1877⟩,⟨(R Z2678 u124 124),(R Z6966 u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u43 Z530 43),Z4088,Z7772,(R u43 Z530 43)⟩,⟨(R Z1301 u90 90),(R Z5194 u87 87),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u56 Z2061 56),Z5720,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2947,Z7132,Z2947,Z2947⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R (R Z4460 u26 26) u90 90) u124 124),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1489,(R Z5304 u124 124),Z1489,Z1489⟩,⟨(R u43 Z2245 43),(R (R Z6254 u16 16) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3324,(R (R (R Z7342 u16 16) u64 64) u80 80),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,(R (R Z7368 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z932,(R Z4579 u124 124),Z932,Z932⟩,⟨Z1534,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1534,Z1534⟩,⟨(R u45 Z2308 45),(R Z6719 u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z180,Z3635,Z7471,Z180⟩,⟨Z1040,(R (R Z4826 u26 26) u90 90),Z1040,Z1040⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5521 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),Z6876,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z360,Z3845,Z7667,Z360⟩,⟨Z1160,(R (R Z4979 u26 26) u90 90),Z1160,Z1160⟩,⟨Z1946,(R (R (R (R Z5629 u26 26) u90 90) u102 102) u124 124),Z1946,Z1946⟩,⟨(R u56 Z2736 56),(R Z7010 u70 70),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4263 u26 26) u90 90),(R Z7817 u64 64),(R Z590 u16 16)⟩,⟨Z1392,(R (R Z5236 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5762 u102 102),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R (R Z7294 u16 16) u80 80),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3467,(R (R Z7385 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z985 u87 87),(R Z4688 u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1583,(R Z5388 u126 126),Z1583,Z1583⟩,⟨Z2329,(R (R Z6773 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R u1 Z200 1),Z3677,Z7525,(R u1 Z200 1)⟩,⟨(R Z1091 u87 87),Z4854,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1784,(R Z5546 u87 87),Z1784,Z1784⟩,⟨(R u113 Z2556 113),(R (R (R Z6922 u16 16) u70 70) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3878,(R Z7687 u64 64),(R (R Z403 u70 70) u80 80)⟩,⟨Z1207,(R Z5000 u126 126),Z1207,Z1207⟩,⟨Z2017,Z5658,Z2017,Z2017⟩,⟨(R u56 Z2793 56),(R (R Z7036 u64 64) u70 70),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4384 u87 87),(R Z7842 u64 64),(R u45 Z634 45)⟩,⟨Z1421,(R Z5256 u126 126),Z1421,Z1421⟩,⟨Z2203,(R (R Z5793 u102 102) u124 124),Z2203,Z2203⟩,⟨(R u109 Z3151 109),(R (R Z7314 u16 16) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3524,Z7407,(R u1 Z100 1)⟩,⟨Z1002,(R Z4748 u124 124),Z1002,Z1002⟩,⟨Z1625,(R (R Z5437 u26 26) u90 90),Z1625,Z1625⟩,⟨(R (R Z2458 u16 16) u64 64),Z6794,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z273 u14 14),Z3722,Z7570,(R Z273 u14 14)⟩,⟨Z1108,(R Z4896 u126 126),Z1108,Z1108⟩,⟨Z1856,(R (R Z5588 u26 26) u90 90),Z1856,Z1856⟩,⟨Z2628,(R Z6941 u70 70),Z2628,Z2628⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4016,Z7754,(R (R Z484 u14 14) u26 26)⟩,⟨Z1241,Z5024,Z1241,Z1241⟩,⟨Z2049,(R Z5691 u126 126),Z2049,Z2049⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R (R Z7067 u16 16) u64 64) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R (R Z4438 u26 26) u90 90) u102 102),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5279,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2228 107),(R Z5844 u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u127 (R Z3258 u111 111) 127),(R (R Z7330 u16 16) u80 80),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z159,Z3596,(R Z7433 u64 64),Z159⟩,⟨Z1024,Z4792,Z1024,Z1024⟩,⟨Z1660,(R Z5483 u102 102),Z1660,Z1660⟩,⟨(R u113 Z2506 113),Z6843,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z331,Z3773,(R Z7631 u64 64),Z331⟩,⟨Z1139,(R Z4958 u102 102),Z1139,Z1139⟩,⟨Z1882,(R (R Z5608 u26 26) u90 90),Z1882,Z1882⟩,⟨(R u49 Z2682 49),(R Z6976 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4114 u126 126),(R Z7786 u64 64),(R u107 Z547 107)⟩,⟨Z1306,Z5203,Z1306,Z1306⟩,⟨(R u56 Z2065 56),(R (R Z5729 u102 102) u124 124),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2960,Z7154,Z2960,Z2960⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4464 u26 26) u90 90) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1497,(R Z5324 u124 124),Z1497,Z1497⟩,⟨(R u43 Z2249 43),(R (R Z6278 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3339,(R (R Z7349 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,(R (R Z7372 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z953,Z4596,Z953,Z953⟩,⟨Z1547,Z5363,Z1547,Z1547⟩,⟨(R u45 Z2312 45),(R (R Z6732 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z184,Z3642,Z7479,Z184⟩,⟨Z1045,(R (R (R Z4830 u26 26) u90 90) u102 102),Z1045,Z1045⟩,⟨Z1744,(R Z5527 u87 87),Z1744,Z1744⟩,⟨(R u49 Z2528 49),(R Z6882 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z369,Z3860,Z7673,Z369⟩,⟨Z1164,(R (R (R Z4983 u26 26) u90 90) u102 102),Z1164,Z1164⟩,⟨Z1955,(R (R (R Z5635 u26 26) u90 90) u124 124),Z1955,Z1955⟩,⟨(R u56 Z2750 56),(R (R Z7021 u64 64) u70 70),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z599,(R Z4304 u124 124),Z7825,Z599⟩,⟨Z1397,(R (R Z5240 u26 26) u90 90),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5768,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3073 u64 64),(R (R Z7299 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,(R (R Z7389 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z990,(R (R Z4724 u124 124) u126 126),Z990,Z990⟩,⟨(R Z1594 u63 63),(R Z5406 u126 126),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u45 Z2334 45),(R (R Z6777 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3684,(R Z7530 u64 64),(R u65 Z232 65)⟩,⟨Z1096,(R Z4865 u124 124),Z1096,Z1096⟩,⟨Z1807,(R Z5552 u87 87),Z1807,Z1807⟩,⟨(R u49 Z2578 49),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3976,Z7708,(R u1 Z411 1)⟩,⟨(R u56 Z1211 56),Z5006,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2023,(R Z5664 u102 102),Z2023,Z2023⟩,⟨(R u127 Z2830 127),(R (R Z7054 u16 16) u80 80),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4421 u26 26) u90 90),(R Z7848 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1431,Z5263,Z1431,Z1431⟩,⟨(R u43 Z2210 43),(R Z5804 u124 124),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z3179 u64 64),(R (R Z7318 u16 16) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3553,Z7413,(R u65 Z116 65)⟩,⟨Z1006,(R (R Z4771 u26 26) u90 90),Z1006,Z1006⟩,⟨Z1636,Z5443,Z1636,Z1636⟩,⟨Z2478,Z6802,Z2478,Z2478⟩⟩,⟨⟨Z308,Z3739,Z7584,Z308⟩,⟨Z1112,Z4925,Z1112,Z1112⟩,⟨Z1863,(R (R Z5592 u26 26) u90 90),Z1863,Z1863⟩,⟨(R u56 Z2646 56),(R Z6950 u70 70),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4042 u126 126),Z7760,(R u78 Z498 78)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z5033 u102 102) u124 124),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2053,(R Z5699 u124 124),Z2053,Z2053⟩,⟨Z2893,Z7078,Z2893,Z2893⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4445 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1466,(R Z5286 u102 102),Z1466,Z1466⟩,⟨(R u107 Z2234 107),(R (R Z5866 u124 124) u126 126),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7334 u16 16) u80 80),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z164,Z3609,Z7448,Z164⟩,⟨Z1028,Z4804,Z1028,Z1028⟩,⟨Z1669,(R Z5497 u126 126),Z1669,Z1669⟩,⟨(R u113 Z2510 113),Z6849,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z344,Z3800,Z7646,Z344⟩,⟨(R Z1145 u70 70),(R Z4963 u124 124),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1887,(R (R Z5612 u26 26) u90 90),Z1887,Z1887⟩,⟨Z2705,(R (R Z6981 u64 64) u70 70),Z2705,Z2705⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4204 u26 26) u90 90),Z7791,(R u107 Z556 107)⟩,⟨Z1365,Z5213,Z1365,Z1365⟩,⟨(R u56 Z2069 56),Z5738,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7160,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4496,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1507,(R Z5335 u87 87),Z1507,Z1507⟩,⟨(R u107 Z2269 107),Z6302,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3357,(R (R Z7355 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35439 ok35439)
