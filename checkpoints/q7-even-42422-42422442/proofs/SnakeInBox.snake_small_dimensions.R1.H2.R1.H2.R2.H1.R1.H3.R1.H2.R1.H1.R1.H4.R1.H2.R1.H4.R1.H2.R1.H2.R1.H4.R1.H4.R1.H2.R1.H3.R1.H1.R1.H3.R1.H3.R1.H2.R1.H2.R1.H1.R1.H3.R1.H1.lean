import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s21819 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13087473688) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 9371765731446508404766) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465414) (lf 1099000916437008432) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129856716849)) (node (node (lf 110510650499207) (lf 13087801524) (lf 110510650499207) (lf 110510650499207)) (node (lf 130853696225422) (lf 139652204838996) (lf 130853696225422) (lf 130853696225422)) (node (lf 9003002017000365523092) (lf 17181179966) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1007731)) (node (node (lf 9346855575561) (lf 837753103238496272) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076626847213796245654) (lf 9371900852629469298742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1827023) (lf 3211559)) (node (node (lf 10671546515) (lf 102266125352984) (lf 10671546515) (lf 10671546515)) (node (lf 15503843527) (lf 1099000914021089292) (lf 15503843527) (lf 15503843527)) (lf 7584161893) (lf 3178857))) (node (node (node (lf 1597579) (lf 918841536568459288) (lf 1597579) (lf 1597579)) (node (lf 1324114369164140578) (lf 17047060606) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 53331750412361) (lf 7674476113383164837896) (lf 53331750412361) (lf 53331750412361)) (lf 132507057856721)) (node (node (lf 11476770955) (lf 105565331415094) (lf 11476770955) (lf 11476770955)) (node (lf 132503030833297) (lf 113262181318734) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728663) (lf 8560118009296671146032) (lf 1728663) (lf 1728663)) (lf 1153061709118619870)) (node (node (lf 88520417976457) (lf 112159850332176) (lf 88520417976457) (lf 88520417976457)) (node (lf 138001260109995) (lf 954875284074168396) (lf 138001260109995) (lf 138001260109995)) (lf 1990885) (lf 3227955)) (node (node (lf 88520954912905) (lf 105565599760408) (lf 88520954912905) (lf 88520954912905)) (node (lf 128106595147973) (lf 1044957719029415956) (lf 128106595147973) (lf 128106595147973)) (lf 15906726059) (lf 3252619))) (node (node (node (lf 13221568645) (lf 1409187) (lf 13221568645) (lf 13221568645)) (node (lf 129205167038635) (lf 131953610063926) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858317001) (lf 8707800026287440527368) (lf 114912858317001) (lf 114912858317001)) (lf 9224480056519836713138)) (node (node (lf 112709673787525) (lf 139650460008483) (lf 112709673787525) (lf 112709673787525)) (node (lf 8929061901273753084066) (lf 112162669756492) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 729161) (lf 1153055660864077932) (lf 729161) (lf 729161)) (lf 3293443)) (node (node (lf 10403094675) (lf 105565599694864) (lf 10403094675) (lf 10403094675)) (node (lf 140750441808032) (lf 9371900865823608832078) (lf 140750441808032) (lf 140750441808032)) (lf 7047258181) (lf 3293509)) (node (node (lf 10671579275) (lf 8855355973274968883224) (lf 10671579275) (lf 10671579275)) (node (lf 7181279307) (lf 1004399484933111844) (lf 7181279307) (lf 7181279307)) (lf 1080994218402152652) (lf 3473791))) (node (node (node (lf 10134610055) (lf 12081004579) (lf 10134610055) (lf 10134610055)) (node (lf 1062946280693907596) (lf 17047224446) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 942163) (lf 1153035863748902932) (lf 942163) (lf 942163)) (lf 8523800631)) (node (node (lf 87420906365067) (lf 927853686511222860) (lf 87420906365067) (lf 87420906365067)) (node (lf 1098977826827436180) (lf 1080977172347093070) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1827019) (lf 3490073)) (node (node (lf 117110136283269) (lf 9372026932528314974224) (lf 117110136283269) (lf 117110136283269)) (node (lf 125908377215173) (lf 1099000913752653832) (lf 125908377215173) (lf 125908377215173)) (lf 1892455) (lf 3490135)) (node (node (lf 999886538786652302) (lf 112160789856286) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12249124497688531337228) (lf 1004399485335765034) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 140203907735783) (lf 819734300642795536)))) (node (node (node (node (lf 155655) (lf 98966247596056) (lf 155655) (lf 155655)) (node (lf 1315106069256880132) (lf 9371900839435329765406) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405666967695) (lf 134155384815678) (lf 131405666967695) (lf 131405666967695)) (lf 62129454063665)) (node (node (lf 110511187370117) (lf 113261777895491) (lf 110511187370117) (lf 110511187370117)) (node (lf 20402012209) (lf 12483723436) (lf 20402012209) (lf 20402012209)) (node (lf 680007) (lf 1071971071261786192) (lf 680007) (lf 680007)) (lf 17114816699)) (node (node (lf 26939175837705) (lf 86871082516496) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825655833) (lf 116561118969940) (lf 3825655833) (lf 3825655833)) (lf 1585320401457315920) (lf 3326247)) (node (node (lf 12282159239) (lf 819754098428919832) (lf 12282159239) (lf 12282159239)) (node (lf 44535120453701) (lf 1004393985898496014) (lf 44535120453701) (lf 44535120453701)) (lf 131957033582820) (lf 3342697))) (node (node (node (lf 1089541) (lf 1080971123154092056) (lf 1089541) (lf 1089541)) (node (lf 15503646887) (lf 13423247432) (lf 15503646887) (lf 15503646887)) (node (lf 53331750412305) (lf 140748226887688) (lf 53331750412305) (lf 53331750412305)) (lf 141303419314385)) (node (node (lf 13624270987) (lf 954863187500105782) (lf 13624270987) (lf 13624270987)) (node (lf 1378131176212152338) (lf 954876382243618894) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 2023623) (lf 8707800052675719594040) (lf 2023623) (lf 2023623)) (lf 141304358904001)) (node (node (lf 114909770817673) (lf 131951059927056) (lf 114909770817673) (lf 114909770817673)) (node (lf 137451504222362) (lf 131954281152608) (lf 137451504222362) (lf 137451504222362)) (lf 1990887) (lf 3424567)) (node (node (lf 101715631349897) (lf 1080966175351767064) (lf 101715631349897) (lf 101715631349897)) (node (lf 128107668906181) (lf 122606687879206) (lf 128107668906181) (lf 128107668906181)) (lf 9224444023324234301610) (lf 3449251))) (node (node (node (lf 11074183301) (lf 1523747) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 13691732044) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858284177) (lf 828750301762093068) (lf 114912858284177) (lf 114912858284177)) (lf 958565)) (node (node (lf 918813498284261508) (lf 112163273834572) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973740181) (lf 139650460450942) (lf 101716973740181) (lf 101716973740181)) (lf 14564368537) (lf 3178761)) (node (node (lf 1677893651) (lf 1144016569598197776) (lf 1677893651) (lf 1677893651)) (node (lf 581699) (lf 122605076635662) (lf 581699) (lf 581699)) (lf 7852564517) (lf 3391821)) (node (node (lf 221205) (lf 954846690329395224) (lf 221205) (lf 221205)) (node (lf 13758980235) (lf 1044957720103157796) (lf 13758980235) (lf 13758980235)) (lf 1067481769849749676) (lf 107214597963811))) (node (node (node (lf 13356032135) (lf 107214598930486) (lf 13356032135) (lf 13356032135)) (node (lf 16040468651) (lf 13422559304) (lf 16040468651) (lf 16040468651)) (node (lf 1990867) (lf 140748898172970) (lf 1990867) (lf 1990867)) (lf 17114783927)) (node (node (lf 9731956871) (lf 113262784675918) (lf 9731956871) (lf 9731956871)) (node (lf 34638441930791) (lf 1144030865665278036) (lf 34638441930791) (lf 34638441930791)) (lf 1728667) (lf 3359007)) (node (node (lf 954862087049461892) (lf 837756402310299672) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 125908377182341) (lf 1004392886252634124) (lf 125908377182341) (lf 125908377182341)) (lf 7449927751) (lf 3375457)) (node (node (lf 106113677861009) (lf 131951999451166) (lf 106113677861009) (lf 106113677861009)) (node (lf 130306155323533) (lf 1004417077522071594) (lf 130306155323533) (lf 130306155323533)) (lf 17114734831) (lf 102265521307664)))) (node (node (node (node (lf 1138821) (lf 878301993096364056) (lf 1138821) (lf 1138821)) (node (lf 125905692565637) (lf 1523884) (lf 125905692565637) (lf 125905692565637)) (node (lf 8781650092566125297806) (lf 1071979320820219984) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192107241)) (node (node (lf 900799099506311300) (lf 13087703136) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12953460909) (lf 116560313548884) (lf 12953460909) (lf 12953460909)) (node (lf 974871) (lf 140753058922600) (lf 974871) (lf 974871)) (lf 208915397509228)) (node (node (lf 10035389090457605750796) (lf 8855148803294062952464) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106115288719513) (lf 1144024268998164552) (lf 106115288719513) (lf 106115288719513)) (lf 876645) (lf 3260715)) (node (node (lf 31337759285257) (lf 927840489486008344) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729796874309) (lf 1004417075643023374) (lf 57729796874309) (lf 57729796874309)) (lf 131957033566408) (lf 3162479))) (node (node (node (lf 4630585349) (lf 94568603475998) (lf 4630585349) (lf 4630585349)) (node (lf 163830118498314) (lf 16107602032) (lf 163830118498314) (lf 163830118498314)) (node (lf 44535388905489) (lf 7674638242969750470664) (lf 44535388905489) (lf 44535388905489)) (lf 9445818464107209818288)) (node (node (lf 5167489035) (lf 1144014369366392867) (lf 5167489035) (lf 5167489035)) (node (lf 100617462112403) (lf 102266796671030) (lf 100617462112403) (lf 100617462112403)) (node (lf 1777753) (lf 1153035866970128452) (lf 1777753) (lf 1777753)) (lf 17248944320)) (node (node (lf 7674638247921714299016) (lf 102266125287440) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 174826577117214) (lf 8855355999663247949896) (lf 174826577117214) (lf 174826577117214)) (lf 1925315) (lf 3162431)) (node (node (lf 7969714099905612644488) (lf 927847086555775000) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8560262142083443769540) (lf 122608701145156) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7584194637) (lf 3391869))) (node (node (node (lf 1105927) (lf 1597632) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 16107651184) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178579089) (lf 9002776796880513089548) (lf 132505178579089) (lf 132505178579089)) (lf 134706416615636)) (node (node (lf 1171471) (lf 131954483134576) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 116561118920788) (lf 134702322573461) (lf 134702322573461)) (lf 1007691) (lf 3178765)) (node (node (lf 5704425477) (lf 1080969473349779472) (lf 5704425477) (lf 5704425477)) (node (lf 1663171) (lf 1004392885984198664) (lf 1663171) (lf 1663171)) (lf 15638241477) (lf 3490127)) (node (node (lf 10551960965571011592206) (lf 1143997876692320280) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1679437) (lf 140752454975524) (lf 1679437) (lf 1679437)) (lf 69826572574823) (lf 711647910458277904))) (node (node (node (lf 40133852209159) (lf 131954482970736) (lf 40133852209159) (lf 40133852209159)) (node (lf 11476983951) (lf 13690994764) (lf 11476983951) (lf 11476983951)) (node (lf 12544308436063486623812) (lf 936846589766008882) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 7852597305)) (node (node (lf 13892722831) (lf 1144030862041055267) (lf 13892722831) (lf 13892722831)) (node (lf 93696104703966975552176150) (lf 900825490804768822) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 9224371956932425629850) (lf 3522847)) (node (node (lf 3691192343) (lf 100065759117336) (lf 3691192343) (lf 3691192343)) (node (lf 8412670172895966150788) (lf 1004403881369075724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257863) (lf 3490145)) (node (node (lf 105563922038928) (lf 102266662273054) (lf 105563922038928) (lf 105563922038928)) (node (lf 8707854109071898132676) (lf 1099000916034355242) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203773452495) (lf 105562780491792)))) (node (node (node (node (lf 1138823) (lf 105564056256536) (lf 1138823) (lf 1138823)) (node (lf 1026915284114751620) (lf 13825835086) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535523156041) (lf 1071986468652433516) (lf 44535523156041) (lf 44535523156041)) (lf 141303419363561)) (node (node (lf 2885804043) (lf 139651064430718) (lf 2885804043) (lf 2885804043)) (node (lf 16174817457) (lf 954863188104085558) (lf 16174817457) (lf 16174817457)) (node (lf 1777863) (lf 9002776811174164250662) (lf 1777863) (lf 1777863)) (lf 14093884496544365527102)) (node (node (lf 88520417992845) (lf 100065222246416) (lf 88520417992845) (lf 88520417992845)) (node (lf 101717040857240) (lf 927851487286640712) (lf 101717040857240) (lf 101717040857240)) (lf 942187) (lf 3244337)) (node (node (lf 10330573028832560988168) (lf 837769596450029592) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 99135754527527676485877828) (lf 1004396185324437524) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7449960491) (lf 3482023))) (node (node (node (lf 4630683653) (lf 819741998096760862) (lf 4630683653) (lf 4630683653)) (node (lf 12550774955) (lf 112162400469046) (lf 12550774955) (lf 12550774955)) (node (lf 62128917192777) (lf 936823494652968968) (lf 62128917192777) (lf 62128917192777)) (lf 111830139851395719213236274)) (node (node (lf 95117487743115) (lf 12886425667) (lf 95117487743115) (lf 95117487743115)) (node (lf 102816619585683) (lf 100067638509622) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973385241) (lf 9003074071839315427408) (lf 5973385241) (lf 5973385241)) (lf 3227907)) (node (node (lf 1204243) (lf 98965710962704) (lf 1204243) (lf 1204243)) (node (lf 141300197630113) (lf 927853679867445324) (lf 141300197630113) (lf 141300197630113)) (lf 1597603) (lf 3350935)) (node (node (lf 7969822190145161560200) (lf 1144019868669952024) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8560262142083443769480) (lf 130856850292846) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 130307900154029) (lf 3359103))) (node (node (node (lf 2617368583) (lf 14228676692) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577741) (lf 13825998926) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080978823360118928) (lf 1153055654421626892) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 134705476960436)) (node (node (lf 43431850270727) (lf 927851487487967304) (lf 43431850270727) (lf 43431850270727)) (node (lf 134702322458773) (lf 109963243159624) (lf 134702322458773) (lf 134702322458773)) (lf 1827037) (lf 3391763)) (node (node (lf 117110136283283) (lf 8855337954478412857360) (lf 117110136283283) (lf 117110136283283)) (node (lf 97926681115941660810297348) (lf 1004417075240370184) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906676901) (lf 3539285)) (node (node (lf 8191075032088930599054) (lf 100066161770526) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 59928551661581) (lf 1004417077253636134) (lf 59928551661581) (lf 59928551661581)) (lf 13503584177088541573222) (lf 13087408144))) (node (node (node (lf 9739988966106397196292) (lf 12483723299) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768433111182) (lf 131955220676686) (lf 96768433111182) (lf 96768433111182)) (node (lf 9003002018649834406084) (lf 1062950677867495480) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1693418338057388088)) (node (node (lf 13892706439) (lf 139651063988320) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669479) (lf 105565330866230) (lf 135802102669479) (lf 135802102669479)) (lf 794719) (lf 3260709)) (node (node (lf 10268893331) (lf 10201333784) (lf 10268893331) (lf 10268893331)) (node (lf 98531217785703672605851654) (lf 1004417075508805644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15503777959) (lf 3195235)) (node (node (lf 417827) (lf 98966650486814) (lf 417827) (lf 417827)) (node (lf 8707854107422429315212) (lf 1004410480854859824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1974385) (lf 107212048171024))))) (node (node (node (node (node (lf 155653) (lf 107213927677976) (lf 155653) (lf 155653)) (node (lf 160531180961796) (lf 900822190659272734) (lf 160531180961796) (lf 160531180961796)) (node (lf 100948774286038799349235726) (lf 1004410480989077554) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 62129722695761)) (node (node (lf 110511187370119) (lf 112162266251299) (lf 110511187370119) (lf 110511187370119)) (node (lf 130853293572238) (lf 16107044960) (lf 130853293572238) (lf 130853293572238)) (node (lf 729159) (lf 936856485370658884) (lf 729159) (lf 729159)) (lf 1007723)) (node (node (lf 26939175854093) (lf 7526956208386795044880) (lf 26939175854093) (lf 26939175854093)) (node (lf 1107986675685179542) (lf 1144014369366736950) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 2089183) (lf 3227943)) (node (node (lf 12282159251) (lf 954857689203769368) (lf 12282159251) (lf 12282159251)) (node (lf 13893165191) (lf 140752454778892) (lf 13893165191) (lf 13893165191)) (lf 7584161865) (lf 3211625))) (node (node (node (lf 1335443) (lf 954870333587488792) (lf 1335443) (lf 1335443)) (node (lf 1324114368157466630) (lf 12215287862) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 62127843434569) (lf 7674485120582419595272) (lf 62127843434569) (lf 62127843434569)) (lf 132507057856689)) (node (node (lf 13624254603) (lf 107215270101046) (lf 13624254603) (lf 13624254603)) (node (lf 132504104607889) (lf 131953878990960) (lf 132504104607889) (lf 132504104607889)) (node (lf 1827015) (lf 8707691961886615994416) (lf 1827015) (lf 1827015)) (lf 1153061709118554334)) (node (node (lf 114908697043081) (lf 113259361976336) (lf 114908697043081) (lf 114908697043081)) (node (lf 102816283967642) (lf 954876383585796174) (lf 102816283967642) (lf 102816283967642)) (lf 1876163) (lf 3277107)) (node (node (lf 101715631349909) (lf 900822190256619544) (lf 101715631349909) (lf 101715631349909)) (node (lf 128107132035271) (lf 1062972117538930708) (lf 128107132035271) (lf 128107132035271)) (lf 16846282987) (lf 3375481))) (node (node (node (lf 10000375941) (lf 1597612) (lf 10000375941) (lf 10000375941)) (node (lf 12550758539) (lf 139650191573046) (lf 12550758539) (lf 12550758539)) (node (lf 132505178595533) (lf 8781587002582412951560) (lf 132505178595533) (lf 132505178595533)) (lf 2007157)) (node (node (lf 112711552868493) (lf 109964048269347) (lf 112711552868493) (lf 112711552868493)) (node (lf 8929043885775664726162) (lf 113262181384270) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 5973286937) (lf 3350935)) (node (node (lf 12013707411) (lf 900822189719748624) (lf 12013707411) (lf 12013707411)) (node (lf 1153027619828400288) (lf 1080977167783559246) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 7047258149) (lf 3293511)) (node (node (lf 12550660251) (lf 7822347312344609701912) (lf 12550660251) (lf 12550660251)) (node (lf 5167996939) (lf 122606552858660) (lf 5167996939) (lf 5167996939)) (lf 1080994218402152620) (lf 3506559))) (node (node (node (lf 11208351879) (lf 12081004611) (lf 11208351879) (lf 11208351879)) (node (lf 1062946280693858444) (lf 112163608428616) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 679955) (lf 140748495519780) (lf 679955) (lf 679955)) (lf 17114783987)) (node (node (lf 9731956875) (lf 112163273048140) (lf 9731956875) (lf 9731956875)) (node (lf 1098979476296204436) (lf 1144027567130394702) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 2056415) (lf 3522841)) (node (node (lf 810731505810817156) (lf 86871619387416) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 117111478853765) (lf 1004380791624548364) (lf 117111478853765) (lf 117111478853765)) (lf 7449944167) (lf 3359067)) (node (node (lf 88521357598865) (lf 113260301500446) (lf 88521357598865) (lf 88521357598865)) (node (lf 130305886871749) (lf 1004403883382341674) (lf 130305886871749) (lf 130305886871749)) (lf 132507192058063) (lf 819734301515366416)))) (node (node (node (node (lf 155659) (lf 107214464548888) (lf 155659) (lf 155659)) (node (lf 1315106069256880132) (lf 1144001175227203614) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405532717199) (lf 1062972120760156228) (lf 131405532717199) (lf 131405532717199)) (lf 13577312605488510992464)) (node (node (lf 110511187435657) (lf 116560312827939) (lf 110511187435657) (lf 110511187435657)) (node (lf 167133284016144) (lf 109963243782216) (lf 167133284016144) (lf 167133284016144)) (node (lf 778311) (lf 1098992669026058320) (lf 778311) (lf 778311)) (lf 16846315707)) (node (node (lf 44533509398537) (lf 6715326490739862650896) (lf 44533509398537) (lf 44533509398537)) (node (lf 171527639580696) (lf 12886425696) (lf 171527639580696) (lf 171527639580696)) (lf 193520556818520) (lf 3162411)) (node (node (lf 6715326495144419672198) (lf 102266662223896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 57729259987013) (lf 1004396184921784334) (lf 57729259987013) (lf 57729259987013)) (lf 1080992019110461640) (lf 3178861))) (node (node (node (lf 872488965) (lf 1144021517937393688) (lf 872488965) (lf 872488965)) (node (lf 15503515783) (lf 13825900622) (lf 15503515783) (lf 15503515783)) (node (lf 62127843434513) (lf 7674584199774221926408) (lf 62127843434513) (lf 62127843434513)) (lf 9445818464107210014928)) (node (node (lf 13624500363) (lf 954870335600754742) (lf 13624500363) (lf 13624500363)) (node (lf 1378164161762451490) (lf 116559776055380) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 1630359) (lf 8707908139066776682552) (lf 1630359) (lf 1630359)) (lf 17249059056)) (node (node (lf 114910844559497) (lf 139647641436176) (lf 114910844559497) (lf 114910844559497)) (node (lf 1126002723126591642) (lf 139650862661728) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1892547) (lf 3506487)) (node (node (lf 119309428072601) (lf 1144016570135068696) (lf 119309428072601) (lf 119309428072601)) (node (lf 128106595131529) (lf 122606956314666) (lf 128106595131529) (lf 128106595131529)) (lf 1941613) (lf 3506553))) (node (node (node (lf 13221666949) (lf 1523779) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 13825949774) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178595473) (lf 936836692819181580) (lf 132505178595473) (lf 132505178595473)) (lf 958549)) (node (node (lf 918828891648401546) (lf 116561320345684) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702591025331) (lf 109964049154120) (lf 134702591025331) (lf 134702591025331)) (lf 14564270233) (lf 3211529)) (node (node (lf 5704425491) (lf 900825488254631952) (lf 5704425491) (lf 5704425491)) (node (lf 614467) (lf 1004379691844468744) (lf 614467) (lf 614467)) (lf 6778560549) (lf 3457357)) (node (node (lf 172045) (lf 8855392002071987912728) (lf 172045) (lf 172045)) (node (lf 15772278987) (lf 1062972118612672548) (lf 15772278987) (lf 15772278987)) (lf 1080994217999302828) (lf 139651063988259))) (node (node (node (lf 7305658333200028598407) (lf 109964250415176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879637135) (lf 131954818023496) (lf 11879637135) (lf 11879637135)) (node (lf 1728659) (lf 828759099197292592) (lf 1728659) (lf 1728659)) (lf 16577781943)) (node (node (lf 113809185431687) (lf 116559172075604) (lf 113809185431687) (lf 113809185431687)) (node (lf 34638441930775) (lf 139650057355360) (lf 34638441930775) (lf 34638441930775)) (lf 2056395) (lf 3408159)) (node (node (lf 1237015) (lf 9371657641756916432920) (lf 1237015) (lf 1237015)) (node (lf 7822338331541218279556) (lf 1004393985764278284) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449927719) (lf 3408225)) (node (node (lf 88521290481808) (lf 139648580960286) (lf 88521290481808) (lf 88521290481808)) (node (lf 130306960629957) (lf 1044957720505810986) (lf 130306960629957) (lf 130306960629957)) (lf 16175194319) (lf 102264245608464)))) (node (node (node (node (lf 1204357) (lf 102265521373208) (lf 1204357) (lf 1204357)) (node (lf 125906229436549) (lf 1573036) (lf 125906229436549) (lf 125906229436549)) (node (lf 8781650092566125265038) (lf 1062977070374420584) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141303419363565)) (node (node (lf 1138699) (lf 131954483036272) (lf 1138699) (lf 1138699)) (node (lf 11879686289) (lf 131953476337776) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038938879508502) (lf 1099008062188847212) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2089087)) (node (node (lf 10035389090457605750792) (lf 9371657637358869921808) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 106115288703129) (lf 1144026468021420108) (lf 106115288703129) (lf 106115288703129)) (lf 942181) (lf 3326251)) (node (node (lf 10330428896601853558792) (lf 98966247833624) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 44535120437257) (lf 1044957718626762766) (lf 44535120437257) (lf 44535120437257)) (lf 7449976939) (lf 3244399))) (node (node (node (lf 2483134469) (lf 94568603738142) (lf 2483134469) (lf 2483134469)) (node (lf 163834346430498) (lf 17047126142) (lf 163834346430498) (lf 163834346430498)) (node (lf 62128917192781) (lf 1153018270757289992) (lf 62128917192781) (lf 62128917192781)) (lf 1990771)) (node (node (lf 1140957189) (lf 1144014369366499382) (lf 1140957189) (lf 1140957189)) (node (lf 133602945179827) (lf 105565331554358) (lf 133602945179827) (lf 133602945179827)) (node (lf 6510288981) (lf 8707908152260916215888) (lf 6510288981) (lf 6510288981)) (lf 3162371)) (node (node (lf 7674638256168252850316) (lf 819754097892048912) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 174830805049398) (lf 927851480844189768) (lf 174830805049398) (lf 174830805049398)) (lf 1925283) (lf 3211583)) (node (node (lf 7969822190145161576596) (lf 954868684320047128) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7969930299079227113608) (lf 122609506451536) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7315693645) (lf 3416479))) (node (node (node (lf 1006706695) (lf 13423370312) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125901) (lf 17047175294) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178546321) (lf 1153018271025725452) (lf 132505178546321) (lf 132505178546321)) (lf 134706416615604)) (node (node (lf 17043571204107) (lf 139650862964862) (lf 17043571204107) (lf 17043571204107)) (node (lf 101716973625493) (lf 12886376544) (lf 101716973625493) (lf 101716973625493)) (lf 614427) (lf 3244301)) (node (node (lf 10182981044251920580612) (lf 1144019868133081104) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1613893) (lf 1004396184519131144) (lf 1613893) (lf 1613893)) (lf 15638241445) (lf 3539279)) (node (node (lf 10551960982613777399830) (lf 9372026936926361485336) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 59928820162635) (lf 1004396186532397094) (lf 59928820162635) (lf 59928820162635)) (lf 69826572574799) (lf 878288798419763216))) (node (node (node (lf 13745036271621) (lf 100067638165539) (lf 13745036271621) (lf 13745036271621)) (node (lf 16040419495) (lf 139651667968076) (lf 16040419495) (lf 16040419495)) (node (lf 12544182333624451366932) (lf 1098976176351641650) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1693418338862825560)) (node (node (lf 10671480971) (lf 1144030862041055299) (lf 10671480971) (lf 10671480971)) (node (lf 101717107957927) (lf 918839889314283574) (lf 101717107957927) (lf 101717107957927)) (lf 14832804045) (lf 3178789)) (node (node (lf 2080563219) (lf 12483493912) (lf 2080563219) (lf 2080563219)) (node (lf 1630279) (lf 116007872479244) (lf 1630279) (lf 1630279)) (lf 15638257831) (lf 3514795)) (node (node (lf 303139) (lf 918833290633904158) (lf 303139) (lf 303139)) (node (lf 8117504253868195217548) (lf 140752455024682) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114718439) (lf 107215269789712)))) (node (node (node (node (lf 1204359) (lf 105563317362712) (lf 1204359) (lf 1204359)) (node (lf 1026919682161262724) (lf 14228488276) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 53331750412365) (lf 1099008066416705644) (lf 53331750412365) (lf 53331750412365)) (lf 132507192074417)) (node (node (lf 5033517067) (lf 102266795638819) (lf 5033517067) (lf 5033517067)) (node (lf 16174686353) (lf 1144014372453990454) (lf 16174686353) (lf 16174686353)) (node (lf 2023641) (lf 6789194546121779052586) (lf 2023641) (lf 2023641)) (lf 14093884494345342271550)) (node (node (lf 114908697059469) (lf 12483428368) (lf 114908697059469) (lf 114908697059469)) (node (lf 105565532897432) (lf 954873085050912840) (lf 105565532897432) (lf 105565532897432)) (lf 106994141370981130044981282) (lf 3309873)) (node (node (lf 10330573028832560971784) (lf 864791194214252568) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 99135164195684672269221896) (lf 1004399483859370004) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040960235) (lf 3506545))) (node (node (node (lf 4630814725) (lf 102265521422366) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 113261912113206) (lf 11611234443) (lf 11611234443)) (node (lf 53331750363153) (lf 7674728314962298044424) (lf 53331750363153) (lf 53331750363153)) (lf 16846332147)) (node (node (lf 112709673787531) (lf 13087801530) (lf 112709673787531) (lf 112709673787531)) (node (lf 133603213631667) (lf 1144014372990861366) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510288969) (lf 1153051260938453072) (lf 6510288969) (lf 6510288969)) (lf 3252619)) (node (node (lf 3422724115) (lf 1144013271063314448) (lf 3422724115) (lf 3422724115)) (node (lf 106115221553312) (lf 8855365009061525962828) (lf 106115221553312) (lf 106115221553312)) (lf 8929278100447367282850) (lf 3547567)) (node (node (lf 253979) (lf 900803494800850968) (lf 253979) (lf 253979)) (node (lf 8560262142083443753096) (lf 134154579869812) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507057823917) (lf 3383707))) (node (node (node (lf 9597689991) (lf 1335392) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 14228652116) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080978823360086160) (lf 936836692953399310) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2023543)) (node (node (lf 43432789811215) (lf 109964249792584) (lf 43432789811215) (lf 43432789811215)) (node (lf 828761849185206420) (lf 1144024268595511368) (lf 828761849185206420) (lf 828761849185206420)) (lf 1810635) (lf 3277077)) (node (node (lf 99516071190661) (lf 7600977371862391160848) (lf 99516071190661) (lf 99516071190661)) (node (lf 97926681115943859833552900) (lf 1044957718224109576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443547845) (lf 3359063)) (node (node (lf 999887088878043286) (lf 12483543070) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12249124497688531386436) (lf 1044957720237375526) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 13503521126143666995278) (lf 107213927612432))) (node (node (node (lf 9740205138888510980100) (lf 12483723427) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130853696258214) (lf 139651802185806) (lf 130853696258214) (lf 130853696258214)) (node (lf 8117540287063797563540) (lf 1071957877122252856) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1693417238545760312)) (node (node (lf 13892837519) (lf 5829855753602429288464) (lf 13892837519) (lf 13892837519)) (node (lf 828762948696850582) (lf 1144019870683217974) (lf 828762948696850582) (lf 828762948696850582)) (lf 778319) (lf 3309861)) (node (node (lf 10671562903) (lf 139648178307096) (lf 10671562903) (lf 10671562903)) (node (lf 13893181639) (lf 1044957718492545036) (lf 13893181639) (lf 13893181639)) (lf 1908841) (lf 3228003)) (node (node (lf 1351843) (lf 1080962877219536926) (lf 1351843) (lf 1351843)) (node (lf 8707854109071898083468) (lf 1004417077924724784) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856946281) (lf 1080971122617221136))))) (node (node (node (node (node (lf 548869) (lf 98966247333912) (lf 548869) (lf 548869)) (node (lf 160535408844834) (lf 1080966175754420254) (lf 160535408844834) (lf 160535408844834)) (node (lf 100949364644900102929465358) (lf 129757338239038) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129722695729)) (node (node (lf 84122371432581) (lf 113261777895459) (lf 84122371432581) (lf 84122371432581)) (node (lf 1450033) (lf 17046683744) (lf 1450033) (lf 1450033)) (node (lf 974937) (lf 1044949473497514064) (lf 974937) (lf 974937)) (lf 17114816755)) (node (node (lf 26939175854089) (lf 8855121781696298680336) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107986125593821334) (lf 109964049203272) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1826975) (lf 3260711)) (node (node (lf 10671546503) (lf 1080958478770372632) (lf 10671546503) (lf 10671546503)) (node (lf 8486430125394151096454) (lf 122606285078542) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13282160193960349040712) (lf 3228009))) (node (node (node (lf 1597587) (lf 107212585041944) (lf 1597587) (lf 1597587)) (node (lf 10847144912192639614982) (lf 1523892) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535523123217) (lf 7674512142180183867400) (lf 44535523123217) (lf 44535523123217)) (lf 141303419347153)) (node (node (lf 10403045515) (lf 900827140072210486) (lf 10403045515) (lf 10403045515)) (node (lf 1080969475564863632) (lf 139650460385406) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 2023647) (lf 1153035865627951152) (lf 2023647) (lf 2023647)) (lf 1153061708850118878)) (node (node (lf 97317584773261) (lf 116557896908816) (lf 97317584773261) (lf 97317584773261)) (node (lf 137451504287914) (lf 113262583349326) (lf 137451504287914) (lf 137451504287914)) (lf 1876131) (lf 3309875)) (node (node (lf 119307817394325) (lf 918836588766134296) (lf 119307817394325) (lf 119307817394325)) (node (lf 128107132035269) (lf 1071979316793688084) (lf 128107132035269) (lf 128107132035269)) (lf 16040943819) (lf 3408249))) (node (node (node (lf 11074117765) (lf 1474723) (lf 11074117765) (lf 11074117765)) (node (lf 15772115115) (lf 1573050) (lf 15772115115) (lf 15772115115)) (node (lf 114912858316945) (lf 9002947931467330224136) (lf 114912858316945) (lf 114912858316945)) (lf 958579)) (node (node (lf 112711552835717) (lf 109964048269379) (lf 112711552835717) (lf 112711552835717)) (node (lf 8929061901273685835922) (lf 12483723360) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 729113) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 927843787484020752) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1597507) (lf 1080980466318442580) (lf 1597507) (lf 1597507)) (lf 7315693637) (lf 3424585)) (node (node (lf 12550627475) (lf 927825092565123096) (lf 12550627475) (lf 12550627475)) (node (lf 5302214667) (lf 1004410480049553444) (lf 5302214667) (lf 5302214667)) (lf 8855504637150434525356) (lf 3539327))) (node (node (node (lf 13355835527) (lf 13087703212) (lf 13355835527) (lf 13355835527)) (node (lf 11879669927) (lf 113263120072776) (lf 11879669927) (lf 11879669927)) (node (lf 1745107) (lf 936839992696242214) (lf 1745107) (lf 1745107)) (lf 16577880247)) (node (node (lf 113809185431691) (lf 1080976073842098252) (lf 113809185431691) (lf 113809185431691)) (node (lf 1499191) (lf 116560312926292) (lf 1499191) (lf 1499191)) (lf 1826971) (lf 3391773)) (node (node (lf 954846693886673028) (lf 810734804546076696) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125908377247941) (lf 1004384090159480844) (lf 125908377247941) (lf 125908377247941)) (lf 7047274567) (lf 3391835)) (node (node (lf 106113677910169) (lf 116558836432926) (lf 106113677910169) (lf 106113677910169)) (node (lf 130305886871693) (lf 122606955511850) (lf 130305886871693) (lf 130305886871693)) (lf 16175194343) (lf 878301992559493136)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819738698689306648) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 1474732) (lf 99517413499013) (lf 99517413499013)) (node (lf 8781650092566125297862) (lf 1099000917779185732) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13577312605488510795824)) (node (node (lf 684626317392527492) (lf 116560312827971) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 167133284016144) (lf 112162267037772) (lf 167133284016144) (lf 167133284016144)) (node (lf 974919) (lf 140751448309840) (lf 974919) (lf 974919)) (lf 1007725)) (node (node (lf 10035244958226898321416) (lf 837756401773428752) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 106115288719541) (lf 131954281758832) (lf 106115288719541) (lf 106115288719541)) (lf 193520556818512) (lf 3195179)) (node (node (lf 1253401) (lf 105565197107224) (lf 1253401) (lf 1253401)) (node (lf 40136939708425) (lf 1004399483456716814) (lf 40136939708425) (lf 40136939708425)) (lf 128108541542600) (lf 3195245))) (node (node (node (lf 1409359877) (lf 10603487262) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298439) (lf 14228553812) (lf 127005875298439) (lf 127005875298439)) (node (lf 53331750395977) (lf 7674593206973476683784) (lf 53331750395977) (lf 53331750395977)) (lf 9445818464107210014896)) (node (node (lf 7453250302387237781643) (lf 107214598307894) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1378164161560985618) (lf 1080980470345105492) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 2023575) (lf 1153055657374416952) (lf 2023575) (lf 2023575)) (lf 17249059008)) (node (node (lf 6493974569610265067656) (lf 98967590404112) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1126002723126591642) (lf 7600977402648716738632) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1892515) (lf 3178809)) (node (node (lf 119309428007049) (lf 900825488791502872) (lf 119309428007049) (lf 119309428007049)) (node (lf 128107668971721) (lf 122607358967856) (lf 128107668971721) (lf 128107668971721)) (lf 7584194667) (lf 3187075))) (node (node (node (lf 13221798021) (lf 1597626) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 14228602964) (lf 130304007577771) (lf 130304007577771)) (node (lf 132505178579145) (lf 1062937482385784844) (lf 132505178579145) (lf 132505178579145)) (lf 134706483601589)) (node (node (lf 918828891447050372) (lf 12886237280) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 99517816152213) (lf 112163072409676) (lf 99517816152213) (lf 99517816152213)) (lf 778315) (lf 3227913)) (node (node (lf 1677893637) (lf 918839886764146704) (lf 1677893637) (lf 1677893637)) (node (lf 1614019) (lf 1004380791356112904) (lf 1614019) (lf 1614019)) (lf 15906709733) (lf 3359055)) (node (node (lf 156132396138508) (lf 9371900836136794882072) (lf 156132396138508) (lf 156132396138508)) (node (lf 13893197963) (lf 1071979317867429924) (lf 13893197963) (lf 13893197963)) (lf 1957999) (lf 878285499884830736))) (node (node (node (lf 1122313) (lf 112163273670732) (lf 1122313) (lf 1122313)) (node (lf 16040468647) (lf 113263388508236) (lf 16040468647) (lf 16040468647)) (node (lf 1744981) (lf 936845490254381104) (lf 1744981) (lf 1744981)) (lf 1144050111280365750)) (node (node (lf 10671497359) (lf 116561319559252) (lf 10671497359) (lf 10671497359)) (node (lf 34638307680295) (lf 918836590779400246) (lf 34638307680295) (lf 34638307680295)) (lf 1663131) (lf 3473695)) (node (node (lf 2080579607) (lf 11543969816) (lf 2080579607) (lf 2080579607)) (node (lf 8412634141899923931268) (lf 1004396184787566604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040927463) (lf 3440993)) (node (node (lf 105563922088088) (lf 1144008873956327454) (lf 105563922088088) (lf 105563922088088)) (node (lf 130305886822541) (lf 1062972119015325738) (lf 130305886822541) (lf 130305886822541)) (lf 140203773485263) (lf 107214867136528)))) (node (node (node (node (lf 1335429) (lf 107214867202072) (lf 1335429) (lf 1335429)) (node (lf 810742502000967812) (lf 13423181896) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8781650092016033906830) (lf 1071984269629177960) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192107217)) (node (node (lf 1006739467) (lf 139650057355299) (lf 1006739467) (lf 1006739467)) (node (lf 16174686381) (lf 139650057732222) (lf 16174686381) (lf 16174686381)) (node (lf 1777875) (lf 140753327358060) (lf 1777875) (lf 1777875)) (lf 14093884496544902529118)) (node (node (lf 10035389090457605734408) (lf 11543904272) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105565532897460) (lf 1144027567533047886) (lf 105565532897460) (lf 105565532897460)) (lf 876647) (lf 3178801)) (node (node (lf 10330573011789929414664) (lf 1080962876816883736) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 57729259970569) (lf 1062972117136277518) (lf 57729259970569) (lf 57729259970569)) (lf 7315742763) (lf 3285391))) (node (node (node (lf 4630618117) (lf 107214464598046) (lf 4630618117) (lf 4630618117)) (node (lf 1342130965958639626) (lf 12483739702) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 53331750395921) (lf 7674647250169005228040) (lf 53331750395921) (lf 53331750395921)) (lf 7852679219)) (node (node (lf 5167521805) (lf 1144021519950659638) (lf 5167521805) (lf 5167521805)) (node (lf 102816485367955) (lf 900819993112412214) (lf 102816485367955) (lf 102816485367955)) (node (lf 5973385289) (lf 9003056057440805912656) (lf 5973385289) (lf 5973385289)) (lf 3187075)) (node (node (lf 7674638256168252850312) (lf 102266662158352) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 141300197695665) (lf 8855365006862502707272) (lf 141300197695665) (lf 141300197695665)) (lf 1990851) (lf 3244351)) (node (node (lf 7969822186296669536392) (lf 105563317600280) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8560226109437932765320) (lf 127558315409512) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13429734148749317144652) (lf 3441021))) (node (node (node (lf 2617319431) (lf 13826023502) (lf 2617319431) (lf 2617319431)) (node (lf 97318390243469) (lf 13423345736) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080978823360118984) (lf 1153035863212032012) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 134706416484532)) (node (node (lf 43431850270731) (lf 139651064529022) (lf 43431850270731) (lf 43431850270731)) (node (lf 134702591025317) (lf 131954281709680) (lf 134702591025317) (lf 134702591025317)) (lf 1007643) (lf 3457297)) (node (node (lf 99516071190675) (lf 7527172381168909221904) (lf 99516071190675) (lf 99516071190675)) (node (lf 46734412161093) (lf 122604673810440) (lf 46734412161093) (lf 46734412161093)) (lf 16443613413) (lf 3391829)) (node (node (lf 10551960982613777399822) (lf 11544018974) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 59928551710789) (lf 1004399485067329574) (lf 59928551710789) (lf 59928551710789)) (lf 69826438324303) (lf 9663963152))) (node (node (node (lf 40133852209157) (lf 100067638272054) (lf 40133852209157) (lf 40133852209157)) (node (lf 16040419471) (lf 116562057658446) (lf 16040419471) (lf 16040419471)) (node (lf 12544308436063486623764) (lf 140749435043890) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1693418338862694456)) (node (node (lf 13892706443) (lf 1144030866671910996) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 927847088569040950) (lf 101717107957911) (lf 101717107957911)) (lf 14832795852) (lf 3195173)) (node (node (lf 2080563207) (lf 12886147096) (lf 2080563207) (lf 2080563207)) (node (lf 5302198343) (lf 122604942245900) (lf 5302198343) (lf 5302198343)) (lf 16040911015) (lf 3539297)) (node (node (lf 319523) (lf 927840489888661534) (lf 319523) (lf 319523)) (node (lf 8707800064226900869260) (lf 122607358165040) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114718415) (lf 900827137522073616)))) (node (node (node (node (lf 1597575) (lf 107215269855256) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 1409120) (lf 1368103) (lf 1368103)) (node (lf 62127843434573) (lf 140753462091886) (lf 62127843434573) (lf 62127843434573)) (lf 141303419363537)) (node (node (lf 9597722763) (lf 102266796531766) (lf 9597722763) (lf 9597722763)) (node (lf 106114751766673) (lf 109963646435400) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777815) (lf 1153035865225297962) (lf 1777815) (lf 1777815)) (lf 141304358985975)) (node (node (lf 88520417992841) (lf 12886081552) (lf 88520417992841) (lf 88520417992841)) (node (lf 105565532881048) (lf 109964048465992) (lf 105565532881048) (lf 105565532881048)) (lf 1892581) (lf 3162419)) (node (node (lf 101715631349911) (lf 7822239225953552613400) (lf 101715631349911) (lf 101715631349911)) (node (lf 99135754527527676485877768) (lf 122605479116820) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16846266603) (lf 3391859))) (node (node (node (lf 9463472261) (lf 107215269904414) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 116560447045686) (lf 15772000427) (lf 15772000427)) (node (lf 62127843385361) (lf 9002893888271801679880) (lf 62127843385361) (lf 62127843385361)) (lf 16443662515)) (node (node (lf 112711552835723) (lf 112163273785420) (lf 112711552835723) (lf 112711552835723)) (node (lf 133603213598867) (lf 12886425780) (lf 133603213598867) (lf 133603213598867)) (node (lf 794713) (lf 1153052360450097232) (lf 794713) (lf 794713)) (lf 3260675)) (node (node (lf 3422740499) (lf 837769595913158672) (lf 3422740499) (lf 3422740499)) (node (lf 140750441873584) (lf 1080976068271931468) (lf 140750441873584) (lf 140750441873584)) (lf 1876069) (lf 3178821)) (node (node (lf 221195) (lf 8855337958876459368472) (lf 221195) (lf 221195)) (node (lf 1663051) (lf 17181179987) (lf 1663051) (lf 1663051)) (lf 132507057627309) (lf 3408255))) (node (node (node (lf 11208302727) (lf 1597536) (lf 11208302727) (lf 11208302727)) (node (lf 792728653582860428) (lf 1572960) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080978823225868432) (lf 1153018271159943182) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 1040503)) (node (node (lf 43432789794827) (lf 1080973874818842696) (lf 43432789794827) (lf 43432789794827)) (node (lf 1098979476296319140) (lf 1144026467618766924) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 2056413) (lf 3408153)) (node (node (lf 117108257235077) (lf 8855355968876922372112) (lf 117108257235077) (lf 117108257235077)) (node (lf 117111747322053) (lf 1062972116733624328) (lf 117111747322053) (lf 117111747322053)) (lf 16443547813) (lf 3408215)) (node (node (lf 999887088878043278) (lf 12886196254) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12248998395249496195084) (lf 1062972118746890278) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 140203907735787) (lf 98966986424336))) (node (node (node (lf 9740205143286557491204) (lf 12483723331) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071953479747289230) (lf 14227865684) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 9003002018649834406036) (lf 140749837697080) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2056315)) (node (node (lf 7600770206283894702214) (lf 83572547584016) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1107986675685277862) (lf 7822347328837284118582) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1040479) (lf 3326245)) (node (node (lf 10268893319) (lf 98967590469656) (lf 10268893319) (lf 10268893319)) (node (lf 15503794375) (lf 1062972117002059788) (lf 15503794375) (lf 15503794375)) (lf 7584161895) (lf 3309923)) (node (node (lf 1368227) (lf 1144013272002838558) (lf 1368227) (lf 1368227)) (node (lf 61028331806735) (lf 1062972119417978928) (lf 61028331806735) (lf 61028331806735)) (lf 62129856946225) (lf 1144021517400522768))))) (node (node (node (node (node (lf 90119) (lf 98966986489880) (lf 90119) (lf 90119)) (node (lf 1315106069256880132) (lf 954849988864278558) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100949364644900102929432590) (lf 130856849883198) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129722499121)) (node (node (lf 110510650499205) (lf 113261778591822) (lf 110510650499205) (lf 110510650499205)) (node (lf 20401496080) (lf 100067639132214) (lf 20401496080) (lf 20401496080)) (node (lf 729111) (lf 1062963872007028816) (lf 729111) (lf 729111)) (lf 17114816747)) (node (node (lf 44533509398543) (lf 9371630615761105649680) (lf 44533509398543) (lf 44533509398543)) (node (lf 1515577) (lf 112163072458828) (lf 1515577) (lf 1515577)) (lf 1585320401457315920) (lf 3309863)) (node (node (lf 12282224791) (lf 1144008873553674264) (lf 12282224791) (lf 12282224791)) (node (lf 1646665) (lf 1004392886386851854) (lf 1646665) (lf 1646665)) (lf 1080992019110461640) (lf 3309929))) (node (node (node (lf 7158066364012550996100) (lf 1080953530968047640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282290311) (lf 1573044) (lf 12282290311) (lf 12282290311)) (node (lf 62128917192783) (lf 936836692550746120) (lf 62128917192783) (lf 62128917192783)) (lf 141303419347121)) (node (node (lf 11476787339) (lf 918841538581725238) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 112163072344140) (lf 1466419) (lf 1466419)) (node (lf 1826967) (lf 8560226100085774745656) (lf 1826967) (lf 1826967)) (lf 1148555360443678942)) (node (node (lf 114909770817677) (lf 9664462864) (lf 114909770817677) (lf 114909770817677)) (node (lf 137451504287898) (lf 1080977173152399438) (lf 137451504287898) (lf 137451504287898)) (lf 1925351) (lf 3359031)) (node (node (lf 119309428007061) (lf 927843788020891672) (lf 119309428007061) (lf 119309428007061)) (node (lf 114912455598217) (lf 122606553661476) (lf 114912455598217) (lf 114912455598217)) (lf 16040943787) (lf 3424633))) (node (node (node (lf 13221601413) (lf 13087719478) (lf 13221601413) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 13423296584) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178595529) (lf 1153035862943596552) (lf 132505178595529) (lf 132505178595529)) (lf 7852679253)) (node (node (lf 774698310208405636) (lf 109964250579016) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101716973740197) (lf 131953879056496) (lf 101716973740197) (lf 101716973740197)) (lf 14564368585) (lf 3547567)) (node (node (lf 1220629) (lf 1080966174814896144) (lf 1220629) (lf 1220629)) (node (lf 565315) (lf 1144030862041153620) (lf 565315) (lf 565315)) (lf 7315693605) (lf 3375437)) (node (node (lf 12550627467) (lf 8855364980474223640600) (lf 12550627467) (lf 12550627467)) (node (lf 13893214411) (lf 1004417077119418404) (lf 13893214411) (lf 13893214411)) (lf 1080994218401956012) (lf 107212584542232))) (node (node (node (lf 11208417415) (lf 100067101294627) (lf 11208417415) (lf 11208417415)) (node (lf 11879669903) (lf 116561655005256) (lf 11879669903) (lf 11879669903)) (node (lf 1728707) (lf 140748629737510) (lf 1728707) (lf 1728707)) (lf 17114783975)) (node (node (lf 87420906365063) (lf 1144026468625399884) (lf 87420906365063) (lf 87420906365063)) (node (lf 34638441930803) (lf 1080980470881976404) (lf 34638441930803) (lf 34638441930803)) (lf 2056403) (lf 3440925)) (node (node (lf 954862087250813074) (lf 6715326495137909162008) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 117111747289221) (lf 122606285062156) (lf 117111747289221) (lf 117111747289221)) (lf 7047274535) (lf 3318163)) (node (node (lf 106113677910161) (lf 10603986974) (lf 106113677910161) (lf 106113677910161)) (node (lf 114912724033677) (lf 1004410480452206634) (lf 114912724033677) (lf 114912724033677)) (lf 140203907735759) (lf 102264245346320)))) (node (node (node (node (lf 1106053) (lf 819738699561877528) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 12215222326) (lf 125906229502117) (lf 125906229502117)) (node (lf 8191291231262545068174) (lf 1062972121565462608) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13577312604388730732592)) (node (node (lf 7379382255801213173892) (lf 116561320247380) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 167133284016144) (lf 113261778665550) (lf 167133284016144) (lf 167133284016144)) (node (lf 581655) (lf 1099005863165591656) (lf 581655) (lf 581655)) (lf 958573)) (node (node (lf 10035389073414974177288) (lf 7379409277394614468624) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101717107974297) (lf 139650863153278) (lf 101717107974297) (lf 101717107974297)) (lf 843877) (lf 3244331)) (node (node (lf 31337759301641) (lf 918833290231250968) (lf 31337759301641) (lf 31337759301641)) (node (lf 57729259986953) (lf 122605076463630) (lf 57729259986953) (lf 57729259986953)) (lf 131957033582792) (lf 3244397))) (node (node (node (lf 2483101701) (lf 13087522846) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1474656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62127843418185) (lf 7674611221371986198536) (lf 62127843418185) (lf 62127843418185)) (lf 8892402629997261095088)) (node (node (lf 1155085) (lf 1080971125167358006) (lf 1155085) (lf 1155085)) (node (lf 102816619602099) (lf 1144030865128407124) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002143725928598) (lf 140753863868478) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141304291786944)) (node (node (lf 7674566190327676371080) (lf 819749699845537808) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 69823216672799) (lf 918844281589432392) (lf 69823216672799) (lf 69823216672799)) (lf 1990891) (lf 3211577)) (node (node (lf 6789122479188201341064) (lf 918839887301017624) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 128107132035209) (lf 14966587454) (lf 128107132035209) (lf 128107132035209)) (lf 7315742797) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 1573027) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 1523808) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724066449) (lf 140748226920460) (lf 114912724066449) (lf 114912724066449)) (lf 134705544077493)) (node (node (lf 918828891648401540) (lf 13087801440) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702322573477) (lf 113262584037454) (lf 134702322573477) (lf 134702322573477)) (lf 680011) (lf 3293449)) (node (node (lf 5704458261) (lf 927847086018904080) (lf 5704458261) (lf 5704458261)) (node (lf 1630403) (lf 1004384089891045384) (lf 1630403) (lf 1630403)) (lf 16443580645) (lf 3457359)) (node (node (lf 1302559) (lf 1080947480969609240) (lf 1302559) (lf 1302559)) (node (lf 8634004080183119200394) (lf 1099000915631702052) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 69826572574827) (lf 711647908310794256))) (node (node (node (lf 13745036271623) (lf 13087637600) (lf 13745036271623) (lf 13745036271623)) (node (lf 16040468623) (lf 116561923440716) (lf 16040468623) (lf 16040468623)) (node (lf 64327135043605) (lf 140749300826160) (lf 64327135043605) (lf 64327135043605)) (lf 7986913337)) (node (node (lf 113810124972175) (lf 1080980471888609364) (lf 113810124972175) (lf 113810124972175)) (node (lf 93696104730989123407855638) (lf 1144016572148334646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2056347) (lf 3490079)) (node (node (lf 1677910023) (lf 12080840728) (lf 1677910023) (lf 1677910023)) (node (lf 8412670170696942895236) (lf 1004399483322499084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577798375) (lf 3473761)) (node (node (lf 105563922088080) (lf 819754098831573022) (lf 105563922088080) (lf 105563922088080)) (node (lf 130306960629901) (lf 1071979318270083114) (lf 130306960629901) (lf 130306960629901)) (lf 17114718443) (lf 105562780229648)))) (node (node (node (node (lf 1597573) (lf 105563317100568) (lf 1597573) (lf 1597573)) (node (lf 1026919682631049378) (lf 13691617356) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1712209) (lf 1099005867393450088) (lf 1712209) (lf 1712209)) (lf 132507192107185)) (node (node (lf 2885787659) (lf 139650057658494) (lf 2885787659) (lf 2885787659)) (node (lf 12953460881) (lf 102266796605494) (lf 12953460881) (lf 12953460881)) (node (lf 1827033) (lf 140753864228980) (lf 1827033) (lf 1827033)) (lf 14093884496544902398014)) (node (node (lf 79724190736521) (lf 12080775184) (lf 79724190736521) (lf 79724190736521)) (node (lf 864792845495992472) (lf 918844288031883336) (lf 864792845495992472) (lf 864792845495992472)) (lf 942183) (lf 3211569)) (node (node (lf 10330573028832560988180) (lf 1144013271600185368) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 57729796874249) (lf 1071979316391034894) (lf 57729796874249) (lf 57729796874249)) (lf 7449960523) (lf 3457393))) (node (node (node (lf 2483200005) (lf 819741997224189982) (lf 2483200005) (lf 2483200005)) (node (lf 1342130965958639626) (lf 12886392886) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 62127843418129) (lf 7674674271766769500168) (lf 62127843418129) (lf 62127843418129)) (lf 7986896947)) (node (node (lf 9887797105876965343236) (lf 12886425635) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133603213615283) (lf 954863188640956470) (lf 133603213615283) (lf 133603213615283)) (node (lf 729173) (lf 1153049061915164752) (lf 729173) (lf 729173)) (lf 3195139)) (node (node (lf 7674638256168252833928) (lf 105565197041680) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 141300197695649) (lf 1080973869248675912) (lf 141300197695649) (lf 141300197695649)) (lf 1990819) (lf 3326271)) (node (node (lf 7969822190145161576584) (lf 1080969473886650392) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8560262138234951729288) (lf 129757338665068) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507057873069) (lf 3506557))) (node (node (node (lf 4764803079) (lf 14227767363) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577765) (lf 13691781196) (lf 130304007577765) (lf 130304007577765)) (node (lf 941365585509941392) (lf 1153051256375050252) (lf 941365585509941392) (lf 941365585509941392)) (lf 1103514964915290292)) (node (node (lf 17043571204103) (lf 918844288233209928) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702591025301) (lf 139650863104126) (lf 134702591025301) (lf 134702591025301)) (lf 12765696389844098957338) (lf 3522833)) (node (node (lf 117108257235091) (lf 7600959357463881646096) (lf 117108257235091) (lf 117108257235091)) (node (lf 97926681079912863791333380) (lf 950373879711924232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676933) (lf 3490133)) (node (node (lf 10551960982613777367054) (lf 12080889886) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 59928820162629) (lf 122606687076390) (lf 59928820162629) (lf 59928820162629)) (lf 69826438291535) (lf 9664225296))) (node (node (node (lf 40133852274697) (lf 107214598996022) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040386703) (lf 13825212494) (lf 16040386703) (lf 16040386703)) (node (lf 134704470204565) (lf 1044936279357980728) (lf 134704470204565) (lf 134704470204565)) (lf 13872483031964266987576)) (node (node (lf 10671480967) (lf 131954482479200) (lf 10671480967) (lf 10671480967)) (node (lf 135802102669491) (lf 954868686333313078) (lf 135802102669491) (lf 135802102669491)) (lf 1826911) (lf 3227941)) (node (node (lf 3691241495) (lf 116558433779736) (lf 3691241495) (lf 3691241495)) (node (lf 6912860231) (lf 1004410478438940684) (lf 6912860231) (lf 6912860231)) (lf 16577781927) (lf 3162467)) (node (node (lf 352291) (lf 954862087652933662) (lf 352291) (lf 352291)) (node (lf 8707854109071898132620) (lf 950367285326413872) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9372026984762366017742) (lf 918841536031588368)))) (node (node (node (node (lf 1204363) (lf 900827138058944536) (lf 1204363) (lf 1204363)) (node (lf 1324087979878400006) (lf 16107536496) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 44535523155985) (lf 720652915320127496) (lf 44535523155985) (lf 44535523155985)) (lf 141303419347177)) (node (node (lf 10403029131) (lf 102266795745334) (lf 10403029131) (lf 10403029131)) (node (lf 132504104607917) (lf 112162669690956) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023635) (lf 7674674293757002055728) (lf 2023635) (lf 2023635)) (lf 141304358953199)) (node (node (lf 114908697059465) (lf 109960827043856) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816351084699) (lf 1080973874617516104) (lf 102816351084699) (lf 102816351084699)) (lf 1925349) (lf 3195187)) (node (node (lf 101715094462601) (lf 9371765728147973521432) (lf 101715094462601) (lf 101715094462601)) (node (lf 99135754527527676485861384) (lf 1004410478975811604) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15906726091) (lf 3424627))) (node (node (node (lf 10000343173) (lf 954870333990141982) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431499) (lf 12214599734) (lf 102815948431499) (lf 102815948431499)) (node (lf 62128917192721) (lf 8560226073697495678984) (lf 62128917192721) (lf 62128917192721)) (lf 16846315699)) (node (node (lf 95117487743109) (lf 13087752288) (lf 95117487743109) (lf 95117487743109)) (node (lf 6863008549520194945170) (lf 109963646500936) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510288921) (lf 1153051262549065832) (lf 6510288921) (lf 6510288921)) (lf 3285391)) (node (node (lf 82814444134824463330082835) (lf 864791193677381648) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 140750441873568) (lf 954876377143345230) (lf 140750441873568) (lf 140750441873568)) (lf 7315726437) (lf 3260741)) (node (node (lf 10671579283) (lf 918817893310365720) (lf 10671579283) (lf 10671579283)) (node (lf 5302231115) (lf 1004393987374891044) (lf 5302231115) (lf 5302231115)) (lf 130307497500845) (lf 3441023))) (node (node (node (lf 13355786375) (lf 16107724912) (lf 13355786375) (lf 13355786375)) (node (lf 1062946280693907620) (lf 16107700336) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 696403) (lf 1153035863346249742) (lf 696403) (lf 696403)) (lf 974903)) (node (node (lf 43432789794823) (lf 1144024269602144328) (lf 43432789794823) (lf 43432789794823)) (node (lf 1098979476296319124) (lf 113261778042958) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1810587) (lf 3424537)) (node (node (lf 117110136316053) (lf 8855364976076177129488) (lf 117110136316053) (lf 117110136316053)) (node (lf 112713432342661) (lf 1071979315988381704) (lf 112713432342661) (lf 112713432342661)) (lf 15369543845) (lf 3424599)) (node (node (lf 999887088878010510) (lf 109961766567966) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12249124497688531386380) (lf 1071979318001647654) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16175194347) (lf 107214464483344))) (node (node (node (lf 84122371432583) (lf 13087752372) (lf 84122371432583) (lf 84122371432583)) (node (lf 130853696258190) (lf 131955623329876) (lf 130853696258190) (lf 130853696258190)) (node (lf 9002984002601856041108) (lf 114359947362366) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1040507)) (node (node (lf 1187857) (lf 6715299469142098378768) (lf 1187857) (lf 1187857)) (node (lf 1107986675685277846) (lf 954863183003811894) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 778271) (lf 3162407)) (node (node (lf 12282175639) (lf 819749700382408728) (lf 12282175639) (lf 12282175639)) (node (lf 13490512007) (lf 1071979316256817164) (lf 13490512007) (lf 13490512007)) (lf 7047274569) (lf 3342691)) (node (node (lf 1400995) (lf 7822239229252087496734) (lf 1400995) (lf 1400995)) (node (lf 61028197556295) (lf 1071979318672736304) (lf 61028197556295) (lf 61028197556295)) (lf 62129856913457) (lf 711652306357305368))))))
set_option maxRecDepth 524288 in
private def p21819 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x309401b82c1040207cc10586f30f5a1bfc385862719de256416282e505e630b469a8c2f014234ac2d38d3984ce310c611856b1a6f01641124d35846608c428a80070449256600f8013184e0494063825912b133be1648cee9a57092c123462785820b2c6228c471a56189c4ac4d2b85820b2461282cb188a14bc2908d2a9a630dfc0134d2b8d1e31042e181cb04b23082160c2c11a6230c41608273188634ac2fc8ccb0bfe30fc68cc54d1a3134ce04c8d249a6330bc694c6bb0de61eb43858d290132308c13b8d2f988634b62cc8cc49a571aec37a8ca1051134a610a8d2518550b0616087ad0de61aea691c14302d11aee10a8c2b03e6080e2d68c45040631042a382048407085461581f304060dc62aa8215185600a401d8037006630ec6128c21069a11dc1b845ad83e6152410242c1985a348c16082c90596085461581f31862309401b82030dea1ebc38b8c45185a2d5c347895f188230bc2d085ad0aae30ec144846f0bf2072c61082530d75348e38586ff042a30ac0f982e51a46087c28a856b000e01646218c23046a09d461742c1985a30c410082c1057e0b0c290852f0c7a311410a8c2b0a9207cc4af8c2f040a1bd43d7871705121a3c2fc8c411a4f08e42e1495f8e161bfc11982310a2a001c11145ad851217e40e585c304a63082160c70b1862080400f8013028630942d68d27058214bc31e8c451a52091c4af89589a53085461581f30e1608cc6174d27842a30ac612803703e608cc61782030dea1ebc38b828701fe072c6108239018d16b610a8c2b0286309401b8013003e1c2c37f8c2d186207cc28885150446001c6928c2f04121bd43d7871705120a1c07f81cb184216b40638253188134960f9823092bf094c4af4d23842a30ac0f982e505e608846164d218de608546158d1f806615c60f98202834f154418a831d05ea0bdc0d383a1095e15c42c64d1d898e12ba68dc1f30a86082a034c069045d169602585a49a0f09dc61147858f421e12678c1c7038a009a655c0070469328e2cc8c428d671acc0064ac187d630b2371c103050d1b1e0e283268d6f1adc00646b5866e309a1f5c1f505d2088410f856b00b2310c13a8c2286e30fb41b843e387d60f8c278421599460852169c7ad0e39085e36386e2842b33c410b8c250d6a30dc10a8c4503f6156410c821b04a20b1c6178c3503ee18d409d82ad1a0e1c843d0870e842f1ad461b8215188a07ec169821704351ad665186b48d77286c28f84f309011ad610a8c4519e215640fd8ac10436094461781f719560b3461a86351a0e1c3c35d87210d6a0aaa68cc5730b1132ae6558cee80cb01942574d17869a0dc2689c069095d33c610a895a9957085462280451582096c4ac4ac1842a31140fd8219042f15644ac4215842a085c128824f184232ac11c8c211882157c61d83f507b22b02650c7af0e2d085e2ae81fb042d1ad61738c38842b15740fd8215042f085c10c82d91941085661781f70aba08546188cf11a26341c38586b50e2a0a22678c25b184233c4655c2d9195533c612d8c210aba07ec678821a9a2b1eb437f455f83f601342af821a9a27310461885f90c0a332c61f8d118ada1622381c6bb0e051b0e28d86c30efd343e0d18c269a1b1654119459f8b8216742cf84f09a171bfc3d68714845b14ec013822d0a76009c33581890605342631e86529a0f34141198c210b2a096c6204d05812e08c267ac701187b1ebc386495d82760aa235fc6bf0e45085667a895d188a157410a8c3d1849340e0fd821899ff189c6234cf7869a01342af836c92bb33d44ae8c3719fe33da680c1f5044133fe67a8215184a154c61ec1fb187a086267ec7ad0e1533ee2d085c299f31c043d7871e842b012467a895d186e07ec10a82d9188a08642a98cf78ce230fa10ac04919ea07ec10a43fb824a309a1fac3fb09b60fd267ac2551842095c6208cf503961a3c61282d9188933d612a8c2104ae310467881fb04361574679c68f188933c60248caa92bb328c4ae4cef984232ae0e58c2499470124650cc25187b01144afc1cb184125760fd821504320b542ac895b988a25663478c4092af07ec026855f04311dee3d086f68b97151c01b820a8b8f1aec3bd851a8a3f171c28f85ca92ab1eec374442b8856256c4aa842f0832257a215c42b12aa256420e8956885710ac598841f166910ae21b842b1659256e21e8431084a2cea4aac95b12ba108c4aa4bf980aa159c1114391868e00ec1ad835717f20e442378c2497f331141c88c3c815702ac27849df8c7a153c328459193be160c4f4458f8b2214742c743a98a02336a1d0c3a9074212ba5fbcbf917ee12ba5b9cb7316ea12ba301c6030c12181c65546039942180c6514cd599aa07841ddc1c1004d0ed61dd8499076916961a684770ab60dc22d1c5a50b4613c2676c4cb036933ae26581b699d31dac673c7b30ea933960e6850919c71b943d9876a99c30efc1ee4751879a1052362c6c50ea1337e280837b078e11042074cdd84720ca266dc37b0825336634486a299af0f1c1f8432584ea0ca20dcc6ef0ee61f0a0d7c1b9093a06ba191c32509de0c8a66ac181037e0782669c1c303b5334626283090ce9333e27c84b30a1533360bb81d29997310c62085fd1861332627c843f198f12fc28340a3813e028c2784cc583ee08ca661c1430585) (ReplayFast.packedGroup 6 0x7cc133826504d2308c6168c4305da01642b582ab19f20892002c2151856082c002853d0a8e150c6208c3f0c4603341268cfa819b082c0028c39006630d410a8c2b185e069c611826b185a0824176870f0f42144c0f980cc834f09b410a8c2b041600142a18c3f0a8e310406881a7050509b610580050a1e30e40198c35042a30ac0f9826904da09bc6178c2d18460bb402c8099044a33d411b420b987200cc61a8215185607cc28a8097185a0bb41058c4304d209bc6178c2300b2089438087af0e1a0822105c215185607cc04b8c2d0a2a00cc61a8c3905da166461782671846016411287010f5e1c7c28c82aa812f09941368ca3185d001661c8033186a085461581f3000a158410582e505da0b9c6168c3704ca09b41358c2f1886308c2b18099187e08dc2a7870f034e16243d08c4105321bdc04b420b8ac2082c621826d185a159c61f854f0c361622105c517006630d410a8c2b03e615ac616826504d630bc6118099046e1c3c3d080cd8e420aaa002cc39006630d410a8c2b03e60b0462080050efe1ce43848713019a30bc1338265184630b402c82ed044900161608c41042a30ac00287af0dea1c3438f80cd185e00cc61a8c3904ca30b41768215185607cc15481258006082a066c1f31a19001638082c11882085461581f3019a30dc1528005007600dc28d8c3b184a18cc2ad82d708ee195a066c215185607cc0928c2f1a1a033410242c186e20a960198c35042a30ac61c81f304161bcc3d686ff0e1608cc1528c2f185a099c1768d37184508866558224812f085461581f3062a0b5c2e58c24806730e40198c2d0d761bcc3d6870b0dfe025c61b8215185607cc17483eb0442087c6178515195500ce0198c3105820854615820103e634a4617827104e6308c17b8c21063e3104665854705120bd410242f780660bdc618431f8b420284129824685ef040c35d828705eb328437a42c1858230bc35d86f30f5a1bfc04b8c3718722b041608c2f04e600cc61882c1185e1aec37a87af0e2e0a242fc8c43199617fc2d08c3f0a9a349a160c215185607cc16086bb0de61eb4385895f046230b404c8d068583085461581f318861664119870f019f1e8437b86ba8197032c00880ce854b09941048c2e80670a940198a12854b309c19c8c46834f188c68c4033812e30dc10a8c2b03e6069c617824d049631040198c20846b156c32941a7812e30dc11a81a7185908d635d86f30f5a1c2c1368d2e8273166409c420380b207cc10182230a1e145410280cd0271080e0f986ff0e021eb43d786f30e1a08142888138834f085461581f318720ba41c887ad0de6080a09cc099046900ce2a3803304161bcc3d686ff024b099461683eb1871025e1608959012e0bcc616862705760abc17282c10272069c6178215185607cc09286f30f5a1bfc1348d38824b08546158c25006e07cc09241a7842a30ac612803703e60e443d686f3024b082c37c8549187e04946224139812e0bcc61682e50582085461581f305ea04e41268259185e30841c887ad1a4104e65ac8b570582189c17a82a518760bdc617809705e630b415782e5042a30ac0f983910f5a1bcc09c86f9034e30fa09cc215185600cc61083ed02710bde2ab831f064216841f185c8854b025c1798c2d05ca085461581f30a9600ec1528c2f05ee1bcc3d683918dfe1c2c69a42f7842a0fbc6154209842a30ac0f98208854b025c17a8627055e0b041338cff054a0fec695812e85eb025c1798c2d0c4e0ae417b82f5055e0b941008215185607cc62083e50de61eb437f870b072234d46108c2f0c2e0e8461d83f507b22a9a1d0c2e5069a1d0412183a08e83310423b8cf28c2f085461581f3012e0b9462083e50de61eb438582f3185a1bfc69a8c2f0472189a2cec51504490e8610a8c2b03e6012c0138051074208942a88567187d0f9610a8c2b012e189c15c82af07ca00cc1c88c2087cb0854615854707dd0e460218d0f02c504e602183e4824b153c3294097812e3104092816719e5033667e86f2812f0854615812502ce31142a48627058207cc04b8139038e0c7c61780cd04161bcc3d6870b041334b46778230819b08546158029007600cc61d8c2107da0964066416784020b2c31e82c2812f049431382c10402085461581f30b3a18fc19082c3185e0b241658c25188a00dc2a4820b0de61bec3d687670e161d046968c430c2e059c12c8c21012e08c20b3c215185631142a485c30a3e155c2a683d118760e4461f413996ae2d6410483d107c604e461d8c21042a30ac01d854b068e04940f98167041611b437d835b0b8b1d9c3a04097812e025461782671845059e0e58c25184e0b240d181668413189c1608209049a0ca2104cd3b0b420b0410a8c2b03e609941348267185a310c611856b00b233fc2e2853d0aae30ec01d8209044634543794d3b8652189a37cc2151a3630aa1f7c1f304150f961fd80ce82730f941f784f0824b050c6128013003e0b0409c812518810af62aa8652824b072c6138c21024a0964063413999e6050c6128627057a0ad409c86f9031a0c6237cc215185607cc2e586f90f2a1b6c01b815308da1952677c099188609bc61146278c4e33bc55e4d2b83460c72677c2c112b30cd462343a1842a30ac0f98b5716b20dbc1d08c3f0ace0882313c21518560b2c62285490592)) (q (ReplayFast.packedGroup 6 0x89c50c8a1b0e83117c0a787409433285c16f864d0c9e14ea50bc16102b2009a50ac505030e070c0f04757943a12f4509813d141a0abc191830d09f2142c3b587b30eaa2104421817f05fe1994335875705be0b6c122855d0a75283e25584a905fd275605a81cc92b719a4281895a92bf0f1c278495b80161a2425086a692b30b8c17982e0864b13e433f832492af065c0678674922b1ecc3d242fd8646099417dc2fb095a0bf2393c67f0cba117c25b864b0e4d1f060a7816d04411ef6354833e8f6f1ad4339477f82fe1dc626481b28eb7137426f83268eaf051c506815f14361d3e22f87418c9611d2160c50505811ca60458cea8e4f11d43aa87570f661dcc3d287bd0f6e19cc34a87238bf61a4238fcce70f491c76042807f004d1c463dd87268e1b17bc258470b813a009a37fc2f70f451ba61ba86df8f761d6c24944b18cc6199c29d43d989aa0ba21b4c7c104671e643a7413d941e04f4509823313aa0da448a8a1d02ee06ec27f84bd0a161da43b587bb0f661ba43a48ccd03a20cbc06880db1442284450c85030d120f642fa84a90826336420a84170d520ef41e38a1f142e11f62d880b507bd0da611989d502ee06ec27f865f1082210c0f48a1d12da12f428583090ed21dc43b6861b0f761dcc3d48147029e1ba439387ab0dbe283450d8ccd03a219e433a8199065e0344321806d14422844281868906d2126c26386a1142a1aa42c18a1e86d31a24281846508fa11fc26f8957064e0ca417182a7056a0adc1228243066e0bc466c86a1043a17cc25684a90a7601ac1b480268467197c0f381e5122a28744b684f9097a142c0b883090ed61dc43b6861b0f661dcc3d48147029e1d243d586df143619d40cc84650c8601dc50a84c7012e11fc50b8353016a10d434783e0827b283c09e89d50466287450984b10936125c0bb81bb09fe197c28587690ee21eec3b986e90f5633340e8832f1442284434486a107b21aa448a8a1f052e1bfc33c86750b06192c50a84c714351be60a78196846708cc50e41b989fe0cbc0dc4233942605dc0dd84ff097a142c3b487bb0dd233340e8832f01a2288450885030d121be448a83d901b612a450c85f5082a1a8c1e386a90466285a382c0b518991be625e850b0eda1ea436f87710ee61eac3b587b30e92197c14b83410d52287c37f86750df2190c325896d1436186c0cc8465028e01b428b847f026a04b450b8353082e02bc2d883e08dff0c1c19d46f98cf219d42c1864b142a286c506808b02be1bde18981ae8c6f12f4285413d8c6e04f2378c14f0c96088231bc49d0b422842192c69705f2142a09ec13d144228442828689038618dc0ee83250a3112862f486b0827b283c50e84fd0a0a197c4208843097a142c3b8876d0ee61ea43d586df1422070c2d0813d03ba05ac2508185030225b407680f30612186c6688199122a009c0a3814f0c8601dc50d8a1506c611fa377c15f08f91b9626086e18b0619e2283c4bb0872141a35dc44b08251ad6246839c8caf0a5c19e41b98cfe06e46664637894a12b4669463381da07c2313c28302da1dd40e986238e761bc230fc7a90e51186e25f8283032e185e3b685cb8f521b7a2e4c5b1198106e60dc82e88b431414669459d8a0a04f218fc31f0dd1162e34386850a7515de2a6858a8a33140c34486a68a2f1194279847c88f3119423e43fb86ba11e21f5c46508f10f9610486dc87c7140c2f486a487b3140c06d8a190bea1a9a1d0c5ef0be614ea1c8c27306450dc61578322864317742f0853a863f1eec3b44315838203840ec42218972117c11043058cfe333c17482f98ed20bde3dd87b885eb0abc17f42e989fa198419786968583061c66942a584520c12141c4bf0a1509b63d987b084d31dac667424d816a01dc60f42338196287c28f80b50b623132112c45f096611d46748cce844311d40cb87550f661b7210ac17f0365082e3b986ee84131ecc37242078ee21dcc3d541a782fe19a417f413d82f6334a092c1c103b5033601d8206812f13cc1ae847a80d315e42bb84ae80171a2433486a0801307f42bc8068800b00146188033186a085461581f3001230b404b8c3f0d761bcc37a87ad0f5e1c2c38e8717024a0ab40058d25019904960028c31042a30ac04b8c3f0d761bd43d787170de61eb43858009185a07cc28c8233019b30bc1398c43018f17fc14440978d760024616857303fa025c07f8033186a085461581f30de61eb4385871d027a0334612813b039625741568c2105ca18cc28c822f0466003c00c801d185e031c11e853a819b311c09e8009185a049461b857316b2162430f8c410d1e311416b86b5019904f62a6854f12b5049661c857b006630d410a8c2b03e60b9c35d86f30dea1eb43d7871d0e5e0aac4ae82a9061618dc31a813d098a19cc0ca80cf8f561dcc3704009842a30ac0198c3518720bb40f986bb0de61eb437f871d043e002415440cd8a9e0c542c4865305f2186431d86a70d59025e04b80cf0e31025e0028287186100160198c35000a311431a8215185615240f980cd185e069c616826b012e308c04c82370e1e1e8437b8721024a0ab20d3c0cd185e00cc61a8005188a18d410a8c2b187207cc17682ab0e461e543828711034e308c1378c430b3215ac11041a7813201642ce8236819b00cc61a8005188a18d410a8c2b1872) (q (ReplayFast.packedGroup 6 0x14ea6b1c1bb03a51eae1c284ae8e3f11c438f86728db319cc36c87aa9ac3351c0e8495792ae17f41ef4d5f8a52194a671cce30a1518ee31d86529abb0dec20647af89e6145c23d864306a61eba6adc4d107bd35663b287450f5d355e24d84ad03610dae023836a8d8b12b40d944758d8a11d26aac1e11aa703cc07b802699a7110c1e38cd299af110c66b4d518bd61aea6a7c31f0a11353615d84689a970f1c20a4d4982d607424efc2db13be0b8a6a3c48f0805351620d87a889a7134c0e84d438cfe174c34a848d080d35062548414821b01b40864d3f82e20c2437c4d3d808e0db231fc63f189934ee2f5840c9a7312b40ed45a38e8a0e6a1cfc4c30c8612041a9839f0b460e6a69bc6690d4d1c6e360871a9a6b19fc692c65d1a4934ae2d88d2a9a5f006c0b14d2b816a315a694c67f05d11d36321874c9a4f19fc34a4d258ba61a52690c665056611a268cc4d10d29343e121832892db255417b83d987b225b23c1c5930a7e16142da87670f05343633f8d078cba1a52682c38b0ce51af622f83b9076a0dcc1a986bd19ce11c2067ccf9019e3082672c1c303c1332e00f8162985b060c66542e9865e339417445a3891e19c40cc440b8c8630b21e7c5a308160f3a610c309184133fe1aa8cd099f70f241f94cf982e20c240cc4cf58cba0c92679c37508051ede2c187b699df15ec674c5ab0c5d33963e1820b03ad336e078841099b303c409a4cd582da06ec0e84cd38bd61042668c64b199e333667484708f37142c0dd876912aa0742362cce70ed6142a200c4010c161b143cd4ccb8562051232cc71f08e1195632c85210ca9331e26984029987192c2848ce908e933060c081449957120467b82e2988b19a435047b3941e0eca3d7c7b30ce51eb63b287ad0f5e0d4c32184809877169c123495d8c962b023ddc2070a111ece24683988f5f160c33d47ad8e8a1d942c18399091a19e23d4c3bf08011e9e15782fa8f430d4c2bd83988d971b2c05b46d381da2852365c6b90da51ade35b86ca8f3f190c348479d807e010423d405f8312017c25747998c86051c23f47958c8616ac348479189f631123c6c4c91875186e27c861a8f13141466a477d89f2339235dc5010d7503362a580cc8c6f13e431b477983f225723bbc1f71a091dce0fb8d0c83ab13fc0ea421f83ea087a155c1f905550ab60fc82ac855307e4154422383ea088a118c1f7046108de0fb823686af0d1c1ab4359868e0d621adc34706b508160f98204880713ec201447588be11d2238c45f08e1143627c850c83a313fc0e841d789fe075a34cc4fd0d311a5627e8694880f13ec203440189f61002202c4fb08091b663b986d88d731e8435c46cd8f421b323aec7af0eb91ade3d786b68deb1ebc37a47678f5e1e323a5c7990e951b563cc86d48c731ea431c44938f52124a3b2c7a90f4d1d863d987608e871ecc3a1413f8f6604fa3a4c7b30e91135e3dd84d68e731ce43c443798ece0de2367c7670d9d1b6e3ca86da8a371eb428d46b38f5a1aca3b1c7ad0f211cc63d687308c731e7c31c47618f3a18e228dc7770a351d7e3be851a8ebb1de428d44d78ec6135a3a1c76509ad124e3af84928db31d8424946bd8eba124a1bcc74306f104fe36c813e801b1af400646b98d720032283c4f90a0d328e0bb81d389fe074a284c4f90a110fee26384f307f532860bd81da8d3713f434d4ac18cbe33423dcc4cb15811d4622387b8824b1414092413983ee04e2320c50319b111ae2808750843707ec10d436f869a0dba234c4690c8105162358144845f07f4117448188ca120223dc46508f511fe232847e879f0d441e7436b869a0daa1b6c34d06d9103e280840e870b0d3c1c2424783fe091a208c50108211036280840c8827140420944158a021052353c5030d4d1a8e28186a2986b00cc61a42c584020b12161c20105850afe10082be989b080466141df8a0a077a0ecc50503b1076e28281da83bb14140ee46a18a061a82352c5030d49311e0bc81b083c314140f04c4583a2134c2014c43897e13e40cc8617198d31062948588987f14041bd84ae987706cc0db81570e390c5628283149873061c17f4c37837606e2141c5030d121a82073c4f90505038607080e7004d30c6157875a8e8313143a0450b89f2142a617c30f02be1dfa50fc421143d30b60a38478985711141f847458f521d12560c17b03c6022c0d847b98bd62b0234bc7bb09fa1ee434b4c258a0617a435147218f421c82611c1e302f6141414d80ed026a076403f8085037e0eea610c65f0cf1307e05783de958314145604b578182009a560c0fb19b511ce22f8472954f05ec0f18a218a0a03b40ef4221829e088250fc375073928760fd82dc84330b7410c82de94370a6c09946c1801a1d9c3604a138376189e27f8626942305b40cb4a0d8116114c09a496d89fe0cbc666400b8a06002a3a6c45f028e11d210cc04904311cee25581b08daf1cec36b419b8f761d320c9c19b090e064a1fdc46507f5255e05a841f0221025e23280968f2f1e643cb4841855e210248ac1c30a0a334c31981e08df312e437c48438c9a14ea420c30f034d1bbe23286ee8f6324543d84757898a255a3aac4c508be053c32584750e3e19d209eca11027a284c50e8a0d061a12f427c850b0ed61ecc3aa884110860abc19182fb0eae25b412182450452) (ReplayFast.packedGroup 6 0xc9607f825b041e08340fd850109ca138c27084a5094e0ba41978329148a292c4268a35061a10a417f830305620acc11482270a76009c2d4809d017a177c22c8b9085d3140427284e305d2124433081d712aa1da41928a4b14761216157832a864b1214214850885d314041748a4b085219fc34b850c85d3139427184d9092e0cac15782cd059e11e433f8325090e12cc1748a3c889b139427185050652276a06ccb6709ca138c06c81210e363374147c5010a0a276c06d8a4a81b3035404c80d901fe0926143871519fa08c206cc0d50132096c107871b020a2d742ca823719fa1c5414485f90bfa18145af8d1116b5035612d8b670a021414124873901aa03640f7812701862fa40d4ca5d14b2106c52b40d997da129c24b8313176a06d206ac73904b62fb410685010a0a04840d481a1051e02f406a8e0517150356280850501b2035448480dd12450356280850501a603544f140d99732140428284d9092e1134048805100ba2f4c0fa871b020e2fa422d83e70bf22f9c23d8289068e00e438c80d90d72052c53a471b89ca138c66e891a889b2e642808505092e025c22689090fae248c3ea892501be052c0a8871b050d11362808505020e2fa422683af074e2fac5f38605068e00e406c8a78851f04840648b310032024c5c58091051e2fa40838920851f14145cc850109b2125c22c8e01075e17e45f3847b17d60d1c01c882d01b224243ea828f124a037c6ef482d97c614042528503094e141453d89e314ee19c46f08bf114760b3c17f40d981b6036441689e50512377e0a5871a8e73377c7018b988e13159c11185850e721c22702c05b01f9248628089271246106c4904e0384b62fb428281eb01fe048409380c302322d4c5f48b8b00a600b4303828f0e321b3403d8387072633dc5f34ddf84b62fb45dac2d90d1e2fc2124c24917c209545b642498492093c5b74bab89461294253849716e52d9e1078b67049e096c12a8bab176e2eb47018bb91bbe17e43028d111769377e5d685951bbd380e2ca85fd1bbf0a246ef87149c030e9c67b4d0b8516342c111450f8a1e14542da440386ea10842014dab83ce36aa6ffc0fb142937f614b8dfb83d20cea59dc63d05852cc601e81170f0d2cbe6fd8b3108422cea596c4331659107620e8423165d2cb62138439165937ee20d842d166937e62cd85c09bef103420a811f08b937d61b283f086df0eac2a8804106dd37ce25d84210a1102960a080a5004d120e25d8508863f120c2478509063e074a6d3c4c10b063562654c4c9010a05740d84ca7808215441d5836c993f32a464f8605194d22be4578829061223bc4578da7105137c6254849b076e0ec40948458945328c42c18a288037003c00d81649bdf068404648e991b623a446e843311ad23a621c842d11c9236e47b88db084623a26f6c6d70ee937ae0f281da9a9f02d408a47bb9a9e074233cc7bb0cf137a61f581688adf15bc3364903920610d421f89c09207241421989029bcf011c3c3c09d0191159625f843b00ee142430b8cf886f30d242b283790f0e16126f2c0490901378e024804d08f5378625e8d739ae6142a205c7650b96102a370c4bd08721eec3704757898e0fec04b8643028e1d5a0fcc1f503f20bc26efccfd198937766cd876a9bb717d43204dd986ea124a6ebc4c5032d033e26280ce88171314560840b032d1d5e32f87569bab194c2ad847a9ba711e41f581430096058a6e8c4dd09be0ca26e7c23904bd1bfe33f86750dfe1a526e6c45b08b2367626380968ebf010c023847a81c33704070463f865218fc19140e181c20eee6e081df03ba06141dd473d89621a92386c0e301d2009a350c6a10e1a1a8a1e0c43b1b39015e26783bf07821b7c3af805706f10d661ef83e107821cf41ac4d8f8baa146a1eec68f07bd0e3e21684bf09f2310c0cb802d071e01c41ca86df099e118c1ee83db0b5e363c3af46fd8b0a1ce437e4a2183ce28826e5c1c303b9372624e84ab076d371e22783b49b8b2b0410380e69b8705b46c240eb870603ac2074dc1837e06040ed4dbf88a604da660c1bf198136f611c82608813102422c4dbb82e2186a6dcc03d019136de20d83bf080936d611c83229b6717d44c84db189d61a8a6d7c1c5058536b60b8816d13dd36ae07681dc8dd313ec3744da98bd218b26d3c17104413696262807719f1368e34386a69b43192c57243ad897a0eb26cfc04b1a2d367603b8c4293930be428443ad896e13144e443a3875a0e8c2574d9b8e920f7a6ccc65d0cbe2c024cfc65d0cbe267a6cbc4c50eca172c33c8491032d365604c82309b2708e412e475782e21d5a6c8c65f0ea9363e05886c09b1b10fc2864d8b83722aba6c4c32f14251a5e34b87689b0f10d405a877c9b0b053c30d4d8381f6337a6c0c64b0ce91c9e15181ea89fb13f40a7872685fb0c3417e4d7f81f610526bec30d142a0abc17d8271064535ee2d883de8e7b146c39e4d7983960f7a6bbc0e70ed6339c3a04d758cd20f8a6b9c96d0ed135c61a884f09adf090c0134d6d8aba19426b5c6a90bd219024aec95d040e333a6b4c29906791efe25681e0819f01dc2c180ce8e57089c01342f5893a126c17a461f8e56187c10587bf07b10bf615782fd0679359e33f865d0d2219cc2fd869489a7036c26984049acb036c0e845f18b161a822f6c5f10bda)))) (q (q (ReplayFast.packedGroup 6 0x1bcc67e82370126032412cc0ff050d000e5f58259000509c62a185ff0ac61bf4102426f8ac6161212cc3a517d21804085828a849734b45f3400396a60eac5f540018a92150c2a585130a2214f40148001000600bc01b824b046e1c3c3908259173e303416882ad180509661f6836d04b2169460b8ca716c109665a783ab1741095e0f987190e2a1dec67e80cd0ae20814000802f006e14f428885430a92151c10f8253046e092e5f38b9917e20fb423b8d9e843f0fdc60941ed8132068412b85f905121c643bd8571040a15245c0854316f6152c5bb802f006e2d2c1b78b648133128c25284a7092e087c138809904962dca04cc1a104e207b43798cfd043e0f4c5f2809904062e3c1378c0681330a3c04c82370b2a2eac12c8c0487a707b43798cfd1a2a0f4c2cc8139046e001c12d828f971e09ac5eb427197ea087e27284e319ba06842158271049607b43798d1507fa09941338b6b16c6016410f4271885606845b7825317fa151c10286f31a2a09c45ea828f07fb0b9406c428f9a02087c2b5805917fe09d45c6427184e609c45ff8b8d0a020a3c525891b07fa2eb40938bfa81b3140c28289db01b2294a215c1a1012e10ac5b7825f17c212143798d1519fa34b45ff8cc504621454003809904462e3413b8bd4890b07cc25184a5094e125c06685710b5a2fdc01b8c0107da16945cd41ed83e603342b88205005e00dc2a185490a8e07b41fb825916ee2d2c5b2836f170110ae1488a4487ef2d745d18c1b18160dbe23b836e87a70a5414885030d5e2fca124c059044507b6609825916f5068604b84e509c62da40f6824903422f341e98bc1052609bc1948b87051e246a1e9c3a7050a097a1d3c56d0a02140c2cd86110bed068628084e509c6140c0d08bc1052a0ca45298a4b0ba629420d0c5cd0a021414142827f04f6027403181a101f90e5e18781b684b715ac1114249849213942718cdd0909092604b8b6904b60922195c5b90a75096e27184e519ba140425284a70a0a096c19583971786276c48d828f065e2e1c51a809d01fa018c181439783d22e9a195cbc90a02128c2828497174e07ac061812702422f1c1dc8b51072e29a4532841b14c5096e5e484a30a0a125c1898ba703d6049c0908bc707722d441cb8a468493025c28186ad17a107b604b8b6904a6092c5e58bc1047a07b41298bcb179214fc1258bc10c0a140414487190e2e1e1438187670492096c5e6862f0b26158c2da858507a20e1c22b80bf02462d441ca8bc506da156c3478bce84b709d41398b87177e01642b38222849309545e841ed83fe07b45df827304e215cc5e68b870b2617f41448bd10e2a1d8c12485db07fa2f1c31482558a061aaa124c2890e2e1d9c281850f07a21a3c5e7854f0d5618a45e383d7178a0d3402388431a2d07b6280850304922e1c0f68bcd0ada17dc30c8bd083db17f42b581ec84930284280850504ea2f342fe856b05121c64381822300a2015407e811716a107b628080591a1603fc082810716a22f1c1d7845b0c522f420d0c119174d04762b185d8812f025c1278251047209542818a530a0a276c25284a716ea0cbc5228a35061a0bfa06cc32f1469025e5b384e509c6141412d806d012e051c16681a1065603644ed897302da12fc0ca86dd041203560dd81cc812f035412d8b6d16ce14140f6809703d603fc14e811d16de2d8c04c8248812f2d9c06a825b09b207b4106850109c207a404b8b7907a6098414f845908b60e9c1fc43d384ae18945c142578a061aac5c1409783da140412b829116de09841748097064a10a421a8a6c864b140453b841f14e10c16214843f14f1025e20b850109c2136424b85bd012e0fcc1b78b7b0c122a0c2148a7885d3140449189271242109c2de892884af105c28084e109b2024402d8b6305d22dbc12b829f07ee10aa174c1070e3507b6280850503da07bc045812916f2297452c842114a9096e06a8b670a062e0c12d83370d59096e5a584e509c6129428184a70a0a125c12d81b5059a057c19580d913b6294c52682ff060a28d212dcb7109ca138c2528503094e141412d82cd065603644ed8a5312e612fc6b982ff1469096e27284e316ca0644194897284ab2df4167868f1701036627284e30649035627284e304b6095406c80d505d20c961958a4e81ab096c12a80d916ce0354174850109ca138c195828f1496246c09380c317f6106c52442e997fa0b3c3478c0081ab096c12a80d917fa03545b385010a0a2e3408c809d01fa01440318bd5064a0f4c226848505d20b9410f8701187a1dca242c50314a5113627284e319b90f4e280850513c610a408886d50ede1432174c4e509c60ba4197832914690c9612a8b8d023216a422683251bc213da192c485123503665b3850101b20c941e9869709ee121448d8127018604645248b910836292a242c4e509c6121234bc44d1bc216a2226c5010a0629ec4958127018604642268a728b53140428289e31212049c0618119089a278227bc501123228ec09380c3023228e4226c41b17210f4e19280d904b62d9c27b85030a0a2a144f38927024e030c08c8a71172a2d245c883d30376113451f832f19461bac33f8742889b13942718485149d0c9606c83250899121e2598508864b13942718503064a0ca4529432589ca138c1928a4f06560abc51f81771a51) (q (ReplayFast.packedGroup 6 0x22c26583b2820705fc25740e5830e0c0a071c0e5079a103a06cc23904be0b3c19140cd8472083c12e40ad897a330a050c2e30aaa0b6c31e8650813317942ef853a812f07d45fc407d8c6a0ab202ccde110550156366870e80a315d4117403b8a5608ac01340378ae608ba017c23b0e55001e02e822e800b164c2da4001800a000405784e509c61294253829119ba00dc12e802f17ea001c06c81cb05fe0b345cd402f800202bc002829109c6139466e803704ba0984028820f041a07ec25284a700760a1c38a8cfd00b2015448d80e301d200bc29385310b36009c13d822f05620bfa02ac2870e2a33f402a4059800e01563bb8be480a31404281827904fe166c2ba85f70c26185419e830d00a208bc02e8130807700040578005052200dc12e820f041a07ec13084e309ca337427080ff0206014401d80ad171e09fc2cd802e807700141488001015e138c2728cdd006e097407f805106760424106803b16a6016c6f781cb173101462828313000e07ac5d7403b8002042407f80af000a0a4401b825d041a138c2728cdd067600ec5aa805b1bde072c5ce403b8a02129428184a7039603645298a4b0eee0bfc1818cfd059a09dc38a8ba50ba60a2201bc03704760014148800100762fd4028825105aa0154602403b806e08ec0028291000200ec5fa80518a0214145e18d1f0dea1c5c3718287171e03fc08480fd00b62d5201dc03709c6139466e8251180a00ec02882cf00ab1a3c60440518a06294c25284a705fe28d46f08a4e807714144ed4037847608f427184e5000a33741488001015e00ec01b82628077001414884e309ca3374003833d047a07fc2528503094e036442682ff06060acc114853b0b761aaa01bc1ff000a08341078007005f129425380d9109a0bfc15882b30459001e18680d8800b13942718cdd1489000e25e8cf48003068404b8099050a0004002802f0ae21bcc37a8d1519fa1c5c001800704c62dfc1d3805916f5001e04b81a101320004002802f0ae21bcc68a8cfd0dea1c5c0018253050e04140038275051217e412a8c1c800f2e5c01d828880070a140f9825f04ba00dc03e8055074e001c001810517262fe45c440038b360e9c2808503051617e42fb856100062fe43048bd907d22ea40938458800f0e9c03685010946125c003828b0bf20144061811902360ee45d9809d965a107453b405185d20142003c0ff0216001c028c5050a02027407e80510b36140c2fb856104462f641f4840880ab2f7c02a82230a2a331203ec5010a0a01f404e806304b203f203ec07d1a662e5a03ec5010a06166c2ba85f70bf21854145810502162e4201bcbef074e2fac5fc8bd304ee2e2c0828286800b000404c82850342025c01b825f04ba00145f78b5f014201f45cb820317be00f40838c150a86081406686f2820f017404883af1822041c174407d8a02141409c40058a0214141d3800517d62d6c03e8139172501f61d3820317b601f438a80cd99fa34ca002c543040a1bcc37a8cfd0e2e03345a980051a662d32002c2890bf2182400283e902361022066c543040a1bd438b85010a0a01f409180cd0273027419240cd8a86081437a8717019a0a22091c50107d218540918458819b18245f48b9104062f6203ec59b0a02140c2ba80070bed00de00081a1006e094c5bf83a716f6150c10286f31a2a016602c827316d501662b3822300b209d45b140378002026414281a1012e098c01b86f50e2e01f407f828b006e1bcc68a803b16be02860908bb880fb140414485f9006e1bcc68a803b16be30643028607182a30441d7845a807717e428085030b4e09cc2fb82750ac215b40018605172a09245ee400397b609245c94001834202640f682570002094c001803b051217f403e8b5c807703fc01d828b0bfa2d7201bc1f3019a15c410285ad006e150c2a3821e807703fc091803b051501f628085f90bfa17fc01d845b075e304a001c25304ae000c144803b8c0217f46074003805e15c437d86cf0b8a0284129825700060e1c01d807d01fe046c145807b0bfa014c5ca407d8a02001c22c403b805e140428283d101860f9c01d828b00f617f40288053027100ee01785010a0a041401d81eb031a0a2403e85fd00a204e607e8b9480772edc5d8854706ad000e28080030186116c003c5f90511000e2808457051e1152000c1a1013207b412b8285012e097c00086f30df6345467e85c50d9e000c125854b007604e41388007072608dc1f4836c846f34b45f440078a0214141ab83d106da001c07f810502162e4404e80fd00a2018c12d8bd8800f0a2c03d8601000e2fa42cc823686db140422a83a5051f17e407f828a84e301b428084a3092e0e1c1d983b707d2188422c80ff024e046c03d8053170904e6125803b0a96095c09c838704e20a3a09cc36f06ae0f4c300836d07d2030c09c43d386de140414580ff074a04e4212843b168616f459c43a58a020fa422b41398a02141409c436f8a0214141e8836d051603fc22b836f02732fa45ac8599027208dc5c880931c090dbe2808435083e10c4599436d8a0214142fc860108aa2fa45ac8599027208dc5c88093064b045c702428f84960e1c1ab83d11a5a2d4c5f583af17d2180414584350649000e000804707da155c1b6838704e2000a000c57100020812001c557008e0fb41b680030b32) (ReplayFast.packedGroup 6 0x21c358800b070f12f4285876905ee297c53084331a6a32342248a58810f06ec25e850b0ed225540b681d101a21db42e5845305c201b40438081032a289c427885119e2051c157871f185a283c64680270836038c52c4317948a0c5c190c6b1063715dc52a431782da12f4285876d09fe1c7c5de800b14aa10b4646844b14c2296432e8dd8849f12f4285876b0e921da417b81bb049e13fc5228317103220744d7898d06361ac44db8bbd0b6210cc64a8c8d0a3e11244d883bf1a6a0f7c26b89b9015e19f4350829301990c6e0dd84ff08a60c844ad831a864312f4285876905ee1ab44dc8bbd191a197433f86950836135c2e689b1077a357218bca45049e295c25e83070a161db42e5816d033206ec3b4895503a2014c30d814d02920bdc1c380ff06421ac4215831715aa002c2198ad7191a112433d442b86360b941578c7505521c94367807a864306ec0b681d101a2066403682e188a60b8409a431d8e5604f2127c307049e0c74190816d1b0a296a190c9af051626ca18ec9ad1b862c6a127c307097a0c741278147085626bc4d681bb085a1df405783210d6215da190c4bd0a161db42e5876912aa0c1c51d424f88da0c1c12786b1064215de2c78c910b06297a190c9ad162e23144618b1f02da186c073814d0b6210cc3b58c950e9209b42dc85771922072c2be85811ab60d643228690849f291452a831b060e12f41578a57085a14243b4876d12aa1d942e58a3b049e190c327864d0cea0c8c32d865d03fe214453083210a3128ee4ba81bb02da06640e8806d01a204b4170c2a10279093e1708323049e04f2180c30f02fe06bc1e98300947310b458d49238b9a3432490c44f06ba0fca470c64d1a412366186833a91af12dc6c0487188a60eca436c0b5189105160e281449087343c013482d80fe02e409944b187720f4c25882cb048a0c8a3ebc3d30771045621d811486cb193c1b284808fab051c6cb47b1863631f21d2c3530749085618782148f531d7c064404f86c61e743af8de3009d1dde1d08d368ee7051c2ec476186ba022c6e3474b818604da2d1c5a30ed918ee27584dd07f60d7431d855507e11bfe00586ff0d6108d623d823508f11cee068827e8e7312b41dc472b847237421ebc64b192e1ac437f864b04e2322c64b83d70d5a324c33486130a311c7e4ad86ac8e37179c37e47178b06299a380cc531866040462e46ff8d5a187437ec6690a311bee6ab83b88c0f0a8430346f5896e1c7a379c25f04ba16ac60f46e3883e338236ec20f04bd1b161a78d308d2f192c492467b9a6a2b3a307c5830c1d03e61bd80f88cb319fc5874653855e36d21d4c449075118e61df819b09ae12243d446358a4a188629b86528c3f01142ad451d8a3a357a30cc5230a6a194a30bc069045d1856291852b0b1116e628e85b88c2314ac29a866d07ed1826291852b0b0d181e0458dbe865f012410d42ef8c3e0cbc177437f88923362115c37f045508b610082b90459180e4bb83091479180614e833a8bfb050c16482c2864f050c19345d9896e1d3a2acc559043517162a78d5f0b1116e629385c08b5b126c24e82fe8b53016c04645a58cbe1974521454b8a5e152a2ccc6690d49125e24b84f08b2b18f426c45718aaa155c240452f8a4214bc2e0456d85220cea180c3010e3915ae20d85088acf339c3a7456182ee039c18486171bad08fe11f83288ab7157410d454b8aaa19422a1c23904fd14ce22585eb19b5104e11c827a814f029c14040f986de104c07c80268a2b1aa464b45138d52002a288c20d04c5143e2db853a89ef0c34272c299067500be140802f04fd138e3548d7489c30a641a043a7888e0e9a217c42d085d0f5602e8090875f09b467384b70c9611c41ea83ae86ab10b41aa8ccd0a1113662ae8652894f0c8c179827a894b17d435384eb08bb104420a837b08b912862aa84859bf2368c2e040ab8a061a24055832888d711ac23c43d587aa1a4223bc309142111ae2638caa88c307ec16d442f872a0f82215ca110c2e039a20ec79d036110263d886908803197c32e8afa87fb192c56843f7869e119c25740b9817202fc01343e78992055c62343a5896e0e920e9c0e9044e074a0a2c2b502f205121e9c49b0d8900ee01d822e80d705f40354301840207f418043cf89321cea0e9c37f00d5041e045810703a50ee614184a10a310ebe22f8742872f05fc1cb43a78bd635721d2c6590cf50e4e17182db0c7a0b121b7c0f508d50db60be808303610d5e334866305850c962d88583085e0efc1ba840085eb061c0ef42e981e217d420942d58a5a07f40ff85330bee09ea156c603193d0a3e32e86fe851712ec67f403b83fa00ea13acb2d165d09c62598cd084b713146104259898a33e209fc463027d095e230863884ab11843b0425382f637aa128c30d05e908de0bd82368497141c21c876f0f2e183a124c6a9067908de0f285a08457119468e40a989e202a41e7410b886a0f84085848683e70d341a7852b0a46131c0f94223852e0cea10fc64b111d041e29585230b1a041c2c4420590da16c4438420386260cea0f9c589076107b61a685350a46132423d83eb02be194a083c453020d074e1a6834f09960eda0d0cdc919d504e6148833c824712440e941038cd2040a08dc11b083610b446c411b91c2108446b410b8e961dba083c34d069e))) (q (ReplayFast.packedGroup 6 0x13242798dd50a2d02de04a80b68e7f01a43d54493833625542494489886a14320a0c14102c5044e21d811287ff12241ff8742880b101c202848d1a311bae2f584108dab0c4439445ed885217b439f44d5877e107c06d80b50376074426a86eb0dda1d2436a89568db31b6416f4757828e06441cf470581961c123a9c58b0eed17b60cd89550bd911c62598470899b19946a6436d89960db202bc4cd00ad1d3e26087ae88170c24205474b86121d5a34dc4c11ab117c633485f08d3310fc21d8b348aef350435244d581b615dc20244d381b610a428687690d4e25540cd85cd09a5075e21481d68247255417b86990d361354091455984c2156412e473f8ed21432392c23905260982391c351069a0fe2116c2bb04591c7e2fa84108dff1aa461241d78336255406d81d703aa123c66341d38892074a37dc4cb1b9206d237ac22701f91b6e2338d708db335b416d46cf929610a458c46bd887610844a746bb844e1e9a230c20108c119ee0418cec882303c422283c7082118ee36d873e8c530a646de45018a02257a268c42901b6066c4aa84d509a235821b3c36708f516e614f8248871312f42c1838908721db43ea87ac89a716e426946218bea2bf2269c42909a517b606d85ec87c316c41f0834706b1187603b87b68bdb134c2dcc48f080d168e2e387348b031c8c33945678c9619ca27fc5f5078e11046ae411380ee044a258c4290a121da44aa819b09470efc249c0db1ac10e061c086ba890710842d18df28497160c125445399c60352035c22700d510061498dce87fb33c442143d783960f821e7c4930ed90e9623c8481098e33da1cbc0c31a790e2621c8508870f17341ba84830ed2066c6a2414582aa0512190c1470ef90c6e149823904f10c5e265815d009d0c061498d9285d3083412e41d386f60ba2040c0810312074a170c5ed0d4d0a6e10081ff06450476227874a814703c46a8407f89fe01fc051845f0c9612dc30e811d0d620c0459482e115f205dc32f829b088a113c5928b1d06ea160c36c429b896e192c22f829b163a160c33986f50f461b7c1c48c8c853712dc325808b09960a6a170c30115a601fc30e811d06022ca4051864b062e2c742c184b705c21e94339865d1656210458543178116132c1cb8ad2860301fc08e86b1014612dc18b411d80fe028c08e8a5c85c3233c25b8ce70e9e2c2c0a38841028a1ab418080bb05c10476228811c85371af42bd867305361e940a38566862f142c3b58ce7062e1d3c170c1cb189d04761388353062e0b82051c61d14b601fc051811d0641028e22780a2823b289c03f831b08a2028c08e84f303da13240af84790c9e29742608a37109e29146b984b114c104760dd845115e22c740bb84bd0a161da44aa81d1062e0472051cd9d02ba057c051431b985e289a150c5bd0542098a051c3fb0ec2028c2a786208147132427984651b3a0d74045863b02ae0ecc25186c501460f2449042e187ea16f409e429b879e06bc1d98307074901fe52e8a5700fe0a6c35882e1192e152c64a85b114bd0b863258a5a853712f403f84ff0c3a0a6c18d8af3164205dc32f845f0c9609c428587690eda0b8436f87651a0a2c5a18dc4bd0a160c6c170c76b19ce1da44aa81bb097a022c26582e10b0203440a381d10e9e05dc57b429b8c3a01fc52b817f097a0e1c32a83fd0a16325c5dd876b0d5a339c334829b08a6022c2658c8b036230fc20d81470e9e2c8a14dcc970d5a0a6c37f83d71472322a1c3c17f061e1ca418dca5b0516295214dcb0905162c12071c27f010f018c117407f944e2974043807f053616e435884bd01c60c1c1c3815f035e022c18d43878d62207440c89af0cf616c464a89a10a3e1a241dc86a10e56126c127c5570aaa0faa071c4bd0a161db43b2808700fe0a6c2dc86b118fa093c0af8a4501c610043728a55070e295a071c6b118fa093c25e850b0eda1d9451b865f0dca038c52a45b98d6230bc4d785b1192a147c32989a0853701fc52f40e381161bea03fca27010e13fc03f83070b72297425e850b148a18a43b686ad08022ef433d84c902be05140d981af0b0205ac2558a5509260dd414d88a111462bd438e844b01c519ee4cd8d73137118a603f8307148a18740af87d68c3b021c4ba45b9985e10ac4d0407f837601fc3568c7d049e30bc2dc8af903722caa2dccc2f097a28dc14dcd7314c1093e043824f136901fe522808712b616e44da88cf119a057c0a2829b077217a43338d5700fe1c74117824304f516e60438a4512b612f4285876d0eca28dc32f86750c8625d4264815f063a11e22c0c76912aa06ec04582e1036203446a445778ea6188c0e84087810e2972216ca2708570abc0cccdb50279021e21586b1010e06642bb408788561ac452281bb01ce021c0b6876912aa074406882f7001610b41838a2714be29841578d350cfe341c5078a590b9a352a216c087062e10ac3588c4f02da10b2215c1bb01ce10ac0434577831a1ec2216c1cb0c3510ae18b816d0ed225540e880d108a2286a18bc0c30279021e0c6808714ad04760688a1a810f093c043811d0d62066463e411d897a142c3b489550eda172c08e8199861228da08ec5f9037605b40e880d101fe31f40cc86ad00da1a4c09e82a118d604d414686250c52187438a8c7918ee31ec3b185af0239021e522824f062e) (q (ReplayFast.packedGroup 6 0x1fda308c2d70ad7192c42c447585ae12f442a87cd118610a432183fb10420efc2b580b50ed61a3c6cd42d7909a0d3423a84c70b3a18446be88030e560fac6da872b026e11ea133c34d004a099c23d82d105ae181c19142679ba21d6c1338167067518466be8dc5108d16761a68017004a058c30c847e88eb21344008467079e35f44474467897a0baa1e7cdc511550bae0a78474833b20bc45d85050db60674175817b09921844215888085d720740e184bd069a039c3b687650b960ecc0ed88a3093a1e620cec8d50cba14d429186510db61ab425e850510aa13ec233834f0a56232c22f864b110232bc09e86530cda228c6e2881d02f616740ce8611195a132c28582eb079e231a46ac6db11a926be0e58c588f332b043cc81968db71b6c09e49ad855e0c3436c43cf86ea0f3a4d0c85f191d043e3ba86d7021d25d62e986610d29257e13f823910d1255e344850306a2119c39584f091df0c4c6fe46db8d121cac36d48cd8c9623b2462c30d06791bb635486ec90bf214c2c1885e8feb036c1ca87f49187192c41148a18c9623ba438ca29191d213e18682488ff710a421387fa908b160c42947fd81b61ff21bfc45101860dfa421c4f303d920d6233834f0992040a1aac4b306a91ebe44c81b910691e2632e88d68db714140e186da8ebf12f43af477189921e2217ac1e705e915d625d8a1e8acf1ae439a450f8b76143a25ac4b50b06159a293c15f0ee1086650e8218848f079c28280ed0f5e36ac5108297108613a40e0849d095a0d6c2938575048e09fa421c1e701da1ebc6d5829704f20a040e08c3a8f8b0a5c0ff81fd01da09e2241c4270ba6120a135c26b06051ce60e1873903b51e260af847e8e8f0c446fe43918dfa0abc18683910f4d1cfe3a383de8e0b05ec07681d88b8b0c342e244d582da13522f8cd130e7d166607f8704826f18f409b43438546079c1a143e587ca1be21fbc5990bc217c20c5c01d004a062c1fb46ed8dfe0f8c2778d38827713241f5407d827601f2311cd530f11102e0b8840a8467188c3e286ed0466036c6a1404d809a379217ac0ed05e91f5e18884258cd20c0a203c375084a101a241c483090d1f5611c8725023209fa239c14f08e51e760f387ae82df014c0b781948ebf192c23a412d81da03843af879d02591efe14e81e706751eee35c8735066515de6d885768dc7053c0e6439f816a1b8a0c9c39f028e064c0ca8671031d128e0bd8ce4883f107c25147b7852e0d0a3d8c2910a85153611c854c822b01dc08a47af81da372a3d6c297068115762ae8323059e342216cc55d05b11eae10081fd05f515360e18689065112ae2a685c087e313cc1ae83f083c303ec35384eb09de105425581e08b8b0abc3d385c506451ca60808194813f027c06442e18b160b82081c50302051b1634f828084fb07f40ff827c895f020c044823f804e33c411f41ab83c616720cec1ab033a12ba197c5d3065e34d231dc65d014918ce2d88aac8c0f099c19d43598b620d622e2c265067514b60f5833e890710143b4419782e20c240cb43f58f7e1a9a1f3c4bb06ea120a1d9c18703b7076c31981e0875715c4240847907da131c69e437f8b7a0fd21adc009045e019c257415387560d6a01cc03902a50df6008823b1a050db627781e086b715442c64317833625540dd84a285df022c26584f306ba367422783170766055c36280bb19f5068633082ee82a7054c31d835a82d30df41db413785a2313208ec1371b6a047209bc11d1bfa041c188831303420dfc0f4808b099604dc0b481b102f20b0c290852907ce157c180416983d20dfc0d08dfd0626041c09b811d028605a40248300826f02fc691808b09960db40d88179017104766fe8313158a07a4045829d023a0dfc0d081070a5a05f40bc80b9026e1124303817b02d60a743948137082e12f4284876b0e9227944f089e30b8a02b41df8d788e530a7409680d10ec515ce004822f0ae60eda296ca210a5917164f485b113c114b60f4872906220c4c04584cb03620a740a384bd13ae06ec229850b015e1da4096895501a207440bb8a2283430dfc0f4808b053a047426585250a5a00540118d1703420c4c1f3816903610f9e04584cb09560f9c6e441a18116132c67581a109560f9e438858886ff0dfc0f4808b07ce0c4c42243e7835e057c422437f820e07a404583e70b8a02bc05c836d028e057c1bf87ab0efa2b140f4808b07ce171405c817d017e0a743868239089a283413f834104561a7c3554679897a19e23d5c08b03d20a741f385c5017e105c386813486ff022c0f4829d07ce171405c836d02be02fc0be80af023a07a40458a2106fe1c3409a8a0d082e27e44f987ab077e27d23d5c4bd0a121dac3a483df0b6227ea3bec0d504121dac28645c583d2022c1f3829d0c0e04b43be83130e1a022c26583631952057423f85c51b911e8e0dd84bd0f751df604581e9053a04b41f381af02ba1c323b1c4bd0f351bde0f4808b0ded1d861df841b0b6237742864111891237b408841b78cba197c55d40a5897a160c28382070ce500fe0db81b300b600fc052441d8992057420e474382f62882197c369080d0b6616c832e8cef014c015810100f502a605487be8987192c33b40a7814e091a0c7c4c3091e063c1ce46ef89921bba027c4c7009d1a662148698880b066c17b84048a2f) (ReplayFast.packedGroup 6 0xfd2038c09501be1b2a02cc0b302a20732016c851033a00b402c8071011a06ec0e787af0e8e21da046c07100b221340ce81cf10aa008400e80fd112222643ef85ed0b9a174c449829904fe08e4432407180b206740dd885500e205dc04681291bc21ff43b1408d805a0c4c02c807983d20cec19f82a30d5501c6426802d00ea0c4c038807903d20a8c19d4079915a067442681cf10aa008400e80fd0fca17b414c808c80eb0c4c00b85350a4630c415781ed0ca20b743298d0280e300b44268059033a06ec42a86ab11de0bf445687e5148222d43fd823280b300b403888ef005a01c40f480590d52217431b876d0eca1da44aa84bd109a06740dd8535004a186403a82c310ee328c03c821f0eb607b203cc65f18e60b9c33a40758c3220d4083821f0c122682038c0590d52217431b876912aa2134344802d033a06ec42a80710fbe134c6b2866902ee21da038c6370eda1d943b5826d0ed2255425e8689037621043ec85ed0962134c6b284d10cb605dc52088a70b02210c32588aa80b321740ce884d10aa19042e685ed0fb22134005802d0a6a0094295801d03d232043db8313058608bc63a8c6705da21da016c19d109a00b403881bb00ea01e402c811b115a04a60dc88f8823705b4262834d068a18dc3b4876b0eda1d243b285cb02361f2c45a865f1b8a0c2412d879908ee190c3248645098e051c46f84810afe13cc1c788e6823718dc3b482f70ec603446b98a4105323434046c5cd12bd01664128059102101e6038834d002e0094215861902c6120426e84df0b1901d6016884d00ea144c1c8889280eb21343448855033a00b4038834d00ea13140b6808d0d5223dc520863700f20c243b686430c361d942e581470f32120424d84c709e61a9c46e811b070e2392046c68900ea1314038834d0506126c2ce808d0c6e01e43b686430eca172c23f83eb0f321d6c52082c91ad1023637f88f680f3371437f8a4080eb1bfc414407180f201d44578071104a20446f08d6b105501d600b802502ca14d44d6807480e30eb40384079802e00940b28535043e228446689ad0c9622ac6f08d6b11e900b60ce884d005a15ac29a8017004a059403a89ad075a2004038c07105d60ab43e04075875a087c405888f05d62242038c3cf11d900b62fc802d00e21854263834d002e0d3c00e808d076d01c60ce81cf03d6007401080fd0bf221541a68017011e182422d8071184e321462d87f5190501c62fc8855084e236a016c5f9109a14ac29182d7005a0a0c32d8589052e0d0419e830700e22174370885280e30d340f9844f1be100b62fc8615040a0b5c28185f9033a073c1a6834f0a56007401684c703e60ec41db81290256236411786c5031500b642a819d109a081442282d70d2603fc128839110ba109c31b876d0e8a1da425e81bb09f60d14016867900e205dc1848763103e1f1c06f80dd06ea0e641ce86df006201e423186b680e3066c4aa84fb068a229440887c906ea0e740b686270dbe1e4403a80710666118c06e8566805b18dc3b685cb0ed2255425e83450922197c33787631ac60ccc40887c91886284406f80dd0e6a00b4197c1490d71094616b8205065e215442688450bf20d3442e84bd084e18dc65a876d08aa1d94279867307d6197c1288846865f21544268845052e217432184bd084e18dc3b6876f0eca1e5c339865b0cbe14642e6860b0b5603641c88868855b0c244564205909a0b5c34485f9069a005c01285230c32058c2ce84810936131c26f84f305061214304845511d20a5c66e8205190e32e465983370ce20ab216bc5310bf20d3400b80250a56148c35585f705ae18640b1859d0902131c279860908aa23a42e08cb7197617ec65e42d78a6217e429585f70d56213414b852b003a0cf4186822f082604f2166c6ab0f5908ce06d832f0466123c6b242678ca20b7210bcd470f4507761df86f2833b0b5c0ce8475104a20bc0ee88ed0e821d6410b88cf1a7e181c45641dd833a233c166819d08ea209430888ad061220bc0e1834d002e00842d0879d03ba12743fc859d04ce11fc1f584f30eb6238c06482c910d90b360ce886f033a233c148819d105e11d430888cf03ce070c1664611905e1b4c41782c1033a11d40f886079afa2242126c017003a023c01080c9103a23243f9824d118d11d60ce882f05ae08dc46742d7917e067641782d703390f760f286ec85af0b5c11b884c85af0b5c426432d8cbe05c436f42d785ae35f419642d785ae11d40f38606865b0f740e1834d002e00941968d7d0c32058c24084dd0b1b3374432432d88ea079c16b832d0672215429585230532163442f845b0ff632da196c47503ce070c16b8611059b0d3400b8531004214ac00e823912ae3744191832d059a097c12e80c90b7a17dc1178412865b0d3400b8535004a18641618163065a13742404611900621ac43485650fb50b3616682cf0901181e4238853100215943ec4475869a0b042d08dcb093a11d42ce826708fe0fac3ad8dd10592181a23ac2c110b2211c4ae880087bb12f410f888f05d6202a16bc84d038636ac16b43b1869a0d3c1d8811f076d0b5e16b83dd043e131c2ce43dd88ea0b5c321884d097a21541a68d7d0c22131c1fd847f028e19b4284876b0eda1d243b285cb0db61e6445383bf016a0f7236dc4bd032e1f92336c4290836))))) (q (q (q (ReplayFast.packedGroup 6 0xcb610681dc80af29bc0e180e70ed611f46d58925086a1db42e587650e921da417b8711097e13e43558d990c0619d43248645027a36d411c829119ba0cf433e82c70de6133c51e81710962159412c81f9065a1a542b48056878708e42828ce504fe09e424e84ad0bca0d6a058ca4d097200364bb80b1001a29f4526840d05320f944f280e70ed20bdc4aa84bf02da1e6c1ec80d107862a621f2c0e70ed21c4425f8a0916022abc0b6879b1b6a08e4184865f01a20a9c1f282f0881b16245378a7d149a02c4229845d081a27fa22ec0e70ed20bdc4aa84bf02da1e6c1ec80d11532290411c8291086609fc2e6833688a7003454043c39246150a0a6c6ab05f902c6516842b1499003653e80e70eda172c3b2876b0e921da4388858914de293422e845313ee36b4446888b156e15843b1814d1ad6003457380b1078610cc6bd4453949a35ac526858914fa117453784d113ca05c414d80e70ed21c4425f879b01a204f46da823905220a9c15b827f04f217d410e802d0742033410780af04be114c2a5814705c60c1c32f82f089a31a4c073876f0f2e1da425f89ff1482284c0dd816d0f3610cc2d8833301a21cc454c871504720a4413f85cd0bea183457e828709a20a8222ec39114590f7e1ef83bd08b90fd61fa8c448b4313ac2768cdc8aef08dc50381bb0aee2b922cecaff186e2d1a2bbc145062608dc50388ed11d635ac5a381b915fe05fc15783710d7615da2c6cae5062615b4555458987a2084c53e458187ea1bfa2bfc29709f5084e1098a4c8aa3114461145118a9a04f2266c29501f600b4266829b1aa513362de842f818a1442109c21314b508ce1bf855f04a1084e2178a6f046e13340bf83110f56154441f857f055e05141b886bb05fe08cc12182450cca14ec013815b04260b6a2bfc23713ed154618887ab02fe1544157814506e21aec03a857785fe090c332802702b626b22a8c5510e8e249418885530d5604e454845538d1219a437e84d30bea29d22a8c3110a260a643d58ae9152218dc3b482f7047216f419182610572031405e888f004e343411385cd0825105620a802c899b08dc26689e50aa222ac4548b010d12154c4928a9904720a4466e8323038a15ac1ab831305d20cf41fe869f0826018c13f456b8d12134c31085188aa723bc55b455182ee28b41898dfd124a1d8c06880db150229d41e385f51a821462266c23713ca1a4c6f086370ed20bdc55b8d0d062605142e68a99099a153e14884fb8d560cf2266c239053216f4209827f05d218a403180bd0075130e29d85bf0db90ba606282e88977109c202442f885e293225ccd7d145910be217842b14590cbe0a6832e885f29bc516842f14b502ee05d8b56885f29342178a3c896f08e4672827f04f20614028449f818603341958724885f25dc24f842f0963070c540847d8d12337409e442f8cc2039c3b482f70cfe1a542e6847d14fe25d409e842f14e911f62e68859053611f409e449f92ee2794206849f02e212fc3cd80d101ce1db42e587650ed21c4453f865f0612375c12d871703f2215c0a6800d19be037453a449f81ce1db42e587650ed21c440b884bf1ad6279447988f10f3603441848dd719a6053400680dd1681125e330867f0d2a25d42e68983085e270a23ec299038636d42de862908260ad406280bd0076019c6aa442f81f61ec2206cd8913c90f9610e827887630a641d840a98d12070c2828283015219021c0c5e3070104ce09a803d02650eee011827a87530d3c1a8840d0059059615a86c681330d3c1a8802d089634ea011c5eb005a026200ac015004605942304393837605b41f286e2843702fc10d41b39aa60eea0bec02d01c1052632f80a4825f17cc333851881a706cc0bc8392812f148410d408583d202140d7405382fa19ea004c9db146a05dc527884b109228940dd8763037218dc52280d114a61da43b5876d12aa1c443a487650b9604f4148800912e63714184825b0c36053412c800d0d1e072c06980dd1236292c38f85f5075229242178a46801306ec189833d1bfa1aa448d8a51087e359452585f50502002420a83bd078e11f4524400d8cbe3714184825b02920964029800d0d821afc383807d80fa025c17840c186260b7a020c4ed09be030422280ef07e601040974495878e30aa243c76d0eca1dac67384bb08e20e54339410f821e121a237c46f0d21082e686816d03761f0c10581d08153127c054448f942e3672002c5fb0009122e2fd8782821331b46138109189512162a9858888ef193c23c43cf8b7e0f3a23ac6850d0e0e8439e447388721d5c1c4445583fa07fc13d4407801e34ba1ffc01119950fd63448a24879f030c1fc43b18d5236a21cec24f0c5a15442a783ea871f07a40bf86d483631c740d84387899208d21b4c30f03690d9e11c813c820b14fc2da407b80a6041403d4345892a125a19bc4bd1392343217cc2f91a190bae24583fe85af12dc2614197898a065a156c17f0fad0a9625c847280af0d2c02b427d89821872017c27d005d0a8627d8638834305dc0d040ab838e02aa128c0c3054108ce33582a4843f13cc49042058d2a0da42034111886a04420f0c227017106761148302831705ec65480e082a3053c4cb412b8d161332094c4f306cd046e26580890361041e2908c40816717d40f0408d8bea03ec2bb81e10d3a) (q (ReplayFast.packedGroup 6 0xb1c12e825f075600342d288d68b13140447e451f82c20b8a280c29703ce03aa1e3c4c70815070621f8439128503ae355834080830f1c22280eb0a0207040df8041004d0e76265839c871b117c0a782a50dbe0e340ca403f82f600fc6504475864e18ec58244738356254a21ec4df093a04b220cc4650992057c1b185f08327057c0c944158c86192c28f800c87d702944a143658dfe06b426e81ec86c7131c1b1427d8b5a0faa0d6c5e908aa1aa42f486ff07c611d426e81ac83ff131c0ff419389e60d9203bc43d00ee1d943a285cb0325064623981910d6a02920c9c19304f90e76187817f02b602240da436182ee359209ac2930e1a04d203fc07f13b906ce6e081b2869f05b425f879a835b126c1ce419f84ea2cdc59e84191685047e1a7835106c1017602e819f062206b430b40658a6a0d44111811e80c303f4032806101f9047e1a7841480b7016c08f426f8bf609ba08fc11f01210db62ab8d3c80f71704255836c80ab01ec02a8d94862f17a418b403d807a16a2193c64b161105060b18141064d0676335819c807f00fc0ef457781720c0225cc4c9097115ae18881e90c0112e625c84788ad3247403b8a5487e30f1c1f843878cca0aec61c42bd899205fc1c384790cca18f417f41db857a0b320c0c181037e076a2b0c2390651154e321864b0dde02320aac155056233022a5c1c31aa914be6da82b704720a541dd85bb07bd148626f841c8a3f13cc37744f58d0e137441a84c902be0c52273c4c71ba512ee2e984ba86d732c41b58c54826b20b409a44d18b9a12b614984ac8847108c307418b83c6062a1a1c6a90685001629f8004881b0d3c206408586260212167c2cf0b2912262648488898317842ee85e7005a14ea0c9c4c1032512be14d84ae899f0a4c3ea43fd85360ff213ec43d04f903e61d480f8848f0bd412343f78d520fda245c563091512e631e8386895b36d411c82b5086209fa209c29508250da60bf836883fb04bc22e853b095a09140da82cb064504b607681fd025904a60b08128816719a4059431588ee14ea0d8c1e302f60c543c684c902be1bbc0d882cb1981125e1df8496836305ec0f18315036110362918535081912c61a78351082911d623a86a0889700b422583a881c708e4071449f8452143a24bc41919e512260ae812886530c8c6d7832888fb2ae461b8aea88bb088c28c445382ae05746a9436386c611fa21bc1e30e09103e232824f0b3d0d86207802c83ff0d8423f41fd83fa07fc13c42db85b60b72218c0e90e1a02e41068300881b008c1a88d7f00590f962ea85d70d850f7e11c820d04bd0f660a78994860705ec17f83030562089c31142db8e9a0b6a1dac1c319b90e8607d84a2865716fc19540e381c6104a1b6c557076905f6077817c81cb19a4072432d865a370401681b2865b02cc07d84ad03bd0c5e35286a3095a0db2166c25f0c3e0982111c5f5005a0e82088c71f0be102c603b84311a9d02360068a5a80df0a4c24f400d801a293411b89e502221624537800d149a02c403782231ad6023457441118b1229bc0068a4d016201bc0888925086a088c0dd84890ed20c5c6b582cd037228f2166c1bb16022d040bb8d8b053208e42f5873b0f45088e188817f0446249405a84350efa051c51682af135a0b0e33282fe8447144c10dc31100f101be058800d149a08dc2c48a6f043624942448769044627dc161806f156e25b4574406f949a0034188858914de086c49280b5046e088c4fb806f05872934111858904360b34548868919ba0a4411c81c506460b0c297825f04c2011404f42cd8162293410d85531249088e10d892504461624537800d062602d4037c6ab0b1201ba111ca4d001a08dc4f280b1149a1624537821b124a10d405a877d028e12243b48317044600340a283130ed60b340bb87a301a20f643a48a6f124a02d419643d9825e0a6c11c82911b6a09fc15b85f50bde00b429d83c3841e0cde050825e865b29bc55486330bea0f7a166ca6f086a02d43be814709121da418b829b0d1222ac57e856b0bea126c25684a9153206d42d084af1bed088e526800d029b21040a6421b844616240068a4d03d20b3434488ef152208e466e8323038a0b0c290852f0e4a086c20042238e8e0032058c0b1001a15dc526411191de0032058c1110162003452682370b3a281a058c111149a00342c48a6f0b1a08dc0f48b45140e24942d8843701622cfc555812f0bea08e414880e304f50446111858914de00341888111124a15b428f86330b31088e111800d0622162453781e90d56249405a806f827201ba111ca4d001a2104572408582b602120d3c1e509c90446188822281970c440d340b1816a0efc18b873e811b30dc55b406f94de147c065863318ad015e05a8110801b28b40588a4d001a162427a8a6f14fa015c046806f139a208c14d81c31b560a64492843509121dac19b87490b9a260c6da8239056a09fc07d8d53065a270a046c99d0b1229bc4e581c31b56249405a84890ec21da44e182f7011a125c4e640578b1229f4058800d00ae2932054c62504c501be35480a880af29bc073876b0e92070c6d58925086a11f402b85f9053204f46da8cdd054e0ad427383c302e2039c3b685cb0eca1da43888d991b8a0c242b2825b04b21924178806f0e110f0e11c829b11560f0c07d8d5315fa) (ReplayFast.packedGroup 6 0x225c5718741001a2a541da8239019e1a2c19185cd0bca0ae46db850f05fa2b74062862880af285406882e506060a642fc809b01ce1db43b2876b04da1da417b84bf0052073c33f813302c210a420285cd0baa1154067886310c2197400183310e661cdc3988767010e1c54348867300ae04120b0cdff0606343454788870b9a033a099c0e70ed6339c3a0800c825b0c0c04d80e70ed6339c3b482f7006600a43ee893b0e82343400685cd019e24b208ac1150d5600a418c8117827204f208ac0ed013600a40e78a151bfe034451982e501ce1db43b2876b04da1da425f800306621ccc51882f71a1a12ec6b385cf0ba2221444486450c921d72076c0291449015e1448056819f0a6450a80f7030e0ed411c841309ba1a2c19182290572143c31182cd009a097a04dc02912dd01ce31b876d0eca1dac13684bd04e2192c46b86730d22038417385630a82164c3c782570b8d00f61a98da6806700cc01e8739006601ca01ec03d006600a404d8ad701da039c3b482f700522acc3308abd1a4e04f42e682930a85026e01986d300e700a455e403d806600a44c6403385ea079c014829706320cea014c13d019e153408a80cf027a01cc08b81f1058200a448a8303030208e46e58db5052a0a6c24e81850366133407d820d0a5e097401e8de70ae615a422b81a9006500a6039811703e20454073876b04da1da4067813d09f21abc5de8181076a08e46e5829b0cfa31a417e8029041a318c0968231037a026c26b412d8e1e1dec1f785470a921a4208bc0cf038604f40398915076603b41498239030a0c6c028827e822b01cc08a86370eda1d943b482f703e2033c09e854d0582266c32f84bd103a206c40b88190d5a26e468682390366372c6348029041a03ec6968c6313621c3c389877b010e346c3394115819e04f42a68073103a2064067813d137219fc32e86370ed20bdc268869481cb02bc19083aa819f01cc52240a98f8a02a2063c2b3058502a6181829f03ce02a40d640b19bda0452043c6490c8a0f92039c0871afa01cc6b58299027a0ed411c872b1b6a19f425e80b1060e0b2c16482c704be09742d583ab001a192c348826d08ce1e944cf8674816336d415a83b50d1619f411c8299053635a4053827f0c6e0bf43b583df05d209b43ca40a78c261b74011407d8e421c0c03e408d840e235a043c07305320c0c05886a90dfe213c2f4819f07c60cf418b86850d0e115404683ad0cb6199c183808704f6029c28783b10c6215ec20b85090eda1d9416b40b180e625cc5298299060618dc3b58ce70e82003406780b10c6e1db43b2891b018e2b0451a40c78c6e1da417b8d0d0cba1db43b287110bf219243228a3502e20c2412d856503f2158c4258a470b0a1d443c08d8f149502c614c83030c6e1dac6738741001a033c18681cf05ca000c19887310e2a1ccc3b387350f0a18dc3b482f71a1a197433f87750dae1db43b2876b04da12fc48d80e50d2219cc08b8005018e02c2072c6370ed20bdc68685cd0c8604f43d5812d02b20584072412d8f560b8c16f820d0562039617e802e81c318dc3b687650ed609b425e84f90c961d7c348867303920ebc00240cf83ce288421e8daa815306cc07680bf041a02a407040b3886a353a039c1330a2229440b5812d027a04cc059830d0a9a10fc286876b19ce1d04046843f0a1a1dac67387410eda172c3b28749109228d412c80cf032e371412d8073148e072c32486450afa1d2c1f08a48816705ac096843f0a1a1db42e587650ed6339c3a4813d0266153414880b31096212451a874104b2033c6e2825b011a01cc52386490c8a15f43a58a49016a0d62059c669030e1eac07282ff05620acc059819d044e00b4311820d04de07743a0808c83bb193c28f416b827a0774099412d8266091c09e812d0a9a246a096c291144236ac3e281e706f61efc24e816b09be0cb43218307002e0884096808c84df14ec2c58d370b4e166c12f42478266091c0eec54d12e504ce0ee836f0266039c3b685cb0d5604f414888c5067a2904183817107821be45288a6b011a1cac1e341ad83ce1eb20cfc2990359027604e819e822f14fc137403d822e00f2187c3ed06d90c0e29c840c80e3036c0384215861e0c0a069c21501a500be258802e871b10342a840c182be03021bdcdab14421efc26f849d02d60c1c30d8d85028e11e4006418f81ce1db42e587450eca1dac6738769097e13e421c85830dca063c1c6436f82660dbc09e8291047236d439586ab067a0c1c16582c9058e097412f83ab001a3614248875486df294c0ee8501026604f414886ab118a0cf418380e70eda172c3b2876905ee19fc51a8dbb12ea13f42b28ac104b2343412d814714960034523864300da17342ff80fb07f60d8c1bd870106de03220eec501026604f414881dd1afa08e46da872b0d560cf448c830705960b2416381711b0a097412f83ab00190bf607d802d1aa50ba610682e3008609720eec501123504ce17e882713a620a4280867f0b122904330858d052226a411c8db5056a04cc28687690ed60bdc3a486950b9a09fc07d8d53138e083417481dd138104ce48281331205163617e89848b1335f44d44133887610a44de8d83138d038608f813301c1091e12388fc85fb1aac4b982fd0b1236343b68765027a08e46da82910e560cf418382cb0592))) (q (ReplayFast.packedGroup 6 0x2b647780c5015a0032070c0291aee259a067c0290c96119c4b140c5861a0e442bf40ad8966142c3b685cb015a34fc01489d8815b00a44b140958f4e0dc413284fa811b1a4c027800d0cfe1aac667876b04da195c09e8db5058e10042d5864b0d210216046850a810729046b9896080d708040fd82da809f020c035804f0b0101ae041800d00d60214667876d0eca1dac3b481bb096621e443e8ac91ae6021a035c083001a02140dd8ccf0ed21dac3b6876500d625243f587e71bc2021e32e82f70966117c27c864b0ebe3434138867f0ce6052c2b1854109ae03842cb878b05a6146c154825480d701ac03cc31300f101ae667876b19ce01ac33f8741135501ae667876b19ce06ec27c8271075e1d041a989a506fe01aa042c029121a00a415189f10c96119c4b483131bf5020e042800d009e020c667876d0eca24d4558865f11ae0c1c6fe4085801a013c0418ac70caa24d41c781e9157e192c2c1858f191d020e6bb898a809f013c03ec00d199e1dac673874112e501ae3a0898080af12144ef4035831e333c3b685cb0ed6339c104876912aa06ec259814f08ce05b466a86e3054a065c01a404f862637f448d40358c8e06540b780950cee00d436482d30d660aac09f40438052276a01fc731066500de1da813c805300a4288806a805300dc01988d3005100de0358693053600a60198a61006e00cc356805700d600a425183a1005a114c06881c3099203fc01985050c6e1da43b5819b0e9200fc567804315963674566839f027a0d4c11c8dd108f5010e232849708062b341de84f30a2e1a2c278403f8052128c1d0802d08a603cc264803302f605142a58489007e010c027403f807e115c63081cb027a315439587a8809f02241b1804f036a059c3ad406b8066291202bc03700661ab402b80290742128c068803314b618dc3b482f71a1a17343b687650ed609b432e84bd0cfe192c02e86910ce6359c20b84290b5615ec3158b2680bb142c3b687650ed609b427c875f0c96072c0e486910ce6043c1d784870915015e01984f9117222dc1938b090cb2089425e865d0c6e000c22f827103921da43b5876d09ae0bdc13687651a1a1a4433980e10b2e158c03985450f160b4c28d80418ef2095201bc029006e1324019817b0082128c1d081ab01a200b44a7863708a61da449b819b028a152c094894d092e252c09e872b009d010601980291176250421b84df03622af201bc0330052015c0198029006e01040d587f10fde249431b80030cba19fc3b4893705ee343403987f3008624fa020caa7128100de019802900820e8445d8036808300cc014805d094606ac0688925129e0104241893712a20514266813c80bb00cc014832712822c24582805d071a0d5452b4037806600a40bd832712822c2458281e301de0d540ec8b0709be13a401b405d88ea2c3202bc473161d010e1ce815502f6085417e86230952020c035404192962494145894c807f1af4367403789de0102019c03700660f740144033805208dc0f2817b006621ec189852700f900ce0148237144a010c01481e502f6077c0688253037e137c01982370626149c006805700ba00fc265865f06260cec1428553010a18dc3af8775028e072c36b810d035d02161f5894680bb14d4162875f028e1b6202bc02903ca0c4c19d8033046e0a4454b40438052017432f8057046e21ec02140578626015a021c1e502f6077c077802d046e010c0c58ac3158e003421380ad0c96051c05287b9157d01760148033046e22740218ab080af07940bd852700fa010e0f2817b03be02140be4037805200dc1838043006618dc3b68765046e07940bd887f10f606dc46b800d036614841294037806e069c0144043806e00a40f2831309c900de0438029006e0c4c019823703ca14141298dc109d20afc02e8043066a320463a8c6705da2ac2021c029010e0c4c01b81e51b8205ec0ef850504a613a402e823700660afc02b80ff01f60b5418282fd0112116c0764037818a00a411b8087062600cc0f28dc1057e094c27784ed09d2137c0bd812503be015c282803701f603dc01682d5004e10740068305019e0c14016831301fe03b422d84590996046c1af83b702d2051c02184a9044a0fe4321813d08d20caa076cc7118ca31fc1768a22819f163c083856f0746046c0218108806f00a412984e903ca05ec0ef831301fe00cc282827700c603ec01b861709961a6422d8c85191231b42ff8a30818b0a4409e408780520794355833e80af00a411b808700ae24d204dc2d90abe01246f4408780521aac18981e5067d01f6100852503f614dc13340578e8600a2019c029006608dc5124033805205ec0f2831103be37043d582fd03ca05ec0ef88d902b60c441e9826a805300cc0148a26806700cc28880ec80670454076802900ae00cc519809b01ce1da417b8711005219fc099807d02e2198434a85cd027a08e42098323043a0a9c18482f080fb0a642fc81c301ce1dd436b876905ee073c0018d0d066217343988715150e0ed411c84dd0d1618fc13f823501a2131c55a8289022500ce02b82990bf2026c073876d0b961d943b482f70e2200cc014893b126619fc33081710d2a0c64184819704b609646e2807d0e1e1c644968d2d051a08e464d40578606026c073876b19ce1da40cd8029142a37fc068812d00ae) (q (ReplayFast.packedGroup 6 0x5401ac06b010a35ac04285f900a201ac001800d0966142c3b4876d12aa1d9403a8035037600ec0bb879b1aca035c259845f09f2197c32580ed04e100ee001800d09660c4c6b4850b0ed6082401a81bb00b21da44aa82990536051402e8a9b116222cc11c8db50ebe0adc0a3814b014e0cdc209827f041a018c068803b0f36075404981750f75017600684b300060c4c6b4850b0ed606ec3b6876504da1da417b8299053619fc06782391b6a0adc053827f01a21e6c24886950c9619cc02e86910af6105c67440cf8966142c3b484f908be19fc26b834b0eda1d943b58867010d00d60068029019e00d44f5823905320c4c6b4829b1b6a0adc053827f01a2003425980030a161db43b2876b04da1da417b867f0cc21a54325867300ba1a4421a843b091500d601489ed005220cc418803480eb0a6c0a2831300e903b633986df0a8203861c58378819f12cc285876d0eca1dac3b48029107220dc500808703921d7a065c12f10821a242818313027233742b682390522015c274827904fe069405bc69f06b5015e097829b00ad0216042806b025e0a6c02888410626003409e8db504720a4415b875f028e03ea050c43f0966142c3b58749014102b64aa81d7092635941e2833302ea05cc2b340a1816a16c46ad84b30a161dac13680b50b62042c2378d86810b014418986ab022d014e106805280d72894039800d008606ec03584e314a609c41a382e50966142c3b687650ed21dac424808680fb143c107820d004614ec017823d07760984113870a80d700a4035800880e700a4004406b801a01441898043027a0a4409c86ab01960ab411382b10d5605fc063819d037612cc285876b19ce01ac27c875f028e21343a9820f066e028411d8273004e34dc217867d075e2922029c2e30f2a097a028c07d00a600a400180ff03d600342598ccf010a01444be8073063215b2039c00d0966000c0298ccf010a01f402887690ed61db43b281bb05ca01cc4cb86890dfa19a42698db280a300342598029000603fc0f58ccf0b8a1db43b28085015a0c1c028800c815b000c01480ff012b07ac2b6813c811735cc4cc40858eda172c3b582090ed225540dd814f02da335439486e280a7033c006401b83d615b2001c0030036245a027c5550599006e00d82a3001a014c667876d0eca1da4001804f0966117c27c808b010a07a432a808d012a05dc32f879b0dbe03445068d6b09662b6c3258d0504e1025655d864b0a290236667876d0eca1dac3b481bb096635cc4398875010d0216667876d0b9602140468d3f1ad6265a046cd77131102162598d730109022e00d800d00a6000c02782e50a26086c04281510ebd0216667876d0eca1dac673876903761d04039c809100a021a00dc00d0ebe0234039800d199e1db43b28003010a0c1c00d8a22810b051c0f481af01160212046c00d0ebe0034001814f12dd01ce3a38072810b07a432a864b0b1e21c2039c00d0ebe01cc001804f0caa04ac006814f02a20f64138835312fa072c37e86891016201c3bb85f519ba16844c884df0ec20f3c4c74073801a333c3b687650d261aac32b83070f1100fe05b803f0da1014e00180158052275a001c015009e35ac006804f002a000c0298073199e1dac67380851256333c3b687650ed61da40dd84b31ae61f843f18086810b12cc189806b028a01d61b8817f018e26b403a815b0d7635ba039c00d009e005400180530052244c039890b00521f443e7803480e70c4c259817f018e142c3b58ce70ee626b2029c095011a35ac667876b19ce02b4667876d0b9612cc6b98d3f120d000e00a804f1ad623bc0068003199e1dac673874112f5000e0068003199e1db43b2876b0ed206ec2598d730856339c3a0880d101e021a001c2a3001a12cc00186a904920a0c183865b0109000e00684b3005223bc285876b19ce000c3a0896a8007003425988ef0a161dac673876905ee00a432e842b01c219fc00182711a1a1d041a387ff00e500d6001867f0cba12cc285807305f1005600a804f001a00d4076814500a624ac34480ef125205dc667876908be12cc27c865f0dbe0dcc08240658a460192082cccf0eda1d9425986970fb209c425a867306a6247c09e857b099612bc1db40ef809e003400a8035125604bc25980ed0626333c3b58ce700d603bc3af8147125e015e1488db50472015a07dc337041e088c071405781c60adc1e1822280a700340278015006a03bc0768145062600a448887d31226242c344865f0c960294487826919ce1764238814706a604bc02983fd0112015c37d40ef829a03b604a8ccf0ed61db467385cb015a34fc47e40ad8e8223fa04ac029010707ac2e24035802a013c00684b300521a4c01a89110106171404a81ea806b013c00a800d09661a4c0568ccf0ed600d404a8d730ed206ec3f1876d0eca1f8404340958626025201ac4b31ae600a40f5865d0b8a1f843f1803511fd02b60148908811b00a40f588fb029e039c3b685c50b96065c485401591de013c062800d015a333c3b68765002a0c1c6e1805192e2006e32f88d6802b013c04680c5001a02b4667876d0b9612cc00d81771a7e1e6c4bd880101a2005432b401b818a0034667876b19ce1d044b84015827a0054256831b1b6a1a7c02882b708ba006c10780a10801031618687a706e2099419e83910d55) (ReplayFast.packedGroup 6 0x1db4017800519aa03441868669005200e40f584a50ada2a8449884d5154500e62e58a5101fe0b943498a1306661cc438a87350b6200e4525828703a6092c52340398b6210cc366816d097e0efc3b080dd01be0f6c1a38849050e0cbc2118677032900be039803b00720c343d586370ed206ec001802905320cec0f5803d089600bc29980a301e20e0426d84eb079a0f2c24c838311c2285c18a402f8c6e1da40cd89550086193c02d8981134e083c20d83bf042e0b740ee80d1056200ba02dc64f08961eac66a80d104fe0a0409e823b044e083c50b82e28087112c3d586370ed2066c4aa805b1302269c20d83bf042e034413f8281047a08ec11482270085016e22587ab19aa034413f82810452089c09e823d0476010e29d82b3143100f617285cd0bd6010c29e803d0c4e048c4d540438bd600b42ef85e5061a0a6419e86130f56008c32680c7056606240c182dd0432286405c837d04c100f617b803d1a1a2c5201ec19b08363514150834906ee19fc34086831182168c199403b800a292201cc30d00521aac031852c80571d240a3847f06a60f5a002ca2500520024015803b000618dc3b687450eca1dac136876905ee010c0dd84bd099213cc377864302be11ec1a9818d07a20b941b4806d007210ec1cd869b091a0c7c33a830b0e5a1cbc3988767066619fc68680050d2100e601d800302be13241b48193005603fc01c8843062611841fb86370eda1d9425e84f30dde190c6ce864d09122a74588829f0b7a197433980230af618bc1ea805b050100ee015803900e600a407f81eb09ed00e600184f308ca00a401c84c903261bbc0af88430c8619346ce803b007a0022028ca97153a0524551403d8a060c4c230866902060ab41b4805f0af20b841c2403b8d560c4c09c8aa5153a18ec5514039805200240018043005200ac07f81eb09e60c3401c84bf01ce05b43b6879b01a2036c01d8cdf0ada2a8201dc56d153a01dc5514039805200ac07f81eb0ada2602015c4bd00a2142c3b687650ed609b43b482f7000600ac4218039007600fc49e8935099213cc0c9841502be367423d894306a600f201fcd73033e252201ec7e9097a0da41fb806d12920f9c32e867f1a1a251433986910b9a110c14c8cee807712f42858769000601c401e803b007d00f60f48003099213cc188877f02ae026c1288a88807312f4028850b0eda00ac0018039128e24d426484f3082a057c6ce847b1286070401e403980060634236807100d6017425e850b0eda1d143b582090ed20f445638879007621f45588abf1592197c0bb80390e3e2b0a02ec00300d607a4264846500ba163c3558a29192101c60f48003091213240c9831302be034c681829d04050146001802b108600a44868071140a01444f840718052000c41d82ef14061324283858308721db43b287450e9e057c4f8405188a20c4c0af846100a101ae1fd863505dd00ae0158072807f067c564402b944a00fc015802900860c3403581eb09c901ae31b876912aa335406882a3109e294c22886370ed20bdc68685cd050208a409e80c30b7a0dfc09881530c5d00fe014802b097a000c40a8969120200fc0cf8074807f00fc4c540598d520fd201fc2a308a200a44b481bb1026205431b876d0e8a1dac3b482f7097a000c42789ab0cfe343437585cd134e0bac01f89a3084226042de837f0f4218ba01fcd9d0102056424780bb0792087a015ca2500e6010c4b9802900d600ac0f588d9052224c2015c30d02da18dc3b685cb097a000c0158059148d00ae50982e50c6e1da44aa8cd502da1db42e587450ed6082434984bd07a201c406a8195005600fa038c00309e602145284039884e1d8c25e8583014a0dd437485750c920e642318039006201c406a4059898e36741ae83fb089e051c02c4087833a1d4a042c4390b060e2425e819080d7246c01486ab00d6018c0044075811626aa035c6370ed20bdc5638ac90cba19fc34a8d250b9a10445614063861a195a02ec50302fe0ab4334811080b30654168806d0f6501460f484890992064c189815f0a4e034c0bc81351a0500ee4b68ab0806b04ac0bf8311033a0caa00ac5eb088e33b404480f8800701740358d6b001a12cc001850b0eda1d943b489550bf200d4028845f09f200540dd86550076192c138808d036e2aec33981770a821e6c6b286df01ae038201dc003001a12cc285876b041206ec02c82991ad61da407f82e5062205fc3d5812b0076067411c8dd104e20d4c03a834711322254287862904be01140428ae30bd6335c0318542810b10a4056407584e20d4c325875f04720b94259850b0eda1d943b5826d0ed20bdc22f802909f219fc26b834b010e34341d781cb0d2207d40fb88830b9a16ac64c8c5119ae02f437a854280c703d4064403b8966142c3b687650ed600ec3b4405d800601ac01a801500ba1a240318a930472337419181c506ae146426985f515c1018e344800d0966000c28581bb0eda1d94050807500c617d428c865b0cc6158454684b509fe2a2a031c4b30a1601d4344876912aa021411c83290cc6018a042ca8706c22a3a03ac6890dfa19a42fa806389a628aa02ec00d096600d4285801503761db43b280510d56017404681b7152a235c183813880bb0034259850b0eda1d943b5876905ca0c4409c803b90c2218c0438a94802b)))) (q (q (ReplayFast.packedGroup 6 0x293a023c00f000900fe078802d0861004e2d28754801f0c1c0078013046e070c026823905220ed46d58dd1064619f401f8a151afa37fc25380d115d6173449c899315be131432e828f040a190c6d084e715b100fe009804d001e08e41918237060e0c64023800d007e27446c88b02809f172c6d2840b098e29a201fc29104720c1c01f404d8052004e00782390522004c1918307009a013c028803f808e0b1c006825f0b56197433f803e80a30c8c18c84a705e6173413c80d113f2082c4c9404f860e282c4e8816d15d61bc40238b46809b003c11c801306460a9c183831306222bac4fc81a11571004e00780030026011c11c832305220c6425382f30b9a09e4068804d05f218da026c9fd069e265a009c04704720c8c6e882910622004c25c825f034617f41a085290d56184c071403f8c96102446b401f88fa27e200cca8513ce30dc51f401180420042009c4c900260132008c0190022007c01f400f8d120ed411c83230522003c0068307009e0c4c163825d015e000c4bc839313cd013e0078035800628ba007c689076a0a6c3448035061a0c44289800b0dfa0cd42d082390bea33746e88323005a071c0e282f3057609e43bb803d01fa003c20385590ae237346fa80c8807b03a438680b904220c0201ac689007a0c4c6b582390522012c01a8dd1023a013409d825d061e097a01ecd6b0079011e148805e807b00f40f58047063100f601e8318806b08e466e8323038a059a00ac035000a000c00d8015067607a402540138abe0b642ad847b00262cec3ad404d8992157c09d847f0eb6057404b8c4c8097132422682391ba20c8c02481370c7a2cec26c82cd08f6071412e83ed081d01266e884c9027611e42af804b0c7e0974028825e806b0014001801b002a0a44017c29b089a08e46e883230576076c11c856b099204ec23c834d0abe012c12e825f006a027c207401b800a006c14f8015000600a414d833b03d601242d082390a660c8c016802f059a18f428e850e805f08e41918dd1053600ec31f8407028600ba024c029000a006c14f833b03d6005402680490c32147416c805a80930ffc014829f067607ac00180490b4208e4299830108020c8c01680bf0b6e16ec11640498abe01240b181410572137413e404d8052001400d829f067607ac00a8003009a013c30c851d00b70a6c11c840106460aec287404f805207ac01dc2391ba200ea026c01b000a005402682390ab90136014829f067607ac11980030e560e9200dc029003600142a7801500060a6c344823919ba00ac6e88323038a013459d803b080e05040248576807712042af803a809b08e4191829b005604bc14e82bb0ea6013c3448cdd038a08e41918dd1053600ac6e9849d084a089c017ccf1017201341804015827a00bc00a8003000a010614f831302be11842648d69047236d439588ef056e1bbc23d80a701b20b3c13f85bd1bce0972017c13d002a001400180258626057c23084c908ca36d409c872b11de0a4415b86ef03da11dc35580d9059e07f409780ab065636e40174015800a0054012805d0082016c012800500060a7c02fc2391b6a1cac16582c9058e11e4240825f04ba131c18740419ad6010202ec13d00b60094002800300520d3c068829b053e08e46da803d04fe0adc0f580a709c1016e09e8025000a00a4021c29f053635a42b685a1047236d40f58533056e00b405384ac804b000c0028025005207ac021813d008f168411c8db50e560a4416582c9058e1204075847904ba097c0238689068a01461f6809e808700a40128094808325fc61b8986807f0a6c11f402580060014012813d007b36d439582cb05920b1c01dc48108f20c042008557098e0e5a01cc1770ec500be12e826304821702012c015000a000c14b829b0cae009419d402b805a03c403240258d5604f409780e31b6a0adc11c872b025e17d42f78223005a130c066864f041e11ac0578127024210040a3877d00f609d200ac005002a00a40418003061a0abc17d837105360abc35d8243048a08a404c8a18802b0314002c02913b62894001802f0072001414c8364800b00e42fc8015000600bc26481bb000a12f431b80250ed21dac3b6895503360bdc104876500f200ec21a80b5083e2754015868d0d1e16bc2d9803d0372294a01ecaef113e226c32e8d0d0ce6158c2ed87930e4201042e3403b927a1fb401f4039802a00bc002803b0c6e1dac01c8209000613240dd891b086a02d44ea802b0b622942015c26d0e92356c3cf802a80730c4c001815f099207a437b80d319ee1dc43218203053a0142012caed03722c4a00ac003005e00f40028039000630bc0f4815f09920da40bf831308c204f4021801d004a005c01680150121010e0bf8313018e067414c8c2f03d2057c23080430a1e193c011853b047a097c130827f041a1e1a021c31302fe06740af8461018e0a7c06082e3056201f201ecc2f03d20c4c156817f018e057c23084c90a06119403484f51a6e0da4334805f106a021c2fa864f03fe10640484039807200bc001815f09920da40368c2f03d20c4c35586370eea1b5c09c833d12620a140594039805e000c0af817f0626118400288bd153e04e40ce80c70d561d4c156864f041e2562017c073005e00a4186803904921c9c3de403992e618dc3b7879700761dac3a4876912aa) (q (ReplayFast.packedGroup 5 0x1c8c1f984430b8500160168c6f192a1fcc46888cf087e18146468c9108821822001c02d088617ac1d44001827a0004527800900210006001800b0002003c0028343008d001600280118006003c00080190085000e00180090022008c56240118022007a001c00f001600140118dfd0052000c00d801512ca004c6e28dbb0c86051c01d4023801e1eac000800b053a012419d85a11b6a14cc15c82bb005a00940118613007a1c940f0831a804b36d415d8413093e133a008c05d0001002600581e700a10006005800f0f7e012c00880010722293c1c88004800f11240f9400180120004008800713ce002c14d802b0376003c005829d053601246da812f095a0adc34f822300de083c0668401015e12841718147039a1b9c2e58197147d001e008800b001e0a7419d81e9104a273c3448165053636d40978431095a0c6c15b80070b9a17d42f7822300de271410780cd137e0c94200812700f626ea000c011004a009c417802700160a7400286370eda1a240b2800308ca0a6c0248001005e131c0978431095a02dc18d402f8eca164412d89d8804f0014005829d0536012400184bd000206ec1a780d11b6a04bc395802b095a0c6c15b822f0d3e17d4111806700de08ac13a820f019a193c0728400804b003c005829d067607a402d4019801607a40284015801e0052009c013001e0c2400ac01b13dd004e007801b12c90046517800b053a003c00a89d6801b11041f8400b801a002c0088033004e293a008c00d001601440f5804d001e05fc0ce87ab053e194c11c8db5145e374415d82b900060af40f6850f099200ba005c00f0a9e0104007854f001a01440f5804d1082002c01a400d80a200340128a3e801b0144008805d053e003c00c804500662174493885b150a28bc184867f002600345278db50e5608e425b82b5009e03cc07b82fd0f6a285c029401980a2004402e8018804b00a401240118022012c0c6805103d60106019854d149d0046028804500a207ac008804113cd01160f2803312f100460e780510022006600c8025808207aa008c1cf001201440f58291008a04bc07180250d3e17d400880348093003c19e4045801e04e2017c09b04bd002e02c884100160ce401740418522001400182391b6a00946e88041009204dc25c40118d12337427480110a06003c022402585220092022c057019606940304027942a03dc0798303001e061c0ce87ab070e36d415c82390522143c0138629008a097a025c00f0a9d0096012804a80bb003c2dc4059853e213c02c405b8052003c00d896280a3003c2b640118d120042023c1e7053a02a4075400f801e011c527404d800a) (ReplayFast.packedGroup 4 0x26004807b01390056071813c8007000c09e4013807e04f2002c0050279003e200813c801b0c0409e400b852a04f2004c5bf0279001e107813c8007000c256400580de000e00180011175000e00088cf000600b429a85390a460014260871b09620344004883d0072228a002c001005a1ab400583a10002001c3f980170042001406481ef189e02d4464400b8002001c0018005005a0d440f883a7049900261818002800f0264001c005000214c429585230b8200240018587118e232446885830b621ac465f40038006001c016400980021ac43f980170042001406485230a6217044648d2b11a10016001884300022074279802d069a005c1a8801d119e0014006800907e616f422284410d621fcc0f8808f189e30a4080800a801b001400088cf0006210c40e83e9023e0344005c029069e20f2002c001000613cc421802d069a335c00684950e461ac40f880af000a0a140054009800600b41a683510a62148c2798008800700b41a880010026000c46588c90c960d5446383a70002232c3258003119214d429186510a62170435885c911a1000e00183d10026000429a85230ca21ac44658029002a325c3af81ef001e26ba00ac0130c96084a009c001119d0046149813c801f049c08c811e80171fcc40e88d1119e231c0588cc88013))) (q (ReplayFast.packedGroup 2 0x29745308a451bc210b40008a3680070a6c3448165025e0c740cc82a7056e000c1118007003200440028013001a003c0578121024e17bc2f4807b09560d9c2fa80010772126c34f824f001232941b58cb718be30d464e83950062015200cc0010d1200dc0f740038d1200dc000829b000607ba00bc02914b9) (q (ReplayFast.packedGroup 1 0xc52f800b0bd20052001c001002e2974002895b146e289c4ee86370ed225540dd817703a217e43588ddb14b2036c48e800300fd0016000801713ba) (ReplayFast.packedGroup 0 0x1148a0004002812f12b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21819 : (runProg 6 (evenMask 217) (s21819,get4 s21819 0) p21819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 54] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h22 h30 h60 h62 h64 h78 h84 h87 h95 h112 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u62 (R u30 (R u14 Z1529 14) 30) 62)
  have u32 := (R u62 (R u30 (R u14 Z1535 14) 30) 62)
  have u26 := (R u62 (R u30 (R u14 Z1538 14) 30) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21819 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4060 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5257,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2017,Z6488,Z2017,Z2017⟩,Z2850⟩,⟨⟨Z174,(R (R Z4432 u26 26) u32 32),Z174,Z174⟩,⟨(R (R u87 Z1199 87) u95 95),(R (R Z5407 u20 20) u84 84),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨Z2206,(R (R (R Z7376 u16 16) u64 64) u95 95),Z2206,Z2206⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨Z354,(R Z4740 u29 29),Z354,Z354⟩,⟨Z1410,Z5697,Z1410,Z1410⟩,(R u109 (R u107 Z2419 107) 109),Z3500⟩,⟨⟨(R u107 Z551 107),(R (R Z4955 u22 22) u29 29),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u107 Z1827 107),Z6096,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u60 Z2639 60),Z3793⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4092,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z958 u20 20) u23 23),(R (R (R Z5326 u20 20) u22 22) u84 84),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z2054,Z6725,Z2054,Z2054⟩,Z2878⟩,⟨⟨(R u65 Z226 65),(R Z4474 u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1243,(R (R Z5457 u22 22) u29 29),Z1243,Z1243⟩,⟨(R u107 Z2234 107),Z7647,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3260 u95 95)⟩,⟨⟨Z390,(R (R Z4791 u20 20) u84 84),Z390,Z390⟩,⟨Z1510,(R Z5762 u32 32),Z1510,Z1510⟩,(R u113 Z2508 113),Z3557⟩,⟨⟨Z602,(R (R Z5002 u29 29) u32 32),Z602,Z602⟩,⟨Z1866,Z6216,Z1866,Z1866⟩,(R u113 Z2714 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4254 u20 20) u22 22) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R (R Z5359 u20 20) u84 84),Z1077,Z1077⟩,⟨Z2076,Z6870,Z2076,Z2076⟩,Z2942⟩,⟨⟨Z286,(R Z4549 u29 29),Z286,Z286⟩,⟨Z1302,(R (R Z5600 u26 26) u29 29),Z1302,Z1302⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7851 u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3325⟩,⟨⟨(R u65 Z437 65),(R (R Z4849 u29 29) u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1675 u94 94) u95 95),Z5842,(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,(R u49 Z2525 49),Z3639⟩,⟨⟨(R u109 Z659 109),Z5032,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u45 Z1898 45),Z6304,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R Z2781 u126 126),Z3884⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4317 u22 22) u26 26),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1145 u94 94),(R (R (R Z5381 u20 20) u32 32) u84 84),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7282 u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u43 Z3018 43)⟩,⟨⟨Z328,Z4624,Z328,Z328⟩,⟨(R Z1358 u94 94),(R Z5634 u26 26),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u109 Z2319 109),Z3437⟩,⟨⟨Z505,Z4900,Z505,Z505⟩,⟨Z1771,Z6024,Z1771,Z1771⟩,Z2575,Z3722⟩,⟨⟨(R Z776 u95 95),(R (R Z5200 u20 20) u84 84),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R Z1969 u46 46),Z6404,(R Z1969 u46 46),(R Z1969 u46 46)⟩,Z2818,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4071 u26 26),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z907 u20 20) u26 26),Z5302,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z2032,(R Z6624 u95 95),Z2032,Z2032⟩,Z2859⟩,⟨⟨Z182,(R Z4443 u26 26),Z182,Z182⟩,⟨(R (R (R (R Z1223 u20 20) u22 22) u23 23) u32 32),(R (R (R Z5432 u22 22) u26 26) u29 29),(R (R (R (R Z1223 u20 20) u22 22) u23 23) u32 32),(R (R (R (R Z1223 u20 20) u22 22) u23 23) u32 32)⟩,⟨(R u43 Z2216 43),(R Z7385 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u109 Z3147 109)⟩,⟨⟨Z365,(R (R Z4768 u20 20) u84 84),Z365,Z365⟩,⟨(R u60 Z1423 60),(R (R Z5711 u29 29) u32 32),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R (R Z2457 u16 16) u46 46),Z3506⟩,⟨⟨(R u107 Z558 107),(R Z4979 u26 26),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1838,Z6116,Z1838,Z1838⟩,(R (R Z2676 u84 84) u124 124),Z3800⟩⟩,⟨⟨⟨Z35,Z4108,Z35,Z35⟩,⟨(R u87 Z980 87),(R (R (R Z5343 u20 20) u26 26) u84 84),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2058,(R (R Z6778 u16 16) u64 64),Z2058,Z2058⟩,Z2883⟩,⟨⟨(R u65 Z233 65),Z4490,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z5488 u22 22),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u107 Z2238 107),Z7755,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3299⟩,⟨⟨Z397,(R (R Z4795 u20 20) u84 84),Z397,Z397⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R Z5779 u32 32) u112 112),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,(R u113 Z2512 113),Z3575⟩,⟨⟨Z608,(R Z5008 u29 29),Z608,Z608⟩,⟨Z1877,(R Z6240 u16 16),Z1877,Z1877⟩,Z2731,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4269 u20 20) u29 29) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1122,(R (R (R Z5365 u20 20) u29 29) u84 84),Z1122,Z1122⟩,⟨Z2082,(R Z6922 u16 16),Z2082,Z2082⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨(R Z295 u78 78),(R Z4560 u32 32),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1336,(R (R Z5607 u26 26) u29 29),Z1336,Z1336⟩,(R u107 Z2272 107),Z3351⟩,⟨⟨(R u14 Z460 14),(R Z4858 u29 29),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5882,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2531 49),Z3672⟩,⟨⟨(R u30 (R u14 Z677 14) 30),(R Z5042 u112 112),(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,⟨(R u109 Z1925 109),Z6332,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2785 u126 126),Z3926⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4324 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1178 87),(R (R (R Z5385 u20 20) u84 84) u112 112),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7331 u16 16) u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u87 Z332 87),(R Z4656 u112 112),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1365,(R Z5642 u26 26),Z1365,Z1365⟩,(R u109 Z2324 109),Z3460⟩,⟨⟨(R Z510 u78 78),(R Z4926 u29 29),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1777,Z6044,Z1777,Z1777⟩,(R u49 Z2587 49),Z3758⟩,⟨⟨Z820,(R (R Z5204 u20 20) u84 84),Z820,Z820⟩,⟨Z1985,Z6428,Z1985,Z1985⟩,(R u87 Z2822 87),(R Z4006 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4076,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z928,(R (R (R (R Z5316 u20 20) u22 22) u29 29) u84 84),Z928,Z928⟩,⟨Z2046,Z6664,Z2046,Z2046⟩,Z2867⟩,⟨⟨(R Z190 u84 84),(R (R Z4452 u26 26) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u87 Z1229 87),(R (R Z5437 u22 22) u26 26),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2224 43),(R (R Z7391 u16 16) u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R u62 (R Z3179 u46 46) 62) u64 64)⟩,⟨⟨(R Z377 u16 16),Z4780,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1445,(R Z5724 u29 29),Z1445,Z1445⟩,(R u49 Z2491 49),Z3522⟩,⟨⟨Z579,(R Z4984 u26 26),Z579,Z579⟩,⟨Z1849,Z6148,Z1849,Z1849⟩,(R (R Z2680 u84 84) u124 124),Z3818⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4193 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z5348 u20 20) u26 26) u84 84),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2062,Z6823,Z2062,Z2062⟩,Z2890⟩,⟨⟨(R u14 Z256 14),Z4509,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1283,(R (R Z5587 u26 26) u29 29),Z1283,Z1283⟩,⟨Z2242,(R Z7822 u64 64),Z2242,Z2242⟩,(R (R (R Z3316 u112 112) u124 124) u126 126)⟩,⟨⟨Z402,(R (R Z4802 u22 22) u29 29),Z402,Z402⟩,⟨(R (R (R Z1593 u23 23) u29 29) u32 32),Z5792,(R (R (R Z1593 u23 23) u29 29) u32 32),(R (R (R Z1593 u23 23) u29 29) u32 32)⟩,(R u113 Z2516 113),Z3606⟩,⟨⟨Z613,(R Z5014 u32 32),Z613,Z613⟩,⟨Z1884,(R Z6268 u16 16),Z1884,Z1884⟩,(R u62 Z2748 62),Z3874⟩⟩,⟨⟨⟨Z88,(R (R (R Z4276 u20 20) u32 32) u84 84),Z88,Z88⟩,⟨Z1128,(R (R (R Z5369 u20 20) u29 29) u84 84),Z1128,Z1128⟩,⟨Z2091,Z6969,Z2091,Z2091⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z300,(R Z4576 u32 32),Z300,Z300⟩,⟨Z1343,(R (R Z5611 u26 26) u32 32),Z1343,Z1343⟩,(R u45 Z2309 45),Z3372⟩,⟨⟨(R u14 Z477 14),(R Z4864 u32 32),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5972,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2551 113),Z3686⟩,⟨⟨(R Z746 u16 16),(R Z5050 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1943,(R Z6348 u64 64),Z1943,Z1943⟩,Z2792,Z3983⟩⟩,⟨⟨⟨Z150,(R Z4356 u22 22),Z150,Z150⟩,⟨(R u87 Z1186 87),(R (R (R Z5392 u20 20) u84 84) u112 112),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2176 u46 46),(R Z7347 u16 16),(R Z2176 u46 46),(R Z2176 u46 46)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u87 Z336 87),Z4689,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1384,(R Z5663 u32 32),Z1384,Z1384⟩,(R u109 Z2328 109),Z3467⟩,⟨⟨(R u43 Z522 43),(R (R Z4940 u20 20) u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1782,Z6064,Z1782,Z1782⟩,(R u113 Z2604 113),Z3762⟩,⟨⟨(R (R Z829 u78 78) u112 112),(R (R Z5236 u26 26) u29 29),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z1990,Z6444,Z1990,Z1990⟩,Z2830,(R Z4011 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4082 u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z932 u84 84),(R (R (R Z5320 u20 20) u22 22) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2050,Z6692,Z2050,Z2050⟩,Z2871⟩,⟨⟨(R u1 Z206 1),(R Z4468 u26 26),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1236 87),(R Z5448 u22 22),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2228 107),Z7499,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3235 u64 64)⟩,⟨⟨Z381,(R (R Z4787 u20 20) u84 84),Z381,Z381⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5754 u32 32),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u49 Z2499 49),Z3547⟩,⟨⟨(R Z590 u16 16),(R Z4991 u29 29),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1858,Z6184,Z1858,Z1858⟩,(R u49 Z2694 49),Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4207,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1070 87),(R (R Z5355 u20 20) u84 84),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2066,(R Z6857 u95 95),Z2066,Z2066⟩,Z2916⟩,⟨⟨Z276,(R (R Z4515 u29 29) u32 32),Z276,Z276⟩,⟨Z1292,(R (R Z5593 u26 26) u112 112),Z1292,Z1292⟩,⟨(R u43 Z2246 43),Z7838,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3321⟩,⟨⟨Z406,(R (R Z4833 u26 26) u112 112),Z406,Z406⟩,⟨Z1671,(R Z5818 u112 112),Z1671,Z1671⟩,(R u113 Z2520 113),Z3613⟩,⟨⟨Z617,(R Z5020 u32 32),Z617,Z617⟩,⟨Z1888,(R Z6284 u16 16),Z1888,Z1888⟩,Z2770,Z3880⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4292 u20 20) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1137,(R (R (R Z5375 u20 20) u32 32) u84 84),Z1137,Z1137⟩,⟨(R Z2099 u112 112),(R Z7036 u64 64),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z307,Z4596,Z307,Z307⟩,⟨Z1353,(R (R Z5620 u26 26) u112 112),Z1353,Z1353⟩,(R u109 Z2313 109),Z3403⟩,⟨⟨Z495,Z4872,Z495,Z495⟩,⟨Z1755,Z6008,Z1755,Z1755⟩,(R u113 Z2555 113),Z3715⟩,⟨⟨Z772,(R (R Z5196 u20 20) u84 84),Z772,Z772⟩,⟨Z1962,Z6380,Z1962,Z1962⟩,(R Z2809 u23 23),(R (R Z3988 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4425 u26 26) u29 29),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u87 Z1195 87) u95 95),(R (R Z5399 u20 20) u84 84),(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨Z2202,(R Z7358 u16 16),Z2202,Z2202⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u87 Z345 87),(R Z4708 u112 112),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1395,(R (R Z5667 u32 32) u112 112),Z1395,Z1395⟩,(R u45 (R u43 Z2383 43) 45),Z3493⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4947 u20 20) u84 84) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1807,Z6080,Z1807,Z1807⟩,(R u113 Z2617 113),Z3767⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5242 u26 26) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1994,Z6468,Z1994,Z1994⟩,Z2840,(R Z4032 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4064 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z5259 u29 29),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z2018,Z6508,Z2018,Z2018⟩,Z2852⟩,⟨⟨Z176,(R Z4437 u26 26),Z176,Z176⟩,⟨(R (R u87 Z1200 87) u95 95),(R (R (R Z5408 u20 20) u84 84) u112 112),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨(R u43 Z2212 43),(R Z7377 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨Z356,Z4743,Z356,Z356⟩,⟨(R Z1411 u95 95),(R Z5701 u112 112),(R Z1411 u95 95),(R Z1411 u95 95)⟩,(R u109 (R u107 Z2420 107) 109),Z3501⟩,⟨⟨(R u107 Z554 107),(R Z4960 u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u107 Z1828 107),(R Z6100 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u60 Z2645 60),Z3794⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R (R (R Z5340 u20 20) u26 26) u84 84),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z2055,Z6742,Z2055,Z2055⟩,Z2879⟩,⟨⟨(R u65 Z227 65),(R Z4476 u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1247,(R (R Z5460 u22 22) u29 29),Z1247,Z1247⟩,⟨(R u107 Z2235 107),Z7648,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3261 u95 95)⟩,⟨⟨Z392,(R (R Z4792 u20 20) u84 84),Z392,Z392⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z5768 u32 32),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,(R u113 Z2509 113),Z3559⟩,⟨⟨Z603,(R Z5003 u29 29),Z603,Z603⟩,⟨Z1869,Z6220,Z1869,Z1869⟩,(R u113 Z2718 113),Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4256 u20 20) u22 22) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1082 87),(R (R Z5362 u20 20) u84 84),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2078,Z6871,Z2078,Z2078⟩,Z2946⟩,⟨⟨Z289,(R Z4553 u32 32),Z289,Z289⟩,⟨Z1304,(R (R Z5601 u26 26) u29 29),Z1304,Z1304⟩,(R u43 Z2251 43),Z3328⟩,⟨⟨(R u65 Z440 65),(R Z4850 u29 29),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1676 u95 95),(R Z5843 u112 112),(R Z1676 u95 95),(R Z1676 u95 95)⟩,(R u49 Z2526 49),Z3649⟩,⟨⟨(R u109 Z660 109),Z5036,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u45 Z1899 45),(R Z6320 u95 95),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R Z2782 u126 126),Z3885⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4319 u22 22) u26 26),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1147 u94 94),(R (R Z5382 u20 20) u84 84),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7306 u16 16) u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u87 Z329 87),(R Z4632 u112 112),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1359 u94 94),(R Z5637 u26 26),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u109 Z2320 109),Z3439⟩,⟨⟨(R Z506 u78 78),(R (R Z4921 u20 20) u84 84),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1772,Z6032,Z1772,Z1772⟩,(R u49 Z2576 49),Z3733⟩,⟨⟨Z808,(R (R Z5201 u20 20) u84 84),Z808,Z808⟩,⟨Z1975,Z6412,Z1975,Z1975⟩,Z2819,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4072 u26 26),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z908 u22 22) u26 26),(R Z5306 u112 112),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z2038,Z6640,Z2038,Z2038⟩,(R Z2861 u64 64)⟩,⟨⟨Z185,(R Z4445 u26 26),Z185,Z185⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R Z5434 u22 22) u26 26),(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,⟨(R u43 Z2219 43),(R Z7386 u16 16),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R u109 Z3150 109)⟩,⟨⟨Z372,Z4772,Z372,Z372⟩,⟨(R (R (R Z1434 u20 20) u26 26) u32 32),(R (R (R Z5712 u29 29) u32 32) u112 112),(R (R (R Z1434 u20 20) u26 26) u32 32),(R (R (R Z1434 u20 20) u26 26) u32 32)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3517⟩,⟨⟨Z559,(R (R Z4980 u26 26) u29 29),Z559,Z559⟩,⟨Z1840,Z6120,Z1840,Z1840⟩,(R Z2677 u84 84),Z3810⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4120,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z981 87),(R (R (R Z5345 u20 20) u26 26) u84 84),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z2059,Z6787,Z2059,Z2059⟩,Z2887⟩,⟨⟨(R u65 Z239 65),Z4492,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1276 u26 26) u29 29),(R (R Z5494 u22 22) u112 112),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u107 Z2239 107),Z7759,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R (R Z3311 u112 112) u124 124) u126 126)⟩,⟨⟨Z398,(R (R Z4798 u20 20) u84 84),Z398,Z398⟩,⟨(R Z1517 u94 94),(R (R Z5782 u32 32) u112 112),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u113 Z2513 113),Z3578⟩,⟨⟨Z610,(R Z5011 u29 29),Z610,Z610⟩,⟨Z1879,(R Z6244 u16 16),Z1879,Z1879⟩,Z2734,Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4271 u20 20) u29 29) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,(R (R (R Z5366 u20 20) u29 29) u84 84),Z1124,Z1124⟩,⟨Z2085,(R Z6926 u16 16),Z2085,Z2085⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨(R Z297 u78 78),(R Z4568 u32 32),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1337,(R (R Z5608 u26 26) u32 32),Z1337,Z1337⟩,(R u107 Z2277 107),Z3352⟩,⟨⟨(R u14 Z466 14),(R Z4859 u32 32),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5956,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2532 49),Z3675⟩,⟨⟨(R u30 (R u14 Z688 14) 30),Z5043,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨(R u109 Z1930 109),Z6336,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2786 u126 126),Z3970⟩⟩,⟨⟨⟨Z139,(R Z4336 u22 22),Z139,Z139⟩,⟨(R u87 Z1180 87),(R (R Z5386 u20 20) u84 84),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7333 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3045 107)⟩,⟨⟨Z333,(R Z4674 u112 112),Z333,Z333⟩,⟨Z1366,(R (R Z5646 u26 26) u112 112),Z1366,Z1366⟩,(R u109 Z2325 109),Z3462⟩,⟨⟨Z512,Z4936,Z512,Z512⟩,⟨Z1779,Z6048,Z1779,Z1779⟩,(R u49 Z2588 49),Z3759⟩,⟨⟨(R (R Z825 u78 78) u112 112),(R (R Z5207 u20 20) u84 84),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1986,Z6432,Z1986,Z1986⟩,(R u87 Z2823 87),(R Z4007 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4078 u29 29),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,(R (R (R (R Z5317 u20 20) u22 22) u32 32) u84 84),Z929,Z929⟩,⟨Z2047,Z6676,Z2047,Z2047⟩,Z2868⟩,⟨⟨Z194,(R Z4456 u26 26),Z194,Z194⟩,⟨(R u87 Z1230 87),(R (R Z5439 u22 22) u26 26),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u43 Z2225 43),(R Z7393 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3211⟩,⟨⟨(R Z378 u16 16),Z4783,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1451,(R Z5731 u29 29),Z1451,Z1451⟩,(R u49 Z2492 49),Z3525⟩,⟨⟨(R Z586 u16 16),(R (R Z4986 u26 26) u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1850,Z6152,Z1850,Z1850⟩,(R u49 Z2682 49),Z3821⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4195 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z5351 u20 20) u26 26) u84 84),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2063,(R Z6828 u64 64),Z2063,Z2063⟩,Z2893⟩,⟨⟨(R u14 Z258 14),Z4511,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1284,(R (R Z5588 u26 26) u32 32),Z1284,Z1284⟩,⟨(R u43 Z2243 43),Z7833,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3317⟩,⟨⟨Z403,(R Z4826 u26 26),Z403,Z403⟩,⟨(R (R (R Z1594 u23 23) u29 29) u32 32),(R Z5797 u112 112),(R (R (R Z1594 u23 23) u29 29) u32 32),(R (R (R Z1594 u23 23) u29 29) u32 32)⟩,(R u113 Z2517 113),Z3608⟩,⟨⟨Z614,(R Z5015 u32 32),Z614,Z614⟩,⟨Z1885,(R Z6272 u16 16),Z1885,Z1885⟩,(R u62 Z2751 62),Z3875⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4280 u20 20) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1131,(R (R (R Z5372 u20 20) u29 29) u84 84),Z1131,Z1131⟩,⟨Z2094,(R Z6981 u64 64),Z2094,Z2094⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z302,(R Z4586 u32 32),Z302,Z302⟩,⟨Z1347,(R (R (R Z5612 u26 26) u32 32) u112 112),Z1347,Z1347⟩,(R u45 Z2310 45),Z3375⟩,⟨⟨(R Z483 u26 26),(R Z4867 u32 32),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1731,Z5980,Z1731,Z1731⟩,(R u113 Z2552 113),Z3688⟩,⟨⟨(R Z747 u16 16),Z5053,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1946,Z6352,Z1946,Z1946⟩,Z2795,Z3984⟩⟩,⟨⟨⟨Z152,(R Z4421 u26 26),Z152,Z152⟩,⟨(R u87 Z1187 87),(R (R Z5396 u20 20) u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2177 u46 46),(R Z7351 u16 16),(R Z2177 u46 46),(R Z2177 u46 46)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u87 Z340 87),Z4691,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1388,(R Z5664 u32 32),Z1388,Z1388⟩,(R u109 Z2360 109),Z3488⟩,⟨⟨(R u43 Z525 43),(R (R (R Z4941 u20 20) u29 29) u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1784,(R Z6070 u95 95),Z1784,Z1784⟩,(R u113 Z2605 113),Z3763⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5239 u26 26),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1991,(R Z6448 u64 64),Z1991,Z1991⟩,(R u87 Z2831 87),(R Z4012 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4083 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z933 u84 84),(R (R (R Z5321 u20 20) u22 22) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2051,Z6696,Z2051,Z2051⟩,Z2873⟩,⟨⟨(R u1 Z213 1),(R Z4469 u29 29),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1237 87),(R Z5453 u22 22),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u107 Z2229 107),Z7568,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3236 u64 64)⟩,⟨⟨Z383,(R (R (R Z4788 u20 20) u29 29) u84 84),Z383,Z383⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5755 u32 32),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u49 Z2505 49),Z3550⟩,⟨⟨(R Z591 u16 16),(R Z4992 u32 32),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1859,Z6188,Z1859,Z1859⟩,(R u113 Z2708 113),Z3831⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4210 u29 29),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1071 87),(R (R Z5356 u20 20) u84 84),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2067,Z6863,Z2067,Z2067⟩,(R u113 Z2924 113)⟩,⟨⟨Z277,(R (R Z4516 u29 29) u32 32),Z277,Z277⟩,⟨Z1293,(R Z5597 u26 26),Z1293,Z1293⟩,⟨(R u43 Z2247 43),(R Z7839 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3322⟩,⟨⟨(R u1 Z414 1),(R Z4837 u26 26),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1672 u94 94) u95 95),Z5819,(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,(R u113 Z2521 113),Z3620⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z5024 u112 112),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1889,(R Z6286 u16 16),Z1889,Z1889⟩,Z2773,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4294 u20 20) u84 84) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,(R (R (R Z5376 u20 20) u32 32) u84 84),Z1140,Z1140⟩,⟨(R Z2100 u112 112),(R Z7062 u16 16),(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z2999⟩,⟨⟨Z309,(R Z4604 u112 112),Z309,Z309⟩,⟨(R Z1354 u94 94),(R Z5624 u26 26),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u109 Z2315 109),Z3417⟩,⟨⟨Z499,Z4876,Z499,Z499⟩,⟨Z1756,Z6012,Z1756,Z1756⟩,(R u113 Z2556 113),Z3716⟩,⟨⟨(R Z773 u95 95),(R (R (R Z5197 u20 20) u29 29) u84 84),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R Z1964 u46 46),Z6384,(R Z1964 u46 46),(R Z1964 u46 46)⟩,(R Z2810 u23 23),(R Z3992 u22 22)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4426 u26 26) u29 29),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u87 Z1196 87) u95 95),(R (R Z5402 u20 20) u84 84),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z2203,(R Z7359 u16 16),Z2203,Z2203⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u87 Z346 87),Z4734,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1407 u95 95),(R Z5671 u32 32),(R Z1407 u95 95),(R Z1407 u95 95)⟩,(R u45 (R u43 Z2393 43) 45),Z3495⟩,⟨⟨(R u107 Z545 107),(R (R Z4951 u20 20) u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u107 Z1815 107),Z6084,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2628,Z3769⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5243 u26 26),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1995,Z6472,Z1995,Z1995⟩,Z2841,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4069 u26 26),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z5264 u29 29),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z2020,(R Z6616 u95 95),Z2020,Z2020⟩,Z2853⟩,⟨⟨Z178,(R Z4441 u26 26),Z178,Z178⟩,⟨Z1201,(R (R (R Z5411 u20 20) u84 84) u112 112),Z1201,Z1201⟩,⟨(R u43 Z2213 43),(R Z7383 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3143 109)⟩,⟨⟨Z359,Z4747,Z359,Z359⟩,⟨(R Z1412 u95 95),(R (R Z5708 u29 29) u32 32),(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R u109 (R u107 Z2421 107) 109),Z3503⟩,⟨⟨(R u107 Z556 107),(R Z4962 u22 22),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1833,(R Z6108 u16 16),Z1833,Z1833⟩,(R Z2651 u20 20),Z3795⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4104 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z962 u23 23),(R (R (R (R Z5341 u20 20) u26 26) u29 29) u84 84),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z2056,Z6758,Z2056,Z2056⟩,Z2880⟩,⟨⟨(R u65 Z231 65),Z4480,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1253 u84 84),(R (R Z5463 u22 22) u29 29),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u107 Z2236 107),(R Z7677 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3262 u95 95)⟩,⟨⟨Z393,(R (R Z4793 u20 20) u84 84),Z393,Z393⟩,⟨(R (R Z1514 u94 94) u95 95),(R (R Z5769 u32 32) u112 112),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,(R u113 Z2510 113),Z3560⟩,⟨⟨Z604,(R Z5004 u29 29),Z604,Z604⟩,⟨Z1875,Z6224,Z1875,Z1875⟩,(R u113 Z2719 113),Z3859⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4262 u20 20) u26 26) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1083 87),(R (R (R (R Z5363 u20 20) u29 29) u32 32) u84 84),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2079,Z6872,Z2079,Z2079⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨Z292,(R Z4555 u32 32),Z292,Z292⟩,⟨Z1306,(R (R (R Z5603 u26 26) u29 29) u112 112),Z1306,Z1306⟩,(R u60 (R u43 Z2252 43) 60),Z3337⟩,⟨⟨Z455,(R Z4852 u29 29),Z455,Z455⟩,⟨Z1678,(R Z5853 u112 112),Z1678,Z1678⟩,(R u49 Z2528 49),Z3654⟩,⟨⟨(R u109 Z663 109),(R Z5037 u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u45 Z1905 45),Z6324,(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2783,Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4320 u22 22) u26 26),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1175 87),(R (R Z5383 u20 20) u84 84),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7314 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3041 107)⟩,⟨⟨Z330,Z4636,Z330,Z330⟩,⟨Z1360,(R (R Z5638 u26 26) u112 112),Z1360,Z1360⟩,(R u109 Z2321 109),Z3452⟩,⟨⟨(R Z507 u78 78),(R Z4924 u26 26),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1774,Z6036,Z1774,Z1774⟩,(R u49 Z2578 49),Z3735⟩,⟨⟨Z809,(R (R Z5202 u20 20) u84 84),Z809,Z809⟩,⟨Z1979,(R Z6420 u95 95),Z1979,Z1979⟩,(R u87 Z2820 87),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4073,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,(R (R (R (R Z5314 u20 20) u22 22) u26 26) u84 84),Z926,Z926⟩,⟨Z2043,Z6648,Z2043,Z2043⟩,(R Z2864 u64 64)⟩,⟨⟨(R Z188 u84 84),(R Z4447 u26 26),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R (R Z1225 u22 22) u23 23) u32 32),(R (R Z5435 u22 22) u26 26),(R (R (R Z1225 u22 22) u23 23) u32 32),(R (R (R Z1225 u22 22) u23 23) u32 32)⟩,⟨(R u43 Z2222 43),(R (R Z7387 u16 16) u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u62 (R u30 Z3167 30) 62)⟩,⟨⟨(R Z374 u16 16),(R Z4773 u29 29),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1440,(R (R Z5713 u29 29) u32 32),Z1440,Z1440⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3519⟩,⟨⟨Z565,(R (R Z4981 u26 26) u32 32),Z565,Z565⟩,⟨Z1841,Z6124,Z1841,Z1841⟩,(R (R Z2678 u84 84) u124 124),Z3811⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4189 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,(R (R (R Z5346 u20 20) u26 26) u84 84),Z982,Z982⟩,⟨Z2060,Z6800,Z2060,Z2060⟩,Z2888⟩,⟨⟨Z244,(R Z4496 u112 112),Z244,Z244⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z5495 u22 22),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2240 107),(R Z7768 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R (R Z3313 u112 112) u124 124) u126 126)⟩,⟨⟨Z400,(R (R Z4800 u22 22) u26 26),Z400,Z400⟩,⟨(R Z1518 u95 95),Z5789,(R Z1518 u95 95),(R Z1518 u95 95)⟩,(R u113 Z2514 113),Z3581⟩,⟨⟨Z611,(R Z5012 u32 32),Z611,Z611⟩,⟨Z1880,(R Z6248 u16 16),Z1880,Z1880⟩,(R u62 Z2736 62),Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4272 u20 20) u29 29) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,(R (R (R Z5367 u20 20) u29 29) u84 84),Z1125,Z1125⟩,⟨Z2087,(R Z6928 u16 16),Z2087,Z2087⟩,Z2982⟩,⟨⟨(R Z298 u78 78),(R (R Z4570 u32 32) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1341,(R (R Z5609 u26 26) u32 32),Z1341,Z1341⟩,(R u45 Z2303 45),Z3353⟩,⟨⟨(R u14 Z470 14),(R Z4860 u32 32),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5960,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2549 113),Z3680⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),Z5046,(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,⟨(R u109 Z1931 109),Z6340,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2787,Z3976⟩⟩,⟨⟨⟨Z141,(R Z4340 u22 22),Z141,Z141⟩,⟨(R u87 Z1181 87),(R (R Z5390 u20 20) u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2155,(R Z7337 u16 16),Z2155,Z2155⟩,(R Z3047 u124 124)⟩,⟨⟨(R u87 Z334 87),(R Z4676 u112 112),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1371,(R Z5655 u29 29),Z1371,Z1371⟩,(R u109 Z2326 109),Z3464⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4937 u20 20) u22 22) u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1780,Z6052,Z1780,Z1780⟩,(R u113 Z2602 113),Z3760⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R Z5221 u22 22),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1988,Z6436,Z1988,Z1988⟩,Z2827,(R Z4008 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4080 u29 29),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z930 u84 84),(R (R (R Z5318 u20 20) u22 22) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z2048,Z6680,Z2048,Z2048⟩,Z2869⟩,⟨⟨(R u1 Z195 1),(R Z4465 u26 26),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1231 87),(R (R Z5442 u22 22) u26 26),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u107 Z2226 107),(R (R Z7394 u16 16) u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z379 u16 16),(R (R (R Z4784 u20 20) u22 22) u84 84),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5737 u29 29),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u49 Z2495 49),Z3545⟩,⟨⟨(R Z587 u16 16),(R Z4987 u26 26),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1853,Z6156,Z1853,Z1853⟩,(R u49 Z2688 49),Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4204 u26 26),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R (R Z5352 u20 20) u29 29) u84 84),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2064,Z6833,Z2064,Z2064⟩,(R u49 Z2902 49)⟩,⟨⟨(R u14 Z262 14),Z4512,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1286,(R Z5589 u26 26),Z1286,Z1286⟩,⟨(R u43 Z2244 43),Z7835,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3318⟩,⟨⟨Z404,(R (R Z4827 u26 26) u29 29),Z404,Z404⟩,⟨Z1669,Z5798,Z1669,Z1669⟩,(R u113 Z2518 113),Z3609⟩,⟨⟨Z615,(R (R Z5016 u32 32) u112 112),Z615,Z615⟩,⟨Z1886,(R Z6276 u16 16),Z1886,Z1886⟩,(R Z2757 u22 22),Z3876⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4288 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1133,(R (R (R Z5373 u20 20) u32 32) u84 84),Z1133,Z1133⟩,⟨(R Z2096 u112 112),(R Z7026 u64 64),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z304,(R Z4588 u32 32),Z304,Z304⟩,⟨Z1348,(R (R Z5613 u26 26) u32 32),Z1348,Z1348⟩,(R u45 Z2311 45),Z3395⟩,⟨⟨Z488,Z4868,Z488,Z488⟩,⟨Z1742,(R Z6000 u95 95),Z1742,Z1742⟩,(R u113 Z2553 113),Z3708⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5193 u20 20) u22 22) u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1949,Z6356,Z1949,Z1949⟩,Z2801,(R (R Z3985 u20 20) u84 84)⟩⟩,⟨⟨⟨Z156,(R Z4423 u26 26),Z156,Z156⟩,⟨(R u87 Z1190 87),(R (R Z5397 u20 20) u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2178 u46 46),(R (R Z7352 u16 16) u64 64),(R Z2178 u46 46),(R Z2178 u46 46)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u87 Z342 87),Z4692,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1389,(R Z5665 u32 32),Z1389,Z1389⟩,(R (R (R Z2381 u78 78) u112 112) u126 126),Z3489⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4942 u20 20) u32 32) u84 84),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u43 Z1789 43),(R Z6072 u95 95),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2614 113),Z3764⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5240 u26 26),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1992,(R Z6464 u95 95),Z1992,Z1992⟩,(R u87 Z2833 87),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4084 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,(R (R (R (R Z5322 u20 20) u22 22) u84 84) u112 112),Z936,Z936⟩,⟨Z2052,(R Z6708 u64 64),Z2052,Z2052⟩,Z2874⟩,⟨⟨(R u65 Z221 65),(R Z4470 u29 29),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1241,(R (R Z5455 u22 22) u29 29),Z1241,Z1241⟩,⟨(R u107 Z2230 107),(R Z7622 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3238⟩,⟨⟨Z384,(R (R (R Z4789 u20 20) u32 32) u84 84),Z384,Z384⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5756 u32 32) u112 112),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u113 Z2506 113),Z3553⟩,⟨⟨Z597,Z4996,Z597,Z597⟩,⟨Z1862,(R Z6204 u95 95),Z1862,Z1862⟩,(R u113 Z2712 113),Z3835⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4216 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1072 87),(R (R Z5357 u20 20) u84 84),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2068,Z6867,Z2068,Z2068⟩,(R u113 Z2928 113)⟩,⟨⟨Z283,(R Z4524 u29 29),Z283,Z283⟩,⟨Z1299,(R (R (R Z5598 u26 26) u29 29) u32 32),Z1299,Z1299⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7841 u64 64),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3323⟩,⟨⟨(R u1 Z420 1),(R Z4838 u29 29),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1673 u94 94) u95 95),(R Z5828 u112 112),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,Z2522,Z3632⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z5025,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1890,(R (R Z6289 u16 16) u64 64),Z1890,Z1890⟩,Z2776,Z3882⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4296 u20 20) u84 84) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1142 u94 94),(R (R (R (R Z5377 u20 20) u32 32) u84 84) u112 112),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z2101 u112 112),(R Z7117 u64 64),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z315,Z4608,Z315,Z315⟩,⟨(R Z1355 u94 94),(R Z5631 u26 26),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u109 Z2316 109),Z3433⟩,⟨⟨Z500,Z4879,Z500,Z500⟩,⟨Z1768,Z6016,Z1768,Z1768⟩,(R u113 Z2557 113),Z3718⟩,⟨⟨(R Z774 u95 95),(R (R (R Z5198 u20 20) u32 32) u84 84),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R Z1965 u46 46),Z6388,(R Z1965 u46 46),(R Z1965 u46 46)⟩,Z2815,(R Z3998 u26 26)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4427 u26 26) u29 29),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 Z1197 87),(R (R (R Z5403 u20 20) u84 84) u112 112),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2204,(R (R Z7361 u16 16) u64 64),Z2204,Z2204⟩,Z3105⟩,⟨⟨Z348,(R (R Z4735 u20 20) u84 84),Z348,Z348⟩,⟨(R Z1408 u95 95),Z5687,(R Z1408 u95 95),(R Z1408 u95 95)⟩,(R u45 (R u43 Z2394 43) 45),Z3496⟩,⟨⟨(R u107 Z547 107),(R (R Z4953 u22 22) u26 26),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u107 Z1818 107),Z6088,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u60 Z2633 60),Z3773⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5246 u26 26),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2006,Z6480,Z2006,Z2006⟩,Z2844,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4070 u26 26),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z906 u20 20) u22 22),(R Z5298 u112 112),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z2021,(R Z6620 u95 95),Z2021,Z2021⟩,Z2856⟩,⟨⟨Z180,(R Z4442 u26 26),Z180,Z180⟩,⟨(R (R (R (R Z1222 u20 20) u22 22) u23 23) u32 32),(R (R Z5431 u22 22) u26 26),(R (R (R (R Z1222 u20 20) u22 22) u23 23) u32 32),(R (R (R (R Z1222 u20 20) u22 22) u23 23) u32 32)⟩,⟨(R u43 Z2214 43),(R Z7384 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3145 109)⟩,⟨⟨Z363,Z4750,Z363,Z363⟩,⟨Z1413,(R (R Z5709 u29 29) u32 32),Z1413,Z1413⟩,(R (R Z2456 u46 46) u64 64),Z3505⟩,⟨⟨(R u107 Z557 107),(R Z4965 u22 22),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1837,Z6112,Z1837,Z1837⟩,(R Z2675 u124 124),Z3799⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4106,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z979 87),(R (R (R (R Z5342 u20 20) u26 26) u32 32) u84 84),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2057,(R Z6773 u16 16),Z2057,Z2057⟩,Z2881⟩,⟨⟨(R u65 Z232 65),Z4484,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,(R (R Z5465 u22 22) u32 32),Z1254,Z1254⟩,⟨(R u107 Z2237 107),Z7754,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3263 u95 95)⟩,⟨⟨Z394,(R (R (R Z4794 u20 20) u84 84) u112 112),Z394,Z394⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z5770 u32 32),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,(R u113 Z2511 113),Z3572⟩,⟨⟨Z607,(R Z5005 u29 29),Z607,Z607⟩,⟨Z1876,(R Z6236 u16 16),Z1876,Z1876⟩,(R u113 Z2720 113),Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4268 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1093,(R (R (R Z5364 u20 20) u29 29) u84 84),Z1093,Z1093⟩,⟨Z2081,(R Z6873 u64 64),Z2081,Z2081⟩,(R u60 Z2949 60)⟩,⟨⟨(R Z294 u78 78),(R Z4556 u32 32),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1335,(R (R Z5604 u26 26) u29 29),Z1335,Z1335⟩,(R u107 Z2270 107),Z3339⟩,⟨⟨Z459,(R Z4855 u29 29),Z459,Z459⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5856 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2529 49),Z3671⟩,⟨⟨(R u109 Z664 109),Z5038,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u109 Z1918 109),Z6328,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2784 u126 126),Z3898⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4321 u22 22),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1177 87),(R (R Z5384 u20 20) u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7319 u16 16) u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3042 107)⟩,⟨⟨Z331,Z4648,Z331,Z331⟩,⟨Z1361,(R Z5639 u26 26),Z1361,Z1361⟩,(R u109 Z2323 109),Z3454⟩,⟨⟨(R Z508 u78 78),Z4925,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1775,(R Z6040 u16 16),Z1775,Z1775⟩,(R u49 Z2579 49),Z3756⟩,⟨⟨Z811,(R (R (R Z5203 u20 20) u84 84) u112 112),Z811,Z811⟩,⟨Z1982,Z6424,Z1982,Z1982⟩,Z2821,(R Z4005 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4075,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z927,(R (R (R Z5315 u20 20) u22 22) u84 84),Z927,Z927⟩,⟨Z2044,Z6660,Z2044,Z2044⟩,(R Z2866 u64 64)⟩,⟨⟨Z189,(R Z4448 u26 26),Z189,Z189⟩,⟨(R (R (R Z1227 u20 20) u22 22) u32 32),(R (R Z5436 u22 22) u26 26),(R (R (R Z1227 u20 20) u22 22) u32 32),(R (R (R Z1227 u20 20) u22 22) u32 32)⟩,⟨(R u43 Z2223 43),(R Z7390 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u62 (R u30 Z3176 30) 62)⟩,⟨⟨(R Z375 u16 16),Z4775,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1442,(R (R Z5716 u29 29) u32 32),Z1442,Z1442⟩,(R u49 Z2490 49),Z3521⟩,⟨⟨Z573,(R Z4983 u26 26),Z573,Z573⟩,⟨Z1847,(R Z6140 u95 95),Z1847,Z1847⟩,(R (R Z2679 u84 84) u124 124),Z3813⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4192 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z986 u84 84),(R (R (R (R Z5347 u20 20) u26 26) u84 84) u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2061,Z6812,Z2061,Z2061⟩,Z2889⟩,⟨⟨Z247,Z4500,Z247,Z247⟩,⟨Z1281,(R Z5498 u22 22),Z1281,Z1281⟩,⟨(R u107 Z2241 107),(R (R Z7817 u64 64) u95 95),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R Z3314 u112 112) u126 126)⟩,⟨⟨Z401,(R Z4801 u22 22),Z401,Z401⟩,⟨Z1591,(R Z5791 u112 112),Z1591,Z1591⟩,(R u113 Z2515 113),Z3582⟩,⟨⟨Z612,(R Z5013 u32 32),Z612,Z612⟩,⟨Z1882,(R (R Z6264 u16 16) u95 95),Z1882,Z1882⟩,(R u62 Z2742 62),Z3868⟩⟩,⟨⟨⟨Z87,(R (R (R Z4274 u20 20) u32 32) u84 84),Z87,Z87⟩,⟨Z1127,(R (R (R (R Z5368 u20 20) u29 29) u84 84) u112 112),Z1127,Z1127⟩,⟨Z2088,(R (R Z6931 u16 16) u64 64),Z2088,Z2088⟩,Z2992⟩,⟨⟨(R Z299 u78 78),(R (R Z4572 u32 32) u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1342,(R (R Z5610 u26 26) u32 32),Z1342,Z1342⟩,(R u45 Z2306 45),Z3357⟩,⟨⟨(R u14 Z472 14),(R Z4861 u32 32),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5964,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2550 113),Z3684⟩,⟨⟨Z724,(R Z5047 u112 112),Z724,Z724⟩,⟨Z1939,Z6344,Z1939,Z1939⟩,Z2789,Z3981⟩⟩,⟨⟨⟨Z146,(R (R Z4352 u22 22) u112 112),Z146,Z146⟩,⟨(R u87 Z1184 87),(R (R Z5391 u20 20) u84 84),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2175,(R (R Z7342 u16 16) u64 64),Z2175,Z2175⟩,(R u60 Z3056 60)⟩,⟨⟨Z335,Z4680,Z335,Z335⟩,⟨Z1383,(R Z5662 u29 29),Z1383,Z1383⟩,(R u109 Z2327 109),Z3465⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4939 u20 20) u26 26) u84 84),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1781,Z6056,Z1781,Z1781⟩,(R u113 Z2603 113),Z3761⟩,⟨⟨(R (R Z827 u78 78) u112 112),(R Z5235 u26 26),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1989,Z6440,Z1989,Z1989⟩,(R u87 Z2828 87),(R Z4009 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4081 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z931 u84 84),(R (R (R Z5319 u20 20) u22 22) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z2049,Z6684,Z2049,Z2049⟩,Z2870⟩,⟨⟨(R u1 Z200 1),(R Z4466 u26 26),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1235 87),(R (R Z5443 u22 22) u29 29),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u107 Z2227 107),(R (R Z7397 u16 16) u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z380,(R (R (R Z4786 u20 20) u26 26) u84 84),Z380,Z380⟩,⟨(R Z1462 u124 124),(R Z5753 u32 32),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u49 Z2496 49),Z3546⟩,⟨⟨(R Z588 u16 16),(R Z4990 u26 26),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1856,Z6160,Z1856,Z1856⟩,(R u49 Z2693 49),Z3829⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4205,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R (R Z5353 u20 20) u32 32) u84 84),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2065,Z6842,Z2065,Z2065⟩,(R u49 Z2908 49)⟩,⟨⟨(R Z270 u22 22),(R (R Z4513 u29 29) u32 32),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1287,(R Z5592 u26 26),Z1287,Z1287⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7836 u64 64),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3319⟩,⟨⟨Z405,(R (R Z4828 u26 26) u32 32),Z405,Z405⟩,⟨Z1670,(R Z5807 u112 112),Z1670,Z1670⟩,(R u113 Z2519 113),Z3612⟩,⟨⟨Z616,(R Z5017 u32 32),Z616,Z616⟩,⟨Z1887,(R Z6280 u16 16),Z1887,Z1887⟩,Z2764,Z3878⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4291 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1134,(R (R (R Z5374 u20 20) u32 32) u84 84),Z1134,Z1134⟩,⟨(R Z2097 u112 112),(R Z7033 u64 64),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R Z2996 u124 124)⟩,⟨⟨Z305,Z4592,Z305,Z305⟩,⟨Z1349,(R (R Z5616 u26 26) u32 32),Z1349,Z1349⟩,(R (R u45 Z2312 45) u46 46),Z3399⟩,⟨⟨Z489,Z4869,Z489,Z489⟩,⟨Z1754,Z6006,Z1754,Z1754⟩,(R u113 Z2554 113),Z3713⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5195 u20 20) u26 26) u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1955,(R Z6372 u95 95),Z1955,Z1955⟩,Z2804,(R (R Z3987 u20 20) u84 84)⟩⟩,⟨⟨⟨Z159,(R Z4424 u26 26),Z159,Z159⟩,⟨(R u87 Z1193 87),(R (R (R Z5398 u20 20) u84 84) u112 112),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2201,(R Z7357 u16 16),Z2201,Z2201⟩,(R u60 Z3076 60)⟩,⟨⟨(R u87 Z343 87),(R Z4696 u112 112),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1390,(R Z5666 u32 32),Z1390,Z1390⟩,Z2382,Z3491⟩,⟨⟨(R u43 Z531 43),(R (R Z4946 u20 20) u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u43 Z1801 43),Z6076,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2616 113),Z3765⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5241 u26 26),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1993,Z6466,Z1993,Z1993⟩,Z2834,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4088,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z957 u20 20) u23 23),(R (R (R Z5323 u20 20) u22 22) u84 84),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z2053,(R Z6715 u16 16),Z2053,Z2053⟩,Z2877⟩,⟨⟨(R u65 Z225 65),(R Z4471 u29 29),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1242,(R (R Z5456 u22 22) u29 29),Z1242,Z1242⟩,⟨(R u107 Z2233 107),Z7646,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3242⟩,⟨⟨Z386,(R (R Z4790 u20 20) u84 84),Z386,Z386⟩,⟨Z1509,(R Z5757 u32 32),Z1509,Z1509⟩,(R u113 Z2507 113),Z3555⟩,⟨⟨Z599,Z5001,Z599,Z599⟩,⟨Z1863,Z6208,Z1863,Z1863⟩,(R u113 Z2713 113),Z3837⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4232,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,(R (R (R Z5358 u20 20) u84 84) u112 112),Z1076,Z1076⟩,⟨Z2069,Z6869,Z2069,Z2069⟩,(R u113 Z2937 113)⟩,⟨⟨Z285,(R (R Z4536 u29 29) u112 112),Z285,Z285⟩,⟨Z1301,(R (R Z5599 u26 26) u29 29),Z1301,Z1301⟩,⟨(R u43 Z2249 43),(R Z7845 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3324⟩,⟨⟨Z429,(R Z4839 u32 32),Z429,Z429⟩,⟨(R (R Z1674 u94 94) u95 95),(R Z5838 u112 112),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,(R u49 Z2523 49),Z3637⟩,⟨⟨(R u109 Z657 109),(R Z5031 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u45 Z1892 45),Z6296,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2779,Z3883⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4300 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1143 u94 94),(R (R (R Z5378 u20 20) u32 32) u84 84),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7162 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z318,Z4620,Z318,Z318⟩,⟨(R Z1356 u94 94),(R (R Z5633 u26 26) u112 112),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u109 Z2317 109),Z3434⟩,⟨⟨Z501,Z4885,Z501,Z501⟩,⟨Z1770,Z6020,Z1770,Z1770⟩,(R u113 Z2558 113),Z3719⟩,⟨⟨(R Z775 u95 95),(R (R Z5199 u20 20) u84 84),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R Z1967 u46 46),Z6392,(R Z1967 u46 46),(R Z1967 u46 46)⟩,(R u87 Z2817 87),(R Z4000 u26 26)⟩⟩,⟨⟨⟨Z172,(R (R Z4428 u26 26) u29 29),Z172,Z172⟩,⟨(R (R u87 Z1198 87) u95 95),(R (R Z5404 u20 20) u84 84),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z2205,(R (R Z7371 u16 16) u95 95),Z2205,Z2205⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z353,Z4739,Z353,Z353⟩,⟨(R Z1409 u95 95),(R Z5693 u112 112),(R Z1409 u95 95),(R Z1409 u95 95)⟩,(R u45 (R u43 Z2395 43) 45),Z3498⟩,⟨⟨(R u107 Z548 107),(R Z4954 u22 22),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u107 Z1819 107),Z6092,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u60 Z2636 60),Z3774⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5252,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2008,Z6484,Z2008,Z2008⟩,Z2847,Z4053⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21819 ok21819)
