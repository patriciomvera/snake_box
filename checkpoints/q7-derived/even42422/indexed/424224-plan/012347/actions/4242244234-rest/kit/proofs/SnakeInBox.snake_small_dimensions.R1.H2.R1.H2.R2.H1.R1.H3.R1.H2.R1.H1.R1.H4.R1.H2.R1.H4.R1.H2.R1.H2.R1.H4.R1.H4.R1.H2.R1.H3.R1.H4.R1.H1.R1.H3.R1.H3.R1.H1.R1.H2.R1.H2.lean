import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s34946 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 221565) (lf 3589) (lf 3589)) (node (lf 5372024291182003210) (lf 34145369166) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8247326714725514) (lf 11427307333644) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 17074789935) (lf 8316178505166886) (lf 17074789935) (lf 17074789935))) (node (node (lf 27017941639) (lf 13763241594896) (lf 27017941639) (lf 27017941639)) (node (lf 16016917) (lf 15349987703844) (lf 16016917) (lf 16016917)) (node (lf 32401365649) (lf 17617720998924) (lf 32401365649) (lf 32401365649)) (node (lf 67496633) (lf 9023989657692202) (lf 67496633) (lf 67496633))) (node (node (lf 54862473) (lf 13765120646174) (lf 54862473) (lf 54862473)) (node (lf 8809175004828826) (lf 16246167885892) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 108235) (lf 8596276678510612) (lf 108235) (lf 108235)) (node (lf 206083) (lf 8176268602279996) (lf 206083) (lf 206083))) (node (node (lf 29577262228) (lf 45152300) (lf 29577262228) (lf 29577262228)) (node (lf 11428729413) (lf 6907562634005512) (lf 11428729413) (lf 11428729413)) (node (lf 29150759) (lf 6626916047021092) (lf 29150759) (lf 29150759)) (lf 198981))) (node (node (node (lf 99979) (lf 16518886776856) (lf 99979) (lf 99979)) (node (lf 14645746213) (lf 14525346642952) (lf 14645746213) (lf 14645746213)) (node (lf 8318658068976836) (lf 16239836547084) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 17487022116046) (lf 8177090283216934) (lf 17487022116046) (lf 17487022116046))) (node (node (lf 53288587) (lf 7191375148781584) (lf 53288587) (lf 53288587)) (node (lf 50164403) (lf 15972892725286) (lf 50164403) (lf 50164403)) (node (lf 6128983214411523092) (lf 16799526607884) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33355323) (lf 8598067411450930) (lf 33355323) (lf 33355323))) (node (node (lf 55915157) (lf 8950870523287582) (lf 55915157) (lf 55915157)) (node (lf 50690733) (lf 17624185241710) (lf 50690733) (lf 50690733)) (node (lf 48671) (lf 7330601346556948) (lf 48671) (lf 48671)) (node (lf 203023) (lf 9023579756747836) (lf 203023) (lf 203023))) (node (node (lf 17055249) (lf 62971950) (lf 17055249) (lf 17055249)) (node (lf 101959) (lf 8175024672367624) (lf 101959) (lf 101959)) (node (lf 32407670473) (lf 8597653215539236) (lf 32407670473) (lf 32407670473)) (lf 216399))) (node (node (node (lf 51712645) (lf 13426116558906) (lf 51712645) (lf 51712645)) (node (lf 6319525391) (lf 28369254412) (lf 6319525391) (lf 6319525391)) (node (lf 28105870991) (lf 14316489167884) (lf 28105870991) (lf 28105870991)) (node (lf 12956660217204816) (lf 6627329169190954) (lf 12956660217204816) (lf 12956660217204816))) (node (node (lf 4865508142411944966) (lf 14039194292248) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 17068585) (lf 14524552343602) (lf 17068585) (lf 17068585)) (node (lf 111315) (lf 9018625780370446) (lf 111315) (lf 111315)) (node (lf 6849877879488034876) (lf 8316455798995000) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 6564361) (lf 48788520) (lf 6564361) (lf 6564361)) (node (lf 34276212411) (lf 16785836349448) (lf 34276212411) (lf 34276212411)) (node (lf 124651) (lf 9020275853130772) (lf 124651) (lf 124651)) (node (lf 208165) (lf 9021519246172228) (lf 208165) (lf 208165))) (node (node (lf 23128786052) (lf 26893914176) (lf 23128786052) (lf 23128786052)) (node (lf 5911824443228325896) (lf 8175711867140104) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62772939) (lf 8598477849266212) (lf 62772939) (lf 62772939)) (lf 207203))) (node (node (node (lf 43855495) (lf 55658068) (lf 43855495) (lf 43855495)) (node (lf 63002768) (lf 16385203297294) (lf 63002768) (lf 63002768)) (node (lf 15187877393) (lf 15967641956364) (lf 15187877393) (lf 15187877393)) (node (lf 63296209) (lf 9020278805920810) (lf 63296209) (lf 63296209))) (node (node (lf 14177456430726) (lf 8458288505067544) (lf 14177456430726) (lf 14177456430726)) (node (lf 25685227179) (lf 14527776202812) (lf 25685227179) (lf 25685227179)) (node (lf 56994457) (lf 8386956345506830) (lf 56994457) (lf 56994457)) (node (lf 17557083503806) (lf 9021517635559480) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 14868143220872) (lf 62971944) (lf 14868143220872) (lf 14868143220872)) (node (lf 33849913) (lf 6274106492733448) (lf 33849913) (lf 33849913)) (node (lf 30722597) (lf 8314941286140964) (lf 30722597) (lf 30722597)) (node (lf 214325) (lf 9023585662327912) (lf 214325) (lf 214325))) (node (node (lf 14103629349) (lf 8950876160432200) (lf 14103629349) (lf 14103629349)) (node (lf 29180138121) (lf 8599298724896776) (lf 29180138121) (lf 29180138121)) (node (lf 32408721101) (lf 6485629070234662) (lf 32408721101) (lf 32408721101)) (lf 211313)))) (node (node (node (node (lf 4650039322884967428) (lf 215423) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 16105367230114) (lf 62978160) (lf 16105367230114) (lf 16105367230114)) (node (lf 14651005509) (lf 15962810099724) (lf 14651005509) (lf 14651005509)) (node (lf 6597710796859939886) (lf 6697972254930982) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 10464723799172) (lf 19359879184) (lf 10464723799172) (lf 10464723799172)) (node (lf 30696981) (lf 15972892200996) (lf 30696981) (lf 30696981)) (node (lf 16520780028048) (lf 16793889441804) (lf 16520780028048) (lf 16520780028048)) (node (lf 67490521) (lf 7331017689952306) (lf 67490521) (lf 67490521))) (node (node (lf 39660179) (lf 17475986545694) (lf 39660179) (lf 39660179)) (node (lf 17070651) (lf 15971293122640) (lf 17070651) (lf 17070651)) (node (lf 104091) (lf 8174201649253396) (lf 104091) (lf 104091)) (node (lf 198921) (lf 9020693538703420) (lf 198921) (lf 198921))) (node (node (lf 81439) (lf 17479744648238) (lf 81439) (lf 81439)) (node (lf 28642218693) (lf 8385306272746504) (lf 28642218693) (lf 28642218693)) (node (lf 62770887) (lf 8175028430464036) (lf 62770887) (lf 62770887)) (lf 209221))) (node (node (node (lf 68101) (lf 99880) (lf 68101) (lf 68101)) (node (lf 10562741395015692) (lf 15352396292104) (lf 10562741395015692) (lf 10562741395015692)) (node (lf 16247378252996) (lf 12254360128524) (lf 16247378252996) (lf 16247378252996)) (node (lf 17343766125) (lf 8319477040074790) (lf 17343766125) (lf 17343766125))) (node (node (lf 10346570253) (lf 27418204176) (lf 10346570253) (lf 10346570253)) (node (lf 50164375) (lf 14525087119402) (lf 50164375) (lf 50164375)) (node (lf 32941386389) (lf 8384070127462414) (lf 32941386389) (lf 32941386389)) (node (lf 65922747) (lf 8599304362041394) (lf 65922747) (lf 65922747))) (node (node (lf 77335) (lf 32253730846) (lf 77335) (lf 77335)) (node (lf 8740697631) (lf 10188741416968) (lf 8740697631) (lf 8740697631)) (node (lf 52837) (lf 6627326216400916) (lf 52837) (lf 52837)) (node (lf 213273) (lf 8317006360119358) (lf 213273) (lf 213273))) (node (node (lf 20003) (lf 17486992433198) (lf 20003) (lf 20003)) (node (lf 52792967) (lf 6627324605788168) (lf 52792967) (lf 52792967)) (node (lf 61197001) (lf 7331290688813092) (lf 61197001) (lf 61197001)) (lf 206161))) (node (node (node (lf 13491068014725) (lf 26221279290) (lf 13491068014725) (lf 13491068014725)) (node (lf 14910510607) (lf 28371355660) (lf 14910510607) (lf 14910510607)) (node (lf 32132402831) (lf 16790399767564) (lf 32132402831) (lf 32132402831)) (node (lf 63299309) (lf 8386547786739754) (lf 63299309) (lf 63299309))) (node (node (lf 4866635143709728262) (lf 17475181236248) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 50688665) (lf 16795918985266) (lf 50688665) (lf 50688665)) (node (lf 108231) (lf 9018900658279438) (lf 108231) (lf 108231)) (node (lf 6886012574028586078) (lf 8175855748545592) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 20574972553) (lf 50364456) (lf 20574972553) (lf 20574972553)) (node (lf 50165407) (lf 7328125834763272) (lf 50165407) (lf 50165407)) (node (lf 124579) (lf 9023162071175188) (lf 124579) (lf 124579)) (node (lf 207143) (lf 8601230923323460) (lf 207143) (lf 207143))) (node (node (lf 15691169481860) (lf 8950875086690368) (lf 15691169481860) (lf 15691169481860)) (node (lf 28104298181) (lf 9020136803563528) (lf 28104298181) (lf 28104298181)) (node (lf 8812479994762410) (lf 8599302482993188) (lf 8812479994762410) (lf 8812479994762410)) (lf 207209))) (node (node (node (lf 5507387911) (lf 63014512) (lf 5507387911) (lf 5507387911)) (node (lf 91699) (lf 17620544847892) (lf 91699) (lf 91699)) (node (lf 15187874321) (lf 17616915689484) (lf 15187874321) (lf 15187874321)) (node (lf 65923827) (lf 9020691122784298) (lf 65923827) (lf 65923827))) (node (node (lf 4464141) (lf 39909400) (lf 4464141) (lf 4464141)) (node (lf 25416263323) (lf 16385215355964) (lf 25416263323) (lf 25416263323)) (node (lf 47691) (lf 9021511998414862) (lf 47691) (lf 47691)) (node (lf 17347437121) (lf 8390123078604856) (lf 17347437121) (lf 17347437121))) (node (node (lf 79507) (lf 13217241783340) (lf 79507) (lf 79507)) (node (lf 34544647869) (lf 6907425195051016) (lf 34544647869) (lf 34544647869)) (node (lf 61196997) (lf 6274522567693348) (lf 61196997) (lf 61196997)) (node (lf 212283) (lf 9023998784497774) (lf 212283) (lf 212283))) (node (node (lf 7661177353) (lf 32264740936) (lf 7661177353) (lf 7661177353)) (node (lf 8177095005538440) (lf 9023160460562440) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32408705709) (lf 8174478943081510) (lf 32408705709) (lf 32408705709)) (lf 218023)))) (node (node (node (node (lf 83589) (lf 205185) (lf 83589) (lf 83589)) (node (lf 88621) (lf 14521856968712) (lf 88621) (lf 88621)) (node (lf 5984586550283113540) (lf 11429454825484) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 32409243343) (lf 8316453383075878) (lf 32409243343) (lf 32409243343))) (node (node (lf 13764334260870) (lf 13763241597968) (lf 13764334260870) (lf 13764334260870)) (node (lf 14961173) (lf 16795915315236) (lf 14961173) (lf 14961173)) (node (lf 109267) (lf 16795500060684) (lf 109267) (lf 109267)) (node (lf 34423820504) (lf 9019867562799154) (lf 34423820504) (lf 34423820504))) (node (node (lf 47003283) (lf 7190827272011806) (lf 47003283) (lf 47003283)) (node (lf 16793237037) (lf 17622171189328) (lf 16793237037) (lf 16793237037)) (node (lf 24422989) (lf 8174476527162388) (lf 24422989) (lf 24422989)) (node (lf 208137) (lf 8599305704218684) (lf 208137) (lf 208137))) (node (node (lf 25677344399) (lf 16518473613358) (lf 25677344399) (lf 25677344399)) (node (lf 28641168005) (lf 6907837511914504) (lf 28641168005) (lf 28641168005)) (node (lf 119401) (lf 9019453366887460) (lf 119401) (lf 119401)) (lf 216393))) (node (node (node (lf 5511685) (lf 51206188) (lf 5511685) (lf 5511685)) (node (lf 31855040165) (lf 16383591111688) (lf 31855040165) (lf 31855040165)) (node (lf 6020685853485732934) (lf 15965226028044) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17343766097) (lf 9023576803957798) (lf 17343766097) (lf 17343766097))) (node (node (lf 9434640309819914) (lf 37812240) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 47009431) (lf 15971283161130) (lf 47009431) (lf 47009431)) (node (lf 8600134121530516) (lf 6485213532145678) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 17346914877) (lf 9023440975616050) (lf 17346914877) (lf 17346914877))) (node (node (lf 40185479) (lf 45111336) (lf 40185479) (lf 40185479)) (node (lf 17062723103) (lf 12250333583368) (lf 17062723103) (lf 17062723103)) (node (lf 120549) (lf 8597651068055572) (lf 120549) (lf 120549)) (node (lf 213279) (lf 9023167708319806) (lf 213279) (lf 213279))) (node (node (lf 85667) (lf 26892341306) (lf 85667) (lf 85667)) (node (lf 8106588688450694) (lf 8175436989231112) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 29153899) (lf 8597928093448228) (lf 29153899) (lf 29153899)) (lf 217429))) (node (node (node (lf 10231303) (lf 52512328) (lf 10231303) (lf 10231303)) (node (lf 14914706959) (lf 31197024268) (lf 14914706959) (lf 14914706959)) (node (lf 8389164252630158) (lf 15966836646924) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 67494639) (lf 6909079025907754) (lf 67494639) (lf 67494639))) (node (node (lf 27821153927) (lf 39869464) (lf 27821153927) (lf 27821153927)) (node (lf 95803) (lf 14525090789432) (lf 95803) (lf 95803)) (node (lf 102039) (lf 8386544028643342) (lf 102039) (lf 102039)) (node (lf 34560931567) (lf 9020280684969016) (lf 34560931567) (lf 34560931567))) (node (node (lf 29165431433) (lf 26876088360) (lf 29165431433) (lf 29165431433)) (node (lf 17480567059614) (lf 6484113215203336) (lf 17480567059614) (lf 17480567059614)) (node (lf 28627557) (lf 5992772710976548) (lf 28627557) (lf 28627557)) (node (lf 199979) (lf 8319482677219408) (lf 199979) (lf 199979))) (node (node (lf 10351220965264930) (lf 32262643776) (lf 10351220965264930) (lf 10351220965264930)) (node (lf 31325523593) (lf 9020274242518024) (lf 31325523593) (lf 31325523593)) (node (lf 16806894181) (lf 8600951750447140) (lf 16806894181) (lf 16806894181)) (lf 207213))) (node (node (node (lf 9808654857) (lf 66684542) (lf 9808654857) (lf 9808654857)) (node (lf 49112723) (lf 14522669618212) (lf 49112723) (lf 49112723)) (node (lf 28105874121) (lf 15968178829324) (lf 28105874121) (lf 28105874121)) (node (lf 125557) (lf 9021515756511274) (lf 125557) (lf 125557))) (node (node (lf 21242383) (lf 14177439076382) (lf 21242383) (lf 21242383)) (node (lf 25684698795) (lf 14526166108222) (lf 25684698795) (lf 25684698795)) (node (lf 114397) (lf 5851895635134484) (lf 114397) (lf 114397)) (node (lf 67501761) (lf 6909218880781372) (lf 67501761) (lf 67501761))) (node (node (lf 41760395) (lf 25009615916) (lf 41760395) (lf 41760395)) (node (lf 67470013) (lf 8385168833792008) (lf 67470013) (lf 67470013)) (node (lf 62245541) (lf 6907841270010916) (lf 62245541) (lf 62245541)) (lf 205117)) (node (node (lf 10418427941898248) (lf 28507678796) (lf 10418427941898248) (lf 10418427941898248)) (node (lf 104011) (lf 9023572777425928) (lf 104011) (lf 104011)) (node (lf 8460567284127916) (lf 6486178826052646) (lf 8460567284127916) (lf 8460567284127916)) (lf 199555)))) (node (node (node (node (lf 83591) (lf 13421544225816) (lf 83591) (lf 83591)) (node (lf 8199099917) (lf 14524541333512) (lf 8199099917) (lf 8199099917)) (node (lf 29717011141) (lf 12941289080844) (lf 29717011141) (lf 29717011141)) (node (lf 8953355324476622) (lf 9020278269049894) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 11278859) (lf 8949631693648912) (lf 11278859) (lf 11278859)) (node (lf 30702117) (lf 14522670142502) (lf 30702117) (lf 30702117)) (node (lf 109141) (lf 17623358165004) (lf 109141) (lf 109141)) (node (lf 34420666552) (lf 8597929972496434) (lf 34420666552) (lf 34420666552))) (node (node (lf 22295061) (lf 8950045889560606) (lf 22295061) (lf 22295061)) (node (lf 32799277) (lf 16799283079276) (lf 32799277) (lf 32799277)) (node (lf 113365) (lf 9018901463585812) (lf 113365) (lf 113365)) (node (lf 204045) (lf 9023167439884348) (lf 204045) (lf 204045))) (node (node (lf 15281266961550) (lf 17481623703598) (lf 15281266961550) (lf 15281266961550)) (node (lf 7473132551373956) (lf 8385581150655496) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 6489131342348980264) (lf 7331015810904100) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 216397))) (node (node (node (lf 18098693) (lf 24982090798) (lf 18098693) (lf 18098693)) (node (lf 62225069) (lf 29973563404) (lf 62225069) (lf 62225069)) (node (lf 6020685853350202382) (lf 12254897001484) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 17343763025) (lf 8175029235770410) (lf 17343763025) (lf 17343763025))) (node (node (lf 6316368399) (lf 6555171302161432) (lf 6316368399) (lf 6316368399)) (node (lf 24742808726) (lf 16383600024618) (lf 24742808726) (lf 24742808726)) (node (lf 45591) (lf 8385169639098382) (lf 45591) (lf 45591)) (node (lf 6849983639570143324) (lf 6697974670850104) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 41758343) (lf 23592) (lf 41758343) (lf 41758343)) (node (lf 17062190623) (lf 14311925749768) (lf 17062190623) (lf 17062190623)) (node (lf 120551) (lf 8597925945964564) (lf 120551) (lf 120551)) (node (lf 198949) (lf 9023992342046782) (lf 198949) (lf 198949))) (node (node (lf 11817509) (lf 32261070906) (lf 11817509) (lf 11817509)) (node (lf 11964549641) (lf 9019861925654536) (lf 11964549641) (lf 11964549641)) (node (lf 65919723) (lf 8386959298296868) (lf 65919723) (lf 65919723)) (lf 218459))) (node (node (node (lf 52236935) (lf 16520106008652) (lf 52236935) (lf 52236935)) (node (lf 63265425) (lf 34418262028) (lf 63265425) (lf 63265425)) (node (lf 15187877453) (lf 17616110380044) (lf 15187877453) (lf 15187877453)) (node (lf 63298281) (lf 8386822664648746) (lf 63298281) (lf 63298281))) (node (node (lf 10877042234502) (lf 7472851201331224) (lf 10877042234502) (lf 10877042234502)) (node (lf 8471209515) (lf 16795920558136) (lf 8471209515) (lf 8471209515)) (node (lf 23374361) (lf 8175712672446478) (lf 23374361) (lf 23374361)) (node (lf 17626477223134) (lf 8177092699136056) (lf 17626477223134) (lf 17626477223134))) (node (node (lf 14863981684872) (lf 27412961320) (lf 14863981684872) (lf 14863981684872)) (node (lf 17071673) (lf 8595175556261896) (lf 17071673) (lf 17071673)) (node (lf 30726757) (lf 6696460157996068) (lf 30726757) (lf 30726757)) (node (lf 215341) (lf 9023445002147920) (lf 215341) (lf 215341))) (node (node (lf 60640903) (lf 17480549988416) (lf 60640903) (lf 60640903)) (node (lf 31329718981) (lf 9020686559381512) (lf 31329718981) (lf 31329718981)) (node (lf 16805829165) (lf 9023439096567844) (lf 16805829165) (lf 16805829165)) (lf 204143))) (node (node (node (lf 4758337233298133510) (lf 20438855696) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 14968357) (lf 14524548673572) (lf 14968357) (lf 14968357)) (node (lf 28105872017) (lf 17617452562444) (lf 28105872017) (lf 28105872017)) (node (lf 64342741) (lf 8390121199556650) (lf 64342741) (lf 64342741))) (node (node (lf 21242377) (lf 17475986542622) (lf 21242377) (lf 21242377)) (node (lf 33737762475) (lf 17622166470718) (lf 33737762475) (lf 33737762475)) (node (lf 113307) (lf 6625951826855956) (lf 113307) (lf 113307)) (node (lf 199555) (lf 8386962519522364) (lf 199555) (lf 199555))) (node (node (lf 49624725) (lf 27425544236) (lf 49624725) (lf 49624725)) (node (lf 101059) (lf 6274243931687944) (lf 101059) (lf 101059)) (node (lf 8601235784829092) (lf 8385584908751908) (lf 8601235784829092) (lf 8601235784829092)) (lf 213313)) (node (node (lf 5370334616419582986) (lf 17482160601164) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 53843595) (lf 12938336279564) (lf 53843595) (lf 53843595)) (node (lf 122479) (lf 9019453635322918) (lf 122479) (lf 122479)) (lf 213919))))) (node (node (node (node (node (lf 5637) (lf 210303) (lf 5637) (lf 5637)) (node (lf 25144153739) (lf 32267886676) (lf 25144153739) (lf 25144153739)) (node (lf 105037) (lf 12251944200204) (lf 105037) (lf 105037)) (node (lf 6597710796861000750) (lf 8386547249868838) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 20573393541) (lf 14175560028176) (lf 20573393541) (lf 20573393541)) (node (lf 30702131) (lf 14526159292452) (lf 30702131) (lf 30702131)) (node (lf 32401363601) (lf 14319978842124) (lf 32401363601) (lf 32401363601)) (node (lf 64344793) (lf 6627330242932786) (lf 64344793) (lf 64344793))) (node (node (lf 27955371144) (lf 14039999601694) (lf 27955371144) (lf 27955371144)) (node (lf 8809037429298330) (lf 16383606840388) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 128723) (lf 9018489146722324) (lf 128723) (lf 128723)) (node (lf 209815) (lf 8317006091683900) (lf 209815) (lf 209815))) (node (node (lf 57768090) (lf 34136456236) (lf 57768090) (lf 57768090)) (node (lf 5840188786643076100) (lf 7329775102217224) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62771943) (lf 6697284791723044) (lf 62771943) (lf 62771943)) (lf 200005))) (node (node (node (lf 83603) (lf 13423424854046) (lf 83603) (lf 83603)) (node (lf 14641547789) (lf 15349980363784) (lf 14641547789) (lf 14641547789)) (node (lf 15146256012484) (lf 16377276024844) (lf 15146256012484) (lf 15146256012484)) (node (lf 17486886587598) (lf 8317827772620838) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 44906123) (lf 26881331216) (lf 44906123) (lf 44906123)) (node (lf 48588455) (lf 17620549566502) (lf 48588455) (lf 48588455)) (node (lf 29181184661) (lf 17624163474444) (lf 29181184661) (lf 29181184661)) (node (lf 66975475) (lf 9020279879662642) (lf 66975475) (lf 66975475))) (node (node (lf 28628560517) (lf 27690310686) (lf 28628560517) (lf 28628560517)) (node (lf 25819444396) (lf 17624188387438) (lf 25819444396) (lf 25819444396)) (node (lf 114383) (lf 8315763772384276) (lf 114383) (lf 114383)) (node (lf 204047) (lf 9023992073611324) (lf 204047) (lf 204047))) (node (node (lf 17052177) (lf 63534) (lf 17052177) (lf 17052177)) (node (lf 20746823) (lf 8315762161771528) (lf 20746823) (lf 20746823)) (node (lf 61198025) (lf 9019865683750948) (lf 61198025) (lf 61198025)) (lf 218447))) (node (node (node (lf 43330181) (lf 48842298) (lf 43330181) (lf 43330181)) (node (lf 14910510631) (lf 29979867148) (lf 14910510631) (lf 14910510631)) (node (lf 32132931215) (lf 15965762901004) (lf 32132931215) (lf 32132931215)) (node (lf 12956660216680528) (lf 6908804147998762) (lf 12956660216680528) (lf 12956660216680528))) (node (node (lf 4866634042318787590) (lf 14588952203288) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 17068569) (lf 15349186064434) (lf 17068569) (lf 17068569)) (node (lf 114393) (lf 6485625849009166) (lf 114393) (lf 114393)) (node (lf 6849983638762731580) (lf 8386824543696952) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 14955029) (lf 17479744648232) (lf 14955029) (lf 14955029)) (node (lf 50691743) (lf 17610473216008) (lf 50691743) (lf 50691743)) (node (lf 120515) (lf 8317000722974740) (lf 120515) (lf 120515)) (node (lf 197927) (lf 8319481066606660) (lf 197927) (lf 197927))) (node (node (lf 30646815394) (lf 27430787136) (lf 30646815394) (lf 30646815394)) (node (lf 5912387942937561096) (lf 8316449356544008) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 62772907) (lf 9020690317477924) (lf 62772907) (lf 62772907)) (lf 199017))) (node (node (node (lf 52252295) (lf 55617603) (lf 52252295) (lf 52252295)) (node (lf 32262674576) (lf 17620543275022) (lf 32262674576) (lf 32262674576)) (node (lf 15187876425) (lf 16242520911884) (lf 15187876425) (lf 15187876425)) (node (lf 67494609) (lf 7331841249937450) (lf 67494609) (lf 67494609))) (node (node (lf 14177456166022) (lf 27688737816) (lf 14177456166022) (lf 14177456166022)) (node (lf 25685227163) (lf 15352409923644) (lf 25685227163) (lf 25685227163)) (node (lf 111305) (lf 9020275047824398) (lf 111305) (lf 111305)) (node (lf 131713) (lf 8319479455993912) (lf 131713) (lf 131713))) (node (node (lf 79387) (lf 63528) (lf 79387) (lf 79387)) (node (lf 11267803901884472) (lf 6485212726839304) (lf 11267803901884472) (lf 11267803901884472)) (node (lf 26511909) (lf 8385310030842916) (lf 26511909) (lf 26511909)) (node (lf 217397) (lf 9023997979191400) (lf 217397) (lf 217397))) (node (node (lf 7661178377) (lf 27701320776) (lf 7661178377) (lf 7661178377)) (node (lf 31327621769) (lf 9021511193108488) (lf 31327621769) (lf 31327621769)) (node (lf 32408721069) (lf 6626366559638566) (lf 32408721069) (lf 32408721069)) (lf 213361)))) (node (node (node (node (lf 69253) (lf 217471) (lf 69253) (lf 69253)) (node (lf 16103487915146) (lf 34154282096) (lf 16103487915146) (lf 16103487915146)) (node (lf 10891856397) (lf 16237689055244) (lf 10891856397) (lf 10891856397)) (node (lf 34288819947) (lf 6909078489036838) (lf 34288819947) (lf 34288819947))) (node (node (lf 7047339141565572) (lf 17474107494416) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 16020005) (lf 16246159497252) (lf 16020005) (lf 16020005)) (node (lf 16520780026000) (lf 17618526308364) (lf 16520780026000) (lf 16520780026000)) (node (lf 67490489) (lf 8316180115779634) (lf 67490489) (lf 67490489))) (node (node (lf 40708755) (lf 6768202486936606) (lf 40708755) (lf 40708755)) (node (lf 16794286651) (lf 16246171031632) (lf 16794286651) (lf 16794286651)) (node (lf 128667) (lf 6274520420209684) (lf 128667) (lf 128667)) (node (lf 200969) (lf 8177093236006972) (lf 200969) (lf 200969))) (node (node (lf 16530959) (lf 14044563013678) (lf 16530959) (lf 16530959)) (node (lf 30789702341) (lf 9018624975064072) (lf 30789702341) (lf 30789702341)) (node (lf 62770855) (lf 8315765919867940) (lf 62770855) (lf 62770855)) (lf 211273))) (node (node (node (lf 3412485) (lf 32263430184) (lf 3412485) (lf 3412485)) (node (lf 45438629) (lf 15971274248200) (lf 45438629) (lf 45438629)) (node (lf 16247379040964) (lf 12666678561804) (lf 16247379040964) (lf 16247379040964)) (node (lf 15195757137) (lf 8389845784776742) (lf 15195757137) (lf 15195757137))) (node (node (lf 9432437527680004) (lf 27686640656) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 48582295) (lf 14525355555882) (lf 48582295) (lf 48582295)) (node (lf 32939281045) (lf 5851894829828110) (lf 32939281045) (lf 32939281045)) (node (lf 65918651) (lf 9021516830253106) (lf 65918651) (lf 65918651))) (node (node (lf 8139287) (lf 41482270) (lf 8139287) (lf 8139287)) (node (lf 17062723131) (lf 11288257239048) (lf 17062723131) (lf 17062723131)) (node (lf 54887) (lf 6697694961102868) (lf 54887) (lf 54887)) (node (lf 218393) (lf 8177093504442430) (lf 218393) (lf 218393))) (node (node (lf 22051) (lf 25818595386) (lf 22051) (lf 22051)) (node (lf 60661447) (lf 6697693350490120) (lf 60661447) (lf 60661447)) (node (lf 63296201) (lf 8175715625236516) (lf 63296201) (lf 63296201)) (lf 211285))) (node (node (node (lf 69127) (lf 50415168) (lf 69127) (lf 69127)) (node (lf 8468057615) (lf 28374507532) (lf 8468057615) (lf 8468057615)) (node (lf 8389164252632262) (lf 17615036634124) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34557255401) (lf 8597654020845610) (lf 34557255401) (lf 34557255401))) (node (node (lf 21378702987) (lf 23125317656) (lf 21378702987) (lf 21378702987)) (node (lf 99001) (lf 16797529598002) (lf 99001) (lf 99001)) (node (lf 108183) (lf 8597237945885710) (lf 108183) (lf 108183)) (node (lf 6886012574028577854) (lf 8316593237949496) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 24870465173) (lf 14183076237352) (lf 24870465173) (lf 24870465173)) (node (lf 66944699) (lf 5780425768183816) (lf 66944699) (lf 66944699)) (node (lf 100003) (lf 8601224480872468) (lf 100003) (lf 100003)) (node (lf 208167) (lf 9023443391535172) (lf 208167) (lf 208167))) (node (node (lf 85543) (lf 27699223616) (lf 85543) (lf 85543)) (node (lf 31325523653) (lf 6909211901459464) (lf 31325523653) (lf 31325523653)) (node (lf 121453) (lf 9021514951204900) (lf 121453) (lf 121453)) (lf 209257))) (node (node (node (lf 5509489161) (lf 83580) (lf 5509489161) (lf 5509489161)) (node (lf 15492627) (lf 17622155460628) (lf 15492627) (lf 15492627)) (node (lf 6056784125626454032) (lf 13081949796364) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 64349875) (lf 8177090820087850) (lf 64349875) (lf 64349875))) (node (node (lf 10876100109) (lf 34131213336) (lf 10876100109) (lf 10876100109)) (node (lf 33738290867) (lf 17617452574268) (lf 33738290867) (lf 33738290867)) (node (lf 63069) (lf 9023161265868814) (lf 63069) (lf 63069)) (node (lf 17346912833) (lf 8601229312710712) (lf 17346912833) (lf 17346912833))) (node (node (lf 79499) (lf 14041878649900) (lf 79499) (lf 79499)) (node (lf 50691769) (lf 7329637663262728) (lf 50691769) (lf 50691769)) (node (lf 61196965) (lf 6485628801799204) (lf 61196965) (lf 61196965)) (lf 219451)) (node (node (lf 14107824677) (lf 52492360) (lf 14107824677) (lf 14107824677)) (node (lf 8177644761352328) (lf 8390116636153864) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 31869737645) (lf 8315216432485414) (lf 31869737645) (lf 31869737645)) (lf 219505)))) (node (node (node (node (lf 99973) (lf 13421542128656) (lf 99973) (lf 99973)) (node (lf 8199099941) (lf 15346490689544) (lf 8199099941) (lf 8199099941)) (node (lf 28105348805) (lf 11704333781004) (lf 28105348805) (lf 28105348805)) (node (lf 34288819919) (lf 8386822127777830) (lf 34288819919) (lf 34288819919))) (node (node (lf 13764334260868) (lf 14038120553488) (lf 13764334260868) (lf 13764334260868)) (node (lf 30700069) (lf 16797525927972) (lf 30700069) (lf 30700069)) (node (lf 108227) (lf 17620136927244) (lf 108227) (lf 108227)) (node (lf 34423820472) (lf 6697973865543730) (lf 34423820472) (lf 34423820472))) (node (node (lf 7400970914441363) (lf 25811255326) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 17070637) (lf 16248993536104) (lf 17070637) (lf 17070637)) (node (lf 32815701) (lf 8315214016566292) (lf 32815701) (lf 32815701)) (node (lf 198925) (lf 9021518172430396) (lf 198925) (lf 198925))) (node (node (lf 15277104901262) (lf 17480549957678) (lf 15277104901262) (lf 15277104901262)) (node (lf 30791801541) (lf 7330049980126216) (lf 30791801541) (lf 30791801541)) (node (lf 15194165801) (lf 6627328363884580) (lf 15194165801) (lf 15194165801)) (lf 218441))) (node (node (node (lf 9705989) (lf 16518892019756) (lf 9705989) (lf 9705989)) (node (lf 31859235499) (lf 17620541702152) (lf 31859235499) (lf 31859235499)) (node (lf 6020121941324106766) (lf 16240104983564) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17343765097) (lf 9023989120821286) (lf 17343765097) (lf 17343765097))) (node (node (lf 9434640309031940) (lf 34129116176) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 50155159) (lf 15972893773866) (lf 50155159) (lf 50155159)) (node (lf 8599858840176788) (lf 6625951021549582) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 17346910781) (lf 8601365946358834) (lf 17346910781) (lf 17346910781))) (node (node (lf 78487) (lf 24979725352) (lf 78487) (lf 78487)) (node (lf 8471207455) (lf 12662652016648) (lf 8471207455) (lf 8471207455)) (node (lf 124645) (lf 9019863536267284) (lf 124645) (lf 124645)) (node (lf 217375) (lf 8601230118017086) (lf 217375) (lf 217375))) (node (node (lf 87715) (lf 27429214266) (lf 87715) (lf 87715)) (node (lf 102985) (lf 8316174478635016) (lf 102985) (lf 102985)) (node (lf 28628523) (lf 9020140561659940) (lf 28628523) (lf 28628523)) (lf 218453))) (node (node (node (lf 37556871) (lf 52528712) (lf 37556871) (lf 37556871)) (node (lf 10633247847107598) (lf 31730751500) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 8389164117101710) (lf 16241715602444) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 63299281) (lf 7331291494119466) (lf 63299281) (lf 63299281))) (node (node (lf 27824824975) (lf 25004373016) (lf 27824824975) (lf 27824824975)) (node (lf 8471737907) (lf 15349992946744) (lf 8471737907) (lf 8471737907)) (node (lf 15284770016406) (lf 6697969033705486) (lf 15284770016406) (lf 15284770016406)) (node (lf 34560931519) (lf 8317005554812984) (lf 34560931519) (lf 34560931519))) (node (node (lf 29173822101) (lf 17481623703592) (lf 29173822101) (lf 29173822101)) (node (lf 98881) (lf 7328538151626760) (lf 98881) (lf 98881)) (node (lf 30724709) (lf 6274247689784356) (lf 30724709) (lf 30724709)) (node (lf 203051) (lf 8600957656027216) (lf 203051) (lf 203051))) (node (node (lf 5299825134215644166) (lf 50395200) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 29180138181) (lf 7331836686534664) (lf 29180138181) (lf 29180138181)) (node (lf 16806894157) (lf 9023164218658852) (lf 16806894157) (lf 16806894157)) (lf 209261))) (node (node (node (lf 4757210232804084740) (lf 32263436400) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 63796915) (lf 15347303339044) (lf 63796915) (lf 63796915)) (node (lf 32401366733) (lf 16243057784844) (lf 32401366733) (lf 32401366733)) (node (lf 32828019) (lf 8319477576945706) (lf 32828019) (lf 32828019))) (node (node (lf 4463113) (lf 14589757509662) (lf 4463113) (lf 4463113)) (node (lf 25684694683) (lf 15972899016766) (lf 25684694683) (lf 25684694683)) (node (lf 113363) (lf 5992633124538388) (lf 113363) (lf 113363)) (node (lf 67494593) (lf 7331431348993084) (lf 67494593) (lf 67494593))) (node (node (lf 49102491) (lf 25814925356) (lf 49102491) (lf 49102491)) (node (lf 67470009) (lf 8596275067897864) (lf 67470009) (lf 67470009)) (node (lf 64342725) (lf 7330053738222628) (lf 64342725) (lf 64342725)) (lf 197951)) (node (node (lf 87595) (lf 32265789516) (lf 87595) (lf 87595)) (node (lf 20748875) (lf 9023985094289416) (lf 20748875) (lf 20748875)) (node (lf 16524545464492) (lf 7330603762476070) (lf 16524545464492) (lf 16524545464492)) (lf 201607)))) (node (node (node (node (lf 99975) (lf 13423423281176) (lf 99975) (lf 99975)) (node (lf 14645746219) (lf 15349175054344) (lf 14645746219) (lf 14645746219)) (node (lf 31864494789) (lf 13078728558604) (lf 31864494789) (lf 31864494789)) (node (lf 17487022118118) (lf 8176265649489958) (lf 17487022118118) (lf 17487022118118))) (node (node (lf 11279883) (lf 7050087903559696) (lf 11279883) (lf 11279883)) (node (lf 30702101) (lf 14525086070822) (lf 30702101) (lf 30702101)) (node (lf 15725791765) (lf 16386939738124) (lf 15725791765) (lf 15725791765)) (node (lf 128635) (lf 9020142440708146) (lf 128635) (lf 128635))) (node (node (lf 40184467) (lf 26885001246) (lf 40184467) (lf 40184467)) (node (lf 11126791401141292) (lf 16799286225004) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 113357) (lf 6486176410133524) (lf 113357) (lf 113357)) (node (lf 206093) (lf 8390123615475772) (lf 206093) (lf 206093))) (node (node (lf 7824008685366414) (lf 53516334) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8036082504795268) (lf 9018899852973064) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 12674084653010984) (lf 8175440747327524) (lf 12674084653010984) (lf 12674084653010984)) (lf 210255))) (node (node (node (lf 18106885) (lf 27431573550) (lf 18106885) (lf 18106885)) (node (lf 31859235493) (lf 28363475980) (lf 31859235493) (lf 31859235493)) (node (lf 28105873095) (lf 12667215434764) (lf 28105873095) (lf 28105873095)) (node (lf 6633810031209926736) (lf 8315766725174314) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 10611335695) (lf 21246262296) (lf 10611335695) (lf 10611335695)) (node (lf 25549687958) (lf 16795916888106) (lf 25549687958) (lf 25549687958)) (node (lf 61011) (lf 8596275873204238) (lf 61011) (lf 61011)) (node (lf 6849983639570143292) (lf 6909080904955960) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 81559) (lf 32241638440) (lf 81559) (lf 81559)) (node (lf 11193036841704478) (lf 15961199482888) (lf 11193036841704478) (lf 11193036841704478)) (node (lf 124647) (lf 9020138414176276) (lf 124647) (lf 124647)) (node (lf 199973) (lf 8177094309748804) (lf 199973) (lf 199973))) (node (node (lf 10766853) (lf 48822330) (lf 10766853) (lf 10766853)) (node (lf 14112033289) (lf 6697968228399112) (lf 14112033289) (lf 14112033289)) (node (lf 62248651) (lf 8598065532402724) (lf 62248651) (lf 62248651)) (lf 207763))) (node (node (node (lf 39657095) (lf 27431598156) (lf 39657095) (lf 39657095)) (node (lf 63275665) (lf 15346492262414) (lf 63275665) (lf 63275665)) (node (lf 10892384785) (lf 12943973445644) (lf 10892384785) (lf 10892384785)) (node (lf 67494637) (lf 9020141366966314) (lf 67494637) (lf 67494637))) (node (node (lf 7258857692533894) (lf 26883428376) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 5660817894048293914) (lf 16797531170872) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 23368217) (lf 8316450161850382) (lf 23368217) (lf 23368217)) (node (lf 17626477214910) (lf 8317830188539960) (lf 17626477214910) (lf 17626477214910))) (node (node (lf 14868143221908) (lf 54041640) (lf 14868143221908) (lf 14868143221908)) (node (lf 33849919) (lf 9017388024473608) (lf 33849919) (lf 33849919)) (node (lf 28625477) (lf 6907566392101924) (lf 28625477) (lf 28625477)) (node (lf 216365) (lf 9023582441102416) (lf 216365) (lf 216365))) (node (node (lf 30913938566) (lf 27432884296) (lf 30913938566) (lf 30913938566)) (node (lf 29178038921) (lf 8177086256685064) (lf 29178038921) (lf 29178038921)) (node (lf 6561611630829422636) (lf 8601364067310628) (lf 6561611630829422636) (lf 6561611630829422636)) (lf 205711))) (node (node (node (lf 4758337233298133508) (lf 21244165136) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14968341) (lf 15349182394404) (lf 14968341) (lf 14968341)) (node (lf 32401366673) (lf 14319173532684) (lf 32401366673) (lf 32401366673)) (node (lf 32946899156) (lf 8601227433662506) (lf 32946899156) (lf 32946899156))) (node (node (lf 38084233) (lf 23126890526) (lf 38084233) (lf 38084233)) (node (lf 6697975103968410) (lf 14527778299972) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 114379) (lf 6696320571557908) (lf 114379) (lf 114379)) (node (lf 201607) (lf 8598068753628220) (lf 201607) (lf 201607))) (node (node (lf 58030741) (lf 27693980716) (lf 58030741) (lf 58030741)) (node (lf 102083) (lf 6485350165793800) (lf 102083) (lf 102083)) (node (lf 118375) (lf 8596691142857764) (lf 118375) (lf 118375)) (lf 217409)) (node (node (lf 5372024291182269986) (lf 28508203086) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 61710027) (lf 16236883745804) (lf 61710027) (lf 61710027)) (node (lf 17075330639) (lf 6627328632320038) (lf 17075330639) (lf 17075330639)) (lf 215421))))) (node (node (node (node (node (lf 5639) (lf 211867) (lf 5639) (lf 5639)) (node (lf 31590275755) (lf 55638100) (lf 31590275755) (lf 31590275755)) (node (lf 10891859525) (lf 12664262633484) (lf 10891859525) (lf 10891859525)) (node (lf 6597218146260130862) (lf 8597653483974694) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 27015844485) (lf 37769232) (lf 27015844485) (lf 27015844485)) (node (lf 13388309) (lf 14527769911332) (lf 13388309) (lf 13388309)) (node (lf 16520780028104) (lf 15969252575244) (lf 16520780028104) (lf 16520780028104)) (node (lf 64344761) (lf 6697698987634738) (lf 64344761) (lf 64344761))) (node (node (lf 75283) (lf 14177439079454) (lf 75283) (lf 75283)) (node (lf 8809174868251802) (lf 16795923703876) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 108187) (lf 6485351776406548) (lf 108187) (lf 108187)) (node (lf 220075) (lf 8387374836385852) (lf 220075) (lf 220075))) (node (node (lf 29577262228) (lf 13219120837678) (lf 29577262228) (lf 29577262228)) (node (lf 5840189336398889988) (lf 8174200038640648) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61198023) (lf 6908391025828900) (lf 61198023) (lf 61198023)) (lf 202053))) (node (node (node (lf 99987) (lf 42810398) (lf 99987) (lf 99987)) (node (lf 14645746189) (lf 14526151952392) (lf 14645746189) (lf 14645746189)) (node (lf 16245767640260) (lf 16789594458124) (lf 16245767640260) (lf 16245767640260)) (node (lf 123505) (lf 8599302751428646) (lf 123505) (lf 123505))) (node (node (lf 53302923) (lf 8950593766330384) (lf 53302923) (lf 53302923)) (node (lf 48588439) (lf 14523744937002) (lf 48588439) (lf 48588439)) (node (lf 32940337813) (lf 17624968783884) (lf 32940337813) (lf 32940337813)) (node (lf 66975467) (lf 8317004749506610) (lf 66975467) (lf 66975467))) (node (node (lf 55913093) (lf 8458426749328414) (lf 55913093) (lf 55913093)) (node (lf 97855) (lf 17624990548084) (lf 97855) (lf 97855)) (node (lf 130783) (lf 8597238751192084) (lf 130783) (lf 130783)) (node (lf 206095) (lf 7331843934292030) (lf 206095) (lf 206095))) (node (node (lf 19799807111184) (lf 66649134) (lf 19799807111184) (lf 19799807111184)) (node (lf 54366919) (lf 8597237140579336) (lf 54366919) (lf 54366919)) (node (lf 63296229) (lf 6697971986495524) (lf 63296229) (lf 63296229)) (lf 201041))) (node (node (node (lf 51718789) (lf 51213370) (lf 51718789) (lf 51718789)) (node (lf 8468059663) (lf 28369779724) (lf 8468059663) (lf 8468059663)) (node (lf 32132404935) (lf 16240641856524) (lf 32132404935) (lf 32132404935)) (node (lf 32409246441) (lf 8175441552633898) (lf 32409246441) (lf 32409246441))) (node (node (lf 4866635141830415366) (lf 39866392) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 14963225) (lf 14526162962482) (lf 14963225) (lf 14963225)) (node (lf 111303) (lf 6626363338413070) (lf 111303) (lf 111303)) (node (lf 130687) (lf 8597930777802808) (lf 130687) (lf 130687))) (node (node (lf 14955017) (lf 13769684058152) (lf 14955017) (lf 14955017)) (node (lf 66945727) (lf 6483700898339848) (lf 66945727) (lf 66945727)) (node (lf 120483) (lf 8599300335509524) (lf 120483) (lf 120483)) (node (lf 200999) (lf 9023168513626180) (lf 200999) (lf 200999))) (node (node (lf 15691169481860) (lf 8458293873776704) (lf 15691169481860) (lf 15691169481860)) (node (lf 5912387943877872648) (lf 8386818101245960) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 65918635) (lf 8177090014781476) (lf 65918635) (lf 65918635)) (lf 201065))) (node (node (node (lf 6977933276680327) (lf 55674452) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 63013008) (lf 14522665423892) (lf 63013008) (lf 63013008)) (node (lf 10891858449) (lf 16379960389644) (lf 10891858449) (lf 10891858449)) (node (lf 9023792654438608) (lf 8317003675764778) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 74257) (lf 28494047256) (lf 74257) (lf 74257)) (node (lf 33738816187) (lf 16246165788732) (lf 33738816187) (lf 33738816187)) (node (lf 56988313) (lf 9020687364687886) (lf 56988313) (lf 56988313)) (node (lf 17347443313) (lf 8389848200695864) (lf 17347443313) (lf 17347443313))) (node (node (lf 15482395) (lf 66649128) (lf 15482395) (lf 15482395)) (node (lf 25954187961) (lf 6625950216243208) (lf 25954187961) (lf 25954187961)) (node (lf 62247653) (lf 8596416264948772) (lf 62247653) (lf 62247653)) (node (lf 220469) (lf 9023586199198828) (lf 220469) (lf 220469))) (node (node (lf 14107824679) (lf 28506630216) (lf 14107824679) (lf 14107824679)) (node (lf 8177645701663940) (lf 8319473013542920) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 31871310509) (lf 6907841538446374) (lf 31871310509) (lf 31871310509)) (lf 215409)))) (node (node (node (node (lf 71301) (lf 219519) (lf 71301) (lf 71301)) (node (lf 8245948021818506) (lf 66649212) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14651005453) (lf 16787446966284) (lf 14651005453) (lf 14651005453)) (node (lf 32409245391) (lf 7331290957248550) (lf 32409245391) (lf 32409245391))) (node (node (lf 13763258682500) (lf 23123220496) (lf 13763258682500) (lf 13763258682500)) (node (lf 16019989) (lf 16247770109988) (lf 16019989) (lf 16019989)) (node (lf 16520779501712) (lf 15970863194124) (lf 16520779501712) (lf 16520779501712)) (node (lf 67482297) (lf 8386548860481586) (lf 67482297) (lf 67482297))) (node (node (lf 47000211) (lf 25005945886) (lf 47000211) (lf 47000211)) (node (lf 16021037) (lf 16383609986128) (lf 16021037) (lf 16021037)) (node (lf 8811378329097370) (lf 6485626654315540) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 201993) (lf 8317830725410876) (lf 201993) (lf 201993))) (node (node (lf 5155429569463331854) (lf 14182002491438) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 27567426181) (lf 6485625043702792) (lf 27567426181) (lf 27567426181)) (node (lf 60657319) (lf 8386134664569892) (lf 60657319) (lf 60657319)) (lf 213321))) (node (node (node (lf 9703941) (lf 14044990838828) (lf 9703941) (lf 9703941)) (node (lf 49633963) (lf 15972884860936) (lf 49633963) (lf 49633963)) (node (lf 106063) (lf 12941557517324) (lf 106063) (lf 106063)) (node (lf 17343766121) (lf 9023164487094310) (lf 17343766121) (lf 17343766121))) (node (node (lf 9434636550935556) (lf 28491950096) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 50161319) (lf 14526160865322) (lf 50161319) (lf 50161319)) (node (lf 8600134121530564) (lf 5992632319232014) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 17488499299514) (lf 8600953629495346) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 40185491) (lf 34132786206) (lf 40185491) (lf 40185491)) (node (lf 8740691487) (lf 11425696716808) (lf 8740691487) (lf 8740691487)) (node (lf 6381115388755739682) (lf 7331013663420436) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 220441) (lf 8317830993846334) (lf 220441) (lf 220441))) (node (node (lf 26147) (lf 13219136569402) (lf 26147) (lf 26147)) (node (lf 54365831) (lf 6908799584595976) (lf 54365831) (lf 54365831)) (node (lf 16524007557320) (lf 8316453114640420) (lf 16524007557320) (lf 16524007557320)) (lf 212309))) (node (node (node (lf 3936775) (lf 50366016) (lf 3936775) (lf 3936775)) (node (lf 14914706983) (lf 29985120268) (lf 14914706983) (lf 14914706983)) (node (lf 7825252091006094) (lf 12668289180684) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 32409244369) (lf 9019866489057322) (lf 32409244369) (lf 32409244369))) (node (node (lf 27821153931) (lf 13764315339800) (lf 27821153931) (lf 27821153931)) (node (lf 94873) (lf 17620552712242) (lf 94873) (lf 94873)) (node (lf 114375) (lf 6627325411094542) (lf 114375) (lf 114375)) (node (lf 6886012574026480702) (lf 8386961982651448) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 24870465161) (lf 14595394670632) (lf 24870465161) (lf 24870465161)) (node (lf 34275686047) (lf 5850794512885768) (lf 34275686047) (lf 34275686047)) (node (lf 8530729332999330) (lf 9023436949084180) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 216361) (lf 9023580830489668) (lf 216361) (lf 216361))) (node (node (lf 6319001095) (lf 8458431312731200) (lf 6319001095) (lf 6319001095)) (node (lf 27030030985) (lf 7331424369671176) (lf 27030030985) (lf 27030030985)) (node (lf 16806894187) (lf 8319476771639332) (lf 16806894187) (lf 16806894187)) (lf 199021))) (node (node (node (lf 9804456457) (lf 99964) (lf 9804456457) (lf 9804456457)) (node (lf 30176819) (lf 14522132745252) (lf 30176819) (lf 30176819)) (node (lf 11829656495364112) (lf 13494268229644) (lf 11829656495364112) (lf 11829656495364112)) (node (lf 65922739) (lf 8317828309491754) (lf 65922739) (lf 65922739))) (node (node (lf 4464137) (lf 21218480158) (lf 4464137) (lf 4464137)) (node (lf 25416259227) (lf 17620555333692) (lf 25416259227) (lf 25416259227)) (node (lf 63051) (lf 9023436143777806) (lf 63051) (lf 63051)) (node (lf 26405626241088) (lf 9023441780922424) (lf 26405626241088) (lf 26405626241088))) (node (node (lf 95899) (lf 45112364) (lf 95899) (lf 95899)) (node (lf 67470015) (lf 8174062599686152) (lf 67470015) (lf 67470015)) (node (lf 64346853) (lf 6626366291203108) (lf 64346853) (lf 64346853)) (lf 220475)) (node (node (lf 14103628297) (lf 34143796296) (lf 14103628297) (lf 14103628297)) (node (lf 8177645701663880) (lf 8601222870259720) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16524545476812) (lf 8385585177187366) (lf 16524545476812) (lf 16524545476812)) (lf 203659)))) (node (node (node (node (lf 71303) (lf 42803216) (lf 71303) (lf 71303)) (node (lf 6051088909) (lf 15346759126024) (lf 6051088909) (lf 6051088909)) (node (lf 31864494795) (lf 12254091692044) (lf 31864494795) (lf 31864494795)) (node (lf 34288293583) (lf 9020140830095398) (lf 34288293583) (lf 34288293583))) (node (node (lf 71179) (lf 37772304) (lf 71179) (lf 71179)) (node (lf 30700053) (lf 17620549042212) (lf 30700053) (lf 30700053)) (node (lf 124627) (lf 16248963387404) (lf 124627) (lf 124627)) (node (lf 34423812280) (lf 8316454993688626) (lf 34423812280) (lf 34423812280))) (node (node (lf 76309) (lf 8457464676646942) (lf 76309) (lf 76309)) (node (lf 32801341) (lf 17623379935336) (lf 32801341) (lf 32801341)) (node (lf 32815693) (lf 8385582761268244) (lf 32815693) (lf 32815693)) (node (lf 199949) (lf 8319479992864828) (lf 199949) (lf 199949))) (node (node (lf 15281266963606) (lf 14183076237358) (lf 15281266963606) (lf 15281266963606)) (node (lf 28642216581) (lf 8174474916549640) (lf 28642216581) (lf 28642216581)) (node (lf 12674084653025352) (lf 6697697108586532) (lf 12674084653025352) (lf 12674084653025352)) (lf 211277))) (node (node (node (lf 18094597) (lf 26217609260) (lf 18094597) (lf 18094597)) (node (lf 49633957) (lf 17622152314888) (lf 49633957) (lf 49633957)) (node (lf 6020685853485732878) (lf 16789862894604) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 15195230801) (lf 6486179362923562) (lf 15195230801) (lf 15195230801))) (node (node (lf 9434640309819908) (lf 17474107537424) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 25549694118) (lf 16246161070122) (lf 25549694118) (lf 25549694118)) (node (lf 8600133718083732) (lf 8174063404992526) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 17346902589) (lf 9023578414570546) (lf 17346902589) (lf 17346902589))) (node (node (lf 41758355) (lf 26862443560) (lf 41758355) (lf 41758355)) (node (lf 17062196783) (lf 12937530972168) (lf 17062196783) (lf 17062196783)) (node (lf 117443) (lf 6697969839011860) (lf 117443) (lf 117443)) (node (lf 218399) (lf 9023442586228798) (lf 218399) (lf 218399))) (node (node (lf 91811) (lf 27697650746) (lf 91811) (lf 91811)) (node (lf 14114132549) (lf 8386543223336968) (lf 14114132549) (lf 14114132549)) (node (lf 29152811) (lf 8175853064191012) (lf 29152811) (lf 29152811)) (lf 221525))) (node (node (node (lf 39654023) (lf 53560908) (lf 39654023) (lf 39654023)) (node (lf 50682513) (lf 31733897228) (lf 50682513) (lf 50682513)) (node (lf 107089) (lf 16379155080204) (lf 107089) (lf 107089)) (node (lf 34557254377) (lf 8175716430542890) (lf 34557254377) (lf 34557254377))) (node (node (lf 27824823947) (lf 25809682456) (lf 27824823947) (lf 27824823947)) (node (lf 8471737899) (lf 14527775154232) (lf 8471737899) (lf 8471737899)) (node (lf 111193) (lf 6909075267811342) (lf 111193) (lf 111193)) (node (lf 34560925375) (lf 8598480533620792) (lf 34560925375) (lf 34560925375))) (node (node (lf 29173822089) (lf 53516328) (lf 29173822089) (lf 29173822089)) (node (lf 17071677) (lf 8172963088050184) (lf 17071677) (lf 17071677)) (node (lf 27576901) (lf 6485353923890212) (lf 27576901) (lf 27576901)) (node (lf 207147) (lf 9023170124238928) (lf 207147) (lf 207147))) (node (node (lf 10351220159693830) (lf 34141699136) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 31327621829) (lf 8176261622958088) (lf 31327621829) (lf 31327621829)) (node (lf 16806894125) (lf 8390120394250276) (lf 16806894125) (lf 16806894125)) (lf 197999))) (node (node (node (lf 4758336132710927364) (lf 10464699887632) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 16655124874386) (lf 14523743364132) (lf 16655124874386) (lf 16655124874386)) (node (lf 28105874065) (lf 16380497262604) (lf 28105874065) (lf 28105874065)) (node (lf 32827989) (lf 8600952555753514) (lf 32827989) (lf 32827989))) (node (node (lf 10876099081) (lf 41439262) (lf 10876099081) (lf 10876099081)) (node (lf 33738815147) (lf 16246166313022) (lf 33738815147) (lf 33738815147)) (node (lf 113355) (lf 6274108103346196) (lf 113355) (lf 113355)) (node (lf 34560663744) (lf 8175856285416508) (lf 34560663744) (lf 34560663744))) (node (node (lf 49100435) (lf 7191378906877996) (lf 49100435) (lf 49100435)) (node (lf 17618139969720) (lf 9018487536109576) (lf 17618139969720) (lf 17618139969720)) (node (lf 64342693) (lf 8174478674646052) (lf 64342693) (lf 64342693)) (lf 209815)) (node (node (lf 7931189803) (lf 53540940) (lf 7931189803) (lf 7931189803)) (node (lf 54368971) (lf 11289062546444) (lf 54368971) (lf 54368971)) (node (lf 16317982808236) (lf 8175028698899494) (lf 16317982808236) (lf 16317982808236)) (lf 211325)))) (node (node (node (node (lf 75403) (lf 42807320) (lf 75403) (lf 75403)) (node (lf 14641550861) (lf 14525078206472) (lf 14641550861) (lf 14641550861)) (node (lf 31867642573) (lf 14315683858444) (lf 31867642573) (lf 31867642573)) (node (lf 16524813913294) (lf 8317003138893862) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 40705675) (lf 25807585296) (lf 40705675) (lf 40705675)) (node (lf 30689813) (lf 15349988228134) (lf 30689813) (lf 30689813)) (node (lf 6128983214411523140) (lf 16799258171404) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 33356411) (lf 8316592432643122) (lf 33356411) (lf 33356411))) (node (node (lf 55913107) (lf 8950595645378590) (lf 55913107) (lf 55913107)) (node (lf 50690747) (lf 17623916806252) (lf 50690747) (lf 50690747)) (node (lf 48719) (lf 6626913899537428) (lf 48719) (lf 48719)) (node (lf 208141) (lf 8601229849581628) (lf 208141) (lf 208141))) (node (node (lf 8139281) (lf 54041646) (lf 8139281) (lf 8139281)) (node (lf 8036632260609156) (lf 6486174799520776) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 12674084652486696) (lf 8316178236731428) (lf 12674084652486696) (lf 12674084652486696)) (lf 213327))) (node (node (node (lf 39129733) (lf 83502) (lf 39129733) (lf 39129733)) (node (lf 16243074880676) (lf 28364526604) (lf 16243074880676) (lf 16243074880676)) (node (lf 32132931275) (lf 12942094390284) (lf 32132931275) (lf 32132931275)) (node (lf 12956660217206888) (lf 8597241703982122) (lf 12956660217206888) (lf 12956660217206888))) (node (node (lf 10615529999) (lf 20413173784) (lf 10615529999) (lf 10615529999)) (node (lf 25548115094) (lf 17620550615082) (lf 25548115094) (lf 25548115094)) (node (lf 60999) (lf 9018488341415950) (lf 60999) (lf 60999)) (node (lf 6849983639570135100) (lf 7331293373167672) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 77447) (lf 32529448) (lf 77447) (lf 77447)) (node (lf 50691771) (lf 16236078438408) (lf 50691771) (lf 50691771)) (node (lf 118467) (lf 8316588406111252) (lf 118467) (lf 118467)) (node (lf 202021) (lf 8317831799152708) (lf 202021) (lf 202021))) (node (node (lf 26497573) (lf 34140126266) (lf 26497573) (lf 26497573)) (node (lf 14114132489) (lf 6909074462504968) (lf 14114132489) (lf 14114132489)) (node (lf 62248619) (lf 9020278000614436) (lf 62248619) (lf 62248619)) (lf 220075))) (node (node (node (lf 43851399) (lf 54085198) (lf 43851399) (lf 43851399)) (node (lf 50419856) (lf 14522663851022) (lf 50419856) (lf 50419856)) (node (lf 15187877449) (lf 13493731356684) (lf 15187877449) (lf 15187877449)) (node (lf 63298257) (lf 8316591358901290) (lf 63298257) (lf 63298257))) (node (node (lf 14175577117830) (lf 8950594840072216) (lf 14175577117830) (lf 14175577117830)) (node (lf 5660817894048289818) (lf 17622164897848) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 56994505) (lf 8386818906552334) (lf 56994505) (lf 56994505)) (node (lf 9024756338244798) (lf 8388198933241912) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 7612489329617032) (lf 16520352668712) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 17070649) (lf 5851894024521736) (lf 17070649) (lf 17070649)) (node (lf 28625445) (lf 7329778860313636) (lf 28625445) (lf 28625445)) (node (lf 216367) (lf 9023994757965904) (lf 216367) (lf 216367))) (node (node (lf 7661178405) (lf 8458294947518536) (lf 7661178405) (lf 7661178405)) (node (lf 31325522569) (lf 8317823746088968) (lf 31325522569) (lf 31325522569)) (node (lf 6561189211801688108) (lf 9023576535522340) (lf 6561189211801688108) (lf 6561189211801688108)) (lf 207215))) (node (node (node (lf 20573393543) (lf 19339431952) (lf 20573393543) (lf 20573393543)) (node (lf 30700083) (lf 14525085546532) (lf 30700083) (lf 30700083)) (node (lf 32401365705) (lf 16243326221324) (lf 32401365705) (lf 32401365705)) (node (lf 67496681) (lf 9023439901874218) (lf 67496681) (lf 67496681))) (node (node (lf 28089589385) (lf 12803044301854) (lf 28089589385) (lf 28089589385)) (node (lf 8809175004832938) (lf 15971289976900) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 128735) (lf 7329639273875476) (lf 128735) (lf 128735)) (node (lf 201987) (lf 9020281221839932) (lf 201987) (lf 201987))) (node (node (lf 49362068) (lf 28499290156) (lf 49362068) (lf 49362068)) (node (lf 104131) (lf 6626087655197704) (lf 104131) (lf 104131)) (node (lf 29151847) (lf 9018903611069476) (lf 29151847) (lf 29151847)) (lf 220481)) (node (node (lf 5372023466279846922) (lf 32266313806) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 54367883) (lf 17611278523404) (lf 54367883) (lf 54367883)) (node (lf 17075330607) (lf 6697697377021990) (lf 17075330607) (lf 17075330607)) (lf 217469))))) (node (node (node (node (node (lf 34323) (lf 213375) (lf 34323) (lf 34323)) (node (lf 12804953031818) (lf 34146942036) (lf 12804953031818) (lf 12804953031818)) (node (lf 10354461197) (lf 13488899500044) (lf 10354461197) (lf 10354461197)) (node (lf 6597710796860988462) (lf 9019865952186406) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 27017945737) (lf 16512031150096) (lf 27017945737) (lf 27017945737)) (node (lf 30696997) (lf 15352403632164) (lf 30696997) (lf 30696997)) (node (lf 14390073069712) (lf 16244131530764) (lf 14390073069712) (lf 14390073069712)) (node (lf 64336569) (lf 6908805221740594) (lf 64336569) (lf 64336569))) (node (node (lf 13380115) (lf 41442334) (lf 13380115) (lf 13380115)) (node (lf 96829) (lf 17620557430852) (lf 96829) (lf 96829)) (node (lf 128715) (lf 7329776712829972) (lf 128715) (lf 128715)) (node (lf 222127) (lf 8598481070491708) (lf 222127) (lf 222127))) (node (node (lf 57768084) (lf 48788526) (lf 57768084) (lf 57768084)) (node (lf 5840189336935760900) (lf 8314937528044552) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 61197991) (lf 7330603494040612) (lf 61197991) (lf 61197991)) (lf 206149))) (node (node (node (lf 6836920372497540) (lf 51199006) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 10562741395018788) (lf 14527762571272) (lf 10562741395018788) (lf 10562741395018788)) (node (lf 16247379040970) (lf 17614231324684) (lf 16247379040970) (lf 16247379040970)) (node (lf 15195757161) (lf 9021515219640358) (lf 15195757161) (lf 15195757161))) (node (node (lf 13904191757451) (lf 7262018771392528) (lf 13904191757451) (lf 13904191757451)) (node (lf 50164391) (lf 14524550246442) (lf 50164391) (lf 50164391)) (node (lf 29718055573) (lf 5780426573490190) (lf 29718055573) (lf 29718055573)) (node (lf 66975419) (lf 9020692196526130) (lf 66975419) (lf 66975419))) (node (node (lf 14588969297028) (lf 28495620126) (lf 14588969297028) (lf 14588969297028)) (node (lf 8740697647) (lf 17624993693812) (lf 8740697647) (lf 8740697647)) (node (lf 114335) (lf 9019451219403796) (lf 114335) (lf 114335)) (node (lf 208143) (lf 8176268870715454) (lf 208143) (lf 208143))) (node (node (lf 18979) (lf 32244817966) (lf 18979) (lf 18979)) (node (lf 60658375) (lf 9019449608791048) (lf 60658375) (lf 60658375)) (node (lf 32407669449) (lf 6909078220601380) (lf 32407669449) (lf 32407669449)) (lf 203089))) (node (node (node (lf 51726981) (lf 25007290426) (lf 51726981) (lf 51726981)) (node (lf 14914706987) (lf 29980392460) (lf 14914706987) (lf 14914706987)) (node (lf 27836386959) (lf 16378081334284) (lf 27836386959) (lf 27836386959)) (node (lf 32409246417) (lf 8316179042037802) (lf 32409246417) (lf 32409246417))) (node (node (lf 4866635143709728266) (lf 20433621016) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 8739115545) (lf 16247773780018) (lf 8739115545) (lf 8739115545)) (node (lf 111255) (lf 8385581955961870) (lf 111255) (lf 111255)) (node (lf 17347436095) (lf 9020143246014520) (lf 17347436095) (lf 17347436095))) (node (node (lf 5047131659050690568) (lf 14044563013672) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 34276212383) (lf 6624438387743752) (lf 34276212383) (lf 34276212383)) (node (lf 124611) (lf 9021512803721236) (lf 124611) (lf 124611)) (node (lf 202023) (lf 8390124689217604) (lf 202023) (lf 202023))) (node (node (lf 30644978820) (lf 14044575602752) (lf 30644978820) (lf 30644978820)) (node (lf 5912387943877871624) (lf 8597924335351816) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 61707947) (lf 8317827504185380) (lf 61707947) (lf 61707947)) (lf 202089))) (node (node (node (lf 70153) (lf 62998128) (lf 70153) (lf 70153)) (node (lf 32262674576) (lf 14526155098132) (lf 32262674576) (lf 32262674576)) (node (lf 15187876369) (lf 16792278822924) (lf 15187876369) (lf 15187876369)) (node (lf 30729779) (lf 8598478654572586) (lf 30729779) (lf 30729779))) (node (node (lf 2285640201) (lf 32252157976) (lf 2285640201) (lf 2285640201)) (node (lf 25416263339) (lf 16247776401468) (lf 25416263339) (lf 25416263339)) (node (lf 111257) (lf 8317824551395342) (lf 111257) (lf 111257)) (node (lf 17347443265) (lf 9023166903013432) (lf 17347443265) (lf 17347443265))) (node (node (lf 81563) (lf 34124396584) (lf 81563) (lf 81563)) (node (lf 50691773) (lf 6696318960945160) (lf 50691773) (lf 50691773)) (node (lf 64344805) (lf 9018628733160484) (lf 64344805) (lf 64344805)) (node (lf 210235) (lf 9023998516062316) (lf 210235) (lf 210235))) (node (node (lf 14103629321) (lf 14595405162568) (lf 14103629321) (lf 14103629321)) (node (lf 7614145052117128) (lf 8389841758244872) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 32408718029) (lf 7330054006658086) (lf 32408718029) (lf 32408718029)) (lf 216433)))) (node (node (node (node (lf 75397) (lf 221567) (lf 75397) (lf 75397)) (node (lf 16105366963338) (lf 28355598344) (lf 16105366963338) (lf 16105366963338)) (node (lf 14649952781) (lf 17612083832844) (lf 14649952781) (lf 14649952781)) (node (lf 34288819943) (lf 8175715893671974) (lf 34288819943) (lf 34288819943))) (node (node (lf 13764332424324) (lf 12801165253648) (lf 13764332424324) (lf 13764332424324)) (node (lf 30702137) (lf 16385209064484) (lf 30702137) (lf 30702137)) (node (lf 43603) (lf 16245742149644) (lf 43603) (lf 43603)) (node (lf 61190841) (lf 8597655094587442) (lf 61190841) (lf 61190841))) (node (node (lf 47001235) (lf 8949633572697118) (lf 47001235) (lf 47001235)) (node (lf 32799291) (lf 17620560576592) (lf 32799291) (lf 32799291)) (node (lf 113245) (lf 6907839122527252) (lf 113245) (lf 113245)) (node (lf 206089) (lf 8388199470112828) (lf 206089) (lf 206089))) (node (node (lf 25677346447) (lf 50364462) (lf 25677346447) (lf 25677346447)) (node (lf 30791799493) (lf 6626362533106696) (lf 30791799493) (lf 30791799493)) (node (lf 16386434632870) (lf 8597240898675748) (lf 16386434632870) (lf 16386434632870)) (lf 214345))) (node (node (node (lf 18092549) (lf 45172268) (lf 18092549) (lf 18092549)) (node (lf 62216875) (lf 16246152157192) (lf 62216875) (lf 62216875)) (node (lf 14919441935) (lf 14315952294924) (lf 14919441935) (lf 14919441935)) (node (lf 15195755089) (lf 9023439365003302) (lf 15195755089) (lf 15195755089))) (node (node (lf 4830535838627795972) (lf 32250060816) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 50161303) (lf 14527771484202) (lf 50161303) (lf 50161303)) (node (lf 7755433910044820) (lf 6274107298039822) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 17346914925) (lf 8601228507404338) (lf 17346914925) (lf 17346914925))) (node (node (lf 41759383) (lf 13217241782312) (lf 41759383) (lf 41759383)) (node (lf 17062723119) (lf 11700575672328) (lf 17062723119) (lf 17062723119)) (node (lf 118501) (lf 8316176089247764) (lf 118501) (lf 118501)) (node (lf 210207) (lf 9021518440865854) (lf 210207) (lf 210207))) (node (node (lf 84643) (lf 8950049647657018) (lf 84643) (lf 84643)) (node (lf 60657287) (lf 7331012052807688) (lf 60657287) (lf 60657287)) (node (lf 120427) (lf 8386821859342372) (lf 120427) (lf 120427)) (lf 214357))) (node (node (node (lf 10228231) (lf 51216448) (lf 10228231) (lf 10228231)) (node (lf 14910508559) (lf 31193878540) (lf 14910508559) (lf 14910508559)) (node (lf 8389164252632206) (lf 13492926047244) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 63299305) (lf 6697972791801898) (lf 63299305) (lf 63299305))) (node (node (lf 21378702983) (lf 14039194295320) (lf 21378702983) (lf 21378702983)) (node (lf 50688665) (lf 17622163324978) (lf 50688665) (lf 50688665)) (node (lf 114327) (lf 8175437794537486) (lf 114327) (lf 114327)) (node (lf 6886012573489609790) (lf 8598068216757304) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 24870464137) (lf 52465704) (lf 24870464137) (lf 24870464137)) (node (lf 66944671) (lf 6273006981097480) (lf 66944671) (lf 66944671)) (node (lf 117349) (lf 9023986704902164) (lf 117349) (lf 117349)) (node (lf 197931) (lf 9023993147353156) (lf 197931) (lf 197931))) (node (node (lf 13836767783) (lf 28504533056) (lf 13836767783) (lf 13836767783)) (node (lf 31327621831) (lf 8175849306094600) (lf 31327621831) (lf 31327621831)) (node (lf 16805844525) (lf 8389845516341284) (lf 16805844525) (lf 16805844525)) (lf 203117))) (node (node (node (lf 9808650761) (lf 66668158) (lf 9808650761) (lf 9808650761)) (node (lf 10774259677545490) (lf 15346766466084) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 11829656495362064) (lf 14318905096204) (lf 11829656495362064) (lf 11829656495362064)) (node (lf 17212682118322) (lf 8599303288299562) (lf 17212682118322) (lf 17212682118322))) (node (node (lf 10876100105) (lf 12803044298782) (lf 10876100105) (lf 10876100105)) (node (lf 33738290859) (lf 17622165946428) (lf 33738290859) (lf 33738290859)) (node (lf 6237280849675981850) (lf 9023573582732302) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 67501809) (lf 9023991536740408) (lf 67501809) (lf 67501809))) (node (node (lf 41760403) (lf 23117978668) (lf 41760403) (lf 41760403)) (node (lf 50690745) (lf 8314800089090056) (lf 50690745) (lf 50690745)) (node (lf 62245573) (lf 6696735035905060) (lf 62245573) (lf 62245573)) (lf 198973)) (node (node (lf 14107824649) (lf 27702369356) (lf 14107824649) (lf 14107824649)) (node (lf 8177645701662856) (lf 9023435338471432) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16524545476780) (lf 9018903879504934) (lf 16524545476780) (lf 16524545476780)) (lf 215971)))) (node (node (node (node (lf 75399) (lf 51191824) (lf 75399) (lf 75399)) (node (lf 14641550885) (lf 14522662278152) (lf 14641550885) (lf 14641550885)) (node (lf 31863445189) (lf 12666410125324) (lf 31863445189) (lf 31863445189)) (node (lf 34288291535) (lf 8175853332626470) (lf 34288291535) (lf 34288291535))) (node (node (lf 3938827) (lf 25002275856) (lf 3938827) (lf 3938827)) (node (lf 16009749) (lf 17622159654948) (lf 16009749) (lf 16009749)) (node (lf 108179) (lf 16798721298444) (lf 108179) (lf 108179)) (node (lf 32810053816) (lf 8386823738390578) (lf 32810053816) (lf 32810053816))) (node (node (lf 22293011) (lf 13215378472990) (lf 22293011) (lf 22293011)) (node (lf 16794286637) (lf 17623383081064) (lf 16794286637) (lf 16794286637)) (node (lf 58043085) (lf 8596688995374100) (lf 58043085) (lf 58043085)) (node (lf 203021) (lf 8389848737566780) (lf 203021) (lf 203021))) (node (node (lf 15281266963598) (lf 52465710) (lf 15281266963598) (lf 15281266963598)) (node (lf 8036632798268098) (lf 8315212405953544) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 12674084653025320) (lf 6908803342692388) (lf 12674084653025320) (lf 12674084653025320)) (lf 212301))) (node (node (node (lf 9710085) (lf 25007256622) (lf 9710085) (lf 9710085)) (node (lf 62216869) (lf 28362950668) (lf 62216869) (lf 62216869)) (node (lf 6020685853485730830) (lf 17614499761164) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17343765073) (lf 6626916852327466) (lf 17343765073) (lf 17343765073))) (node (node (lf 73231) (lf 10878090492952) (lf 73231) (lf 73231)) (node (lf 25549694102) (lf 16247771682858) (lf 25549694102) (lf 25549694102)) (node (lf 61017) (lf 8314800894396430) (lf 61017) (lf 61017)) (node (lf 16807942717) (lf 9023990731434034) (lf 16807942717) (lf 16807942717))) (node (node (lf 77459) (lf 27669322792) (lf 77459) (lf 77459)) (node (lf 17062196767) (lf 13487288883208) (lf 17062196767) (lf 17062196767)) (node (lf 117411) (lf 8316450967156756) (lf 117411) (lf 117411)) (node (lf 205089) (lf 9023580025183294) (lf 205089) (lf 205089))) (node (node (lf 84517) (lf 28502960186) (lf 84517) (lf 84517)) (node (lf 10890807817) (lf 8597649457442824) (lf 10890807817) (lf 10890807817)) (node (lf 62773995) (lf 8316590553594916) (lf 62773995) (lf 62773995)) (lf 210267))) (node (node (node (lf 43848327) (lf 53577292) (lf 43848327) (lf 43848327)) (node (lf 63275693) (lf 34415116300) (lf 63275693) (lf 63275693)) (node (lf 10892384841) (lf 16791473513484) (lf 10892384841) (lf 10892384841)) (node (lf 32408720081) (lf 8316453919946794) (lf 32408720081) (lf 32408720081))) (node (node (lf 27824823943) (lf 7191376222523416) (lf 27824823943) (lf 27824823943)) (node (lf 8202774059) (lf 16385214307384) (lf 8202774059) (lf 8202774059)) (node (lf 23374409) (lf 7331287736023054) (lf 23374409) (lf 23374409)) (node (lf 34291441343) (lf 9020693001832504) (lf 34291441343) (lf 34291441343))) (node (node (lf 12664958429320) (lf 16520084232232) (lf 12664958429320) (lf 12664958429320)) (node (lf 17331158589) (lf 8313700577454088) (lf 17331158589) (lf 17331158589)) (node (lf 27576869) (lf 6626091413294116) (lf 27576869) (lf 27576869)) (node (lf 208171) (lf 8601232533936208) (lf 208171) (lf 208171))) (node (node (lf 10351220965000198) (lf 16518476783680) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 28104297097) (lf 8316999112361992) (lf 28104297097) (lf 28104297097)) (node (lf 15195216429) (lf 8601226628356132) (lf 15195216429) (lf 15195216429)) (lf 201071))) (node (node (node (lf 4758337232222555140) (lf 6765864145661968) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 16020019) (lf 15348377084964) (lf 16020019) (lf 16020019)) (node (lf 32401366729) (lf 16792815695884) (lf 32401366729) (lf 32401366729)) (node (lf 64349909) (lf 9023165023965226) (lf 64349909) (lf 64349909))) (node (node (lf 21242381) (lf 21238927390) (lf 21242381) (lf 21242381)) (node (lf 25145726619) (lf 16247776925758) (lf 25145726619) (lf 25145726619)) (node (lf 128733) (lf 6485214337452052) (lf 128733) (lf 128733)) (node (lf 197891) (lf 8316593774820412) (lf 197891) (lf 197891))) (node (node (lf 49100427) (lf 26888671276) (lf 49100427) (lf 49100427)) (node (lf 35395) (lf 5992768952880136) (lf 35395) (lf 35395)) (node (lf 60132005) (lf 8315216164049956) (lf 60132005) (lf 60132005)) (lf 211265)) (node (node (lf 7931188747) (lf 34144844876) (lf 7931188747) (lf 7931188747)) (node (lf 61709003) (lf 11701380979724) (lf 61709003) (lf 61709003)) (node (lf 16524543891628) (lf 8597241167111206) (lf 16524543891628) (lf 16524543891628)) (lf 212349)))) (node (node (node (node (lf 83595) (lf 51195928) (lf 83595) (lf 83595)) (node (lf 8199096845) (lf 15349711927304) (lf 8199096845) (lf 8199096845)) (node (lf 31867640517) (lf 15964957591564) (lf 31867640517) (lf 31867640517)) (node (lf 17487022118094) (lf 9020690585913382) (lf 17487022118094) (lf 17487022118094))) (node (node (lf 44899979) (lf 8457462797598736) (lf 44899979) (lf 44899979)) (node (lf 10844766130423828) (lf 14527770435622) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 6128138514200037396) (lf 17623895037964) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 32831035) (lf 8386961177345074) (lf 32831035) (lf 32831035))) (node (node (lf 40184453) (lf 27421874206) (lf 40184453) (lf 40184453)) (node (lf 49641133) (lf 17623919951980) (lf 49641133) (lf 49641133)) (node (lf 65119) (lf 6697282644239380) (lf 65119) (lf 65119)) (node (lf 197903) (lf 9023442317793340) (lf 197903) (lf 197903))) (node (node (lf 17055257) (lf 55617582) (lf 17055257) (lf 17055257)) (node (lf 8036632797480068) (lf 7330599735944200) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 63296231) (lf 8386546981433380) (lf 63296231) (lf 63296231)) (lf 215375))) (node (node (node (lf 43324037) (lf 99886) (lf 43324037) (lf 43324037)) (node (lf 8468059687) (lf 29975139340) (lf 8468059687) (lf 8468059687)) (node (lf 32132931271) (lf 13079533868044) (lf 32132931271) (lf 32132931271)) (node (lf 12956660217206864) (lf 9019454172193834) (lf 12956660217206864) (lf 12956660217206864))) (node (node (lf 10615537167) (lf 13764315336728) (lf 10615537167) (lf 10615537167)) (node (lf 94777) (lf 17622161227818) (lf 94777) (lf 94777)) (node (lf 60951) (lf 6626088460504078) (lf 60951) (lf 60951)) (node (lf 6849983639568037948) (lf 8175718309591096) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 78361) (lf 34124356648) (lf 78361) (lf 78361)) (node (lf 25954186911) (lf 16373517916168) (lf 25954186911) (lf 25954186911)) (node (lf 118435) (lf 8598063384919060) (lf 118435) (lf 118435)) (node (lf 207141) (lf 8599306777960516) (lf 207141) (lf 207141))) (node (node (lf 5263725831013024772) (lf 7261750335934528) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 5912387943877872708) (lf 7331286930716680) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 65920747) (lf 8317002870458404) (lf 65920747) (lf 65920747)) (lf 197987))) (node (node (node (lf 52240007) (lf 54101582) (lf 52240007) (lf 52240007)) (node (lf 63013036) (lf 14525079779342) (lf 63013036) (lf 63013036)) (node (lf 10892382737) (lf 14318368223244) (lf 10892382737) (lf 10892382737)) (node (lf 67494633) (lf 8386960103603242) (lf 67494633) (lf 67494633))) (node (node (lf 14177456430730) (lf 27420301336) (lf 14177456430730) (lf 14177456430730)) (node (lf 25685227187) (lf 14525360274492) (lf 25685227187) (lf 25685227187)) (node (lf 111317) (lf 9020137608869902) (lf 111317) (lf 111317)) (node (lf 17626474069182) (lf 8599305167347768) (lf 17626474069182) (lf 17626474069182))) (node (node (lf 14868143221896) (lf 55617576) (lf 14868143221896) (lf 14868143221896)) (node (lf 33849917) (lf 5992631513925640) (lf 33849917) (lf 33849917)) (node (lf 30722629) (lf 8174203796737060) (lf 30722629) (lf 30722629)) (node (lf 197939) (lf 9023448223373416) (lf 197939) (lf 197939))) (node (node (lf 5513169417) (lf 14045649344584) (lf 5513169417) (lf 5513169417)) (node (lf 31329723081) (lf 8388192490790920) (lf 31329723081) (lf 31329723081)) (node (lf 6561611424266754092) (lf 9023988852385828) (lf 6561611424266754092) (lf 6561611424266754092)) (lf 209263))) (node (node (node (lf 27015844487) (lf 13213483683856) (lf 27015844487) (lf 27015844487)) (node (lf 16016933) (lf 15349719267364) (lf 16016933) (lf 16016933)) (node (lf 28105347729) (lf 16380765699084) (lf 28105347729) (lf 28105347729)) (node (lf 67496665) (lf 9023577340828714) (lf 67496665) (lf 67496665))) (node (node (lf 54862479) (lf 13215362735134) (lf 54862479) (lf 54862479)) (node (lf 8809175004832922) (lf 15972900589636) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 114331) (lf 8314801699702804) (lf 114331) (lf 114331)) (node (lf 203659) (lf 7331843665856572) (lf 203659) (lf 203659))) (node (node (lf 57750676) (lf 32257400876) (lf 57750676) (lf 57750676)) (node (lf 100933) (lf 6696456399899656) (lf 100933) (lf 100933)) (node (lf 27577895) (lf 6486178557617188) (lf 27577895) (lf 27577895)) (lf 222127)) (node (node (lf 5372024290913567754) (lf 54065230) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 61707915) (lf 11289867855884) (lf 61707915) (lf 61707915)) (node (lf 15195741743) (lf 8175441015762982) (lf 15195741743) (lf 15195741743)) (lf 219517))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5ef86b63578d8e4ec608b3128c9e32c8cbe5ef97ba5f18b022d8849a3638c051f7df725b5834e51394521cf873a2019f3e5ed83c21f7800a05996717dbc4228229f6e5df608b7dc96d610f96710fdc47e16a83f60fc8a5600283ad821cb662ef60831b584c981ec752013607304c816581bc6ee24d87097b6cb6a7b6600b7dc96d62b097c27dc96d62aba009817df725b5806659c4f8f3128bd937dc1327dc96d65e6834e37d83fa0fc8b6616aa06e5ee4df73e397063a88df63a28f9a3c08e727dc96d6019944e514a05e5ee8b662ae9ed60ee83c25d797b681997c2143853a800973e5a997a61bc8ad20228d165f18d5e2ef88061cd854a7cf60675c19f725b58e720198aba8199ed5817df725b5834e81797c281c9ed629483a181cdf725b5a0670ee83c2802975d818c9ba269605f7dca0725b54f8f3c083e67dc96d60198f8e5ed8b0e817973e819a0625e9a0825eea08681e97c1821d7a63358cb22b286ee2d687661c2893233d60831bb9f725b580663e68f022d99f66207a00231287065f0876681fcace2d660630d89f725b5a06211ea07e5f08d0a5d785225a9821a18f9f8d81fdf725b5a07b14985465d760777cf8b59818df725b5a0625f0a07314ca06f11c977d81acc8a2d660632b49f7281896d5819df725b58a9e2b08ac65f097a6818ccd633d8d0a255975e14896a5817cf8e5ed9f725b584f2143975e815cd0a5f04f8f3e68e7238981327dc96d60198aae7b583d65d7a05211c86de5ee8f8e31284ca0728546057973e201881e81597a53e3cb662ee9f6620197a68158f8d816cb1a26960577dc96d6142850e5a997c27c9c08a7c960537dc96d65df84fe3e3c5465cf42ef3f68f8d0bac2ee0ba804d813ce8a37d8ea28134e2b3f98e29813c3fa04c9671812cea637f8e5d811ca8230d4def37b801180acdf638a8155325cb06325a029810cae22f743230c881b180fc6ee2af89361c35edf0d79edd3afc83e20b8a19396cfe23af4e0f3838e5980eca0e213438f0d78ad60e360370d7838d80cc0be269602f1bc873d80acdaa30d60272c18b597d9cb660d581322079f65808c0ba0ed601f04f8c41806caea0e1c35e0e15f677d983f9805dfae2ee60130869f8d381ce063e9600f3f88e85802cd0a5ed600704c881e7d983fd7f1c35e0239fc5800cab21bb806a207870e33a8bbd3a3c8060594df337c8e8537fcdfe3a34e6f3ed8e6d224c6f602f88922c487617dddf765c95fff2d983f57fecbda7fdcb722dd8a197fcc2f62865fef2a6804e0ec9fed41dd6725ee86f25e9884a20790757fbc04e09e857537ccdf23e18b2d7face8a7e5cfe63a8438b0d79fe60e28a5e2989f957f9c01600683b629c84157dac47e7da97257f8ccb62f743930d7801a0e45f6b12684967da5fdf0d783917f6df8a3895fd71bc808e2bb87357f4c6f20238aee1ce5fcf0d78ad60e15f8b3f88e9d7dcdf727e25fcb27082bd7e5c3b600a8415215c98e15d484b21589ea2125f730d7846e11a84565ee977e59c97267e59f725e99fc72bb838d7f0c6f21cf804e28d9fbf1fc884d7eec02e1d4824e27287d97eddf1a0c25fb32ef9faf0599fab3e89fa73dd8e357e8ca322585f9f38b9f9b3f68f097dcd67201a846e5ee881e2ad86ee11a977e11597267e581322d98356108835e0e38a662ba97c235b8bbe3e68f9e37c8dfe3a78f0a0ff870e16885ae24d973e7dc96a57e5c1322d98356108835e007805202380865e996a61bb8ab620781663898e2e37c8dfe3a78f0a0ff870e16885ae24d973e7e4d7c27e3ccd613a5f8b0d79f225e983820e180865a99672014801a1bb835e2988a9e2b88aea5ee97c220789361c38f0a37f8e2e10597267e1c13210e81650e0c35e0e05f230d7808e7c85f833e79f7f3f68e797dec21a33585ce13a5f77173977d7dcc21a13a5f6f1b786457dad6925ef813e2e184157d9cbba2fbce9e3f88f992f9cbe62988bed7d8c4722f74e5f0d580a212083a5070d00a39741bf06f802a0705f5f5b5977e14b96a57d6c36a0b482da13a57ab5ea97ca20796757d5c09e2bf83a57d4c98626082d67d3c14a2864f233f48f217d2c19e7d156b333184c95a5d6965ac850a5b95697144850e5a55f470b383257c2ca467c25f430d4834e0d59aa17cfc7b21e589a5523cb8630e548b522948e2695f3b2e284157cddf1e30c5f331819f2f3558d522a65f2b0b8804d1f7cafe0ea47d31f7898a1f45f271bc89562b9873d7c8caee0e45f1f2e08b7e2865f1b0b482d60135f1727282bd2cecff23d64b372ce8a522cd5f130b8814d3d1c7fa2294e0b3828f457c3ca461d287ea23888997c2c74a2285f073538db97c0cd4e33684e9310cb861074c3f3108a7230f5eff1669efb27382bd3d2c40e10582da2e282c32e38a190abc2c226382ad17ecf063f98f4917dc5fa28585f57bdcb662ed5ef32be8b6a3025eef0b983297bacc5e3159e297b9c2ce0ca5ee35a982865d75edf02183917b6c35612385aa0fd5ed70d3837d) (ReplayFast.packedGroup 6 0x2574e8703b8e863f88e115e6cb8630d57073538db55a4caa62cb47df0d889a62c687dd59cca822a2822213a54532a28a7202b83b5395cf7a39552d72b28be11cfc4222f746772b68be90fdc3f65d79f725b58676145873e16f977d4b4c14628646771cf9f761cf83f65d79f725b58676145863a5df525f27189a519dd79a19d83f65d7836a7dc96d6148852614596a65f0977e7de97261ac925e0ee83d65c197b63b9969212292d13eacb7a1044e9f2a08bdd3a3c2667bf4e7b2738d2d1cfc3f65d79f7239e96d519dc3f65d79f725b5834e108867611684725c997ba59c8aba2d9806604c873e5ed83d60df8e723f88e9e0ff85a239ec52214996a67b897c11cfc676116972659c81327dc96d601984725ee8aba1cf84220fd975e0d3944e5148faa15697060ee837e39e8fda38b855e3a397a620781653a3ce8e7d74fab19d845a5c983f65d7836a5e692d63ea970612297bd7d7cad21bc9f3e1cb8736270808a0ae5ee30daa0115efcee65a453f32db84793c3cb6a12481360fe473f19d873e4fc4ee72c3a0211cfc73e5c98f0e5c18ee60da9ee25e6848e5ef8b168085ee33c3855a5c14ee73c397061cf97265a48ee6122855a5e64ee70fd975e7dc96d63b993f33c397061cf97261568fa93c3c73e5c983f65d78f0e4b5df725b5979a11f8ee63eac4227dc96d60d384725ee93f259c4f0f0fd975e7dc96d61cf97260da8f0e4b597be4ec97c619d85be3ea9ee208685267e453b332892df36a8de94b5c3f65d79f725b583ba108834e2da84862c0a04e0e8507702d89a53b8cfb63b84fab5d786c246a4f0f1b386753b9c5165df4edf2c18c3538dc13612083f91f7c0c60ed473f11686775df9f725b583f6145975d0fdd4524ec854a1508546138979a5c18e361cf85927bb87de3c384aa0fd847e12597265a485ee10181b20058fa50fdc73e3c384aa1f7a0ae51485424ec854a7bb86e65f185921a98e365df85465c1979a13885a20fd972617b845e10197ba35986363b78fa63f880163b981b219d83165a44fa70938df728c83050fdd79a7dc96d60d383f63f88df659c4f0f82b854215197065e6836a7da92d93c2c13e10547df38d87dd1cfce361cf87df7dc9f5d1cfce365df85465c185425e69f725b5834e1cf87de108845e5c9967211f83f63f88df50fdce863a783f51f7c36a15197061508e364ec9f765e69f6a5df92d218a92dd1cfce365df85465c185425e693b2138854a0da9f725b5834e5ee84423c28e7239e8fe23f68e863a78e2e0fd96725c9873e7da87de5e9884a20792d51f7df6a7dc96d659c80665df97ba11086f23c387de04f820612e4f0f5df9f723e996d51cfdf725b5836a4ec854a15084e2151970638d97ba3c28e723f88e8659c80660d3977e1108e9e5e683f65c98e7e3dd8f0e2ae944e514840641d84965a4873e24c8ea25e986f2022894680c804d1cfdf725b5834e38d977e1108f0a39c8fe23a785465c185425e68e860fd97264ec84060da84e259c8e7a3f68e2e3e78faa802880620797a61bc808a1cf87320138ad27ee600b7dc96d6019834e059816a00281ca80283aa0f084ca82297b5802df725b58aba2958bba7ffcc4a13250777dc96d60d38e365df97ba1108f0a39c8fe23a785465c185425e68e860fd97264ec84060da854a13896720198e7e3dd8f0e39e8fda38b8f9e2ae90767ff87de5e9884a2079316059862a0028bbe29583ad1f7df725b5834e022804e02587de0eb8ad22bf97b57ffdf725b580665ee8aba5df89323a897a63e9c95614c97c13c2ce365df9f725b5844259c8066814853281597b53a8c6ee207870d38dc5465c185425e693b215285a20daa00a173972611fa0ae82797ba59c9f725b5834e5e6970611f9ffe3ab8eea3e98eaa3dd8e363a88fe63eb8ea63f68f0a39e8e9e3f88b661b7944e514806604c8df60dfa0660f097c25ed853a800a08a5a997a613186f20229f3e2b481ca1cd8806057609f1b79f725b5834e11c9672019a0a60fc8ea63aa8fda3dd8e7a38d837e0f097b632ca09e13160af4ec9f777dd967182acf763c35f777dc96d610a843e7dd60a704a81325c9845e828cb7a105609f0728155826caca2f6609707284c9824e00e39c608f1b584bd814df725b58aae0d3837e814a01d817ca662a08be9807c3c25c15f6f11c8ada33d8d0e28c895e2868ebe2dd8be94fccb6604c8df67e283f94ecc5967db836a7dc96d60d38542151979a5c1a05e4ec97b62ab8afe0f0837e39c8fe23a183aa0e880a211f849a5a4972680797bd4ece05681785421529f6e0da9f725b5944e5148ac214c853a5df96a60bd82f2086967213a8a6629d8a822a38cda28693b25e986ee4fc8766823880621287f21c1847232c8f1210684ce3ba97260728e3a04c8155823cce2513945216689c6269895a1d2824e00688014fcd7a659c979a5148b5a3458c9e32c97c636d97be5ee884a3638d5e20793f14ecd79a51394527cf808a1cd8b5a3458ebe32797c636d97ba)) (q (ReplayFast.packedGroup 6 0x1c0a19224f622b0b382fd382ce0a3f5622709a804d365cd3a36562232e98c7d887cae61cd621b0fd84f25b562171fa8895884cbfe21b620f2ab9ed5882c2ce881ca320bf422709a82253dbdf1e30e4e033808f6d880cad21cd61ff1f9886187ec08a1cd61f71fa889987cc82a28661ef2fd8861836cd3a83661eb2b4872d879c01238b619f39f9fa605a611b1d287c9259c11e01e8082259600b7f0a0070479fe701e80822575fc309e9f9302c89a57d9c7260495f632b68d217d5c26e013571326f8cfa1ee8125408c8b22e9900b20888623cd8f293fcc08a7f04fe733b9f913f8cab68014f4b0d98f493f7cdde8024fdb10e9f653f4c33a46a4fbf14da19d3edc8ee5c44fab291a1190dfcac60df4f970d88fa93e0c3663ea4e370d48e353a8cab63a84f7f2dc9f613dec3ce7d54eff0d99fe5104c36210444df0d684dd0e9c3520e943af0d483ad0e8c3520e843fb0d583f90fcc3560fc43ff0d583fd100c35610047071bb87051c2c6ee1c2470f1bb870d219ca3a2194943247894124ec91e24e4d9728f8d950c6ca420c64d9b28f8d99364ca3e364487328e887121bca3a21b486328e886121aca3a21a4edb3bf8ed93b2cefe3b249df3de89dd3c9cf7a3c940133f68011386cfda3864f073f98f0539dcfe639d4f333f48f313adcfd23ad4e9b3f48e993b0cfde3b04f2f3fc8f2d37ed00a37e4ecf4028ecd3baceea3ef4f773ba8f953c4ceea3c44f533dd8f51392cf763924e1f3dd8e1d3dccfb64084a5b3f88a5937bcfe237b4e3f3f88e3d296cf7e2964f6f3e08a59277cf722774dfb3db89dd004cdfa00443ab0d483a9878c5e2877d73e2a0840e00e84e9256c9ba28b8959876c2ce875c25e0ca4d9f28f8d9d804ca4a804617f273a17d861c9ca8615eff2939efd832c59a83257c324897c180fc07280f4f0f0d58f0d3c2c3663c260230d8a0217d2ca4e7d25f472939f457e3c36a7e361d32c5948d7cec3667ce5f072929f053d1ca463d15f030da9f01310c366310472f1bc872d1cec6f21ce4cdf24a8cdd089c92e089440f0d9840d0edc3620ed496b2488969257c92225749672488965200c6fa20047331bc87311cdc6f21cd489b29188991d8c6f61d8441f0d9841d5cfc366104441b0d98419105c366105489f291889d225ca4622548a329188a1229ca462294dc32928dc136cca4a36c4dbb2928db95b5df725b543f70fd973d13ac36a13a433329383310c9ca4e0c9432b293832936dca4a36d4dbf2928dbd0b9c6920b94ee70d88ee50e2c4560e261cf013a0b209682b1872c9c62d58d2d0cdca4e0cd5ee72939ee5871c74e26961c308aa1bf28d82fd86ec02e09361b71fa884d86ccb56348432f293832d86aca4a86a61af23f87cd86ac2761a79ee5869ca3209282fd868ca461d289a5867c52a14e9b25398ced239860c3293a0c13f2c7a22694f1f3f28f1d866cf663ff61972b58b59864cf5a1df618f065819e013618b3f78f1d861c25e04382b1860c8ae4bc50074028a3e4018d9585fc59a34c617b293869e36d61773cd8f1524fc91e24f478b1d187893f2cfde3f2617334ca16f2c289a5380c0123dd8e015c1ca4a5c161070f796e95c4c74a8414f673de8f655b8d7ce5b883c25c44f374028f35828c366828616b82e8fc1859cbf64bf495b24889595efc9225ef4fcf3f48fcd858c98e34a615f2cf8d21856c9a63488b561d86157708881a616615323b9f093aecfd23ae614f82b8ef10b9ca4e09d82e60cd614b1fa8a1935ec61e35e6147090826627082b5850c9ee27c85fd822ca4e82257071a5970584fc88606f60d327c89e2834613b0439f1584ddf1a0bf613304180fa0134ed33fc8ed184bc91e1c0893982dca3282d60cf83382ad7e8c9227e84efb3bf8ef984ad0163d0cfd23d05eef293869a7bb60db28f867283661270b3a0d5848cb0e2d6611f01e80fa7c68305846c8f62286113293a111845c0a6046611319f9eed843c5326c84fef3fc8fee35f610b401900a3bb86c5841cc262256103292868e36d8a160ca60ff3528d462a660fb24a8d4633760f72b28b59258c92228b896183cc922258495b1c4895983bca3623a87ea21160eb2b28bdd049c92225641230488016049600b2d2a00981acb062b2a069839c91e08c8941838cd3e1858d79307cc163078a99837c9ce0ad60db2fe8d99835ca4e1a1a0d309d8329833c0fa0419f19832c9ce7ee60c70b383057d2c2727d260c30b881960c95f7718a9f7582fc9c62d58d3182ed00a40160b7090830182cc23e08d804d82bcff23fb4f5f3d78d7a3f78ff53d6cf5a3fc8f19829c9ce167a031827cfde3d7608b1a482767bb606728f8d3a3739f76365a0573fb8ff240360533d68ff2394604f3538a4a378868236d603309782b5804cb0636c600b2928b3e2a68d4a3058db17eec2660ad5f932488cf27c78a9939acf7a39a5f7b099856d7ddcdce7dacd3a35e47ff1ff8a197d7c9be34a5eff0b883290dfc0760df57c326e8a3225757bf28b8712) (ReplayFast.packedGroup 6 0x266899e26195ee522547f55b947e10b94a955bc42a111956d949d472539843a546652355f842a52c651f0cf9195946c5c23e065172b5a51301f9fdd940e502111843e573650f03ba50b3878e7d941ca722f8650353f844a54655ef11195ed93fca4a2618dea32f8d2d93eca4a3318de9133ccb213364f77f68f0d3f6cab63f664e72d983f94d7ca4e929935e19c866a485535f2928a4e48c86664d7634f2da84868d364a7929a4e593cc6724d764ef4d48dca4d064eb2d88bb9939ca4a293a4e64c4866247e64e72928a4e194865648464e32179ef1937cdce4d264db01e811992fcb0e92f64d702b83b5934c0ae933cb0e0ed51e305e817247864cb1d98909931e38a05564c32928de992fc3b600d8a9992edfa605564b72928a4e4c291fe19b9325923c09e92364b32c583b592bc48a04d83f992acdd23759419929ca4a293865e196864e48764a302783a9927ce7280383a1926cafa2cc6497028849e923527f02b804d499d26649f866e47664932559f61923cb020e9648b312a42d921cbca2a6648304f8c4191fcb323dd8e9591ed1ea91dd18a0ce910991ccb16808646f2918a4e04f80ba071646b2738d31919c51a1489b61918c9c6273811d917c06a1c19f9e056645b0169ed5915c0c602e8899914cb7a1178f09913caba9119f822ee644b2be8aae8f1a445323cb6e2c58c8e2218c39911c0667b564431eb9fd568de44268d852e6bf644314084fe67b643f3008d9990ec56636d643790d852213d9b1590ddb3a1429d1590cc8b222e93b590bcb6e2f6642b02a829290564273088756225472728b87ea2398bce1c988417c4c1aa7c45f631ee8ad20208739085caca7d8413b085813a0136317350a315908c9c204182460ac641f090a205906c0822b487ba1cd5bff118a3e16fac4ae30d570b090895d5b6d70a6cd9abe0f196d95c2dbea0ee83d25c25beb5d883be6ff57436c1831665756f35d083da0f096f15d0dbea0ef9741905c07a04764132268c39903e40e6d4842a637640f10c842660e640b729988210f9ae58fde40a8fd987a10b98318fdc43a8fd640b6399b5a10a9cad901e40610c843e6bb64076228426610640310e9e198ffe3fe9009cba10c98f9900c436112987d8ffddee727843a63563fb63c842a72d63f71119ad93b2cf6a3b2853d8fcc50e6a763ef2e1973d8fae3ea8fb842e10a98a58fbdb1610e98298fadc766b4844661c63e78f9a3ea6c7852a67a63eb149852269263e77479a3614e9afd8f8cae20e163df06b81aa01363db021808e25763d72988c398f4ca32049639728ca3958f3c2da0c163cb27b89f2180618f24597be2445f2b1fe804d5efc9ba5ef430f28c824a0c342738ed827137ddf1a37d4273863a3b60cc832e09c9f290bec2fa27c830d8f1cb328f0cf763a063bf28d83018eec75a06888998edc2de09a83298c0e3021c142270b782258eccb3203ba3af3878f918eac886244486b1f98869889c27288961ef1d1a1ed840c98e84063a727ba3a31a38db58e7cd3e2e98d7d8e6c80228663338cc83198e5c2da18e8301277c9de3ff63933528dc18e3deba755850e6e5638b7df8e2d8e1cbb235f61bb005a1b98e0c0868dfcaea7f7637b475925a0ce91658ddc01a00e824d8dcc08a80b636b28889411efc7be1e789a58d6d1ce8da9251843e35a8dca10e74d6373141850e6d9635b6efa35a791636f48691a60ce912d8dac33a4576367086824d24fc70224f63638669f698d7c01a105635b13f9d6d8d5ca360c163531028a995f0c74a23b87d91c8c72209297c18d3df8a0fe634b165a32d8d1c4e633d63431658d2988cc9ae88c633f04f804d8cec88624563372e18415810cb7a8106333399886d8cbcde682f632b30988958c9ccea35e63232c1a0fd8c7c59636d8dbe8c28d323528d468c6cb062b38a998c5c66a893631383f8db18c3cb6e2a6630b3788d2935ecd3e35e4c2f30ba3097edc01a28d9fb58c2c68a83f8db58c1d2fa26c91958c0cf123a062ff30b8c2a2a662fb2b787358bdc2e206a83258bccd020ab62ef34f8df98bac52661358bf62f852660e62e72b9872d8b8c5b63b6ceda40062df1fc88518b6c26204662d73538dc18b4c74a22562cf09982bd8b2c2620ac62c704382ad8b0c7e637e62bf240884d8aec8aa1e062b7284884d8accae61ce62af1d1a1fd8aac1a201362a728da0ee1faa2a31ce8ade213629f3778d318a6c25e8309f4a82c62971398cdd8a4caee80b628f0979f458a2c25e0af62872d587d9873c26287362831d2891189fcb6e2f8627b1a7832989dc93a89ce19a35c626f06b9f4589ac2767d1626702282fd898ca2608c8cea250625f09d869e15b625b28388511c7c9ba33c871e04941170298115895c69a894cd4e36d4e673d08e65893cbfa366624b02088493d6c7ee2a6478f1e38f5a24e62471d28899890c7f2211623f020873188ecada2f762371fb8a197d5c27a7d5613728da13588cc70224f88223cc8f6188bc86e84a8d99864ca22))) (q (q (ReplayFast.packedGroup 6 0x3bdceb63bd66cf15289a59b2ca5e30e607b1bda0799b1c8ce38266c338a8e159afc2323d75f4f7d38f499aec3520278e859aac9ee9aa66b7198865a4d24edb34f8a2a3b665c722c817e9714e6722c817e0c68e6697166b34d5a6af0cf91a59aaca160c266a7199931d9a8df5699c669f0cf91d58b8dd8a14b9b4168dda366c99d061429a5135ee2e235e6657297a65595cca8e2a186fa95c669b0b58a0a099a5a696e9fc282c5c5729e86f62a186fa71566971178be59a4c0a606c6293023a2919a3c73202282f99a2cb7a1076687021a035985c08698566832988a66356667f08684e9950e54240f667b0ed80c215b6677052841d99cc75263b666f1908be599ae5f647466672638571818e0623fe62031eaa201998c67a180665f0b68d4e180665b2b78b762f6665729c8bd9994c086093664f34f8f5d992cd6e7af6647263856d990c0a6044663f1b58db598ec46e2f9663715a857609b84e998ce43669799fe13c9a4598bcd3e34e937998ac98628666272b68ade25a66232998a822f6661f18792e18bbc61e4694a43290a2ed21acc0205e8869986c1c20c666172b89fdd8aac19a8aa66131018601983c33a44a660b2baa035981e60619b86724c366074de86664d266031d688a597fca3228665fb0fa91a197dc33a45865f3291874a63b65ef0fa9cb5977ca929774edb97b86220fa8ed997bcd3e97b4edb3b685b997bc6228e161878a6a18597ac1a67d162831f5a2821f465e72b7a37194fc74a94f65e302b8119977c74a868a53e7d565db22788a61d28919975e42e8e48bd9962c9c296265d30fa85b9973c2da18f8305972c6c685389d5382cbfe9718e0a31f65c72ff8869970c23a092804d96fc2d60c145a71699cba74e85ae77b45a796f9cae1699c7596fc5b216a9d2996ec6f624989a596dd70a270a21e96261cf263a1cd96cd94a14398b196bddae776881e6344ecb3b2a36996ac9ee28582fd1fec2d61fe814d969c36a0d88571968c92a967c4ea15c659b1f687ce965cad280b659309090c2432a0b103dd15a0d0924d03cc0f200080f584acd9e84a88698bbc2ca8bb64235c2a58a908a21d963c26204082b1962c2427e8658723ca24524fca2224f658345d834243c64bf0d8a4bd913c446913639f28aa39d92dc13e103619326ba1914d7d35e92d426b09a8325919c52a91960db372a0d98afca368af4fd30d08fd1361cae6361651b11ca5197c4c7fa7c4657b01f838195bca36890627b09da279898c9b28984fb72928fb50dfc34e0df4f971178f958b1c45e3e04ea301a8ea1336ca8229d8c3a3368dc17cac8a2227875a7ca60633f38c8563bc922818563702c879a1d8500b1f99009408c7e628a9021439c6168e750b776098b62079d75106c6f25c28a8e29e8a6a33d89ce42d841a8b196362d68d2d42dc4b60b6863a8d586f25c2802629aa0362a38cf62a18bda12a905a41ad8ee41a851e14c9b3941add8278e85266d6505b416906a42d8bae43958ef7759bae1459e3958dc9ce3798d29106c0261be8a862a38926012804229a84ea63b84221069fde95b8d5a95e8bea436863212da57e9608a1a416958f563951a1439635960c2f68fd657f0bca3f595eca8629aa57a2f79e0f1bc86fa28d89022114f5f33a8f5e25058ef12a906142cde0e78e881e63b506726fa3d1416d05a2e98bb2419505b42c8baa416657b28da5696b1cba65f3d00e82b8d715c2ca325c256e35f396e20f383da6b165771678de291a65733568a1995bc59e273a30995ac6f21be8851959c8fe211655f8f99a6213c9a01715cc362295b9f40b833a40f57cf5f39c560ef9b9d903c906957640b903a409958c36e8fd844290145e71798a195c2c9c25c2655f1bc86f604389ca1f3655b23da32b1be86f68ca655726fa55328c895d953c9be257654727389261bda0df09989a5835c59e8375d9b09d8575746ca9a746909e37590d974fc33e4135d2f16f84e9746ca9a3718026012a03674b908a13a9d1a1b386de7669d3e1be86f615a856e36f898e4388d322fd8ee69515d9b1b786ce009a036312907e30d90da36d89ee2858f7e766a0d674e9d9613c9b6d835c6f21be8ba621490ad766c666835904d74fd08a74f907e19a8dbe4385d3f7669b7213c9d3d746c04a13a802680d8c4a95386d61a2907e30d90e22fe9d1a9549b3e13f9d85954c4f213b9b5d953cdc6952c5961ba5d2f813a549746db1a746851674b654b4388dca436654722990bd950d04e0ce902d3c7c8ba1e28f1e321653f06687fa226653b3778db194de42e2f68b7236c6273289a2722506223233a221940c8ee8464d87255873935dcb062df8a99275cd762758d8557bc13e8cd5543005801a07155132c38ad67f794ab00583b5521c40e5cf801a57b545b1ce884550ae502521947211094a93decb922a643530d48f79509d42a53795120f3942550ad54250a83c251655430ef83da550653302b811194be3c22cb652b0cf918957bca627f7556f0cf91f5522d502) (ReplayFast.packedGroup 6 0x7416613086867a13a42eb01382ea984478f23287021e3693f0a7a93d824c05a928a0927b569470b685de7d3694311aa579a4fc07a07da641a4ec5561f761ff2ae84469114d933cda0ba87f897a3646937165856d6a0dda277e85161469b7a9a19a81a4cca5e2c38cf634b413b04e8331a4bc3b602b8e8d974cd3e188a5d1893cd3a893692b85e8a1689e692725e887188de2362a669233f78d4694e4d7b34f8d79a47c6928765f1709d9ee5040c2620409f15a46dfe625769172b28d25a44cd3a3728d91a43c2760ca690b35386455a4cc665a4604b8128e35a41cdaa30f4f7b249892a2808a063de69034e893aa37293a5a3fcad21ce68fb2d9a4ada3dc8121db8705a3ccc5621788d5a3bc266272a1c5a3ac46a0e168e704c83ff2d983fd133c47213368e34e088be4e55d3300a801a0465b630a782f9692db6274ca8e214c84fe6925b63a39a8ea6d885126c068eb14085366c768e767a99f21419a01a38dd3268e850e69c5d3314e852e1429d31901c02a00681118fde3f6901844a10d9825a37cc5693a650b017a50a03b68db04d8f0e0628e4a3aa68d709d8dc29c8ca160cd57bf23f87225ef871295b823a9c8a5c1993ca2699368d32e98e098b6c0a693642b70ada2da0ab6423270a58e8b2a421a33c2428e568cba3285221429d21a32da6613c9a4da31d2e60d191198a0e8b28a08919a30e58246a68bfa2fa8c268185026c868c314b84fe69368bf6d99a761429d35a2ed7921dd9e11a2dc74e1f568b32718919a2bc02e00e81b9a2ac81e913650b942837da29c13e10768a30b28e65a27c04200f802a37d413b273859e0af82b6029807a04e689b01f838d9c4ca361fa88e69c46897026805607380eda24caa22bf877a31a8b31762caaa0d487063c18e89747dd8a6c79d321459d1d762e8926d884f2762689313b84fe6d0688f19ea8419f5c2ae0af823e265899e098a7d5a22c23e0be6887164a1458c7c68a37889be8c7688300a83b5a1fc9ce34a687b9538cf5a1dc07e80d687304b815da1bc0ae047686b67b85126d068670b3832da18cb8a5cf685f334a68233d5a9f6a79dde1489bbda16c92224a8cf5a15d7061078b8a36c68533538db1a13c2da3e9684b1dd8705698c5e23105a536949a6214c99eda11c59e91a684316789ce0998e8e832a17e8d09ee2a0fe4d215c683b289a83733aa0673d7896e8194b8f2e38415a0ce4d60af682f15a8a7699e682b099859a969665b2d48b4683f64a700a841d7d9ccf226f9f65439cdd6439535f271821520bc82e996493f26b893d0b7e4a64d7426b0b7826999dcb8e99d615b857a15937dc30e37d478f26b878d3f8c3563f850e728a90e5a09ccd633d68232628d31a07cb165e6681b2d28d2da05df62020873a2b98d2da04cbd223e884da03cb461d387c9886e21a5d7680b24b824d9ccccea9cc680701280260936653086a6519f9c9569f9680316f85759ffcada33d67fb35c851e35f67f734e8d7d9fccdde5c167ef1faa6019facb561f467e788e88519f8c67290f653f26885752d3c8f294f4b432d38b419f7c1ce5e84b432d08a999f6c7f205347ef2f4884e21287ee99d9fc611e67d77c68a199f4cb1230e67cf07398e19f2c85221287ea24567c76be9bb210e984d4d6c61a4d667c32b988519efc8ea1fa889d9bdc2da9bd64271fa88e621347272488a461fa88e69098725852ca4685267bb7898d6e7ac67b73c18f899b6c7ea238a2d11c9c7269b667b31a28dbd710c7563ea57b75ed9b8a0ef9c419ebca120bf67ab1d589a59e9c08a1f367a30dc9b459e7c2420ab679b19c931d9e5cade80b67930078a6613a678f7d38146105496b0e09fc609289699e2c7024724d870228d859e1ceea3a5495f257a21e83c678302183818a9c8ea8a9677f0da836617d677b021a6099ddc54e36d67730cf91b5874c6968b5857a87486099dbc74622b87819dacade2b681258ccc8ba1d1817e8cc67672b78bdd380c4d638061f723aa1f59d8c6664c960cf29c8bdd516ca3686f82ae8338a120418a6e516675f0b6a75d833e0ce86f675f18ea3559d6ca263d7675728483059d4ca8a2f763331998bfe8cc674f7f18851884c746884673318ca7319afca269af674b23f8712211507702f90759d1ccb62f9674312484018a8e2a2211673f24088499cedfaa2ee67371fa88ea21367332ea89d59cbc0ba06c62af22ba2ad9cac33e474672718493758b2e41e27082425c282d60b4872a013a1328b267231c489ba81e80fe1f3671f1c497be95ba6a31c8a6a2970671b0b6a3559c5c6469c4cbd2213670f21f89a59c2ca2a35f89da20867073f38ff99c0d70a96d824202082ad9b4c7e69b466ff4d08c264ce66fb7f982b99bdc63e0c266f31a5a2d59b8cade1cb658f27282421c8a58e5c286f29b866ef85386c59bac63e0be66e71d288f296666e37c6a41d8e1ca2a18ba385838ca2a8385d477519a821429b799b7cdfe38b66db7cb8a191dfe18a1df66d777f881e63766d322d8865)) (q (ReplayFast.packedGroup 6 0x3d0a2ad81ec7da1f4871a81e6ab77f09fe60446ab321f8c3daaac68a1658de2a7f8db5aa9c2428826a9f164a2cd880c08a88061e78798155aa5c9be7e86a930d092e5a97c69e36f66cba9da23e0ab627f2dba6ca89f63db8f6a37d0b0c2c2182661f7b885716f8dc0a6aa850e6f8600b289aa9d55bc26615c867a7b8486f21baa92371956e802aa5e98792e5aa4cdc655b886e80289ce4c0930637292fea23a9d3099a831a23cb3e34c661f099a88e15d630729189a5802d262465a9d247d82564c0886e4c18dca4bfaa5e4b9a00a8c1aa924be600ba7491f621b93064b68672465858a4c08dca4bfaa5e4b9956e26f8a32aa5aaa6802867a987aaa9802d5a68029755aaaeaaa12d8121aaac6ce5d4600b248a009aa9c86e4c0930637292fe55b8dc682f6a9755b8dc6038a0be4bb6a93162a26208c8f6a383828e038a34a4bb6a6308a82f9a74c86ea97a1264b9684b04ba9d1862ca76840c4ea15b4fdf19e86e921bc86e4c04f3f017a84921bd56e371886e34a89c64bba162349aa9646592da49880e23cfaa624b9a04e84092e247d8666162956e3f78b0e0ed868a02b97553f7d56e1a285753cfd56e371886eaa48d2521bea964658fde446886e035926121bc86eaa591963f7911aaa983464b99062417956e371aaaa36d8d4a3518f3e4bda2fe2b38d32840aaa13cfd56e371885a0ce8c3a47d8b068408d3121beaa62fc8fde446aa9646592da55b8dc682f8c264bb92f626d874605e88be21b8f3a3cf8b3a862a2621e292fa2c8aaaf26f8d31aa9ea964658fde4468dc636f8346aa99195aaaea62aa9d2e61a3aaa30ce91f5a7fc9c69968d313f7d062417956e371a9fe2978a7633d89be34c8fdea98a31e4b969ff55b8dc6806aaa24b9a9fe1a286e9a7fe01aaa892e681392624b6aaa64bf92e2aa591961629062417956e37186ce36f8db61378d4a351a0fe30ea9fe2b9a0ee47d92f21998ba67656aa7806aaa212d92e5aa8d262aa591961629062417956e37186a6a98862a82f92ee038aaa26c9a95a75f83c26fda4d65d46aa35c18645aa7c9ae2506a97371956e91a905e418a87e2b3a322aa5aa621a292e5aa6e9525be6a9755b8dc691aaa93418905ea566a8f28daa8b23f884d8c8cdbe8c88db5a9ce92291a556f16685964b99196371aa72a4a956daa1ca160ca6a832818db1a9fca1627b8305a9ec07a0936a770228731a9cc596a9792e51c9ca2e1c96a6f0a9829626963a30cb8a168e8478f288878d814e0520a3496b8068969a9ac33e4b96a67206a44da98d30237592fda97d3023739305860e1824bb6a5b2b28c8a2f76a572aa876a31787069ed8b29137cb6e324a239003c00e1376a532db8c922f86a4f31a877a0f78b3537ccafe0f280a21208df1a92cafa2cc8f8680384860d44e4f3158b02217818a3028eea3934def0d581360268ded762c3ce762647f00b84e9762cafe1dd805e2ad9d8a0d48bae91f6a473dd8b3181bc07281b43ab0278afe0f383a90a6c0aa0a68111a90df621eea58a04845d717586454b5ccb24b56a3f2bf8df1a8ee67e7d682fda8dc0828be6a332a08ada1918cf628c82da7fd6a2f20581ea45044cf1b784cda8ae7b62cd6a2796d8731a88e98a9366a0ba82893da87e2262696a1b273a17e81f8d2988bcc0288b6927276a925a85c2ce86f6a1303389ce0ac6a0f7e38d2da82cf563cda2ada81e16e2d64f5f28989ae3d749df34f891e277a325a80e0b20bf69ff7b9898ea1982ce09c81a68698c3aa7eca5e2c18cf634869f7271a1a1873e1ce0af69f328d82ce8a682fda7be2ca963a5b5a7ac9c61f665cf2218c3d4a1ca3697351f328da75621451df477866619a91f1477d1de19c9285a79e3ca8f3511344391163729111a78c9a61e882bda77d2ca19a867284991dda76c36a0d88569a75cdca4b1684b2aaa849a74c1e605569cf8039f8a3978a5638d69cb266898a268899285b87a22d669c772a9c1e12099b1a70e9c26ae83ce5ed69c30db83da5ed4df337c83a55c9dcc61dd9725a6fde4272d848670a69bb16689ce85f8d2a2b3a82589bc26289b69b713c9d5d00cc03200f81b9a6ccb6604c8166a6bdfda0fe69ab24a84e9a69e6ee43969a302ba4d9a67c23e0bf699b0b682fda65e5aa370699305081b9867c446867a1fd7e7df9e059698f1dda45d837ca4a837698b0989f91a61c81e91760cf297a0cd9f4c9a67c7a7d1a60ccc6131697f0b685ea7d3697b5c1a977a18a3ee36c697385b9f3ea5bc9be1ce525f4978b59a57e95e7ba9e163139e19a57de1e78b8c6a78d660f983867a4c3660f1b6a88e468868a4d28686483a95e4d18dca4d084b6983695fa5792da18692721b6a88e46886ce1b5858a763695f1a1920e1b6a88ea57696b035828da59dd8e6d983ba70a696326ba271a57c4aa98391a1a56cc9ea48695709082f9992e64a7b169530f483c66ab62e370683ba6d45a5337293453efda523efa2e1a53c5326bf694b1419d1d741dd0613e85266c05d076c9850e) (ReplayFast.packedGroup 6 0xac88ddeac76b2787f9479ac5d56aac59301ac8eb12ac78ce2260957a348a15e32c8b4a55a8d5e32790d63de6b1f12fab1bac486b255386de14c9551ac4d576a8bab1255aab171119479ac4d5761ac954e21b8d0255e630f24a89262b2a30dac3cc92ac2cb6e30e6b073308d31ac0ca0a27982fd1acc92a145852214984f255494ca55d954a74ba67e555aa2e55a947a111863e18e86b24b9678728289e60c15d2f24a892e74b662b2808922279a2a21cc48d7260a62917ec70617e88d53d3ca362134c0b0778c0938ace2a0564e4f0758e4d302c8123d34b032c0a4969e18c093a4c85e9258e9239281898f1cafa01683da1dea3c67b56af30f5a44da6dc526a6d6aef26ca271a96c81e57d6a2f2b6a859a76ca5e2988c35a75c81a58065ff248a5fd7b1dc667b183ce5f9612f26ba12da74c5527e0694b28da2a1919d3b6233914569cda726459e822069e95903c76ea8b488f29189922238a19747ddc2789851e7ae5a7369c9eb2205993d69cc8122079925680cdb21a84fbf3ef9a0291999f21499a71741e40e7419d1d903e94a90353f330d979a4fc62fb9f28919680cfbe91985161479a017fac7668be45eb2da84869239fea0fe45e717a85e5a3cc05607a80ed393c0a23934f4f5ef876e7e68f4ea3c4e4f127812e39368f763a9b5e1119e35a36c7761c263ab329a3a9968c492a36630301da3018e8c68e8e857bf2ada8f540dd0365ef604324ba5a17edc0427ed4fe310e8fe11c3cac61c34463118a041a53cb6ea96674711ca74581bcabe81b686f01fa86d715dc560124b8f01fa609052c14a2e35f6728b9f658cae32a012655b9568049a35e02229c8f09856c04a8565fefa769fed9a6c9fe9a665df24aa5dd874cd4e8744e0b22c8e0930bcc2e9ec66c705ea6c5968c9969686233288a2317edc03e7ed4fe32d98fe18c9ca268c9674b28ba7491c3c0761c3686b2c3a4698a5eaae33d4d53354a2959f9ca3628ca02d9c8c1327e763032b1a3020df657302ba4b1959c21a251808a09365632ae9ed5953e3e68e2a1fd8f9c06620681d6057422317482227e363336cd83ce6aa624f14285126ef5ff34b09c07a7592c96e7cb7a19d59c32a08a6233d580b92d840e0b8832d601d80a60684fa60159532aea45942fc7661d8508b375865e893504f28ba7e5367c92695c41fb1bc86f61f281fa1f541b7300865e367404b012908a06d90e21a5804a42281b64388a8629ea2528b58dde30e41b76548a863628a7a06d8c327019b9e41390be010803641f81c605f99c1654d952427804a19e908906dd952427804a422867a654909e7018d8a6e7904e42f8a860108a7a00d84b606d902e05d907e31199c319c99c1701d0be300907d654db9e41390be43686621bc9c06432970a6545c0734e8dce2898cea7dd8fea82ea43e41f5b9f012a08a4225b43377a851673cba66735a2b27187d51e2cb261e259a328ba54d663cdde89559530cf903d55bdbb264f842a73e50470b2a331409c69ea35491f1a7a17a09da721012c04a247909e40981ca849a541409d02e55b902643884b641154c36d0a3e613e850ea1a50472a18de229e8c3a9ec50371bc86fa28da565409c91e409909d40cca2a436502741f8d8a42f8c02409904640c8596abc503329e8a8631185a2010841e01290be00d9032071817e66383ea12a9035411cd8a29e8a86311804242f803684981c63008a861688042107859641182866689c92120aafa7015047300a1262a185a2010841e5309a2a65483ea05f84aa41154c38498c0236285a22a18a8e356904e436817e5309ff218799b9409db9e84990256e7c04a6e763f7958a3f5903dd1e837a94e74160df747851e7415ff31be8926783c2f27fc55af33d8d2555bc91e427404b247909e1688049414cde236f404b1678a8e0128a7a00d82660eda59d277cde616789ce832a9d255ba341247eb02413aaee42f8a3a1bc903e41487e6436834240b95ae434a40e42988ae277891e5c290c9247ca2a247870226b8a423ca8f562088d5e24e49df28a82ca1bc970a27790c956bca2a1bc90e63fa970a290891e4325053ac0904e42b90524349e0e0d0902d414eaee40f8c4a27390be2a189261bd8a7a837a54616690e230c8bf656b85824146b03abb903e293a545abbd0daabb9d3e373a1aa4386aff3508bf63666aef0cf904eabb90da34fa55dabbd0ca26faaed957c9b218aa6bd6d0e3e695784f61429b41abeca7a00d83b5abdc1ba7d16af329e803609d86860ed8575abbca4e09da5b9abac22a8325f8328189fa2694bb72d88aba2ed9f829164c1360b987610b98c5303d34a1939379295cc0e2958c11ab9c46a8066ae372385b27456adf3ba8eadab6c45a12f4e4f2d88e4dab5dff683a6ad32a9877681b6acf2baa825ab2c4569446ac72f98b6e2f78a5e2b7a0ee30e617711b9fcd49ae60a348519ba9d82fd219c7461c087e69dba176219517b466917a0369269466c0d60379199ab0c2ce8d56abf2fd8d91aaed016)))) (q (q (q (ReplayFast.packedGroup 6 0xa96d3ee37393e9a77c9e607f8a0a5858446542a7820bf62872b0961e32fa28657d944e58487764ed62878a1944a57e877a4ed628752794561da93b5587cac25839466587949f1db93b52d0c1fe27984b231281f62828cb6324a45232c80322d08ae27f780860bf4b4328089e62118b42525941e524946e527876e0f6929d2d0cb4221b842a508950a541876e20593b52d0d60e54a9466587964258a842a1db83da912492b26989e607f81f62828a02248a5ba7e0892a2138cb22b787da899873924ac4b27c881f607faa5a24a91128a18032a77843a10a951524aca0224a89223278cb22b4a2861cba02e2e480222d06a5b12c9f2207f81f621b9262ac687da3b98cbe46c628724881fe28089e621384b207d8f0a298a2861cb69df50794a651b842e21b926252b83da32f949da75ca4a2918c3d9aec0569ae696f2b49f3ea5b89a5a6ad31e4d0a87b3759345942c9be26964bf28ba1b592ee77a0be633b15489a54b7cc9e1b692dd0c8c0b60c8631b64981e65f1623f27187cd840dcda647842a6e344772b884767b760633518d4e98da7b22c583b600b827a84057bf3efa67e741578f5e39792357978555edcb611f9c2955dddfa55d9d35307cd463078dbd55dc5b272d55736d184f66c8554b9de954952ed4ba5be556b2e993a1558c9be5588cf234855632b48ace049555f28589ee26f9f5e34c8b063f9555b1489b05555c01e04655532b38d31532ca4aa0aa54653254bb52e9c1d553e1320ac554b7f18aeaa1e5533021838d538c4821249c25532ca06292826616689ce85fa9fea9ca16ea8654bb0f69aad51ec92ea6a542f2e9a0624394ac32b0aa5a58551b3551952a0ef9465450c3b600a8c41249c92a249a319444c92226489829e5a6e202087d92b0c816a7545077f6815d140e4ba3aa403300c94e22b0846a2828a0624a892e444850213a8542180450300c94e22b0846a554954a00c94e21408506532a77a55d511300c94e22b0846a554911255d851e553511300c94e22b0846a2e7ca0a279a77a0c24ac300c94e280695762b080329e094e12b0c0325388a0a2798ac25588ad6a3a83092b0d4ca00c94e27c8955a24d8ac226589820ac89922608ac22c887d650b955a1dd89220a091b12b0c032538a57a00c94e22e7a77a55d8ac2553846a14795512e7c0325388a0a2798b9e2b080325388982944a516302caea34b4ac300c94e295e80325388ac228289e62e7c46a0c24ac301f892224b829e09346b32ab83c22bf8b3100cc6b25538032431ab01210c76604840332808992279898250ba33a51e955e00c94ba0778ac22e78aca2b4956a210955a1f388121db91412e7e33a50b8b9e0ef95322c383622b086b2553898230284ca88f8d0a8d04c0b32c8c9e3de4b9f2b0947a557942e00c94ba07791092b0d47a557942e00c94ba077809a0168c0a1d98b9e9438ac12e7e33a260899251e8c0a1f38ad22e784b2280803222686b2553942e281892a24883be88f95322c3854e92f83b636d801630fa02e2f28b91302cb9e12c947a557942e00c94ba077809a2648a0222686b2553a33a01684222818d16444955a1dba50a0ef9532153a12236d8aca30f956a3029571444c6b2553a33a3429576248a8fe022853a532403351e955e8ce942e0168ee654c83be0278ac239f8e1e00c81ca03980ee0a087661db94ca556808a98a403350ba33a3b995320ef91120168ac23a08e0639fa0aa51e955e2e784222818a0224a892624889921328cb2327956a55c88962e48aba5efa8de00c8b42556880687a511351e955e1ac954e50b8b9e28186d61b984aa12b957a36d81f2444547b1ac954e8ce942e2828a06330947a07f8ee6820953255583be13286e61b78db6180a9de49c547b50b8b9e1ac954e282899652e947a1b584aa0c99556076831643d547b8ce8cc2132942e52ea33a1ac954e072947a04baa7a0ef9532151954a1ac954e1438d0a55d6a7b50b805a2e784229318ac18ced5628ceaa7a50b633b50b805a0f68ac23a08f7639f8e1e7e98aae2e78422ac5955eac495728ce80ee026809e52ea47254c633b329876651eab1e201815e04b94ba07fa339ac7d42e1dd955a1d9ab1b248aa76ac06b131ac954e50b805a2ab83da2b08e7e3878e823ddab165578afaac6ab1255a8c4e2cb6b1b2beab1655780ee2cc809a31694ba55e81fe1b996b1ac5c77a03b809a02794ba54ca02291c8af655c8c5e2cc4caf2b28cae2d66b1324887661dd955a20da6e12b0cb9e10886b25539ed62b08aae55d8d0a5586a7b07994798c3cb068c3623f50b86b255383da3459561431c92224b8ce70a7aa792e7eb222e78cb6ac74b9f1ac954eac6ab223459562ac9ab1255aab163398b9e431a23dac9cafa55c8ca212f4b9f2e68b622e7957232892fd431eb122b0834e2488a5a33a90c588fc6b2553ab1aac88d16558ab122b08a0224889e639c8f86ac983c20f6953250ba57255c8c4e2ca8766aca8dea331955e1da955a020a2a288f6b2b) (ReplayFast.packedGroup 6 0x6959b2a1429d094eec1a689a4c134ee9c8e304842a6ce460727c8605748c9c20a7a919510d4427489b221499d6d510d4426d1850e77758a764e851262962a70278afe8ec48f71be88f58a1c9ea27c814d89fc6f61be889601261d7869889586cc98a34861a757b814a226612f288a12d860e1824bd48f71bd88f60126063818a606483866a4964e633988319867cd8e4d248f723d889985ac40e5cf802a00e8a722a083b613a856983dc9ce8d082668329ee2a4d60639819219811c07e945a37e3495a176859a1a725851271a5a176859a2e13d9c79685c52a13e9a15749e3da0494edf8588575322cb6e3228edd55ce8ca55c9a0572ec98a49754eb13e94e96a7da9e699da66149852a6815a67699853a6d15a6b7679a5614e9b29556da6a5569a3d69ac4f213d99f55f3e162a4d561f745850e775561b1f9a231585d1de49856132c3a92d581c56a2c5a6790b8c0a606f81ba0b8a1d690155e3816a4d5477d1de19e95e1580c6daa1055e312a91de1b695e2a10a479578c686477553f29da045477d602477953e12a84ae4a192aa4b1a47a49ca8ce28a8dc647a92c24af8ba633a95e234e97ce836560382291dd57eca1227ca74d47bd1ee49e86724b3526749c91ea19c92c9477d53e1b8859647782fa499808680d8a5e99e8569499c08699f8a6680d51df54f859657e8de249991dd57ed53e1b8859657e95ab75c9b4a56a85261489df67b89a6957ed28257dc61e4b155e337892c956add726d284f2749553f16586421ba550b8188db5499e3b609d8332766a18a80851df4779265536e16a888549f2639ee5520c1060ab54772838dae229546305ea22d516d45a08fa2a504ec25e04ea1d5517ca2e8b742b327c89ee15382b1515c2720b3a1a5513d8b26c8842a71f544313c84fa6ef523ba30923a510833a4895443a30834648e5423111a54d507d41e5089ade10e9835508c44610b987d507d8fa6db842a72e53bb304843a1119ad54ccc9c6377a1b14b7c5821b1523ba30913a0cf90f5480cc4e93a51c32ad806a1c151b304f81b92d0c08298a492b24a865e198920124ad33219692390acc54618240f32698a0224889e607f892a2d080f20ac946e8a493ba21342b30ac91b2022ab0146cca0a27994420bf42b307d941e07f89e628082b20af808a98a91c21f6884e3b9a45251d80320ef91b2498842652086de12f51b328289e646c40f32d089a627981fe07d8a0a28092de201884e91480324eeab02022a62a1d987da510827e0af80f246cc4720c140f33b981f60728d1603c9422519842a21b40f304c805603c8e2b38a8e1503cc05603c80ea46c809e21b842a5365443248a8094eec46e7c852eb2ab83da7b552df2d089a627981fe07d8a0a89991c3248a59a98a50c32da84860fe4b4324a81f607f81ca2698a02279a5ba1f388468a18b4257d944e43084aa47096121dd92de2b092ea58552df91480324b5a02254f83ce4ab9262586842aa948ae254252d7297a5054abc3ce121a6b9470c4aa07f81f65138a0227988461f391c22b08aca4b5aa5258651c307f8ee654f81f651392de4ee92ae03883c6470859256a50c307d81fe2698b4251395f696e892a8a18a0227988461f390c24ed877658493e607d81fe5138ee654f95f601a8a0227988461f3944258692d65858c52587944e34582be56a828a0f191814b5cee654fa45200c944a542846e8658a724b5544b04c83be10a85e9510c1ca2c1a19654283be867a0f658552df07f8ee654f81f651392de2c1a19654283be4aa52df280889658693de2ff9335430c1f607f89a62d0944e57da5ba24aa28628089e621187ce05b8a0a2488ac220790aa43090a24e092de51081a206681a648d833ea8091b5510d32e4f1a27e38284721af95c14b7ca02225961a4f18bfe4cb50c3914803224887761c096124308ee68c3953e58684864cf50ab4f487025014b4396e89a624aa28607f8a02279884607d87ce282892e5188b42510944a1de95fa42a8ac222b88c64fe90ce8c3889542ac1f6512877a57e81fe28089e621193e690c938642a93de22581a64cda30e48f96021968c6e57892de583544307f81f628089e621188161db876a51593e607f8a02279884607da4324e190aa4f7889606993368c3923e517865a31b94424b79465518c4aa96e89a624aa28607f8a02279884607d87ce2829462527a99e583549f21b949e2b0a45200c842a8f89505527d3e64aa90aa4ed8b2631b8c6257e96028c39605518c1f6205949e4ed876a515a9de51993e642a8c6e318945e8c39461a77ca0a279a99f1b883058a1c1fe28089e621181f61f38a0a24b949650794921db8b4212a8be652988124bad3ba4ba8baa4ef4b434f490a24e0a4324f181a68aa92360cfa99e46d492b26989e607f81f6280892a1f388462d0a286525941e5299492204949d8a1df82269892a07d81fe1f38b4228089e621184b212da28621ba9de2b093864edaa7a580876e5176a7b21b8dc610e803257b8db2)) (q (ReplayFast.packedGroup 6 0x3890f943fc12243f979197bd1be9e291b591dc3ea465417b05eab95466d5da577923a3edc9ce85fa0ca3a38b56a88417b05e95da5778fb648ea6b212c91998b0d386a339381466e97a72d919a0cfa5fa947519b4c783ea4b94fb7273a67a099859a8329ee2ace417b486817a12c920e97b91f505ed23a48f921a489920e1939dfa05e8c2668089ee2838a163eda0b6466a2c248d417705d8216a78a34a9d384b691d69e38189dfa8d2a74e12dab8645d4177085a9e212d8175277c0da4a7417727781768db647791d81225e4ab9a0ceaba30389145ae6d0f203791b5a78e9e208562c38b0924dae1c6d60489d8e0a2979105dcc4a9ec868a3099dfa12d81be19999be05d9129a78e7b230984b605ed20e49181be43d817a66f68cf8b0939d8dac23226ca3699fdc42a63c666b95c9c2998ed67228665efa5ea5ed84fccea79155d70438e8d203c9cea334217085826657695de273a17e166a172a78aa19085e13e20382165759256ae69e3e48f925243d88ce2029e25085c80e84f8a4212a8215575c4aa290cbe6a649e3d085e36e8d6a63a99a95d628a8ba68e79e3e3fa8216290663b454833a46f480ba2ca8cd085e5360858adea2c9e122029e25203e13e98e98f20be822a495ab9a78f923e94d8ada2b7821678490662718816203924e88c923598ee7f684f95d60cf91be46991d247390e62e98a2a98e67f7489a13e57593864e893a64d5956a28aa39e98ede3e3fa8a4294d8ade63c880e784637b28aa7f548bd2222e9922d84feb9684fa37a12a8be58dee37a8d6a6562f9a63a81893f277e9e422fea60d84feb9678fa99212aab868dea35a8189dfa9838bfa79098f207b81d2789a13e66f6b9f7639b66a5983d295c9791ae6d2522e9923dae1d1624548ba64576993ae19412a6493e955ad56a4e16b87ae192fe2e992f1ae5c6a28189df93a7ca663a76b932e28d59364c8b23646b8f62d9b261119d81ae2c4224a483729e09b65ae1cbaa2ec93e5ae0e76aad46b7f34e954dadecbf64ce6b7795e838202182ada0fe86aa8661336d684f274a53af4eb8baa2eb938d4ebd3ae2ec93894e6db5e63a842a72c528b21382061fca131174c59e099aa9ea6ea83e85f45c717185d215b5137276a23143fd28a43f80e244d528b03680d64a253234c88bfa2fd93194c8d39a300932184acc0222d817a84a6b43a2697919addf5697c5c579adab42496417705c81769bf48f701281a623d9c55a40c81e78f68db03680de46468d322ca8d1824c3be824669b0a7a699977ca8e9775f2b89f9f29480caa248068932aaa8d9508c12e50863e7111a3e58eac1fe8ea60df15fa0dd938cc5e93864ab92aa9016e7c3cea2452eb01692e9470c81e47044671199b9da9cc46e8f85fb700a9fb5a92c1fe84f5f6fa8b9f6da78c9caa78693329da931a5cca5ea5c68d3375a8d1a70c3cea926947377aa719afc63ea51669b0a8a699977c8f297763e704ba3e5303e92630364e3124a4e17efc0cea70554f26ca6bd2c0c85e1278b01306c2265534b932409fbd102cc1a1028b919eaca469ea659b22089a5553c25e830954d666c6f61bea59945cdd867208492666516f45c864e45b681b26f8cf2a0649672489fc22596b735038dce5026ab7248aab5adbcca67896b6b309a5397d9c9227d98a2e88ddf2e88d6b6726f8922ad9856daaecc02aaea43d7fec9229da9ff9ad9e93a15e6b634f98dd64fa6b5f8fd886dad6c89a0126b574dc8dd64dd680f23fa80dad4dff62f7486726b88ae21962c31c09e1128eca3a8b06b4f3739255ad2c5c2173856dad1c7de15d6b4319786624836b230978a4e8bda99eac8804dacfde166d483c270665032d589c6940692719786564c341b71978c0206da92690f6b3b1f785717cdcb127cd500725b9005acdc26203e82bdac8eb22a624f5b9218717212884e1c58f5981fcd2a81f8d31acce3622506b2b2b2a12192ae4aaaca6b2f099859aa6e856dacad4123739415921cbd69216b271d188ae864621322ea2110e4c3921055d9b1a79d99aa1c98eaa16a572beaa55aa1ea8636d6aff29daafd532d4ca36c6b232828325ac7dc1e3199c21ac6c2022126b172b49f3ea816b132718d21abfca8230e4c832c98c811e2c8ba1e26a7b2c48b162698d1a15d6a531dea2a5a80d256375925131ecba631e69df2838db1a67e2f606b804d3fbcef22e58fed2e4c7f62e469932eb9301a46e8ca2254a7f29f8a8a30e68cf085a535976e5da24468cb2838a1217f68c32c18d31307cc1e36d6843a188db1a02c596378950b1a295099d3cde6277667b166a87d981c10e2d649df16789cea2389dd85ec69e307a17996ec0ce3a3621305fa211277c9de83d4c0b2b58c09966c8a60125d1f7479e2677085161469b969de9a8d953e54e9669b56112983d966c44211198e1953d92a6e6843e78a65070f096f593ac66eabf478b26d80e21e25c4302f8992286888ea644c233089c418f6c3c26fd63b35e49b660f69e318b7c43a5d95a57) (ReplayFast.packedGroup 6 0x1639b9e108a57a8295b9f16384227909e3e9b69b9e72d843a63c66df1dea9c16e7d79278f8176201838a70a9fce78c8aa231383ce6e798f2015a9669ed99be073812e9b7696701583ce28b88327f49e261d981ea8a967b757695deaf366db163a0a778f9b6680fc44663c5b9f5e4a7b6784458f7909e3e05d88061639e324808f9a3e79f8a7e6a0a66e797929b69c2a80f9cb6430813263c603fab284562ba8aee7919e1280fa78269d66db01f95da577838a02b9cb63c399be07da022990811a09989ca8165b9f8299e4205d88064808fa27e98f9e7e682ee3e6a00e57695de3cf9e129b69c2a0f39b9e0d4a496789a9be12699be20988321159dfa179a4b59b6c176201838a72d98f204c805605960a78299e41913d8f281cc06681c60a705d88064808f9e7df9b663e89fa63138b628299c2a0f0a1fe63c60a76d992ea5e4817620198f2019a44e05983d604b9d8e66f8546a4fa8bd163de3e163ab4263c9e4205d8806015a0a61159fcd163de3e79081762019b6663c8066163a0a772d81320598e267e28f0e93999be3b9a9bd163db6605d9e4278f858e5e498f201988069349c2a82999be04b8e4e0599e2638b82021f19f7e048a1fea598d0a0a79e4614e9a75829c1f6029813e9a491b29b6a4da04681228928cc282984c92fbcbeea376bab1678121163db662ae9e4263cabaa1639c29aeac05a05d88060efa45a39f9fa6aea458f6d9805a2ae817620195da5778ee62c399be0eda84a07380c60308e2ea5f9f7e789a1fe33083d24979d8e2b3858db00c422a5366df925a6de0566bff2a89202a5f8fa20019fa60586bfb7f19e11afdc4220e04c9b1f18c99afcc29e9056bef015812e38aa895a8aea2a3cf67b7a2e8f3e9eda499afac05a93192e982dc11a029a0b5a61cab6a616be71ea9fd5326cc9aae56be32ab8afe1ac8f863e2a00e39d83a60009ed5af7c54e77e6bdb33087c69e2649b313a499ae2c0567e98e1eae281558ebe8968eb8b317ebc1322d99a762ee80627eb6bd70f086b28f0a1fdaf4c4227c86bcf115813e3d26bcb2b8846e9446bc7108a579aefc12eaef6bc311595edaefc1d69b26bbb1408f0d7e7c06a7e78705aedc1ee7896bb37f7abaf02182f9aeac1e605a6ba707a88169176b972c1a195ae2c00aa3c6a2327aa755a63db6204866cb1daa6c9a5fc16a7eaa8dd9e2c20224666cb2058aaa91764772a8881ea6362c71088be585cc13204ba2c672d60b707499bd54fc7ae78450ff5e49b668ec83be2b2a12270a458f151a10d085cad287e830905dc2168228175085c176085953e43fa4769e282da82d95da57784b29b29d8e82fa172163aa2228c89bea5f8d32327a9be15987dda88c33ea88458f49c858e468617382f89ce099a17ea0aa0ca3a3a1722699fc2ace8cc2327821a08f81f67ca87619b2c4b2166833e947ab9646260b74a4a0b612cab8982ddd8e82fa0b68b0c58a46a60b782da6ca8b06b8b4b9854274dab8a69da8be144a01a7916b970dc9b66a97e7820be678b91d90fe48991ea12ca78a1609d8d9e2d1f647a854e70a83726d9a57a7f397920f39e318b1e45266f553f05d821612d90fd466cb3a84b50ff43f9199290c88652342178b1817629098f20b684aa08581fe07d83069ba9e2628c953e4e1923e0cf8e8e46f553f205881a784a5e678f421705da2c629084aa91d82da54f9706085a78a0c189ea28ca5869a39e1297b833e4e1a8cf4e787024e0678b57695de099a0b616689ce9bfe9baace66b30cf91a154fc64a12a82da494920e48991ea5c1925a2fe9e42a76953e9ac917616386c63bba0ba42292559ace41e4938cf684f92558b1e2c605d647777ea4765c19c569e693a991dd2265c19c558b1c4ca43fc67a9524fb716486e905ecaaaa70417705d817a9ac8fb609d9f467b984b207da4b65e498f20be9cb643f9d8e0a291a291d91a543fc54e9e09c2a6d9842a0ef92613edc2767d181f63a349df03589dd05ec1769aca6fe0b395de9e2a8ce43f8c0e05e915244b91663ed90f2a979cb699da2c6a29ab7a63c82fa78f8a6297f881e8dc9e11a97cd4277e910a1639d8e1b1854e3bb9c2a82e8486366417b43f8c0e9e283463ed91be46991d6350817aa97ab9505ec16e05eabaa47150ff9e2a1264ea93864d5913a19a8d423ed91aaaebaba643f6baf05b939605eabab84a897a88b6ba744eaa5f23baba53edd5da5778fb5a33e26a05d678b84995da5778fb69e266ff9ac8c4a05da1261a7891ea979dfa309a8ceaeaa6fe8ea9e259bfe6fe193936622d93699bfd33622da6fdaead3864e588b6adb6ba705e9e25ae5c122462ab9a5e46b87a2e9e31a40de12a4098f1adecb8aa29643390c93c623193dd9acc1760b3a6b289e82159acc1764eea6b1a88e68e97b9e11a78c8c645468cf44e912e19391299e2d31e44a834646866b384984c9085c21630f9e42500d4022feab79500d4022ff9349085d3fa5058c3e7908c024d0417b07b98f105dc21605d8179448d122))) (q (q (ReplayFast.packedGroup 5 0x72d9dfa11585e68fb431f08b8ca605d9e3e0829e3263c8056326880657695dea92a5ceaf09cb67e18e2e37f9f9a0d48f3e11f9e1277e882620c831e36b8a196e7c22e78f820a78c98f2326a4720e299be72d8136073a476afe4c9b0829e3208b9b66326a3b20f0a669326c17608b9e3e63c8066111880687f8e7e7e9a072059816a72d812a04b8c4266fabb6329aa4a895a5cd163c0ce2c5a4720ed9f2266f8096784a8ba3cf805e3c48e2203b81ca077ab6e130420b78f822e05d8c9e2c198f2082a196326822e2b5839272d8b06327a1961d9817620180567e18e2e7e691c2afe420b6e7817608b858e70a98f23279e3e2019b6611183be5e4820a72d847a2d9a0723899f8a38d99be07d84c1082c58e70a9b9e6d983be5e4817608b98f20199e3e111ab9e2c18c9e201948e82999be7c380a204b8b5a0598ad238b820a78460a752387ea5e681f60298a4204f84ca06ca3a62135b9f05d822e1639c2a63c8b063279e3e6e79b662b5a1960e49cb68298c9b5e48c9a83ac7ba21260a705d880602780568298e2e7e143931158b860e460a71d99f9a38691c2a3c9e121ea9e256e7c17608b98f22c18c9e78f8806111806687f8e7e7e9a07205a816672d812e52399be221a4be789884a07a9f625e4420b01d8209585d616132458f08b8b06327817657695de0ed802a03180c24978a622b5a9da30e97061faa45631088ea11e84c108bdb9e78c858e08babca5e4846e05d88067c898f2784a8ba85c8aaa917aba60729e2632e84c16e7c58e85d822f6d9822e8fe9b666e7858e05d9a7782881468d54e7778c817620197928ec81ceafb877aa2e8836789470f02681de062422f6d98176201822e78c8aae1c39cb639d9c2a0f098f23e5e0728e2a44539dc58e7908b6a6e7817620192620f59d8e63ca17281c8e267e283fa123abdd0d3c17620192ea0d38e7d1c3db6608b9e322ab9b9e1639e4291499be1c39c2a0f0a4963a28e7691198f11c3db6678c8aae05d880657695de3e5a0a263c801a00e812a019816638b9f7e7b5a3b20f59d8e15185561f7a8be0aaa84d08bdb661639e4205d880608b9cb62da870ea6f98f285ca9ae81c470f79081762018ee666f8f0e3aa834f7e9a44d08bc58e32c9b666e78b7a83a420b7e6834e1bb870e0048932082822e3399a756e7c58e790817620184221178bd263c9cb685c8b6a81c8e2e3899f7e7e283fa3c3a9be12399be77e8ee678c8aae4baa4465e483d607da082763458f) (ReplayFast.packedGroup 4 0xd38e2e78c8e1a2b28b06a3c8c9b1d98b59323c20a08b845e91499be63ca94e39d431f0339b660828176201883678498f22b1831e72d842a81ca38a916431f082817663c883a08b8c9257695de117a45282899be051aad639d42e3033822e08281762c5ab0e1fa82e291583b50b8c20a08b8b16ac38c9205d8c8e23898f266fab2a39d420b05d880678f820a78c8aa263c8c9a0c797920b89e262128c6a2bb9f22ab2a6861089fae72d42e308b831e5e4a57270a8c9a01f817678f98f2201820232982e239799be72d812e120843a9398eaa7e99f86058806a54fa0b50c7c31e326817608b9e3e0829e3263c880601583ce0f79c2a763a4720e2854e66f9cb677e843a7e19fdaa3e431f326817608b9e3e0829e3263c8aa2201831e5e4a57201f9c2a2bfa0a6789884a31a8aee7c8aaca1089cb62d9a04a2ee99be3e781f602982ee04687662cc60a795c9c2a0808ca60b899be3979cb66e7cb6610ea049397c45613042e33298202221aa4a97384ca1a382e10c7de3e0829e3263c8aa20159b9e70a831e7898c6a0d4c1eaa94431f0829e326e79c2a2bf817608b9e3e63c8056326880657695de0c799be04b81ce91d815a7848e2e209883237f83523978496)) (q (ReplayFast.packedGroup 3 0x5d88066d982e20d3979295c9c2a0f09e3281a87661f187ba7899e120c780762b1870672d8f1238e98f20dfc42a81c434f6d98b6e32480ce0efa3b243f9c2a2c18ee67c38c390b8db66082822e05d88060b897920d39e260c79cb663c806610aa07238b9f7e7b5837e2ab9e1278c87ba81a431f082822e05d95da577845e914a0a20c799be63c812a20f81d6a539e129b29e310d3c20a08b817620195da577883620e9e1263c831e72d842a81ca38a0df431f2db8c921178f829e38d4ea768bdd0b8db6608b820a324817620180ce0b89c2a027831e7898c8e72d98f210aa072) (ReplayFast.packedGroup 2 0x5dc7661cd407708b820a01dabca11b8ae25e49fce78c81760f39fde70a801692c417708b820a01d846e7f39e32af2979205d880663ca172015858e70a809e0b8883678981ea1de815a9b080ed0b8c176201820a01d846eaf297927f39e3263ca172784a8ba2aa81e6917407708b820a))))) (ReplayFast.packedGroup 0 0x2e32d88b0108bc9de462420b82c8111))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,21043478295603),(4,7154040715702963204),(12,55399466),(18,105667),(29,34409087036),(60,7825800625201807),(61,14589773260865),(64,27026076295),(69,7047339143139972),(72,26883465353),(73,16797136956100),(78,6839056588160665),(82,53303467),(93,15695472822345),(94,1035020965678431358473),(109,3529349439518312521230),(111,27690344591),(112,211743),(126,8177644760539791),(130,1792257760093966503044),(133,4205109460237383834),(136,32932980379),(137,23932512403),(139,13764306936329),(154,41756302),(156,6838846670840452),(166,12733407892100),(171,24736245896),(172,15212151657639),(173,3898159617423777924),(176,1182763120097559780877466),(183,29980980287),(184,2021525599668948495),(185,49102478),(186,605380804738976608546262148),(187,203625),(190,96404),(195,55933061),(198,10066995192540174),(200,13145724755594),(201,21381065870),(202,25543128214),(203,25543128206),(204,25543126158),(205,13078081645710),(212,529875304437809119760900),(223,18427031603725),(224,45173380),(225,59857061),(226,44912293),(227,61164164),(228,32137893541),(232,20217228447783),(233,10351220965264902),(234,39487557129),(235,20217228447238),(237,60378758),(252,10488934797694474),(253,14311925769224),(254,10492233332577802),(255,10492441101620746),(256,10492234943714826),(258,4512095310435940013),(259,25009673866),(260,16105367230119),(261,31452124810),(262,13426250298001),(263,31455794826),(280,32274470565),(281,16868134976171),(285,31859231381),(307,16317838357136),(311,32946117292),(314,32529540754),(320,10523153062433796),(321,5388982192421737476),(361,4258096022131628091),(369,13013128132246),(372,17621232747161),(373,17274408101548),(377,4006951489216804523),(378,2001149307240846345),(381,13081982624938),(382,529828845200978394488836),(385,8811305308611754),(413,16868142848172),(428,12674084645129765),(450,11406619797654020),(451,4866742897996469257),(453,1144993555721692127790242),(455,30793640649),(456,55939717),(457,2226677025043123094682),(459,15696548434117),(460,14595962014340),(461,15695473642116),(462,15696547383940),(463,16524545476653),(472,15833181032070),(479,7587727005259697220),(482,11548249968366105),(483,2093335253306581512),(495,8213242661147286),(500,15970888681608),(503,15284770000534),(507,4349224923859874989),(510,27827707019),(511,4511883240118236299),(512,16108059989642),(514,4620674557848950928),(515,9024754995796121),(523,32274486981),(528,20438913609),(530,31730014916),(533,29175148710),(536,11759150178276422),(537,2996110820121608),(538,6021283025603812881),(539,45154860),(540,11759150042745870),(547,8811239142405263),(548,32130567823),(549,16383207118022),(550,14321487285390),(551,16383207117966),(552,16383207115918),(553,16383071587470),(565,17209454072986),(573,34142502545),(583,34426666638),(585,8636626584839842),(586,8950595631219263),(590,11970670340647492),(591,23376050819604),(592,11970670340647444),(598,32805067465),(599,3970782161138690180),(600,16796599294612),(601,4403339038965182601),(602,29583825061),(629,13378874294458428),(654,7444245411029359130),(656,8460704181212815),(661,12886153900104750),(662,7011619336587609122),(671,32275012771),(688,8318039591262733),(704,2021525393510518287),(717,24754071572520),(718,213845),(720,14527779408521),(723,27835835019),(739,64309897),(740,8495681051632267),(743,32938752165),(749,1145719658164695091721),(761,32274487468),(763,5390218123502983212),(770,30792577189),(771,34140095039),(772,8316179056717869),(774,1995749427243638925457),(775,4620674625356528802),(776,16592452526734),(779,4620673729184760482),(783,34154340046),(784,32126883466),(798,6633810856246825037),(800,6633810031202570793),(802,34154076905),(805,17693045019327),(806,16524007557193),(811,16317849117384),(822,8988745981852851),(823,33618519730),(825,14593398482057),(852,64087739),(861,4530145099213014178),(862,605617924223379442525210),(865,32935873173),(868,3811562971044463025741),(869,13449243309435966),(870,13449243308645438),(871,8952115813512346),(876,34426713326),(877,34426713278),(878,17626477223102),(879,34426707134),(880,34291178686),(891,7009926146103710212),(892,2021313871740685839),(893,14663336150150),(894,7444245549811274778),(895,203559),(896,141381939357201138801665641476),(897,208749),(898,2309826275586629134),(899,221977),(902,203529),(903,207625),(906,9329083434669060),(909,10492233063878159),(911,199439),(914,207631),(915,3912966606691853),(917,219929),(918,199475),(920,11087341983116302),(921,1043666891110413513750),(922,219935),(923,204577),(926,32810037401),(929,5316783586016496644),(931,78472),(932,524930602805904386298886),(934,217897),(935,32677943980),(936,22279762250253),(941,217901),(942,217903),(943,4511953607518947994),(944,215861),(946,1071499419315083429908),(947,211771),(948,213819),(950,1182846133996286138906),(951,17624985071782),(952,204605),(953,61165199),(954,208751),(957,164653),(958,222017),(959,23130361477),(961,201541),(962,31452124815),(963,20493313791503),(964,208709),(967,1182631054819825848840),(968,217929),(969,219977),(971,213837),(972,217933),(973,211791),(975,22279223282185),(976,217935),(977,16383070510219),(978,7826077119501962),(979,31730014922),(980,207697),(982,1144938034923066742102690),(983,2310249450928633876),(985,219989),(987,2217922837779799710874),(988,204673),(989,208745),(990,4295746193206367394),(991,17280863160509),(992,31858448555),(995,16317982808177),(997,1804116892665793037),(1001,6625265192346756),(1002,8495816743920270),(1005,17618139969689),(1007,16792833575060),(1010,4205180654958488713),(1011,217969),(1012,25809665553),(1014,3948149370017293),(1015,17618139444920),(1016,3948149373163021),(1017,1159188325357606077547674),(1019,5790969430631036988),(1020,1116585245166032083297414),(1025,14539958843388478),(1026,1016519721563463126084),(1032,2255783217497148484),(1033,34287992462),(1036,51165773),(1037,14664815953041),(1041,2038411621419466262),(1043,2264057852479580756117),(1044,34288009918),(1046,16520106039405),(1049,64072388),(1050,8601229867436140),(1053,15284769988231),(1058,13449174318350895),(1066,8458844703332933),(1068,4403830242407389756),(1069,4258307129145063480),(1071,15833180736585),(1072,10492576661261834),(1073,28368513673),(1081,13378666515169851),(1092,8354667478227141),(1096,7046776202993673),(1101,2219576780765041172),(1104,16454873863847),(1115,3356247707654831128),(1116,2198555737317069320239),(1118,13764308509193),(1126,28671613377097),(1132,14179201261190),(1136,22279759104525),(1143,50682408),(1144,7258844646351375),(1147,17475986030120),(1148,31729223868),(1152,12814753959548972),(1163,3681703568247914526),(1166,25811300496),(1175,2217814751801328110742),(1177,34132753960),(1178,17623381265028),(1183,3500680253165605508),(1185,53835437),(1186,571653829645508573959627406),(1195,1025688344169342310921),(1204,4511425704497862283),(1205,16524544678060),(1207,11267803901884457),(1210,20080191621641),(1224,8458431316680256),(1228,34289607369),(1238,6768197923535405),(1239,34421983945),(1254,4294053211561031725),(1259,8458293872984109),(1260,34556707007),(1262,54345361),(1276,4584117925584132772),(1280,34145362543),(1287,8316591373581357),(1288,3840668213714445),(1289,8178121091125289),(1290,16247776430125),(1291,1182847403522725806651),(1296,9023991549872256),(1298,3908425483557385),(1299,4617960541015532589),(1300,61689481),(1301,7507628377325201),(1302,1003063891959088301552273),(1303,16246438725771),(1304,605636478632801317969425),(1309,8989291306385038),(1310,55407795),(1311,16247771650597),(1312,12664957903493),(1313,25009673893),(1314,8318861800668205),(1315,16524812852395),(1319,56982687),(1322,60378757),(1326,2143214871364120891942),(1328,16792295131284),(1330,34426707097),(1334,6904026833889040913),(1336,4294052922707957263),(1338,7436156620010020),(1346,34426684088),(1348,31317905061),(1356,61164181),(1360,27690344069),(1362,32946895013),(1363,4512205958838297),(1364,17625129529528),(1365,13763663172230),(1366,6697284814273593),(1367,2365713279809994977442),(1368,34419882197),(1370,8458293877201472),(1371,4620001234596714541),(1372,9019867572283520),(1373,2364612604068494342203),(1374,2364575941122489874479),(1379,8601234563483756),(1386,3429363185316035644),(1387,9023860566501560),(1397,52769425),(1400,7825802240273545),(1403,32123213455),(1405,16021032),(1406,31729207963),(1408,25954186393),(1409,32127938738),(1412,61165209),(1413,32250026024),(1414,1948551218833166868),(1415,4403829416429383717),(1421,15833180768905),(1436,31590016667),(1444,6489730302249061416),(1445,8596276683761160),(1452,34548842640),(1461,14311925762056),(1462,4185825808144715817),(1464,4295601049061874729),(1468,4185614698131509797),(1473,67239611),(1474,55937177),(1476,9058424848749193),(1481,1921998196476869644842),(1487,31455795371),(1488,3429009824099616799),(1507,2365587071120497211400),(1510,17487022116011),(1514,4259574309860710920),(1517,2143575159334322085929),(1519,8601642184831140),(1520,8495405637407368),(1523,9023992760987826),(1537,8597655102957580),(1538,13081710253727),(1577,8601228505262604),(1583,7331015820615692),(1595,15284365003926),(1620,10281332988987913),(1635,34288793247),(1638,62490254),(1640,28642216084),(1648,64345812),(1651,2180467800373658163726),(1664,4620498492505027742),(1669,8597655108790314),(1674,15969948371080),(1677,6627330270242872),(1682,16792832002196),(1684,17347437102),(1685,3429221895383317560),(1688,16449637537418),(1689,9019865689030773),(1690,4402210933444738104),(1692,9023445019983949),(1693,16314079991979),(1696,4619721137245454398),(1703,9023991546194048),(1713,3534861739570479020109),(1744,34288819387),(1752,25281507977),(1767,1967161203803037197),(1784,4401999415167971366),(1786,8953285932843693),(1791,62215845),(1793,34125177384),(1808,4511425703008870543),(1813,34132755007),(1838,2217814751801329951894),(1857,16792833582244),(1862,4367733418487251569),(1863,9021518187135056),(1864,3970675989006332553),(1865,7755433906362533),(1867,28370107059),(1868,26881365641),(1871,26213909017),(1873,4618383303241695294),(1890,1967268544432590345),(1894,34273840287),(1923,8811376984816277),(1969,2365586928871181183017),(1973,10280714513697284),(1974,10492579216119851),(1975,30646815381),(1976,32932193941),(1977,49888918),(1978,4259573757019726396),(1979,34274623126),(1980,6597218146119605291),(1981,6561611630827821099),(1982,24736246920),(1983,25543126155),(1984,34291410578),(1985,17626474052795),(1986,16383207117454),(1987,27836912270),(1988,27827715723),(1989,97439),(1990,13353362459780),(1991,8425243860378778),(1992,51730597),(1993,32936921749),(1994,4294759441364491396),(1995,8847113526539938),(1996,1088250721305268557792410),(1997,1201699009205055925096090),(1998,33733826186),(1999,8213242659048086),(2000,22860613667),(2001,41757838),(2002,41755271),(2003,4511425704489997978),(2004,17209454057099),(2005,13353361413252),(2006,63530651),(2007,34423810744),(2008,31328406153),(2009,1144938071127784680146074),(2010,6849983777411741756),(2011,1182855714704857342751892),(2012,14315832778760),(2013,13378805574973505),(2014,25549694105),(2015,203557),(2016,33745374358),(2017,9436912354597380),(2018,199467),(2019,32932193938),(2020,7825802235810439),(2021,201515),(2022,203589),(2023,1804118820301838858),(2024,32805857940),(2025,207629),(2026,187149),(2028,586580704477760980259844),(2029,27563993227),(2030,29039342228),(2031,4186670233060135433),(2032,15284769985159),(2033,101029),(2034,14661984791688),(2035,61167781),(2036,28506688165),(2037,27432946341),(2039,30646815364),(2040,17692776581292),(2041,15147331818117),(2042,16313948112969),(2043,1144975072032787941364868),(2044,34154283560),(2045,8354875116201114),(2046,2217886527369828997274),(2047,50405489),(2048,3363148210608413104141),(2049,3970782160589230726),(2050,11971292036370964),(2051,199463),(2052,17626477220583),(2053,529912306683325237695492),(2054,64313509),(2055,1921456566119264700936),(2056,60378767),(2057,16524813650120),(2058,13830484038784004),(2059,15696548432516),(2060,14868144796308),(2061,59853444),(2062,17280321822925),(2063,4618309491118594597),(2064,28368793766),(2065,17616927279753),(2067,66945723),(2068,6146009968129091592),(2069,196477),(2070,8142874722520726),(2071,32677140652),(2072,34140142655),(2073,158763983609865451238625671188),(2074,32140284616),(2075,22280832846357),(2077,2217814751801328110230),(2078,1097585026607238968054920),(2079,9023722855960760),(2080,32262419088),(2081,6561611423455139883),(2082,95903),(2083,32262419116),(2084,3595683816557065),(2085,63012881),(2086,16524545479372),(2087,215893),(2088,31854777994),(2090,207685),(2091,213885),(2092,6836921314907270),(2094,211839),(2095,34423018168),(2096,21380014731),(2097,57768095),(2098,78484),(2099,32274501292),(2100,58031263),(2101,25944206484),(2102,13449174318341663),(2103,16792832002105),(2104,6849983638754591291),(2105,11970670340647449),(2106,8319551422173833),(2107,27836909713),(2108,16797136956052),(2109,17618139968665),(2110,34289608370),(2111,8989294401258658),(2112,4258728101983330349),(2113,2364142396675182580260),(2114,13484419343480888),(2115,9023992086743168),(2116,25953123990),(2117,13763260256900),(2118,8177645703238340),(2119,2032643267233972560521),(2120,16524007018663),(2121,98975),(2122,1182883606523211701777),(2123,23380213668425),(2124,4258024964297357369),(2125,7226149638835332),(2126,13837351070865),(2127,4620283941691370044),(2128,15212555105970),(2129,55931033),(2130,8811239547181722),(2131,195393),(2132,16593392079502),(2133,4258024128515438630),(2134,1211180671687464775658630),(2135,17624998465240),(2136,34423795863),(2137,8456086126108204),(2138,13081713399979),(2139,8213862748890262),(2142,4620674625356514463),(2143,67227801),(2144,7262026312229420),(2145,7085412153373329),(2146,8140671665908882),(2147,8458914655447184),(2148,1876493624525753364),(2149,16524007542949),(2150,195413),(2151,17472090308142),(2152,14871647064726),(2153,8423386415454379),(2154,130719),(2155,3898336713567707784),(2156,34423820487),(2157,16247379041997),(2158,28494080647),(2159,53818516),(2160,53818389),(2161,8142874722538134),(2162,32812405432),(2163,1995749638349062213764),(2164,4602130050576888982),(2165,7332601490135211),(2166,49888921),(2167,25011509419),(2168,25682598059),(2169,312082629362987473308676),(2170,16040145817797),(2171,6021285293481301065),(2172,2310120247737570400922),(2173,14252498297486),(2174,15695473642133),(2175,20080727443981),(2176,16039743163029),(2177,55915668),(2178,55918228),(2179,10281058111080964),(2180,11759356200902175),(2181,16383207119558),(2182,14318382915592),(2183,16863704746628),(2184,6633810856246811153),(2185,6836922120737924),(2186,57753236),(2187,605636478632801317969422),(2188,1948551218563944980),(2189,300138674135202012910626620570),(2190,16868546303148),(2191,14320680929416),(2192,15146256009355),(2193,14321487286926),(2194,16245767606917),(2195,9023988852352533),(2196,34426682555),(2197,34426680991),(2198,17280321821380),(2199,34273846431),(2200,45666839065),(2201,29579621509),(2202,81550),(2203,27824829063),(2204,1182847721010469317140),(2205,605618033157360828066372),(2206,66928282),(2207,62496963),(2208,4331632806402793608),(2209,29706755211),(2210,14868144796296),(2211,41759374),(2212,28507736741),(2213,9024068068165816),(2214,6836922121267857),(2215,17555873968312),(2216,3970641080187719812),(2217,529875304121149771747844),(2218,3735817411837107844),(2219,22967089928777),(2220,16864778488452),(2221,16247379040923),(2222,5916082302006888456),(2223,16593123120273),(2224,13214557434409),(2225,32274487341),(2226,7508384828437137),(2227,29039342216),(2228,16383207118025),(2229,34288008379),(2230,13763931610761),(2231,2180035238952417630728),(2232,1921853942472090087977),(2233,16864779538629),(2234,9018486459494924),(2235,12802256566808),(2236,17693829048456),(2237,27824827531),(2238,4331774300477556880),(2239,4602202692574348450),(2240,2678969353654309),(2241,14871647063190),(2242,17556272415416),(2243,16455825729186),(2244,4620674419475448994),(2245,13449243306260015),(2246,9021511193108497),(2247,17552105898658),(2248,4620674075600714914),(2249,26130613840443),(2250,34288804035),(2251,32399262392),(2252,2143142813759340562441),(2253,32123213450),(2254,7825802248421049),(2255,3500820990655270020),(2256,34423812289),(2257,16866929112755),(2258,63279809),(2259,13694354521345546),(2260,2236207379969595496098),(2261,53835930),(2262,16513920737392),(2263,31452124805),(2264,6147422235541944380),(2265,14592593963652),(2266,23380213668377),(2267,12803068993594),(2268,15696548432533),(2269,28494080651),(2270,6849983777409636924),(2271,32928516740),(2272,32928516757),(2273,6849983639559897645),(2275,4620285322802036816),(2276,34288031422),(2277,28639065748),(2278,1182753896725525078029450),(2279,6849983638351935547),(2280,17626462240398),(2281,17626469597855),(2282,32132929679),(2283,529875341137308366412297),(2285,49888915),(2286,14321487258247),(2287,27563996308),(2288,185125),(2289,1035020967604187580937),(2290,15212555105962),(2291,57768123),(2292,32805857988),(2293,16524812864206),(2294,1737314440083822105125),(2295,3735817413582200452),(2296,62216357),(2297,9436913024114189),(2298,8315766739854381),(2299,32126884011),(2300,4620281192892877332),(2301,16243074091053),(2303,8316593791073325),(2304,2180469415755275064845),(2305,20438914697),(2306,7331291516149805),(2307,3681984076846471689),(2308,2217922979065431166094),(2309,13764335571590),(2310,31326309001),(2311,55915673),(2312,7507624616864913),(2313,16593127055053),(2314,26883205769),(2315,16524814698700),(2316,14183645110865),(2317,8316180130486293),(2318,17626477186711),(2319,6886012574018337839),(2320,14389802781321),(2321,10280714513697293),(2322,1035020965675075127821),(2324,62215823),(2325,14321487269511),(2327,1804118820294498826),(2328,29161229444),(2329,7191375158485576),(2330,34420650137),(2331,29975465615),(2332,62738063),(2333,1967268540397655049),(2334,21246320680),(2335,32529540743),(2336,32126883471),(2337,4367838968524921506),(2338,16455824414833),(2339,10351839440555529),(2340,16867596249737),(2342,6489096433257451560),(2343,20148508971047),(2344,20217226874377),(2345,31455794823),(2346,34154315905),(2347,10492235614279183),(2348,62738054),(2349,25009673871),(2350,64321701),(2351,16246439517901),(2352,34556985024),(2353,10312046829900804),(2354,16520780027977),(2355,61165190),(2356,61165193),(2357,60378761),(2358,13763931607686),(2359,17472093979182),(2360,12885122160547343),(2362,6886012572810376735),(2363,8953340531892270),(2364,2346201810574659575327),(2365,18500448966159),(2366,34552521408),(2367,17693713203384),(2368,32400839364),(2369,1700095637231528856072),(2370,15284367363222),(2371,5280754788997532676),(2372,30646815369),(2373,31317904009),(2374,31859767979),(2375,11840168155167),(2376,9022546548644389),(2377,8318859116304932),(2378,20418154527),(2379,10316731723073576),(2380,11496591528580),(2381,9024754995808460),(2382,34291180270),(2383,26759229606),(2384,26213953680),(2385,58295961),(2386,34410429628),(2387,8319480007544877),(2388,29046966420),(2389,55937172),(2390,34288797329),(2391,4512205958840857),(2392,10281332988987908),(2393,14938614345877),(2394,31733160643),(2395,27971127435),(2396,62738057),(2397,34286437017),(2398,45173385),(2399,4257390682329872429),(2400,10878116200984),(2401,14252096430734),(2402,64072345),(2403,28641150105),(2404,10534114626644),(2405,16040145816196),(2406,4006810752672148623),(2407,8527424607825042),(2408,2002345645007969798),(2409,48318102),(2410,128660),(2411,4620003023987448376),(2412,9023990731393548),(2413,14664681468548),(2414,78345),(2415,57768075),(2416,7507624615810182),(2417,11759356201950751),(2418,1182847509348702779448),(2419,17487022105231),(2420,5660923447027194394),(2421,8988539426543806),(2422,4331843912636899470),(2423,8564673660396164),(2424,13766347526788),(2425,16315023723157),(2426,27824827537),(2427,7473132539513368),(2428,28642742934),(2429,19359874585),(2430,10453291128344),(2431,17209721459866),(2432,16383071558791),(2433,4331669437093847689),(2434,64309892),(2435,50691630),(2436,16656067552917),(2437,31854774933),(2438,14535410447821838),(2439,8632977724091541),(2440,32677944012),(2441,16317309627028),(2442,14527779408516),(2443,34140125819),(2444,8316180130506860),(2445,16655663591590),(2446,2310084218940549592243),(2447,17626477200057),(2448,10464725373572),(2449,29175148722),(2450,2365587074143080468541),(2451,2310247114463016468),(2452,14592597373077),(2453,32274501324),(2454,8989294796833954),(2455,17549017314986),(2456,8809381163259034),(2457,29173572774),(2459,16524537594557),(2460,15284364979335),(2461,53310635),(2462,67233945),(2463,32529540757),(2464,34157218490),(2465,59853461),(2466,31858448010),(2467,14595962014396),(2468,10877042234505),(2469,32274487467),(2470,20843932297),(2471,17475181249055),(2472,4006704579055528586),(2473,13202746013215),(2474,65894548),(2475,12802240836639),(2476,20418157599),(2477,3844363886237652100),(2478,969752721797568010761),(2479,7826077123966635),(2481,2309826275586629137),(2482,3699934612167178),(2483,7825802248417971),(2484,11757019469455886),(2485,3753903960814033468),(2487,1035020967604187319817),(2488,16315023724741),(2489,1996074709655453241476),(2490,49109652),(2491,13414050599303224),(2492,66968763),(2493,29577009812),(2494,2033040465122312136837),(2495,2365190052325061898902),(2496,14664681484441),(2497,195441),(2498,1797563733255189152696380),(2499,4313267046017506966),(2500,32400841389),(2501,2226803161018136623802),(2502,53835963),(2503,4006705061578507426),(2504,11440149525961220),(2505,24997036605),(2506,20433633823),(2507,11497396838026),(2508,13378874293660205),(2509,16247378778769),(2510,4849821353400899628),(2511,16593123117201),(2512,5372203513187933706),(2513,34556188861),(2514,14664816235153),(2515,32397161625),(2516,16524543875235),(2517,57775804),(2518,2310249451334432788),(2519,53838523),(2520,4582421288110028319),(2521,16524545460908),(2522,16317309628629),(2523,5911824375046506504),(2524,13764315349535),(2525,17626477195943),(2526,64309909),(2527,25550747299),(2528,45173397),(2529,108220),(2530,16520779501705),(2531,4511848055746156715),(2532,30784710277),(2533,16315023723140),(2534,13211201994271),(2535,28636689032),(2536,4618171230080490025),(2537,3898442266671648901),(2538,15903245311638),(2539,57775764),(2540,34426707137),(2542,2365441970768929155664),(2543,16383072346766),(2544,8636419751910090),(2545,4620001234596682276),(2546,4331774299940685968),(2547,4185962271035629065),(2548,1135576348757425754027158),(2549,1182624660796196881248904),(2550,14110350187659),(2551,2364610771030647250445),(2552,6886012574018330143),(2553,30659676804),(2554,16589363972232),(2555,16383072345223),(2556,66970299),(2557,4618309484537992741),(2558,6849983639568037945),(2559,32946903764),(2560,6662721610009750),(2561,28505354389),(2562,130753),(2563,8142460926920849),(2564,8494579525980845),(2565,7614419795538057),(2566,32406612664),(2567,17487022085799),(2568,34420657848),(2569,32943220915),(2570,83609),(2571,32664809650),(2572,8107273727324822),(2573,310085905487173550798829588),(2574,605636534154152119924756),(2575,9023718821023385),(2576,9024754713974955),(2577,34420654745),(2578,9432437393461764),(2580,34426707131),(2581,17626474043018),(2582,64342227),(2583,17488500074682),(2584,33737496747),(2585,49888910),(2586,17623238659737),(2587,13766353039497),(2588,4830535838628321796),(2589,59853449),(2590,17343742510),(2591,34423795865),(2592,60378763),(2593,55935641),(2594,49361541),(2595,17624593182904),(2596,11406963394220548),(2597,9293627406424585),(2598,61164169),(2599,55933067),(2600,1043666891112028323350),(2601,31455794831),(2602,2021455023155726861),(2603,27687461007),(2604,16521854556304),(2605,8178677567555720),(2608,17624324747448),(2609,13217262753817),(2610,13975604524722),(2611,7472856568203840),(2612,2255781086921776654),(2613,23130361487),(2614,8947292801606153),(2615,6561154026619312172),(2616,7261750336716817),(2617,10492441101620749),(2618,59865765),(2619,15904050614937),(2621,4295743298371876909),(2622,10492441772709391),(2623,16040144767620),(2624,4620003024524319292),(2625,17693180533951),(2626,17557205645996),(2627,49888922),(2628,13449174319686254),(2629,17624997415608),(2630,2198916836458438424242),(2631,49102489),(2632,8988608281543842),(2633,24997823039),(2634,67239583),(2635,60378777),(2636,15903245824167),(2637,25953920150),(2638,15284770009767),(2639,24869412489),(2640,49629833),(2641,4602167434913334425),(2642,7473408101683332),(2643,32140284588),(2644,3392558803611570697),(2645,55933081),(2646,17555874219170),(2647,4295746327954907708),(2648,1182847721010468524564),(2650,2584131410533868382225),(2651,4205180241029966980),(2652,4205497726623100036),(2653,17626460412075),(2654,34426673323),(2655,525189831445561466690052),(2656,17689007446160),(2657,3840053625231882),(2658,7825802236596871),(2659,13769176850569),(2660,32265820269),(2661,34288008340),(2662,57767572),(2663,1912738515754624294532),(2664,13766348841097),(2665,605617869652624759879224),(2666,32262652462),(2668,1966246616825076228),(2669,8601228505281061),(2670,34415404697),(2673,2143215012239865051183),(2674,16524007018121),(2675,13689750181400079),(2676,17277631692473),(2677,63037151),(2678,34154340069),(2679,34426707147),(2680,7187522698646032),(2681,25550747306),(2682,15970888682632),(2683,7507624616862340),(2684,7226149641728657),(2685,28240089750),(2686,9023861506814164),(2687,4620675308927414434),(2688,16513914667550),(2689,2217814681019461767318),(2690,3876132708717076),(2691,8177642744407698),(2692,20574709769),(2693,53821076),(2694,9023722851758233),(2695,1050361397560567897330820),(2696,104124),(2697,14045668520580),(2698,2021312224493326345),(2699,64346835),(2700,2264003845087568165548),(2701,16313948932745),(2702,32538457267),(2703,2021313870263504390),(2704,16798876770441),(2705,7335808072294633512),(2706,32132906127),(2707,12673878489068041),(2708,529875304437809120547332),(2709,3912691738511876),(2710,17482161363009),(2711,49371301),(2712,96277),(2713,2021455024766339597),(2714,13217236532761),(2715,7825388317520533),(2716,121509),(2717,14595962014357),(2718,4638125385916710038),(2719,128700),(2720,34426707155),(2721,17626468547743),(2722,8318657665536657),(2723,16245364200081),(2724,13217236532753),(2725,64072340),(2726,1736990112672211292710),(2727,29041701512),(2728,11840967946769),(2729,55918233),(2730,17550495285922),(2731,34420665016),(2732,17487022105287),(2733,4006951902999814281),(2734,1182883747260702948399),(2735,3811562971044455161421),(2736,53835935),(2737,16524814669969),(2739,32939009701),(2740,11407790846519817),(2741,2217886914535896995994),(2742,32262683307),(2743,188203),(2744,2180036724538526692920),(2745,64322213),(2746,78357),(2747,1182847721010468499988),(2748,1034984974334470408717),(2749,7258927217579142),(2750,100007),(2751,32677945038),(2752,108180),(2753,17624589247160),(2754,16524814699726),(2755,32140283086),(2756,34423820489),(2757,4331668885742389910),(2758,16245362598537),(2759,2180901767238656489510),(2760,1021943898815598393102980),(2761,3665026476184084),(2763,34415410329),(2764,605636533943530016765972),(2765,14868143219335),(2766,7825802244744342),(2767,2143575933531698788393),(2769,7825802246320278),(2770,13013128140438),(2771,10875024736798),(2772,2217886738614036551834),(2773,16517672763962),(2774,14320815146638),(2775,8316454204688513),(2776,16520088688705),(2777,15284362110102),(2778,34291180239),(2780,17483235108929),(2781,24741235353),(2782,33737496207),(2783,4512343800444953),(2784,1135557902013352448186522),(2785,2365369490963500667452),(2786,3736927377509272525321),(2787,4258025376601632813),(2788,17488499274923),(2789,16524813635749),(2790,7047339116343305),(2792,7046775531905033),(2793,1804294742154155017),(2794,13769847939209),(2795,49367685),(2796,30651013285),(2798,1024588443654825448452),(2799,7226434788877),(2801,43323949),(2802,62212745),(2804,51726893),(2805,2021454954838641165),(2806,31327623305),(2808,1034911716413032910373),(2809,16039743163045),(2810,1893062500639052809),(2812,13768764756614),(2813,43321389),(2815,1025761565463972683789),(2816,32140284461)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34946,get4 s34946 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34946 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12099656d0db4290d5cb3128848a72c61138449b565b283de6c9611384483d20f59781844dd7e0f6975142dde2e72a849266c458f163a95242d5b430f283c26c959bb07481e65a3422f844985902dc0b608b987b12baa5d52ad8ea61e84925fc50b363a985a121987908bc0b601d9b4211584b232381629379fc608b8cc29b599ba781422f7f1a4de05890b208ba4de857a9fa52a910aa8789c6a2da4ee1f5615f01fa4d602ba4628a554ab937a9fa85faaca271a8b652a926908bc162808a17e913a86e7f5822d42cd4e20bea77a349a686a4f8aee16390b22cb910a4b181e635798e52cbe9222cba6c27084b039b59e1a2c098e56d0ea5e02d59bb332a6d666e95af20598e5438eb724e74b2fa48858e0f39e2a20798e102dcc4a01d80b6332a9be56b842212c84ae32390e26d08b2e93580ae85f8a5e29d812204487c21c8a15d2cbc076937a46e4428b2e5e0a7ce66c4b2f8ec8b2e65981ce5b24b2f2aba4463a08f762cb8b362be8766a87978991be46e78b9b565e099b20f484a275f854e77a646f91ba9ae0f683d61539751a6bd6ca0f7854e6c9646f91b83da5e2968e128977591bdb5e65984a26d263b363a9832a6b96696d0c16202ea02291ba17e46c8a5eae688ee048872e08bc58eab2822e44250e393781624389b427079c226169c266ab881e2bea52e70596fa1eb8082a8981216d0e3fa6d050e3a6f813e43883660bea3b2082c0a601e82098ecd4ba85fa3b1a6bcafa94b5b43844aa5a6d0a3c32bf8aae2cba3c291154bba6b94b98feea5a0f09b4378b849e66c55af02da9be332814a8fe84b66d095aea3585968d2a822229890d56bc86ea3da93656ba842867a60eadb55af21ba93650aa9be0528f0a92d8a622a08b8a0b6a5feae8849a56b6ba386795afadb86d656b6b9f66d97f21119965adbdb4a77ba8cf11198d58fec0b66d0a4de058886e50aa9be0d98cca12e820207f89060bea842a4d8efe85fab9aa9da3fa15390b61b0a8ce46a828a5de63fba9da4de438816209cab6e8fe892b24a9381ae6c92226fa93a34c6b6f058aa7606ca3fa66a84a27826843844aa5a111a8416d0db42a6f684378d849e66d5f0736ca852a184dbb7c1a86236e5b436d0a841a4de9367086b5f29da15f33da15da6be9ae0f083ce5b26b434f58dce4f6652f2ab83da94b92e9acad71e3c3968dab2eacaae890f1ab2c0d6ae66a1f85f822da7ed71e5e284925a364df4c7a4de4d163b3442a3b246269af6d597820ef9c1d942c9229426923780977a0f39c158ecc3464a45df377ca3b2709847e72c5df37279df21219c1190ddc1e6ab83d66fd63b3126848e6f141b3a338702adc40b7330a27e02d84b212d886ea6f942a0d981b25729e1a6398b4a2d5a9220588816781872e1cd8a320068f492c0c81678141b3a6f836602d84b221b84b6330a27e312a9ae90daa1e33084b221ba9be052836650a84b689f8f0a92d8a622e282da0bea5fe8dca6d6a7e40b7a6f8cc206c84ae21b814a50a80b62278b0266d9e3678698e66d681d621783724414b0312b8cc202d886e89f8c4a2c08b4a8ec4b0390d8b024cda9368448446a96db5e1279965a4dd85a1119aad8ecc14a0d98efe933859600a9f3a103a3b20b6867a97f8cf6acba1ba3ef611363a849e5fc40b7052a4b604fa93602d80be225a11206f69bf11eab5d06cc1b212e6967786a4376d4844663741b30d98cc289f81b278698e62d28b56a4881622059e061cb873687e8a3226f9fa20079a6e9bd8d0a7e3a43506cc366330a9aea6faa5a0d98cc289f81b2005a922a596a5b89f8c4aa87cb02a7ee92205869c361681d665f4b039b5881a90698ea60c966a5fc985a2d88b01a6fccc2a6b83666d49c1a637a9bea3c81b2029977e0ef81e644269bf89f9272a4883be058977e906a6d506cc13e06c8b560b3836689fa9220588b4a9b5821628c872da6be4ce005802aa15a9670588b4a2d587369b5e6d620688126364b030ef8b01a4dd1b206c8896268a111538d4e27099bc6124997d66ede1e729849212199ae3b99c19538e936538848666e693772c849e66268f3787849e66b4c2b30aa2fea2fdd1a434538bad89389a2eeb624e1684f04b81ce91d67b72bf8b2d004c20e00466db00a801a04764bf7f5a4be7f466c3207985999accee7d764ef1d483b548aea0248a64e729da9f9925c4225cf483fa76883d916df2247c53339829331913c9c68a5808e271a8b601fa2958fedde277b881e63563b319e9f56139a9358e2ca4ea876297982a15d895e2267d150e343890da373909d85de2260cd617386e83b582dc02a10560a706fa256920606f7e6a06d81ccb862c58c45812c07e94c416b7d58571058ea5a4e14007058800605a5fdbaa28d857ebca168d559bf7f191f14d3e4ee4d355db86ea46154fe1ba04450ff01580ed39ddf263484e5f92a8c8fa9f8db1277d5320be483f9a182f91c1cee60ed867a031a676229458f59a978620797790d3c2d2093431f3498db2351a295) (ReplayFast.packedGroup 6 0x39dc20a02d883e397cc8e02d849a01d820a13084567f1934e4f99df22c086d6a2c82fa9de8d292cbc4aaa97449b08299be01d80b64b0a0ea082938a7f18b0208082fa54c8b2d082c0760828e5e1268a366fa84aa39d5beb8a0a9bd39dc49a01da9be08280b656b84c1126ce5e01da9be08280b612684aa052a3ee57ba04e30f979a4b087569618b0652ea78a226449b3978076a6f820a02d8b8613084226faa04e99da482310849a93ba57636da40639d449b1308b0630ea4921269d31924d1de96f9bf627ba63d6fac4c22e19bea4b0a44f2c1a1571659779850e1428f34e5f01da9be08280b68558e5d8a0e3ce8fb615756b84bd397c07602d938a83a92c239782022c0a41a855ab3d397ce5e01d80b608292c252e8d1e83aa4aa5c192c20bea9be2e194ba2c18c3a434a9d60d9a482310820600aa5be21f8df627989a6099a375397c07602d938a39792c139de6aa39da44d83ac0b61324e77a2c8e768a055af28d928643ae5be3104e5f5de9bf6af6a41a56ba171126ebda1e88899082cc8e397849a12a80b64b0820a08b8fb6165977a6fd81221f1a0e908bc4aa1b5a4ee6fd82fa47ca492a90420b01d80b6397849aa6f92c20d9822e04fa54a12a86d693b9bf60beabda89f820908bc07602d8e5e12692c212a915e4d3822e95286d693b9bf6af690e9126ce5e01da9be02d886ea4da8f67c1934ea10849a13081f6adb86d66fd92c1397c07602d8e5d43ac1ee43a6823a08ab1da3cd1d237291d5a32e7cea1b55d35738c52574686f78a8c5278b6823a718c6672b848266d67cf3168c6678d67577809fb63b98b82904cb1691c83b61a280c636d8a0e2dfa4119b5e88617462e384491dd891e17231b9b5a70883ba76061738b89d794ccd33231ba1712e0cb0630f8c36a768b82891a0254ccd3325df64a71b5a4a59b0cb1222664ef1b5977a47764a76fd91dd919dc1a729848678764574258dd643564371499e218ecc8d29195bf78ecaa9a6fd63b38ec83bea549b258ecd6ca0ee9751869e0a6314a1736d69c220ef9785829dc266d783be5e25fb77ed9e1a3199e157edcc6e31c9e29780de027878c527865e033188c6e78d40b778080b56f1ca5e85c40b702d8a3601da9be6f184ae21b814a50a884e2149fb633088fa36185963496073153a1117edca360c29fb62828f496f1c0b628da4266f18076a6fa0a681c890246c88fa3298c8e8a5a4de47ca46e020a5e146cc0ba46c6073909884e332a6765c1a0716f1dbc6780d9be02d5bc702d8a369098c4a01da9be6f184b612ba0c621b814a06fa936213ab9e3298cc223e80a2869a54e8ecaa3e52eabaa5de5bc702d8a3678088fa6f15e0301d80b6a6fa0a68458ca62409e01869e8428f3a4b5780c0763239e028a5611728d9bc5829c36628da56a330884e21289f6284a6760c28b560228d86a3f8b3e3549f65780d4baa6397796f1e7562135b431faa45566aeb424e059a71ddaa2961eca4e48e577b90d9b4275f83ba6d553336d483be70651e37829c1612799a945ec01629783b5448d77e59a81d65a350eba3c9c19311d17a44890e919feb2a5e240b719f987a02d4353311933102dc67e02d8c9e329835295ca4727f191e27859f7278698de66ba84e77f51e31f495ae47893b64ccde021de9779478c7d256b8c464ed435319f807602d8c9e3298c4a829842211584b20d4807e4789e167869ca6706933292e9e214cccafe2d98aa23579ef63e68f9e7e282ee38d8b2a66b876684551e301f91e24cc9fc656b53334cc816156be6d6781a6d656b51e301f81222739269309dbc666943533129fc61f48c260d49e167dc9e1a72998de77f8aaa1dda6d604c9f9d0d4d1e27809e066369c165de8aa20158351309cc26a4860a7a97867d478cc464a74c271f48b2e4ed8c463099e15311c76a1db9781309df720f39c1919fc07602d8c2612ba9be2e1841600aa4b212b886ea6f8b861058c9e95384b6a4d8c4612b886ea6f95eeae780a2327a54e8eca3ee12d8ca6312910aa8f8496adb86d619fa82286991e1311d4ba6d09b629014c2701d80b6a6f8b863098b16311a2960ed97069294c472c5a5722e18c9e329a1120ed854e151802a310a7f2a32a4563114c2701d80b6a6f8c9e3298c4a9b0a296309a86e01da9be12ea0a6108a4ee7859b52706a3c263764ef93ba7cd9b0e9be3278ca6acfa1560588c269b0a86f12ca9799b0c162829a6c24546157a1ba15660c83c22069b59a1bde2a20698e19b0e9c260c81d666cd9b20f0996560cd8320f098e1913d4ba9f3a44e7859b529b09c199f3d7f265f99b28f09965913d4ba913a3b29f398326ab96ca0758056a9467cf9b09c2250898599b0e3c22bfa52e59a64ef0789109913de2a6d5942263863b32a88aae6d655377859b520f6977d52fc03252f848254d62974b1929237392c96f1dbc665f847e6625bc7125848a6f159f368e9b0213d99f168ec4f21489a390a5c9a6084c2120a5824d669d9a67048482727615f6b69aae)) (q (ReplayFast.packedGroup 6 0x7d88a6a9c84aa52e886e90292c231c953d229c8a612f846e52e5a630c88c5a02d8b6e4788c3630f87569738c8e13284c2a9ca84663591df52e91dd635c12299092d727180821f251e331680b60c88b6e47898d612a8c3e30d875687d92d5635c0b63238c5aa9c98d67fc597f5c7842a5b258d766c8e760749e01478cc5a92a4c8f02d8c8a0c84c5b02d8c920c84b9f26f8cee34846f71bd86faad6432332391e2635832202da452118a4aa7fc928e5de9a628fe86d6707997e7048c5a2e751e302d83226ff80b60c891e22f49a75701c07aafca42a86e802e02ca50a27f8fa5478c0b60c88b7a1178bea2b7a45232e98d64d79c0612d81628a5a4deacf8e7620591e1701c0b60c8845e7019d328285c070c880b69148cba63594ba0779109694c7ba0208b5a98aa42aa5c58d702d8aca0c88b7a32c845e2f7526b01f9269538e3e202d432302d832211b8ae2aec534f4e088ae4e5528f4d39a524d24dd34598caf3739161318cadaa4543230c88dd232b84b612a886e49c94e207f939a9028c624b04caf374832232b928d54fdb56638842a72a50b36d29c9e10a98d532bc32237480b632e84ae21ba40a49c90b207b91090c8dc06374832212a886e54f9df252e832237484aa21b9c0654f9df28299d8690280b62b28cad77cc2024e6a40a761cc624d0553f5389df207d86d66fd4323374a15637485960c8482b01e953d0c8dd866fd9c0637480b61ba832285ca60e42c8c6207b915d0c8c82a1f18fb6029812293683228355d877099b5e0ee9d85780d1664578dca4585c0702d8dd232c8cba12d977aacf86d677c912a07b8e75374cdd270184caa6a81fe07da46689f820a02d94ba8298aca31890ce92aa31236c9fae9955c07701a296a9fa539701c0b632c8dd252e977aa4f82f9374d4e2a6a927202d8cba32c9a62acf8dd221799b366c997d374c0b632ea4de4cea9de22748a74a492c237492c920acacaa72abda1f1882a2294caf2f98bde23f8a7232b5a637099e2e0f09b5d66fcad61c1512319a93a9077c1de44847072c3a4ce03187052e7c4a22e759bb2c5a8828cd59af2978a6282d83b560cc07e02ba04aa3b811957be512297a4d549ae46249a5333033933119fd77e5a3971e5e0867e5e295d3ab7a4e14e2d952027a50d4d4dca690098dd1b0c76624644131b08411077c1de63781ce66b41df07a81de5fc43a700083a543fc09e43f533366e97f207696694a3d1de130514381384aaa5d4aeb2ba8d2543ac3c67604fdf93b86e9229c8a62454e7760c98592e7cd8e4d44b030528c3e5e695ee9b043830e18382298a35d20fc1f259a479f27ba039163c9ee896449b27ca2b5104c1f244e422f91590cd082cb024b040b708b820a02d8076104a9be126879e2c5a7560eda9d6165801603180c220f89c6865858e34984aa8df483f8d08b9e269479f01d8412a6f822e0d8820a02da8ca78095d22b58b0e8658f7a1e7a4ce1c1c0c2497449b01d822e02d99bd104c22e02d8412450a81e01d80b608b820a104a756a3295d23b9a4ce00a80c2165849a12a8fde103449b12687aa1ef89e62808852976449b245a7ee246441308b80b6126422f08b841202d87064e2822e02d883e1c1c076082a8ca277822d163ce76246422f01da9be104820a02d822e163a04e310a3ee12a870695da4069244707813a3ee12a8422310a48299d80762c1948e1c1a4923edc7c674c4707226874a74c9332585458f08b8076a6f841208280b65e6a44e701422f01da9be104820a08b9c064779f0508bc0760829e02a32841202da1a6af687c608084c208b8fb60484413163820a02d807613284be115928e10489de163c07608280b61328b0216394ba0809fb5163c076082a9be02d84ca2c0a4aa3238a4a2c1948e2cba8ba1c1820221f88f28098ad21638d1e43a89e626989ee1548db54a3e87a4c750eb8f390e92c0d29237592c51c1c07602d820aa6f84ca92a8c8e2c1948e2cba8ba1c18b023428b062e183661bc8ad27468b5a2d3a322698a0f91c1c0b61328076a6f820a92a8c8e2c1948e2cb8b860d9a2461c18b022b49d1a99aa3720be4b2f28da7351c1eb624a344137ed81fea08420b1c184122cb807602d820a66fe4aa292aa7e90e8db22c5a5720ed801600b80c694282fa3a3824d104c70608280b601da9be12684aa16586ea19e84121038a72a20449b01da4aa3238b1612683b51c1c70666f80b61c184ca7f193e62c0a8b292ea3411c1c20a02d8076a6f84ca1c19143813a7b22c591411c1c20a02d84ca4b085961c1a282844a0eb85fa0e98a0e4ce00580c6030a35647c8a0a27fa96d1c1c0b608284ca16592c24f98706844a4d6a1aa0eb34c8e5f27181211c1c076a6f80b61308b0e4fc82fa02d84ca1baa4ce00a8b0e02d84ca1c1867a244841e2c08a627c9a1fa1eca341126c02a5c18c41082c20a1268b2e08299be3974e7728d9fc69f24e5f126820a02d8e5e39d938b0bea77a4e286d66faea7e36d538b8c28d26271ab95) (ReplayFast.packedGroup 6 0x5ba5dcf6e99dce0f497d1891e8f247361f7988a7fd87ad37237293793f2cfcaa8161a726289a20af619b0ce91d1865cde28e9615385491d1553cd3e187954d85cc03678c613f187a13d857cd665f6615771383ce7aa4757226889e1d59799250c9b2250615397d9255853d93e35b994983ac10a03f9f5601384e215e42eb010802a006803a0ba60e71d2a919835d28646f5f7b139a82d3d6db4215d42eb9df82e90aedee27e395560ae4c332db8c31256c7122569f7a23f8cee3d6555700b9555763c6da76360b7a4c83b530dca7a2a18c3689f60a716280d65a8609f271a1217d9c9be99aa88e7d9607322caabd81ac3c28f0604b317a6dd80ec3c2af8602b1dbaba5288c8ae28851433789141238e4322385fb7072a3b168ec51668e5faf015a849355caa2926440b35584097dec9c6a03555f1669f791c5e56a1c549fb27e955d7c3c3ce8a942c335582c150bcdd650b5f0710ea7217bfea2ea8c5dff166aa19710c99a7105df30f3a6b957ec46e57e57cf16597cd00dcdc600d5d871a8941d74ccbd2240849973cc33e48f466b195866972cd8961119af9727e4ce15c5b5f273a0316d0c92226f87dd69dc9be34846670b2866566cca368528f6d662c69e876597fa319195659c346474577b474833e4954667199a5d15a9cb6e37054ff26ca0e5288c70228894fd57be2e687a8d2524eca2a24e553f5ec968620797dd54dc3c25c54d83360a19a89854ff1d1900924ec70226b8cea8d88939538c26616685713c5cf163c68f362ce94e221854fb08aa229538c9d22504fdf2898fdd49fe5a649f816952fc47219154ab35085b93fdc07a8d94b0f28a893e88ca09e2768ff635f48a72298b0d19ac66e19a535f18f84c519ac66a47f5333248ab812d3cb4e9ad51dfab89d95364d1de2fd8d923fa52d709da5a6a6783253cbcf2e82ba7090fdd6d65a9850a0fd51df2e9a379440e14e43950b796282428bc4fdf28a93e139dca26acc4c8f816a02131cd6668b79719316d65659e842e5974c2f206a97d309e8da4a948a7229842e10a99352c3dcf262384466bc48a76ea843a611435304cabe90c8c81aaff41df440a15244140b72de845e66b8bdd01dc07600dc0b60c8803602e8ee60d481f69358b1a0778b0d1a1c1be9cb814222541df0c880360d481f607743530c880368088b1a02d868630b8cba3248c269148ee685fa9ea4778cba8a599aa8449536229854e15185560d4886e12c8bd2ab2a6e250fab65229c8a64d7953d30bc686309832200d8ee692aa472082a07236f468700d80b60c880ba30b84b63248cba12ba0222978a722c68bea88581be06e82761a19efd30bcc260c880363b9a4729ec8e75309ea7202d41b306c816119fc35232340370c880b6309803602ba4d69338b1a19f8b0f1328cba85f81224b5811119fc0360c88c26077c0ae933859683a40370c880b62c380363098cba077867d30aca5e3f7467f32c8cba442912a30a84ba108845e11b867e42d83da3164c2b32c84ae21b8c2a6ffa46d30ac59631c4b0f00d999a309832202d84ca130845e11b8c2a36f8db28208b0e8b84c2b4a39e024cca9f900dc3222c583b600d80b62db8c260d88c92ac384ca30d8c2a30b535f1dea409478c55626941b306c99a939dc5968449ff130ac5963184b0f0d88b0e2b2a65a2d64c270c880b630a8c2632c8e76477cdbe1538c620c74e7730a8c2639d84b2538886e02d8cb20c8a4de8a591de2de99ae3bfa0a20528bea85fa46e00aa6da9d2a4d6918ab5d477d4aa3168c7210a998a72c854e42c51734d393853f7ca722fa4e7712d8c2730a832202d8c269ec8dbe12fa9aa117846e316820a1538db2666836245ca9fe31883d684890b5309e4aa1658c2692a4c5b3169b5d31cd0b645c83de0f5a9fa57b939a316d9661249ad9309c4aa30a832202d8c62309928e7fc8bde45c8a7251483b6a7e801603180c20f483de7f794fa53f925e6d54c2b02d8c920c88b1602d8b6eac38c360ed8c2a31c8c5a23a9b4131cc54e6fa4c5b02d832212f846e95c8b6e082a09a8444c2b2c58b6e30dab0e12aa41223a8be5309cb7a3188bdd229d97e59a480b017a8910c8cc5a0c8880a132432330a81ca202820a2298a4a0c880b6a6a84be117846e52e8e765de820207dab3e309a15e52fa9c666c8dae0f08c7204b82fa4e8a6ca01e829e70591ce20b8ade9f9833e28682cea804c2b229880a082822e02d83222db8aca2c1a09a81aa94e8c389c611bab0e30a9f0e8688a8e07da3221549bf5385c12eafa483f47881ee20f48e34f493e622b93f9203e02a385480b02d9a76130846e22983222db880a20391de2388fdd477c6d670448e30c880b681a8b06ac388a611b86ea7c3868e929a6921eea56d203c46e2f6880e826935e04891dd202c0b669d84c211b88a60c8880a238a4ee704dfae36d48e32c1a06a238ab0d69dc0b60c884aaab15a630cc9239478d8de079977d323de165df877677f48a731680b60c88c8e478a4529739a62))) (q (q (ReplayFast.packedGroup 6 0x82eaaaa4c1866e36545b716d91968cd92e608585b6a47919516dc1caa31856f849aaa1129e12665f42170d091f5070d30208581c24be919621bab7d085c60e08592e21879301085c1c216591964be867a1ba930237992fe4b6a0da4038b3a89841c346581c20cf92e6165930218792e219e8216498858a4988cf218389be28c900621b92da19c95a66ca9a823d684fe33e9d0a76485620f09bf9085d196070833e4b9930218792e219e89be28c9006085851614784a66dd421728c89be46581c20cf92e6165930218792e219e900608584a719c92d9085db2a14c9d9d070d196a9a9196070863a085a55615b84a60b68a4616589be28c93329d7863aa649d82162926115bc1c2417906215ba34a18ea75ea27a9922f995ce9a8456f18e833a446a75e12da9922f9a1822429e19085d196070863a4c086fe08592f616d92ee15b87462fd90229d792f116dd30234e886e8d287124bf8d924bc421746581c218e82da16589be28c900629182168d287124cca99241a9b5a76089561489a6d15bc4a64bf421746581c216589be0858d2e255a395085c63a0b68a329d78215070c59626f8a32095905e418886e4b8833a44681c27e881268d08d2e08e824a1bf8de62c88ad24bf856e1c492ee26d85b64bd87ea9cd88ea8aaa94e22745b71d1a4ea22e877e404456f4bf824a4c08d3a417906221b92f287ea99231d8b4e4bd41c3446866e0b2930234e859626f8a324018a3e417906221b8ce233b886295486fe16d8d96366896e25e89762fc856e4bc8a2a7da8fea3ff81c23b38a3a37e8f260c694aa4bda5a21f8816e961889e026a2ba4bb456f1caa1be84d9f5a0be827a55c86d215b45b726fa55234e8a32401886e40390163b4a0ae3d085b67da89d613489d228a8b9655c92f237987122cb92fe4bb92f622ea1ed218cce219b8d3a28c905e21b89568598d9a403901682b8f427da89d62748a2a2e592f29cd90364bd92ee212874622a8861859c66e0b2a1663fa81c23b3831a52a84924b6616721b9f6a2758a2a2e592f29cd92f69cfa165835c3ba707607b2fca7bd813e24a81e601f7d28df5516c8ea5165fbf1e687b62695fb70f2a7b574cd3569a99225749c3668d45ac75f483be7165a3b68e9aa2124995568ec49e121995958bd52e58b83da51a59eb29d857615c85be99f57b77ef97b680796d55fdc3ce60856a75a1984e0f6993151fd47e9495603948952d57ed5fa5fa844a65b55fb110843e5fd54db60998760f59885091c9c2091534b8338aca981533f7c8a73d406ca4a4cca76a28596a62f750077c89d25309cc264454247091a6f93f0dd328d5495b28b895912ac266a0fa61e99e417312a817131dc8b281c8bf63f08c753f5ccee3544ebb298841d395d1c605f91a125fc256a28468b1bca0ee012451b3ae9146a78915d13bda3668e851a13b99e9190d73a13f96c512bc232829417305c84ae849925512bc4ae05ca126190897e4948dca1a2925925fc172849900643d901a849925248f8ba6190868a4968d3a8ad924e2338a2a48383962fe8c7e4868fc23f18fd68c3a0ba82b8e5608aa9129fe897e25ba96a47a501b190868a8498172401859647a858a4a1901a486861e763501b4a1a356486a06257e861e56a500705ca12643d925245d90068358de248f925a483a3360e5921905cc4ae40681728b8833a780501b12b8172371a2e28919007273a6d505cc172458a19a165a336580a189180c2da1804ebb7ed93d223293e525cd406553937105ce2a60ce81710e5e3162fe94d905cd34a813a2a63ae901a8498d8a8188d3a16584ae05ca2ee4688396473417334ea886832822a05c93364d0933e2e98cea8c9a2724018fe905cc2ca34e81726b194068c9861e25c5ac734e861e0e5501b34e9366469930e28aa88612b936e4dc8cea6b1a0d93aee1264d28d8a813a06234ea2a61908596835a2ee46991a20e591ce129cde601d439705c82ca8c58bfa40390164068ed23ae8e6a16d84a60c684d20e5825215c60d7190a0ca3a3a69a8d5604f4d2a2a612ba33647391a28368bfa4058fce888a0d54d2e04e8a9a126190868a475937a4d2a062187a8868328d3e0b28172503822a8c989739d68fea25ca619813e04e8cd91d58a9e35e44ba2e2459912a8a984ae454915e8c5900e82b861e8e762a78b891668d78642165912a8de900e82b912e34e902e40a861e8d8a2a58decd3a836a7e2457a712455636328d866e0b2900e3b485b6134a35696f82fa27fa5c2092827a6d081698d7e35e8b8859619e84ae45782da4598d3a44aa0da19c900e2cea0ae898915a28c89be4a1915228a8ba69fe95a67fe9d958d7c64243ca8861a284ae459915e8cd912a8a9a057815a0d98cdc67a165a309862c9ce099a0ca08da18aa0c85758c3ca329bd630b2738266a218e8e15da2f3a4ca4d58b8c6421a2c5961a28de21ba62dfa98893d8adccea08caaed8a9d15a8c9912d703dc0e5c583d26b3628307b81329b2600b33aa009896c3ba) (ReplayFast.packedGroup 6 0x6aa99ba6cf50336589ad6122902f12c81c212d8c1232d9b4640ac6b64c7502301683be4e2501f703901e0f1a259407d7720ef9b45404c4728ef4f27009a0ce2f78a8a2dba3113c8daf210f988d3c7e1ea4dd4edf3b784269fd4edf6d984326134dfb37e9b66613844a6ec4dfb37ea03e78f4dfb110843e64f4d9f6e3843e647428705c8d9e1b786e230d8285367c286364c1728064c7b1dd9df130ddfce3494be32f88c3674585127754c372f8852a13d9d5d2f8da9669184fa697428718e82852a5c9be955895e28ec79a942428728e817287782852a3e66a7d6a20529ec9e227f82fd0a1e66e05c81c21b78c121b3941e1b88a3a0a185261488a8e7b88a792a3c6e21b381720708a8e7e3a3b696a8db68184a8f68b842a60642871b786e21b3828605c81c23048ce214a8a7a2a1ca866794a7b349a67e3b7a342299a09d0a1c17207086e29f186de30486ce29e822a0a1a5aa36d8a8d2a4ca6a6bd4a8f83da24529eca7a2a19ee229a4a8767f843a5ff4a7b6799ee26bd4a3b99b81720708a3a8fa86ce1b786e25078c1213ca7c629e85b2a649aed29ed376a02a1e929adbae10e984928ec6de28e4a3f111949928ec1721b3a169275ca1a2359552a1649d31b386e25f349b76c39b9213e9b3119ddefe19d497701ea7a523de26621248670099f4a830a5c11f8d286070478771784867b2477f197a10a422472b0dc9bb107ec3ce5af404707e803e01186f641246fb758850e6ec40470cf80451bdc3620da86f31a7827615e403f00f90951b5ccba11e41fb00f909643786d6437803e42581fa435862a37386c63bb8f3682ea82a40e83460cf902a41282767d1907a97a816e06d90b91b5c662195904a82290851a3e24e8fc9a0513bc4ee67c41fb1618047a0a903900fc02607e8a922a28046008803e29b86ce1b79fed07ec17207083660da86d617d86f62a2835e29b803607e868e1bc95766c0842e7f885a507ec0260d9836a17d8a922a28046008803e29b906e07e86e67fb41fb00d83660d8957a07e46f718c861a42346d705c81c21b686d618c90d51b5c35e0da80366d99d3613c86d676346f31a38172070861a0d9836a17d835e16c95aa1b981f91a3c172070861a0d9835e0da9c6e6b684f272086e600d9575098c262340a98a0af468b297a3d5067c02606782720138542089441b00983668cf41fb00d9df9012c63e07040439ba81c1009ca862a38a9629e8a6a1e1a8be00987e22fc80421a3868a1e190d242b90ca436903226f8ba61df8ffa3f38c7e31e88aa2318b221bd81fa429402710687e22fc80421a3868a1e186f22a18a6a24c802642990d242b88c61c08bda4368ba631f9e963f18dea3cb8daa1aa9e51009c68e1a2804a00986fa1ca47e31a3a27e07f99991cac9c696181f69b9441b427804329e8a962a38a6a2a187e274687861a3868a05c8be2070802601084167f790561ca86de1068c1216290411f8c7861a3868a2a18a6a05c8be20708026010aafa41f84167f7872a1f886e2507905a73e847e71747871e1868e12d909d1e1c7861a3a55a23d9d3d1a3c68e1e1c78640f48631da979d1dfc04a29186f21be90663388d722758d3634fa5fe0b6877e420468f40b868e0d1909d1f8c1721b387291a3c1721a387e22188cc2130486389f8c9e30d47e31a381721308cc28ca468f218817221987e2378a1961a3a32a13047e321982ce29a81720099fde21887860128a461be8a862a38d5a97fa80633d82fa1f8886f1b78d25219c786950486318e81721bc80261be8a8629a9fde1ca8bea2f78a3632e88451a3c04a29182ce367a3a21a3888641447e305c8a8629a8de62f786e21ca47870128a46951477f184862a424472b2a18042105847916dc6be00d447b11ea3f6070456f15b91fa4c486624c2456f15b865a93c456f487865e48544a70c3a9ed085c9069fa41c3129821647da51e4b9a80a0709305085c4a64658216446905e418886e822a1264b89302553864680792f9129c216446905e41884a60b3a9f2861a29a8a3825e90792f24bb816e06992fa4bdaa1221944a712991f6085911a41790620998e8e832859a90880ce043810603e822a08d92fa4bba0b226b856e4bc870224f8f623c8a76e4bda2aa1feab4a1ca864515bd05e4188216446826690892fa3a3810e4bb89ae83280fa82c89ce498859aa0584a60bd80ce21b945a1fca56e4bd88522408b964bf8b263c744a70be82424be823608f822a085911a417906227382663a380ce043a11e49892ee27889e628d89ae26992f21d0870224f8f623c887861e08b222c988aa860a17e4bfa2aa3289f29085c21686a84a5085c56e08592e5129d30616d84a647d45b715baa91129c56e4b985b64b884a6184a0ca3a3823608f89ce1958d42417906221bab224b692f690f901e3be92de49844a715b92e6072a51e12991f515bc77e15b91951dfc77e84991f51dfc5b61cad2e2832822a09092fa4c0905e418886e34f861e8c9a75a3d78fea25b92ee)) (q (ReplayFast.packedGroup 6 0x434c02690850cb009a65942ec0269c74727009872542bc0268b250a7009a5c1427c0267d54d770098d7537dc02637d42730098271425c0268a65093009a2fd423c02682c4fe70098fe5422c02683f50830099f1941fc0267cb507b0099f312a6c0262a6404f009804d41bc17207086e2417d56e9f1842e72c505b0bea6169164edf3b79cb6625843e6be4e6f2cea2dd02dc59e02d48d74a792aa23192c102dc02605c80b639b824208f8046235905a7c6a35612d8be6add847a5cf8a622a08cf65ef48d7235905b273ab35235c02639b804682c82f60bc823e090823605c84b60a1847641787f2aa288d68a882029f54e6f00994820ab80fa12d82fa0a1804684d40b718ea75e02d817207084b6add8be639b91427fc8dfa1b6a30939bc17211e84b62f940b702d8e8d391ca6e9d4434b0d2844239197660ee970d391c3d20ef9c010d2ce460d283c640d9b390d2c34a6b04e475b7834b112965660883c660b425b10f966504ec172a9740b704e9b6212d81724168be607284b604e820207d825a416834a02dabca05ca0ce9358e6e391906e60b83ca608506f0f583c26154e6f39b83d68f64e6f6ab83ca6c94e4705c81c210c843e3919aba6559aa2aef8b7a9d99ab5391c1720f29ad69d78f8102dc6da02d434b41684b605c934902debca09f817207086a602d907a41b843e6da9abe65a8496028831604b81820d28e6e391507b05ca0ce93540b7638983e63084260ee94da02d986141bdd7e8359b55416c20204ea11605c81c204e82024168d9e8fd814a07d810e12d88e24508755367cd9ea59505b05ca57928bc1722f9425b12d813a043810609681724d2a469096c17281181f608081c237ea3f600d814a450875636788e2ac6884e0968a2e4164d9f36784421129839096c202ac6884e28b9f6104ec02612d81720a186de1b88046add813a41b8202043810607d89ce41e9052ac6a62a7d88ad228ba9ca213928a27d825a269507b1b786e291a506f4079612418ddce41883d60f69771418e1066d1505f00980462838a161e7858e07f808a013814e177a86104ec4b60a18a3604e505b8ac8d2504ed0561b886de12d828604e8a0e1e7858eaa282020ab8d86a1f413b00984b60a186de1b890569cd89ceacd86ce011813a05cab760708db64a38c3e0dc905a213814a1fc941e22981c6128848e656505b080aa9d415c4b6414c6de11d504b36aa9d9410c9a2263a1ad40fcdc221e8cd940dc442112982d147c51e90d9b51147c5161479b913c9c66a9d892312f7c47628ca76a3c9a4c211c9efe2f750334e0939622e93a1404e05a15c4f270098cee28ca76a11d8046404957292a8f2694d8d32921a5aa8045013009a55620b8cee28ca76a24884760119f5a404a4aa2928f2694d89d634ca4867c0826e85b501333b9f5a28c903640490327fe50373d481c140cd5ba54b8522535502f2b6a82540ae4aa37a94413dfcc3653c95b2143958130dcc3653a952130dc4f214995912a3d5ba54b84f2567496325898ce1439899258c4f214998ad11dc1723a786e211da7fe30d81723a784769ff86e22a394426a7863a99f44771b88a8e05c8286070892228b847698999a22f78f7e7c88b7a5808ebe26f828625882221b8957111dc28628b86e22a3817207084760bc89be3d4e76a4cc8bde2de96013c7d9326e9842a73b4a8f18e81723a78f529ffaa2e3718c622f78b762dc8f2640a8a8e3c7502b26f81720a18a2e40181c278382428919ff20dc858a53d4f1f05c8dc63188f263c78e9e3d4a7fe26f828628b90062f78b7a07086ce882928e0fa902a818955940adc6a6b5850a6864f5305c8dc63188bde2dd8b720a18d2636e863a3d4902a7f394c140acdc605c8c622f78b762dc828628d82f22358d293d4ca3651ea63936ec98634a48df2379c9613c9c79237c5261439c69236cdc6318470f123a19d1afc1ca12c84b607088da60b86be6b58c1232c8c9232e9b366cf9b321c3996207d96c61de92ae6aaa02260b81c210c9b266cd813253d94f29b29b2e1918c2a0b685ca3af46bf60b88da12c81c212d86be6ce844a6c985c219148db6ca84b2070982e2369ad640b8c121238c926cf48db236996212c81c253d94f205286be92d8f0a6ce82da2988a822e2844a97f9b261739e0e33d94c1236c8de6cc9b2a12c88da1c348df6ca84b612c8cc607f8ca66d1996240c9b3e36e90361ad8d8e4c948db40d903d1afccba32da4526cc9b466588dc61c3902a6cf903e1289b2a21788aa05b84b2052889e12d88da332a51a6c986be4e548db1c3902a6cf903e1279aaa05b88aa93482051c3c4b20709ad61c384922369b3d1c3c8de6cf885e1c348df12c81c2236cc92304470f6b581360728c4a6cf904232c9b367bc8fba3928f521c388da23796c620187661daaa366cb504312c8c12070503f40a9b3e21784b205288aa05b889e4ce502b12c81c23248ca28fb9b3a60b9b46112902a6c985c26ca502b12d84b240a90371229ad612584a2) (ReplayFast.packedGroup 6 0x47291a2474804a815a7313bee7f29a78312715860e0cf91ca4748cea2899f6a1cad0023be90191c9c726196a6b11c9e6ae0cf872a9fc91d61c9860e406d2de46247270b691d234e804a0118eee3bca0ba82ba38646f8726471a43e468472b2488a321ca8a4a012833e26f869640690063d4865a4684f53012a6be507472b0128a320cf89be401831a4748baa0b686a637a8f521ca91896b4dff62b78be56afdc666b3850e6fc54cb043820548cd09236c50d32b9a816a169fbd305c6a2249cdde29289ce01194ca099859a85fa67a48c8c1643489269bf519b2899f69288e2ae2888f3a35791996a0c5a21915a2f1668e8e0999a1b8bc857167cc59a86259e71b799bbab993e634952e3092892242992e202f92e566bc9be34b89561f559a7191845948cca4a0998046273859a48c8dde8a78c1699ea0be24982baace59a32a88afe0f38b312efdfaa2ef42c30b094e9666cab6821597f50482fd65ae7ae21459633c28849655ccb232d8d25638caaa1dd9f0d623c60e4e1939e4e993aa24e9381606d8b26078512652580b01197ff0b38a320bf827621957cf3c7906256f99a65a196ea5cfc42a5cd55bf734991610a9b8556ec4b212d95b38228645416c62a52a4423108a05d391c4223914fc3108905919dc42219d4f531088f5125ac42225a41c33f081c14cfc4224cf495b25681c1406c4224065007108900556be81207042eb0ba81c105cc1720704c2b1088c2956ac4228334b031088b01569c42266e43831088381564c42266b5583108aa5d55ed5ae0705577108a9913a7c4223a7440b10281c14a3d28e070556f108ab51554c4228285523108a169544c42287554eb108a78d526c422544548f10898094fcd3f20705487108a8d5516c422ab55417108aac5504c4229e045d710885d5501c4227bf53fb108a511137c42213753e71089fcd4f4c4228065373108a9794d0c422a4252fb108a9814b0c422a1852539c481c147ec42292d414b1088149413c42241351cf108a2391fbc7ee070511b1089f4d436c4229854f831088f81433c42294550ab10894853d2c4228fb4f0b108a3e13bfc4228e04edb108a1e13b5c4227b74ed31088f0939ac4228234e631088efd366c4227ce4bcb2f281c111bc46e070447311c81c111ac46a070445711581c1117c45e070445b11681c10e1c4220e14beb1089fdd12ec42212e44c310884c1103c4221034bc72f181c112cc4b20704bd32f481c12f9c4222fa441710884152f5cbd607049731088f49191c422191440710181c1139c276871431b18f91ce13981728499252165a80a505831a19ea75e4d08be6a6492c219c858a765431b4dc934239884e6a029416849925219b82ca5048d3a18f91ce095897205c81c21998eda3b58ed24f98e6a403831a9f88d9a05ba07a4fe4e6318f84e6849a35925cc4e618f941205c81c2433863200d8972501911a505a12618e92524dc866e8d684e618e937284992520b2863e473825616584760a1941205c81c22cb93fa4d0866605f8e6125cc4e605c81c2504863200d863e473a2623d58ece50484e605c81c2849863a4949372199934118fd49a13945ff4299fa1139d4124e8862a25c941612f81c243693720b68d4e1a5863e17f934247e925219684e6099854a473858675c44e712f81c2436937218f8972505869650493a218a93425c191fa494865a56f82da35385fe139a65e9bc8a4aa9e92fa52399b24f990aa97f888a94250ab56f940633a9df62b98cfe778a1a242a51fb25c9416457c2da89e50db5048d3e43693a218a90ce47e92520d0833e45791ce099859a83290d284e93d147ec97286a9415436d3a225c941647e90da47351fb12f81c2825915e50493a218a803618f8dc612a50db0cf945925ccd8a37a93a225c941218a807525cc9724738d8a12f81c292a863e43691fa45794ea4e851fb25c91ce12f81c218f8d8a37a84ab099859a832a13a12a49734e884be070863e362a4aa50490ce0cf897249482ce09d91fa219a20547ed1fa4e844bf10884bd131c42213154f3a16aa2e9f054eb0d092514f4d3d208a8f5e50152af3f992ad47ec34645750db4dc8d424d084ca876864a09790ce97a91fa43693fa4f9aaba4f454ab2898cea1988d3a819549b02d948305c84c14d2d3a24d2945b86a9251515c046423538b34e862aa0e534b1a98de94ccc8b684a897a518532790192e14c4c98a268ab39237c8de6b49af613e9ad54c2c42a25853074508d250f1c3c6923530300d9e3d4bfcd3a3509375009c02651544a700984a54bec026749495b0098959306c02630652f7009a3dd4bcc02683a52ef0099f6549fc02649f52d700992d52d3c0262d3416b00981694b9c0268e252e3009a2554b6c02685d52af009a3114aac02688d528f009a4854a2c02685e4c1f0098c1d27ec02627e5287009a9fd498c0268c85233009a945487c0268735217009a2a947ec026a7c51f7009a225465c026a7b5143009a959446c0268c750db009a185)))) (q (q (q (ReplayFast.packedGroup 6 0x20782a13eddb1e2ac94c23a98eae7e68e062eea0023ed510f3c390c26578ee66a950ef116a0dd3edc8060a8c81a6c2a20226d4293837852613c930a0a482a21169c790a8c57e20ea0de11ca9b605c84f214982a25d28fb607d9ffd3edcc4a6658c8e0809d525088c560ee9d6695c9bed323c17213242a3079813211ca9b60f4995239f9fa6744429315f883a019a0de4c28472a6d84f214994c230d845a237813243b99963ed82925d283d293199510a4c0a607d807a13c8526990a4da0a482a21d98c8e6fb83baaf5910e2d5955d3edc4f2149804607281ee0799d525d2807a029811242382920a88c8e9368fb61d9955eaf59bed43bc472a6d81d243b84b20c650ef05c945a16283d6160955e44f90ee32fa679516c1320198aba71a530b13c852615f883a111873e75748db236852613c9595236d52613e94ed20ec96274f473f74184723df94c258982f20bd930a1cf84fa53b982a56d8a0e655945a8b195aa20b9b12201a14a20e9b0a26d806aa95ab0a6c6473f4c29d0611c94c2589984a1918f7e0bc82f654995b62839a5617088de04c9ff6683944265588da1cf5a0f54995b62839d0611c94c261282f60bc8f7e9d18cb63af883a51684c66e089b66839ba1695d5269af86094c2dd06530847258982f61918f7e14984f24c295969af9c79589dd06655847556ddd0611c8f7e5309e0e4d0995640a54f756d850e53d55ff07b815d556d55a69555672929f1e36c54a3310a8553f8d62655995fe3f894a14a9dcda620881e73152a36de9be6798529b1d9811d45fc60e4a692a24a9ab7e45f5d43160a2c174fd82a13e984974ec76a01a8aaa17e5d379188d2d17ec81617e5d27205aa55746d08a3705d1739ca445744c06605544e729384e5742c50e5985cb3905a42a7e45be770ca06a6405a0f072a6c9557c4f21499d59252c02e005894a273824d484da0e1429be53c9e5aa6804c173778c1d19acc16557456f15b8f2619a864e171921168feb02a4e59f768f99f5725cf2615b5c6f0b795f171ae4c67b55c0f6be9a3214e9d016fec54a08885420ca5bf36fe9c0e1439c7e62c974e5129bf1703dd026529c6651297e56fedd6a1439ed16d5d47a6d55b77260aa2e3485b57566952a14396496cdd6c65a8853a5db5adb6939ada6c9c5c646a82324e75b0f23193816c0d47a3df521f08f908ea62921d6a2cd3e360c60e33a8a26360564f291a70d567d59e54b850e593483b20ea1f1696ca0a0bf59fb69699fa6e4852a6cc5a5b6c09a8a1499a596c0c52214e9dbd6bcc3da8a55a4f6939adb45d9256493954e4865a4f17191aa4d5939e4e989b21c9468f1a39b226939d6d69fc9c62425a3f68f9b761449b0568fc53a1429d4167dda3e67d850e69f5a436909b926c3851267e5a436909d521429a896b2dd126cc850e76f5a8f6e59a8e1429d55693c53a6935a43143853a6905a7b2338319686d1ea171929167cd0f2458954e44b59e30c6949a22c94d522ed032171831a53588ba48d522b171922a3759255535d2461719395526d23e17193854b7d0f617191394a7daca67885126a951033318d25406d6965b050033959aea1119885395c42e10e983d2f7dc8a771843a630472b71f850e74045c70cf8bde0c486a648e90020c68bde4748dd617186521838e56472872a8c94e5728c8e561a985c61688646400831a2f791d237586521838472462a7364b7910246f4e57400831a2f791d237586a617185a21918652011860e471918a4688e564b7a8d23bb91be3cd895a88491b5257d0a625750030cf8bde17185a21a986460c484b29604f5332a8de92f7cbde3a3859a09989ce17185a20c486a61a88a4a3d4857202ba4ceace83b634b8a5ea164f5317185a22f783121a986a22498a4a4004efb30282368324c0b51e89ce7e38f5213a4bdf17185a267c4727183a64d18fe1c214f45c73be8726099859a57a85c69bc8b16a4b45c71c98efa012859a099ab4a27386a61718dea18f8bde30283852f7c59a4068c1118fcefa1c99a1a166860e16092ca4b1863e52aa1464af463faba8725171c726aba87263be9a1a166804a09995ea85f949a69e85c618fa67a273860e4b292c62ea94aa4af82422f79a99171e67a85f8acea16859a09995eaa1a85c6011860e82f92ca4b1929e34e8f5e4af82425c28a323f5824653592aa8875a7b160a7a1686c26616695ea27386a6371970699ea17e2b3804a526a85a8a585820dc94f61f755eba008571406ccb632ca17d3bfcefe4174efb1c9860e4dd8efa4de8dce166a0ca851822a52a936d3bec726166a1461c98efa16689ce29282663a3a0ca4069ee2686501b1c9859a273826639e834244bab369338572400d47a16689ce0998e8e8329ee299f8f5339e8a663f24efb24987271c9a6ae37197069a78dce9ca47279ab87260cf8efa0c6804a40086969bc8a4a0c4860e47291a2474865a2ea8cea972a5825059e6657a901a69e82f63bf8f51406c4f61489d3aab39b6d400c31a9a7833e) (ReplayFast.packedGroup 6 0xa186de32c8422145aaae9ff4517078828632c86de0d28d25078c17243681728b185aa05caa220be84b63248cba9028de21d5830627b81e218881f207b965e609a93e145955d188c1724588622998912d078e40a379889e078915621792d210f99591d5c2da1d545ab05c85aa28b8c923798de21098432983848612498224b48c2a80845ab05c85aa3efd0b210c896116ae9e605ca2c605c8c92379848e37885aa4c34f232a28be5258d0b261f842660d483b20e896260b4e476bf94ee0a84de74e68f2210c84266114de30d280751d5c61a05c46db1b68fbd1b9e53e2c746e3347a6cd186c63218693751b6e612741434b1b895fa0d2847a1b886da57e8de6378834a1b984b605ca2c63918756a8882fa505a3560b4831a81897ee50088ea227a0ee02292151d5c17237984b65fc46e712d817211eaac28b1434b1b681720d2a08a523434b37984b605c982a3788de612d95fa1b686e61b881725a4957651897c21d5926650a83491d5c14a07d82021d5945a2c08d9e0c5952621784a2482434b40d834a564870560acf825fce75e8b157ef72f98fe10a9b71078c1e207b92d1379c17237984c15f0db6e63e843e77b503740da54e0f583de595a11211296dd5e3c77a1db99095d0dd8210e98b55bfc85634b56c36308c4e632569328da3568f382d610356277f08111586dd820f29c2157ec6e204e4d9b265899224b8d9956dde2a5e183de76055b3647843273655970bea35601e9081443ca36443556755998861129ce5559c43610c992940dd036ae3555f6b5987610f9c81549d93678d843e6ea546357294a610f95154b4d7ee5fa84265fc45e705285e64b04ae32b88be540dd036631843e6ce52c305292c24b4840d0d2c34a6fd545b57eab9d501c9cea2350db43682f94c4c3da54a413f04f95514c2c9c65f04d4b35295653e5c42a3e5528b2669311249e7f224948f728d88f51dfcdce1df43973728395473c05e638506f41b847944fc8ae586467719d84711bdc6f64a24bc75018471102cbc6102511b4738471041c10603e910f42083050dac36a3358a99306d09680c825e7b9854230651030a79c053fcc0463fc50efa7599b107ac1eaae2504b197946140acae22b58cc91ffc7fe2a6460727b86053f2cd3a18aa835008c01a008801e8134fb70f096fd3e6ccb611e4d9b032804d314c4b20484c372f4884929aebd265849d35e389d285797e5274cd6235b97dd25cdf0a5559f2921ec76e17e473f2da81369d044c7438823246a42ef23682a213e82920bb44130bc82760c9a676ade9e0d0bbc57e237873e29a42a30a889d283742a30a882ee104887a15f94c28378c360bd84c626fa3761cf89728fa44c70bb82a215f94c201e8c367f08d2a13184bd21ec57e53080fa01e84bea1f84c732f9d35104e0de15f94c20bd82f20a88c3613199568fa864617791190bbc29215f887a26d82ee314a0de0a8841256c9239104c29215f887a26d82ee31496c21049b220a88e7a32f84c5314d6c2837857e1b881f20a2a87e43c42ef21e82ee081487b15f94c283782f60bc8c360a882ee0a496c221e8c5232ea3ea9af92c24464c53837857e0a28c521cfaada8fa4c531b380b6a19974245d487b5b0a0de15f995e20e81ce21e84c61b3a8665d090f521ec57e0f1ccc244042ef0a882ee04fa0de15f94c230d814a3669e0d0bbc57e1cfa3e90a8c57e20e829283784726c5857e43b88de0a89b120f19b1a313831a2bea0de11c9b163139b1e04c8ab215f94c212c8c5226d8cc65108d5e7bd8f9a3e79f8a0bb90c25a48b2a6a983de21e4c532be8c4e04c8ab2206a8de3e68f9e7e282ee430aa4e2ca9aa621ed6c21d9a9a10f1c2926c782a26c4a0de11c90ee15f88de6c58ab20f18c4a3288ca651089b6357887a7bd43c70f1831921ecf9e0bbaa4e7ed96c295c9aa50f1c2920a89b1215f90ee237813283784726c594c231a8c6626d9b220f18806207a3aa6c2995e21e8ea63aa8e1a3928c52246a78a242a1fa07296c2216904a02697420614c531d987ae5b083dea25487b022a3aa6578b6638da4ae6a99b0695c8daa412aab21cd99ae80b43c7837829211c90ee15f88de0a89b126c58c6a26d83c63199b222d99b1e05c94c230d9f8638b8e3a7e68e068009b0a40a8da27838d2e21e882669f43c76c5805601a96c26c2820295c87ae6a989160f28afe2219b9e65742a3837847243b857e23782926c59b1e5308c360a88fb6312930a0f19b1a44f94590f1cc4a04c8b66314910e6c88ea63ab8dfe7e68e068009b0a2b487aa344a1226a984860f196c290a8fc9516d45a6c2806a7e1545b2b487aa809530b3ed8c4a15f829283784726c582a243b88de04c94c226d8c566c681ee44f815e015806a5b09b0a2b49a5144fcb063ed8c4a15f829283784726c590ee2378b666c781725308c360118e2e38e9f9a381a0026c28ad240a82f20bda0fa7c78a993edc57e0a4a0de11c9b1643b88de04c8b663ed910e6c68c9e0c642a35308806)) (q (ReplayFast.packedGroup 6 0x37a8d4e0b042bf0d282bd10bca9210b842a1119cf5157c5264b742bf4848a4a33e8d123458dde4e6804a11c947a0af8b0636a8da27c5855e086a67e0bc82f67838a662a08c0a2d692661ef89a248eaafe40f89769774c0b3a38266302455f4848a4a344939a0af8daa7c58dde3458cfaaa59fba0128b06116846a51e847248e81caad1821e15884ea299aafe2d68b2e1d988f297799fa042855e266d4021629a19157da6a6cd917a2669b3a60b855e20682324f8499b14e9dd64089c09157daaa6b59b3a60b847e206919d0afcd1648482be7668ee640942bf484939a012855e3778d163448a4a2668efa0af499b4e6804a51e8d124848a4a15789a685b84723778cfa525821a99f82f20bd9f022998a82a7287bf5248b5a41987be8dd8999525cdc6aa5804a6b654932b4a075220c0be1ef88821d8548f4d593a6553939d157c21e1579f02370541728d9969500d1aa17191754e6d2124d6cdde12f52df14a8a854b4d0820bf52675c48ff5484ccbe37a501b40696965d2853a5a7520b710832546eca7685ba67e3df517b6cd9a0a67b9022697499b212a23e266874a8e640e701580e545cc26615c514b20692a5446c06a2ad881e7ec50174059805236c8da53d9585246c91a1469ac9442ddaa1439d0d43fca3621450db021838e69d8d220a9824d42bca3242ba58e9c09d2242d50b34849ab931dcd3a2e98c7540dc52613e8e45405d01662b84f6633501714a85126265007627985276296613efcdea92a868d301cbc64464bdf3018bdd1a9e1023ef84461a9500373d90025049a25400ebd2732852a1449c8e71dabc65cb93e67398546ab49bd63c08afe0f3a00e928442f624842e64e4fbf60e991e10b98813eddcee5f49ec2716944a6e94fb328094f122bd09e15e45db45c85c648d923e22b94d50b0c5c217385da0b04faf12e83721af4e571928dc1030c0c603089a5078c1e242c4de73958de53e4e88e2a64f8ba22910d3dec23e8324c172928ada305956d3dcca0e27b9fda1634c273098f7245280d646e4f73309a8da03890f13d0ccc632d8d9d1abc6ae00d4f0764c984e0f0986d05ec77a05e4e97189875510cd66610c97193a2ce8a6f483be5ca4e8b0f683c25bb4e573959c2e0ef979d395c3da3ed4e1f0f683c25c34de73799b6937cc34247a4de76ac83ce5b34de30e18479376d85a63a82e26394d8f5f08d8e112844260d4d8fa339b49175c5d67db4caf6ba8e566e64c736e481ee6124c676e381ee6104c2b6e99ace0f396e9301d81a10e9ece75885126a64bdf71f9a321449d011cfd8a660541fb21c873e400843a07e9aa125aca3225a4ae30ad91652b0c2b64454a2f6ee9cfe10a9945258c3ca0f796b921cdac26e683ce5b7473f60f98220f38c591a9dae610e98390e8cb6610b8592af1847a0e8982295c88a63138afa1cf86a61b3906e60d8d8e1238c063ec8f72376473faf1842e16483a2608a572229847a12e842e08081f660e97ea9388fae7e59a821cf43a311e842e21c89622bf83ca2a8906e31983a1258c42e2a889610e8c3a23a58f767ed496312f84ba31281f637c97e921cc48211f97ea60d81f61b384b9164cc122f788721648c72a50896261d843662d496310e844a720459321c8592304896228b843a6f08386297a022a13998528bd856260c38645eabf5258c87216489620ea4593304898210e844a7218592720498330498ba61d859210d9741258ce963dd8e8a3c187763cf8bae66848733049c8e6318432760a94231c8872ab99dd521cc432760859276994120e1abf66978a5e005aad23c0a00e0ea83b670041531dd8f8a3e48f063878f3e05490fd1dfcaaa2a98aa27a4475718c935913bc4ee68d46eb33a91991b4c34a1ba466f86a9239199c9be4b845d32829fc2420459f099a5f296d42b718382b6458859e174915a33a919a3fa8ece19b912e191a12643d866644a45d3174866f18ea08a4b745d317490f20ad8a32167912e191a12643d866e26f8596401910a16283726ca86d26d145d3a21824288292dd167c1724b782b60b3804a167a0ca67ca206456459f05c92de0ad82767d1816e44a8a4e012912e44e86564588d3a011860e08a82f64e2915a26fa50a090824a08e92e21d090f24bd814216191561dfa43e300a22e0c6901622a8f429c588721f991510adccae44e8d8a78082b68d291450adc2b616782b605c803618ca126854459f1d990f205c8dc644281220388372162859e1b796c5167d9e605c42b73718d8a2739e02174859e27382425c2a79e020a32e0ad46db2488a0227988524f886222608cc6ac146232b09492529881252540731bb80722028dee3c045ab9e1846a2798a0a65f45172648515164ebd211a45172c78f79108d60a533851256241e33ef9ade10f896100ec1e22de81721458f8218e803a16484222f98ada1b645930d281720788f8200e863a1ba403b0788172554803a0068f820b6863a0be830628c859209345170788b7a2b88171078c1720d281e2) (ReplayFast.packedGroup 6 0x1a99cb21de96dd223c6461709aee2da8afa168800e0d6cc4a39a400f0d68b2a3e18e5a0038a59098c0f226480be286814222341ab09880f637182768228dde31981aa39d980a3034e7719184b21fd41ab3198dc603d826206aa08a377827615f81ca303895d31ce1ba8ddaaf5303c2ce2938a32482a509257cc0e183895e0d1948d20ec2762938046aa5824a20ea509319c262377a08a0b389ee9a08c669a182fd319c1aa03d8d1a09d9f821d08a4e28187de0988dde822a68234d8dc60af8d02669864611c857e011a26a2589ee6192854212c8cc6a4f879e319824a20e8c72219cae221981ee07c9d0a5954c735ed8ac24a492b649c904a4b24c671fda3721f489b7183988e0d1895d258c9ee88a47f70ad916a43c915a0ad954e44c4293653995e144997506acdc60af80f60988e760a4a08a06a87f609d82ce183832a192895f47491aa47591ca33aa6ee46647f719189be6028d2e33b87f633b8a4e09d89be3199f451fde81a29382769428a3226f89220b380469ea8a9a1fd8a1aae4883a00789b506ac2768228a4e257a50a0af89be34b8cee258980a0119f4631981aa429a209319c922a2b89b713aab39258c02e031a59d257e08a39d8262371948e0d195ba2b842937c58692191846a0a4483b28c8276494a5f27c4875a25745875b683d625842937c5869219182623318ca209d8a4e0af9f460a4857216189be8829ee234b458709d8e762939f161a486460988ca23319f460a48572810845a12c847203d82be161a1ca34b812203d82be20e89b614989c2319982262f984660f98265958ab281245877d1826219184b27e39ee2a2baa16a7d858526dc2be2628cfe635886688681e6648486707b81f25a0483b21991390a4c4720af855a6d080ba82d8cfe20e90360a49bae6ed89b66e88c720c8458703d860e3719d4245f8efa161948d3bed18e461918224e91913bdcebe6b44e773778261219c58643c46db28c886688a426386a8de903dc0f639d41032ec923d03dc5c60af8dc603d893209886da4d2a0ca24c89ce171822a08d90163bd8ffe3d9a00a48d8efa3a1859a7e381013bed5d64d74ef79cca32601292191b6e0ca37785c603d89320988dc608a86da495925a48686564e246db012900612e426327380460af8c1a83282623bd8ef9098c0462738c1a8a3a2da3a340f71b68dea66285c60118f521b680f637a8a4a2738046248a58a0908a3242d82627f992d1405c5c649546db37782be4059026aa9a28e09782ce29389ce3a1859a8228e8e832a85e43486460bd847271086da2695027405859a85180f5405c9ce17180463068f5342b924d39dcf5239d93a637190164098d02183935634f8266832a13a08a8f5e4e050270af8e85405c04639d90ae4e7500701190ae273826616695eaacda0b53d4c04639d89ce30693a63719226401935a0124e773d48e7648993a637190074ea8d3a183859a832a14608a939e9d686ea25b8fea82ea79a3654e774e982be371aaa639da08a3be4f5337784c939deaa64e78cea097938226b8e767bb93568c987263ff822a3d9aa1684b938539deaa64e7938226b8cea183988e4ea8a3653e8e753bec9ce3a1859a8329ee2040c10282d94e13bdc4ba0124e9f59c841d3a1c59a39e4e476289812144992d2f8d016685843a2f8455f157842d368c42e302a3ea1448a85303cc0e4c791224d54d13687843a603488f071888e8c14cab40198a1302c36e8fa850e10b4b4715b9d85114c4523bd86c52a4ca922d19d5e1429a952d1c53a1439a452a4dbae67f85126c549c307981ee5b5491b0278e860ea48df7a49a861449d49236d7da5ab85125d147ff0dc9a191efe0be04844fb12c92390b0ca3246589c27f9a79d0afc34a0af8cbe13242bf2368cfa0b0846a0af8d1620e845a23781320d28d125308f7e93f8cbe1ef8472072870613e80660558e2e3899f7e7e282926f8961e43087fe9589cb280983be5da47ff0b0847233e84fa0af8d1611a834a93f829258781ca20e845a23781321d987fea61910913ec1ca33e82c211a82be345883a11688de04c8472391891a1d987fe2a484fa6eba9866e04a936cea9866cb47ff01187be0b0834a3458cfa93f8cbe37a82be11a8f7e83e94c20bc82f61ff808a2a49f3d246c2c2345834a33ea4fe0af846a32f87be23694c20bd82f208a845a3448dea11c804a3718b5a46e87f22a4824a2464a93011909d1fce376419a1fa1fc814e07f884d236c2c211a82be33e8d1653082f60bc834a32f8dea83e8d123dfa4fe1ef804648787fe84891710a8e2fa9f282a223647ff2d190ca1ff42a314682a213c89b51efc2be0d282c22b38ad21ef8cbe34590662a4961245c4a9337a822a0128dc6246e25e69348db9f289191efcace2b588d90b0d3e60d282be01182c23d48aca32a8e9e56a8a4a34586468b18cfa3df82da28d92a90b0ccfa1ef82c2236c2be34594c11efc2be8fa8cfa10b84fa3458c110b0c2f60d282be32f8d1633e8f7e2368646))) (q (q (ReplayFast.packedGroup 6 0xb4c046126a7da89282fe0b488ad0d4cde6049dd32171921a193920d00cc00e06a80f6012821612c831a37a8a4a05e8d1a340846a11684720af8dc64ec8da61538542154812683c80320bf8a0a28482d6269835207f81f602f884e69081c6315a1a25b888d50d4c04a0d4901a6939b260a091750d4ca1228280460809fc22279a42420810a22e412708a82f2098835228089a6049820672c879a8f49a4d049c8766938126209879224243530bc8046783814e4318516366808a2bc42ef292857aad9a93a86e8a0692c8dc10b4ca4a152821a99f947a7c08cda2698a1a2228dc105ec17a06a80f6266429391ca572081421703d81aa48e417b00381aa03d84fa05e93b2003846a11684720af84ca072821607f82020a49b3a7239dc663183525d942930c696c20a48c4e6cf976a0d49c910a4ddca722999e5d8826f93d9fad085c17a4ec800e11c82be085831a09b9dca3159db109bcc6a3139db9085ddd27719db607ecc5e0c6417b05e8dea07ea99637182be03d81aa003817a37a81fa08584ca01282fe58182d2284aa3a7e38cda34ba3ba92c8855085c4ca11a820201282fe96a82d237082165569f8e69a42175819f8eaa59b3669382826c9916e46a41fb05e84ca37a8a4a003845a06a80f601182be371822a07e81fe085804a0bc8dc26938a0e0928f5a053909d07ec17a13281ca37a800e11a845a06a80f60af8dc607e8217012822a69389be08eaa0e58141fb29284728b58dc22818a0e351879e99f81fa4779c8e7749d96123930d07ec1fa5b0831907ee67e011a646ad1a6364a28d2e09ea0b62259f2609290a61f2811e04a85da6cc975eafa9db105ec00e06a80f613e400f0af800e12f8cb63288cc612e817a085826e0a482f619182da06a80f60af8cfe7de82ee1a9947e0d689a207e860a2838f722259f261f285d90d6c5763d6a1ba82d41fb01189a215886e607e87ca1c59f2507ee42a07e429309b82be00384be32d817a0858cc6328864606a8cfe0a4835a27889e627a8a367deab4633d89a209e8ae61f2889682d856a17385da1a9435ba6686450bbc35aad2429328ca99909bc00e12f8cb6331817a0af8216191a4fe09b85de173814a5308f7e783426f06a80f60af86a6164842e50782ee1578526377a1ca34b8cae24a89be959877a1da8ff65b44217ab9abf60e1801629783b65bf417b12e81ca12f8cc63288cb631280f60af860e3718d02377826eaf48382af1941229a896aafd838608580160148a5e2a783b605e82920fd84f610e84e264144f77359bce5c99f0d138d85e47399190a4c2920f28812138967ea959675138c43a5cc9d265ca43cb5c8843a59b42930a48d120f284e24f8881a2ec978e4f344e308c8cea47443cb733843a6444293204876e4f893be46bab7e4f0417baf482920f29936643988a619992a05e96790f2ebd240083ca5f597ca74997ad0f2c13280a9e8e70ea04a7a142930fd9c467a891ce79e426f0af80f606a84be32d8ca23318d023778d1a12e800e191826e173814a8af84e227889e60bda93a00c99f6690857a2689512176a9ea07d83ca0dc82924a78316125920d138c64617382da0bf835a15e948608190c69af948a56384e228f950d138c3ca0dc947254794b620684a20c592050f2d27247b92922ec85c619792410d6c996267a6bd09bc6460b680461a9947e0d6860a36889ee2818a0e1e7a93a15e89a209b8b1e225907e17689761c7824d0d6d47e1a984ba19185460d681f607ec1fa686435b15284e20b68046081835a0e8a1be0bf89ea8a1889e4bc85d90e8c2f63fdabf228e81250d6c0460059fc203f9f2a2488a02a5285d907ec37207e403398c8d022a4400f0038cb612f400f12f8032003abc6af493b219185c216f81aa03d82be3128cc6ab99412afd8be21538052212923a0728206550885a0d683a20f2843a45294990f2c3ca13d851261c98aa1218ca913dd9426449922624817a5a043cb34491ce59443a30e89802614851261a43a310e914a6f69bcea959bc90d6c77e1cf88da237877647385fa711403306a80f612f923a072800eaf185aaaf4864617085be16882be3128cc63f887d2ab99412afd83862f880160148a5e2a78d1a15489a61d8885a00c8e4610e9c72688851273a4033237992a7a8887a5f2400f19185c216f81aa03d82be00c923a0038d023028cad003c0324ec864617088a616f800e340835a2a4400f2a893b219185c22298b622be803212f8cc631285be8fa947e17285a20b681aa03d8d02346855210b8da233382f6098820600390c61d99cb100cc64617084be33186a631293b222985be8fa947e06a80f60af85920bb84f213d8cae2a1923a0728cfe2238aa200c982651b83a2ace8c5a159a04a60840332a88afa10e8032ace85666a883ca3939fb66568f8607da00e92896bd223d5166109aeeace813209e826e9b29b7e2558ae63fc435b03d8646170941234685be10b8c0a54582be32b8aa68fa8cce51f888e1d9835a0c68cc6) (ReplayFast.packedGroup 2 0x5ecd1aa4e41270128a326b64033003821612c8dea292817a34680f634081aa0af8dc600c81261518556a4e82ee69641270129a1a12c831a292857e11a845a11c835208081f604982d20d6860e489949a495a9a6486435b01185c64e191aa4c7935652382560b289667f98e662d394d5)) (ReplayFast.packedGroup 1 0x85d06669341ab29e9a3d03ddfc20e8403327889e6a4e400f06a80f6371800e0498031))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(1,18427031855117),(3,67469501),(4,3662869445675231742980),(8,4259575693940462213),(9,14662792461969),(12,29718835879),(13,49349180),(14,62232769),(15,83520),(16,49096748),(17,163),(18,49641004),(19,11152187264132),(28,969969704023982874121),(29,67205180),(45,50672273),(48,15284770000519),(57,4757210232805134854),(61,302595154621021352760180288137),(64,7188486389258782),(65,7753502904623753),(73,3987950479263989804),(78,50690213),(79,31854501421),(82,53302829),(84,3331531247967499196937),(88,17482177905228),(90,6486178853885060),(92,98860),(94,17690757001895),(103,1709247763881813415044),(106,29039611540),(108,4583130353958453829),(112,16588957884972),(119,2227125164045492047888),(120,6697972818541613),(122,7298686284197796361),(126,32241406545),(130,32262652456),(132,14593399007876),(133,1154068668166580182515732),(139,32262669953),(145,7755223844334725),(150,3319438599764855304),(152,1182643180087967907127951),(155,3908494734137865),(156,13078485607044),(161,32265831101),(164,32132648593),(165,2051487175804404968068),(168,302638770509096576537539987600),(173,25404964368),(174,1158975646099687262727312),(176,14661987152529),(186,8809175004812844),(198,122992),(199,9024754726062264),(200,2003440557538418701),(210,131777),(211,14589372738180),(218,16867739158707),(224,44911149),(225,59853357),(229,2292234432866442769),(233,10351220965264901),(241,32812409528),(242,3536812811609987592),(257,25143612972),(258,16592989419052),(259,25009394733),(260,4006598200234163861),(261,31451845677),(262,11770663865476),(264,8599512952678468),(267,8601227446249517),(268,3320640023050607112),(276,605460207108759785588748),(277,44911148),(278,49632812),(279,62215724),(282,49629740),(283,62212652),(284,62224940),(285,16524534708920),(286,31724754084),(294,31730014875),(297,14662524023441),(298,17624447136401),(299,3319865970081935889),(300,63250988),(302,50405421),(303,63012909),(304,62988333),(305,4583129522865733653),(311,32946117165),(313,15903245308575),(315,12944004434068),(318,16587205193772),(326,16520107335761),(327,8599305716801593),(347,8950050066086975),(353,4185825808144691753),(355,33750620868),(359,14665085170308),(365,49349185),(369,49578527),(372,7825795794670212),(373,303881550973522107255833045037),(377,7826077124482605),(383,8599858827564166),(384,17205419931306),(385,15212286403754),(390,48790061),(392,16246171076685),(399,5555658135583092772),(400,3320923432240312328),(401,25819444269),(409,14659033574026),(410,8492652824181913),(411,34275930256),(413,8636487527661757),(415,4186672297880359484),(417,4294758823563436175),(418,32275024590),(419,9023990740887680),(427,25266782783),(431,8492100106874916),(432,16520779472969),(436,25953925304),(437,16589494768804),(438,14659033574545),(440,8213242658255539),(442,13378874565241404),(444,34272267423),(445,17626474858655),(446,4620001784352533100),(449,8460291599344807),(451,17472090308139),(457,3409233519687530004),(458,4620283260134511653),(469,13219120839213),(481,2365478983216533626411),(487,33750622413),(495,9023785384616073),(504,53835308),(507,4349224923859874860),(508,302629061304799706081398170251),(509,2346562212493709606928),(511,13219548125733),(514,22279225379337),(515,9326884411413508),(522,14588969296009),(526,2254851861522797903404),(527,14318919776273),(536,2143249838917807275016),(537,2347138672697867833425),(539,17624996086461),(540,2180900993045969785380),(544,2153196821634141203599),(555,6697285086418052),(558,4330717392640752721),(568,16520376848465),(573,16245767615621),(582,1894047872303763972),(585,66970265),(590,2310320025832297020),(592,11970670339830292),(594,32940305031),(598,7508385767957036),(599,1201439906947865499430929),(600,65879700),(602,55921197),(604,2198916833978351161988),(607,1043666891112028323353),(608,43862573),(621,314950319736905530195733671953),(624,14311914217997),(628,4620287248282221064),(629,2365695476518659649690),(631,61175973),(638,9024479977369762),(648,2328263024805976649),(651,4620071603340893229),(666,27971111469),(670,114324),(675,9022548440860800),(676,8601228520007788),(677,2051559268164045968004),(678,16661580728482),(688,17480152010768),(696,34140921872),(698,17623384682661),(704,8953355317630509),(707,605617779863139998005268),(715,31729752721),(721,1201661267876752439458861),(723,7508523206910596),(736,8953355324203150),(743,34423558357),(751,4850243565865965612),(753,8636489277210813),(754,31871310380),(756,32408705580),(757,31869737516),(759,2365587070437871910957),(761,16317982808109),(762,30644963373),(769,8636695704076477),(773,1206467456448254190367789),(774,14865192006289),(775,9024755127647394),(777,8950594844818441),(778,2365368433783070544420),(779,1025761389537809930756),(780,8953355325263054),(781,16589365020716),(785,13764334214153),(788,16588277355052),(792,34421983928),(796,3826311411497773712),(797,2310320029597474381),(798,1893942731504359945),(803,62988332),(850,9024754320254106),(853,12674016471191592),(861,8847939646900386),(864,6658452662299161),(867,8316593789500461),(868,64324261),(870,3806889842917838980),(871,8317830740090925),(878,34423815864),(884,17474108293648),(886,576564905614800028717555212),(888,16248447521837),(889,4186036914377227305),(892,21223460881),(893,28637742214),(894,9023442327240749),(901,1893062500639578633),(903,4257248014376391205),(917,34291178559),(919,29165166729),(920,22995077677),(923,28681277053513),(929,64082073),(930,4185333223152701989),(933,25818593837),(935,12805892552330),(942,30784706186),(948,31451848237),(949,30644972077),(950,25682597421),(951,9020141376438317),(957,2310120247737567228973),(959,4620322430241800237),(961,4619860222230417932),(962,62212653),(965,1554730468706301129821204),(967,4619860497108357165),(968,16317171189293),(969,4620073118808489108),(971,3848456387856627435580),(976,9058970296688685),(978,32126883373),(988,8848145395296913),(990,78469),(992,31858447917),(994,14112768209542),(996,2365551221418806571170),(997,3523665670982157),(998,17693301363876),(1003,4348238106636343849),(1004,32941123277),(1005,620096085756225303978496013),(1007,4584258726689065108),(1008,27564001837),(1010,1182883853708244057108),(1013,63810235),(1015,28507699805),(1017,2264039697964074353818),(1028,4169151857935082646),(1029,25408632897),(1030,8597240907108360),(1031,4618171372372295721),(1032,1966105741225107465),(1034,9023792652591269),(1035,32945580211),(1036,8458432407446080),(1040,7226635239367304),(1042,605636478632801318755857),(1043,2264057852479580744237),(1044,32274481853),(1045,31860292241),(1046,2310320025829129748),(1047,9023439911321645),(1048,4619861459183140905),(1051,16243745179776),(1054,2125489478873190581402),(1056,21783972996),(1058,17557215627426),(1059,11153129673862),(1060,8988677133934242),(1061,11153936034449),(1063,21782926468),(1065,14659030946950),(1066,25009408557),(1068,3753269137687748646),(1070,7825595823395490),(1074,17557216400034),(1075,31316054573),(1076,2263732959917914533001),(1078,9023991680674450),(1080,17483251647060),(1082,2180108988971741367817),(1083,4512060331551988378),(1087,31729226948),(1088,13769176853129),(1091,14112768199812),(1094,2237627805270546954),(1103,3805763964539412),(1104,34288816802),(1111,66942623),(1132,14179207291023),(1139,3947874490261513),(1144,7825802248417959),(1149,11153935504516),(1150,25009397293),(1154,4511353885786975376),(1157,7294317211491972),(1159,2051487103644114168458),(1162,8457468849488449),(1164,4620675245719789218),(1172,32400841260),(1176,9024754053905570),(1178,17623367881350),(1183,3320922471530041988),(1185,9024756462743714),(1186,28237983922),(1187,8530935485383724),(1190,10463783487561),(1192,1211069070514789254462508),(1193,4258729889487690282),(1195,620176486973319905723892890),(1200,7826077123171885),(1204,15140067019908),(1205,7295830787171460),(1206,3428446532183594116),(1208,7614483404761738),(1209,3898512424428180612),(1211,1211152658980364175361178),(1213,7294318956584580),(1214,17689007431725),(1215,48823931),(1216,17623910766652),(1217,9024755533705378),(1218,16592586773128),(1220,4619121208139731465),(1225,2923937338423317124),(1228,1182883747260700057105),(1231,8495679027880493),(1232,17557205645869),(1235,7261750336723520),(1236,4258729339731867693),(1244,34426672685),(1250,2310320025829145620),(1268,64309805),(1273,61164077),(1276,4584117925584128044),(1278,30644965933),(1280,13219548180504),(1281,17624593166489),(1284,43330093),(1285,31729223828),(1291,2255782805314503227),(1301,20574442630),(1302,8316453123545614),(1304,8318036898535469),(1311,16247771711533),(1312,63013520),(1313,22995082797),(1318,14044592684108),(1320,17626460411530),(1322,1182883853224522038804),(1326,4185966545633048617),(1327,31860030138),(1330,14320669106830),(1333,14182031637582),(1334,4185826082997948940),(1338,4511848055746156077),(1343,23380215507481),(1352,13081713399341),(1353,4295743298371901485),(1357,2364178425472197347848),(1359,4620003017544997384),(1363,8812892550681),(1364,31854498861),(1365,26882154633),(1369,8319477575875117),(1373,32265787949),(1374,16451518944812),(1376,49367597),(1380,30780771885),(1381,14112768201350),(1383,9023996784363648),(1385,32122949165),(1387,8494579525980716),(1388,4258728094459787821),(1389,2180901768476545284137),(1390,32396099217),(1391,4618593859713140781),(1396,10527769230595599),(1398,7649597712568964),(1402,13013128137878),(1403,9021795216755384),(1407,4830713963269592068),(1408,9022546558124077),(1414,2180108992963930257449),(1417,4006810745005216388),(1419,4619864139242733609),(1427,8423936576822934),(1444,27564004909),(1449,4619860081033368076),(1487,2364250483058181151240),(1502,21246310465),(1517,4186670233074835497),(1523,317474518921357862889672710189),(1533,2996167610654005257),(1535,28630924945),(1542,9023990736683020),(1548,4169151439841861769),(1566,29980962960),(1621,32812423864),(1625,20433633809),(1638,6561611420232079403),(1642,17481641034312),(1646,17617601514029),(1647,8460290790870693),(1656,4330717667518659665),(1658,8140602673278101),(1662,8599305179965520),(1670,25819429928),(1675,29046695065),(1678,3068299641460907556),(1680,8599304374659152),(1683,1958820298976426786836),(1688,6768476582125710),(1693,34423820501),(1694,32233527825),(1698,6658450777208345),(1699,4619016621939294288),(1711,4620283259607121958),(1713,2365368431857845162533),(1718,3825820896438333568),(1724,8950041991727625),(1728,16795921117348),(1731,7050083745176128),(1741,4401998450672037896),(1744,29852257942),(1749,9023995175848064),(1751,24737821332),(1757,34421985491),(1777,15765258186901),(1786,34426682556),(1788,1211180616092989855432741),(1790,16861687539359),(1795,4620282709578678314),(1796,17626465402044),(1808,8811238056861839),(1818,923131247139549877252),(1819,9022549517759616),(1829,8950049656045631),(1831,16036380880006),(1836,4006810751449770633),(1852,14039999611417),(1861,13658414234225165),(1862,8988401048059042),(1870,2021312568896004109),(1872,25809678889),(1919,17624458694809),(1985,11442421563660804),(1987,1034912703361480397316),(2027,18422729284105),(2031,7825388723317897),(2062,2021311946119204389),(2074,3947871134829069),(2075,27297354648085),(2076,7444458927821200973),(2089,3319865964172158993),(2105,2198916836664596854450),(2116,4185967782583629865),(2117,31730014908),(2127,4620283941691370043),(2128,25550747314),(2131,4620287240226241036),(2133,2365369911663050904073),(2140,17623373893692),(2153,26757640840),(2173,16868546291916),(2193,17486999257624),(2208,7226434803213),(2213,34141700648),(2221,4512205964880409),(2329,2198916166027973785647),(2341,31455794733),(2351,8317833299724965),(2359,34141700654),(2361,17624324747476),(2370,29852273814),(2379,3947878920768009),(2458,34423548600),(2547,4295743293675065916),(2587,2199422118530604388412),(2606,16520105230924),(2738,13764334211593)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x92a822e1a7aa821328a4a04f80b60038f26081a4162529cb1047c15a92a822e1a7a9aa1328a4a02d800e36b82921508d0e9dd855208182b20e88b2ea2e811e2d08621047c20648aa4aa292846a1169fc272c811e02083e26c383190f8d2a642c83f60c6848267343a31a2aafea168cf67f08a3280142b301180fe04290820ac868aabfa85a33d8a329f442b3a7d8a0296142930ac84ca04f800e34c82060a4a6667e3802e007a4610acc15a92a822e36b84ca292845a011800e3428d068048ace81fa85a081a9ca7f0810a497908242787fa8a18f6d098ca9231b9a41056c64604fc04a18e84be012863a0b6800e5c180b6312813e0ae815a32c8c626559b7634c898626389be19d95eaad28cf62018a3629d8cd23bda4d65f3a2960508fad056c04a18ea08a00397061ff804a18e84ba1af8262050dd428a5413f15f804a18e84ba822800e68683720ac814254b826232c8c9232e813e6e99bba6e5815a19d9a760d49bbd056c00e6be8b6a54a952e07282da01285a2201984e04ca6ca56f8ebe1729b7a12384023aa8eae7e98eea056a4e2015997a07d96e9098c00e54a952e18e83f60129bb22ec949a28d85cd050c2b2012863a02d84ba8229a1a0dc83f615f82da003970605085de170814a04fa2be5268bb254695166db9e0e97f86b613199fd04fc3e6012863a12e82da003860e2e58cb232e955204f844e00a801a0818eb29188ec23488ce218f8465050c63a003970693782b201284ba8229a1a0dc814232c8c9232e83a209894e6547848e121950215394dd0e8c9c626f8d0e66a83526bd9ba26ed9b921de84925b981f665d42630039b762e5804a0dc857e18e84ba82282da1838d22a4e8ce219da1be28d822a14f8ec63a68eb6113826203381f60f89a3a1209971098c2065b8848e37985ca1548261050c63a003970693782b201284ba8229a1a0dc83f60b680460e88d5e2ec949a86f8a369cfa2be240879e2e4842e51f8d860228a023428d0e4278cca7ef81410e8daee54695160e88d1e327a93a6ea84866b043a3545951a68683a2343a93a6b0887212081f665b43a30039a760d49bad0acc63a012a08a68683f60b6800e5c19fc6504aae625a93e60e0a942a9c82fe50583a286c9a2a0ac949a7b18bb206c9e910b0cafe6e742bb66e846902dc0b6003a9ba099859a85f85fa27380463a382c25c287ba02082ba97895e91bed84e07996e91b9d716079abe91a9d84e5ba9bb26e99b86079a47519ac00e30a96f2197850a0f09a91197d6f21429a120f69699176c4b292a40b716680b512ac00e71b95e65409af2511414312f8ca617640b705089ce003ab3602da17e099a4ce57a40b705080462738c1a02d800e19a84a9050c5fa273800e19786a612e804a1b9823e0bd82f208d8242a1786fa293a28e097a28a275814249f46fb1a984ba012866a19346e71a984ba012864e273a03219a46a7193863a9d3465f273864e8a78046450464f52084c9141c06a04ca8e6207850517ec00e99e45db0988205173e6be41745ab00386f915dc64611a456b0038f0a5048bdd145c00e30a9ec614396f108bc02692a4193ad39259009c0262498dc6009822e8948192191830b12c866d08bcdc66fa41931458dc605c830a08b81910c2c6de3719509009c0260c6428736d89ee558926269d422f05c8db628589ee0a140271458dc636d8a1627b802605c822e0648287504830908bc17236d8d4636f8b7e0a1822e283858e96a904e2b98cf508bcdb63518dbe011828628389ee1b78d2635d8ad22144027371856a16a802634889ce17640271458dc6894856a15d8db61e78a0e43f85ce08b8d462858a0627b8dbe2928d0e2b9909233da9aa9f489561c4a18e094802618245db1458dc615a857636d879e22a85aa36f8bf269dab12348898e26a85da7b98b2e48a940253593a64e793821d1823233a8f161e28209176c9162219a6115dc56a16a8dc636d8d3617e85da69d8d22527857517ec5aa371a17d176cdc636d85da7c9a5a9176c5ce343856a16a8dc6894822e36d8d462858a0627b8dbe29285da5588fe64248b12a6aa7d209485faa4a860b48a94d64d59226411938117ee8b61f2820224445db15a8dc636d8d3616445cf15a85aa371822e1458db63518a0e34d8dbe27ea46a3498d3233d8ae643faa8615d45ab3718db6283851636f822e3518d762b490fe27b95624328b0634d9dfe164cdc6a4a857748a94024e9939e55a8d8115acdc68948036157c56a15793a515ac612ad545173718db628589ee14584720c1455f1879355145cdc6894851636d93423a58035145cdc636fac0236d8a1628189ee0118c1621b8dc6704803913dcbce30741933718dbe8948f4a11e418f0639f727928776795418f06397961de9e4d063c76e218400b063800a06444e37d68305003c34a003443b33baa950fdd0164e943a3338aa960d4c352171835b4938cea49543534e98cea4e742bf0afa8250bbca4696642d31078c428e442bf088a205) (ReplayFast.packedGroup 6 0x7e68ea238e8e06141999a553949a8a391bd16fc00ea50845a2e5905e7349b866728b66019a8723899f8a3c38e367a6a57270f459302d8e5e119452b003981e14a98d1163c12e12a456f1eea02514fc0b646a45130039a9e150868d143c04619944e72938a4a1a844ab0199c69051c1463a7445b116813e19186de1b39521113d1aa4758dce4744337011800e99a89be3e4432300395721a38d0e0c8804a0b381720cd86f202f421700398b2613850a607419f05c804a27184aa0f8844e342822a02d819e08544ab1138b5627181720038d2a12a84c9067c44e2d489c602d8172011800e02287961398d2aa1684aa255a37606744e7113879654c804a05c800e3429b5613986e21509c6d139c00e11395320128d0a05c89c60f887aa0228b5608a80b6011959e8e3923a69390ba136cb4e67844ab11395322d48b5608a89c602d804a05c800e7b88d0aa168a8e131ab3a09d9a4e0fd9a1a0c6895611c817200384aa96b953e2e983d26ec44ab41084a9131c47205c800e1ee87c61e8884a69c89a612ac27652644670038d21113c00e11389c634c822a02d804a05c83e2693444f0bd82f22718172011800e24882262e7871e352ab122a689561d39a2a1f282020bb44130039572a099a9d0f8e1aa02f42ef02d817261e82fe0b7c07a02d8112048882a02aa671089c22601289be003812a34c80be1a842270128a3226f800e2e7812a2488d32348954a02f9c6e15ba93a4a88c4a00389be348812a34c804a02f845a28c8b9e55284720119e6a79895f231a8c4e7979e6ea9282267518222152844d089c0467b8824aad98c3e1fe909d04ac00e04a9a75067d2e648e412b92a800e2e7804a28c89be02d89228a5954a34c819ea4e812a154827615b8de612caab5067e2960128a3226f80b692a8a4e0b786a2579950212a83c27f9953a12ca53104ac9be0038d3228c8b9e92a954a8a58472011a4de01280b624889a61f7819e1088cca12c845aaad96e204a887268e9c420bb81be2588956163816208984866b8881e6094227608881e6ad419f0b39f5a1a8ab6504ace8a9378486123819e37986a2150812a197895616381620898e1e0f6881e5c0422770d881e714419f59683da618412b09d82ce48240bf06780b619184b202f87f615f895d02fc646024819e116846a12c84723128d0a09d82ce293804602d800e2488a329428ceeaad9b421088cca0898412119a26a0bb9c4202f81ba258876204a89561d983e21a9446729c8af61398d5a94b8c467109a3a6ee444f94284232c48fe5067c0923429bfa191aae6067433709d8a4e153a05a80883350c8c00e566952a14294d1067e4aa09d8a4e0039ee6153819e0c889a6a16962a551959a54a8a9e2bf850a82494d243194650c8c9920c8419f09d9ee61539f4692a8472011800e0bd8a32670a8a613281f607281a606581fe067866a30f9a8e0148226104877a0f8891a6b3432309d9f4692a84720b38a4e011800e13281f611681ca06981961b681fe7cd99c2a178226286880223d884a8ac876610483e26139bba6ec83226e544133ed99310f8c3da4ba8e723a0a00e3dd83aa2cd9c5e3139c61089d6865f897165ba97d25f78c4e81a409309d82ce1048646024832a150846a3ef409319184120f8800e3488b4a2d59f1615080922798a02089872e10881b2534964a1449599089ccc29c5409308982760b383262938276269800e3488b562d283e201180b602faa16856872e12c846a4bd8122024441319182767b9854e1509f460038d2254c8a4e0fba4aa6d589a685b888209884c90fbc4720bd83e20038d2202d8b560fb892e2809b56093808a21481b2562950614396090fbc0b60f8a1ba0038d222d5a41609d9f4608a8b222938412269a15a1d0889249493ba0fb9bf21be87f50fbd0e205899aa219a1910f8c00e348827629380462489066aa583a2942841285b9f3e191883a1d8802a19941e33e081e10d3c2fa0d383050e7d35256c844a10d98810ddc31a48a8ba60f842bb011800e26f8cee0928cf208e92161fe90a64b8875a1a8947648c414f1b384be01282620038d261b38d2a271837a7d782ba0dd847285880b692aa1aa053839b86ea67e727437b2998a762d64377003a1623498dba6a7944216f9d2e156a67e67a8d2a2999cb9098c6ce00380b6153813e15085520ac8472116846a098822a0dd959e6afa38e0e89a4e86aa5ea7d18c3e07d9bf25ba9bb26139afa6ee881a0158486a6c43777d080b6082a4aaa6a8a4a86a922a0e8831a10b83f60d49b927ab9cde7129d524d5909a0dd837a2e683ee0e7839a1368e0110bcc6e0f8d4024e993566a2939d0e8c00e24889be69dab164194263003868e09883190acc6ce056429326f95d9053d22a0c6826215099fa6c390322cba8b9047c15a92a822e1a7a9aa292820a11a845a02d8046003811e36caa8234d8a0e285879e053889ea2e99e20a4928627190ca150854e154a9d25eda1c658d87520f890a61644293047800e)) (q (ReplayFast.packedGroup 6 0x4f864611c813e002845a003846a6a795727e3802e0399a325ad9a066a6981e07981f9039c19e11a800a00385225ba984e1169afa55c9a9e0859062039800e11a957204f9a9e7e3821e088800a0bf82ae0ca8125039c00e55c847215680e5085cace0af419f045800e777815a11a819d07ecaba04c84aa407a4ce418419f00384727769b462ae95721169c9a634813200297720af81e62b3906212a411704f8646045845a003819e726852611a9af9067c116002800e0679772149846a5ba419f11c8116002800e067846a40780e68ba98d1039c13201581e60558e2e7df80e6717a1fe6b340e707980560558e2e3868dfe027a4a20398a520a284aa6d1419f11a8116338813e0039a66510a67e1569f1699a8351045c116060c15a11a411702d857e338813e0028646045923a7c5864a06083e2153866e144854226f89c63478c721458c8e2b0925226d418304f898e0f8411704f864611c80b60038ce26d5845a01184b20459c6e7c58352049906669d9562aa583a202287060bc819e15287f222b411704f864612c80b6139851205385520e882f207f83266b640f704c8056140a8e502fc00a116800e079973d025d6865a983be3b9986d002e942002809600398d252c80be116984e149852213c994a60798b20869f8e03d905e01240f72f18ada0b08c0502fc096002845a011800e05c94b2634a942613906e149852213c803a652981e513821a0889f8e40b92ee11d4097025800a00380be01fa89aaf1a8762e38a666068466012a47e91840bf1b7800a025800e60794b2116984e085853a6528cd608880be175905d02fc00a0258216003981e613853a652806e0038542640984e1169896342854664c986e3c18afe883847e9274097002809602f800e03da5b2613a89a49a802e43640f70a790c601e854a8d989be03d40bf1b790c6343800a025a93a3428b8e0038f06686a08aa4a80bd025c00e52c400b025818205c800a07e4097060a94204580960028a4e0b79bfa0c842ef0678d85045e9420038116060800a55c82f20bd82ed0cdc04648ea6424c94117060800a045828705c81fb02d9239045c096088800a09da08a0c9947a7e3801ea2b80b6a7d8115025c0960028591060c00ea50845a417818207e803a2f08bce1b7800a0a1833602d88290b0c336a0942870cd841107ec00a12e4183003a942116905e002815f41484b9025c00aa50845a00380964178cb2133847612e409700281720258c9e13240970028096029815e02087ba046415f1168472a50815e3308c4a0258ee6002800e0609cfa6be9cfe6f79cd22d8a8aa0ee9c9aa4f8d0a7034183003847269c884a06081fa07b912507ec47200382861e181322d981f90a1de9a1219c3d07ecab601aa015060deb27ad9e8271384863f6415f05c800a1324097116a94205c800a00384ca3128cc2025a4d2060815e73f9ce23939bdd060c45a003999265e99d2677998204c8aba2068bee430415fa50817200284ca3308c4a074813200382b60579b967ad8066aee415f2d9881a0579bba2aea73a8f9415f1248f0e217aade295409711c845a0039cfa7b299da7ac84923c3885e0758eae0ad8eea295400b00381ca0578506002818211c820207d9eb267681fa7b2885e9688096028a4ce71741fb0608472003815ea5084b207d963a58f82020028b062e081fa3418d0a131a07d07ec00e6ec80467b3814e16a853a1499a9a776807a0a782868d94183002a942116800e0b0905d002c50604ca942116800e0028566580842a4178f1e08090566e58c0606081fa28b418300381f665e8202072a5726b38afe12080a20539b7a0c581823908dfe0eb4567141815ea50800e11c82026ec9ebe07d9eb22ab99da0629eca95c9c5e0f0a9ce745418b5748f0d002c4b21418132072a942116800e10a905e3c781f60809056324997a6e58a2e124a4e22178fba392818a00280a21719ace4c68c229354507057a942116800e73e957e6be84720dc9056141856630195ba6864567116800e6be872a7409c0e08685267269a763394507116800e0579cfa11c82c34158cb212f415fa50845a0038b9641781f608084b205782c26be99927388aba508881a8f98e3a381a8de73fa5726f783c273b8ad215b42c30578082a50800e08081f61418806206a41a6e59eaa58899d20b09c4e9358a5e2c6873680b98ee26e855634c42c30f082c1141cb66057a9421168b96003905e12c820207d81ca1418e2638e9f8a38185be0198aba2ee856667494c630b8c6a67799d69068b061e7849a43b45672d9808212c800e3c3a8fa38d85c279b9c625909646156a4d602b854e159a46240445c3080800e95c9c32713814e31a8ae615b9c5916fd97a3c38e366eea5726b34507a50845a2e5800e41781ca001415fa50845a2e5820207d800e41781caac69a7216f806a141a872057813266445072ad845a2e5800e41784b241b81ca38b8e3a7e68e064708506738876aa379cee73f8b822479499141ce2e) (ReplayFast.packedGroup 6 0x11800e012a082154a1aaa6a922a03c80f633c8cee94281160478a1636c90924e8800a48a803a500411f28c800a0098a4a116804688184220ae811e242411728c8cf22488a4a011800e1c8a67287190824ab40f7002802600780b682080f211c86ca86a804a0258d0e03d811605040f7012847200786ca02d800a2cb80f5050d9c2003890a047a4e630e411f00280260038db23dc8f25045c00a23f80f703da8b903cc01e00280261b280b6820a1aa48a8552082854e01280963428d0e11c8a4a04781f603c97b6045842e0c641170128046045895a1c884d9045c45a003889222e82ba3c940bf5e9881e5ee4097007800a00986ca012847202d8a4a820855286aa9aa09883a20c6922a03d949a2cb88fe14f803b02f9225007c00a003803a05c801e025804a6c080b6349a16212c822e34a814e26f89c607f837a7d1839a5308f2696a9f5a03d949a2c190ed025c03a05c84ca00e801e0458096011800e4c1409705c800a003a4aa8a58ae249480b634983c61138b560358122025a219045c01e00e847205c800a003819e045a2962b880b634981421138b4a2d580d60489b3687e815d045c11600e8285045c19e00381162d286f5067c01e00e8472003804a349a16236e8d2a0e889c6a2c95ee146837a67ea67e0bd82a1045c00e0078d25039c5865b680e694196c5039c3da8cc401f00380e682f81160079f2600e80e612c80b611c8172011800e048815e4508d3201180e600e817211c80b612c81160079f26048815e450804a7b8894a999800e0eda4b2076415f002844e2b88162050a296035802f5d9975a2079665007c116039803a12c804a02d8172002800e0579f8e00b801e82f8112887a556067844e2b8a29612b90e1067c03a02d817219b415f00e84b202d8172003a0be048866e0674117039803a045aa1605741db297831d067c03a05c800a1138ae2050a296035a0a65b1850a5ce415f00e815e0394117045815f05c80b613e41170bc847228da42612c80b6011800e060a37631c898e47d8d3233088f5039c03a05c80e6045815e132418311c8956517850d057c2f63ec82f205c800a92a8a4a11c800e3dca73636c90eeabf868a2c4a8c233d898e94241170129ee2002817208b864a92a80b6116a8ba132a9aa897831a48a80f60ae935614f922625f9395039c03a05c84ca00e8172002a4aa08b804a02d80e628d8a32a2e869e03dc00a0dd83f5039c03a05c800aa6a804a11c82fe88a8a1208883f60c6922a98c956a14f9226aa2a73602fc256182403b05686ce0028026849863a1b3803a02f84b602d845a91ea36e0dc80e6818a5fa6b740e70dc858a8189b2902fc00a1169ff202da2461628c11025c346a38403b00e84be00e800e32480964d08db1025c03a0258fae02d9d42025e296002403b1b390560578cb232e8c92003803a01184f6002845a18e80960dc80be53698361c3984502fc0be00380b61ef40bf0dc845a00389c20ad912a02da0be43c9132309858a0fa9719025c00e02d8d322639ee691e400b1168046003800a025817203980f641b803a41586de1b3847632c8cba13d90622b080be27040f702581724f4809605c813e116abf60e1a79215a40e702586de039800e65280f60258172504852903dc0e6025800e652984e1b7852663440e7039809605c845a003906e625984e13786ce0dc8a2e640848e49c40e73648097116800e04580e606a80f66528efe060800a039800e03d9686045994a0bb9916017813e7b898b206a993e07681f28c697fa11a984e13c8096634a5623428e7e3a0993282a8f761dd8f3e35588068ea9945060c46a03d80e6003811665282ee645813e7b898b206a993e52b94b2002968661384f26348d0e34299321dd9022a4e986d03dc1aa0398116116800e067818241781fa08582ee7409bbe04c8aba07980f612a83d20ef9dde71985461539d6e16c9e71085c1fa015800e039845a06a8182417819e08a81160879d027a7813208581e61dca985087c1fa0398182003845a06a905e04f9ee20879cd26e19d4e04c84f20799daeafa8d0a7a2421f07e800e11681aa060905e067881e08791c23c48e3a0798005087c00e039845a06a8182417813e7b881fa015819e08a87761dc82166be9c7e73b84f23429c99085c81e04c8b667e1911a38b8e267e69f8a3a88726a3941fb00380e611681aa060905e067811604f800a5cd946a51997e65ba81327b882ee2ae974e54f84f23e597723428d0e5f4a93a0f086e5067c00a00381aa5f7845a73e813206741ab04f94bd067c0e6045813e116800e7b39ee20799d62ab9905e6ec84f2afa9dda3429ebd039c15a11a80e5049e9ce3899fad039c15a11c80e6045800a116800e067812674097e6652868e7b381320798aba12a83be1519c65049c0b605680e6342813e0028d0e0f881aa0499a1a6b682fe19a843a7d6419f05680e6045800a116800e6ef9afa61396ea68186fa04c80620558e2e37f8d0a6e98d0e0ea81aa6b340e7))) (q (q (ReplayFast.packedGroup 6 0x2b599be0499c2101cc00a03a81b2639818a5e1805602799b6026809669b808601c81ca78a81862fa81da78181ea03b8766057a4be20ca73507ac12e20341db015812e1dd880ea25418700280ea076809e66d818a5e1809a01c98e604b805e0728aeea769e061dda8963848e3e06193020c58daa77b41db21681b203ac00a78d818a5e198e602799b607280ea70881261278aee2b59e0631e9e2903ac00a78d818a5e18072639809e66d805e0e280ea72b9e2a12492769f39e3e0d284be09b41b3002809669b8086017868a80d4127002818a5e18072639809e66d81b2115812672b41b300280963b59a6d062c18a01c9271062c00a072809e66d98e604b80720809e1a0629c220289e3601784821259cae77b84563d28b021a084bd028c0a21278e91062c00a0809e1a639809e66d81ca0e280ea95c9cae78a9e36a57818a217abd274e9e05060c1da7814097002aa6101cc00a0be800a01c9786a26800a06081b272b80725e18202786809e66d805e78a818a78da572586a6860a78aee1a280968469101060c00a01c97860809e1a639809e06099b506cc00a01c97860809e1a639809e66d8456060d0ceaf49e2aaef9e0501cc00a01c9e2a053c00a27740eb0028ad601795ca573870501cc00a6398056033809e66d812e2c883ce56d9c220e29cae03a80721519d2a7f19e061bb8aaa1dd814e1c28f027e28dee13583f1053c00a7f19e061bb809e66d838a72b95ce572a93a1519d2a0d598e6015809a04b81ca24c814e69b82a66f1a685053c20e8794073002abd24f494127819e3a69b893601c820e1519d2903ac00a120848a708854e77b40c7345930102bcace0da409f0029302002809e6d698e607f9e1a07d978601780ae0d29e2a12f877a0f692ea07a8e7d02bc00a0279b5a0028d1633e9d821499e39027c09e1158ed22988385027c00a6399cae04c847a07f9e1a07d978601795ca573809e1d9876e1de9e0678a808e2bb99beae58bea0609c2278d85ea34590e9027c00a6399cae04c847a07d978601581fe786805e07295ca57380ae0539e061f4881666f8ad670880c60278e2a03a414f0029fc611e40c700282829a19a6d02bc00a11e81ca02b9e068459fd502bc00a6399cae04c847a786881691782fa2afa77a78e405f002805e02b84b20ed8a5e031948637840c7002805e02ba4b278d814e07ea4ce78a9e067868c4a07299b62179d3a63940af00281b200280ae5e1814e7819e1a1db805e02e99b60318c4a07284b612c81823718cbe3289e2a1f49e363ea885e74e92964ca937e0f683de1288451076dfd663ba291053c00a07e814e07641fb00281b1053c00a017814e66d84b2af4948611e414f00280ae5e19e1a1de98e6015805e31281ca02684b2af49b5a11e83da2ab95a603b9e363888afaa9140af002805e0d8814e31281ca02b84b207da57293382020ed98e666d9e3678a9e1a297885e4fe847a3989d3a7818df680b405f002814e708805e5e181fa781a41a78a84b207d8202af499b67869b5a11e83c205281823289e36227885e127926d07ec00a708805e5e181aa78a81f608098e666dabbe786405f002805e0f381db0679e29017c00a01781da06a9e2a1de9e1a06cccc64c0405f002805e01681b1076c00a0278c4a07280ee3888f7606a9e2a47386b206cde067f19b5906ac00a067ccbe4c041830029301057c00a1d987761cd9e05053c00a05384b211e814a8af415b002aac1053d33e12c41433248cb636c413f002862a33a9e2104ac00a9c6411f00286ae725411718c86264e940f7002803616d80b503cc00a37e40b718c93a5024c00a5188442112946d012c00a741403b0028301009c9f228282da4b0402300285b5007c00aaeb400f0be800b00286de003400b04f8576002400f002846a4f9800e2baa8ea002c01e1b7803a00786de002802612ea4aa3128ae202d844e0128022007857e183a296035923a7c5aa16882854e1508162438901a26c82323388d0a3b296525a6a06a5aa404b03c81aa02d801e1b78026002a4aa116804a00786de009809204f8b45024c01e1b795ba12e404b03d801e1b782f6009800a012a4aa12ca42648e827631c89be060809103dc01e1b7802600280f692a84b248e801e1b780f6002802692a804a7c5854e15081163428d1e0fb411700786de03d800a009a4aa7c5854e09d84b22b8844e8a580d6008822631c930a002802600786de0588022a9d81b25ea96d20f09701025c07a0a44023025801e3428d0e02d8ce2009800a1b780f611c811692a8a3612c8c523ec88fa00895ae27d9625045c01e1b780b6033802615f800a04a844e92a8162438a36a12c823226c8f6a9018122383828e48e833609482ce00580820c9a50206e40f700786de056409702580f31b7801d025c03a00980b600281221648b5692a403b009800a05685d9009c01e00280261b280b600e830a00282b2009403b007803a00280261b284bd00ec01e0258d0e11c800a00986ca02d8a4a) (ReplayFast.packedGroup 6 0xe744a70028dd9125c00a54944930029595122c00a6d8448300289d111ec00a51644770028edd11cc00a363446b0029691119c00a83141070028105116c00a1814453002a14110ec00a3e6442f0028fc1070c00a070442b002ab85108c00a96f441b00287ed104c00a84444030028d9d0fdc00a39b43ef00284a50fac00a14743e3002aa210f7c00a5ef43d3002a13d0f1c00a99743c3002a4650bac00a0ba403700280350efc00a55e43bb002883d0ebc00a95343ab0029d1d0e9c00a8f343a300293f10e6c00a9e1438b00291f10e1c00a692437b002a95d0ddc00a9ee437300284ed0d5c00a9a3435300294290d2c00a9024337002a3c90ccc00a37d432b002a10d0c9c00a3e9432300290790c7c00a70743070029de90c0c00a77d42ff00298d90bec00a75d42f70029de10bcc00a78442ef0029ca10b7c00a70542c30029e090afc00a78742bb00297890adc00a78b42b30029e410abc00a6d942ab0029b4d0a9c00a11e42a300296c90a6c00a571429300295c10a1c00a779428300295dd09bc00a50e426300295a108bc00a50f42270028305088c00a5dd421f0029e15085c00a5e0420f0029c19082c00a63741fb002966907bc00a6d441eb002977d077c00a5be41db0029d79075c00a72941d30029ca906cc00a72d41ab002971d067c00a5a3418b0029751061c00a1b4418300298f105cc00a789415f0029e3104ec00a70a411b002979103bc00a7914077002834a05c861a01d40eb002a3fe42a8d8d034c00a18040c7002a355029c00a01d40a30028f89026cca2a41407f2bf9f7e37f83a688340730028dde01d406f0029aae7099c1a6168b62a994063002a955017c0a690181b9000c00a4c0834a0029302002800278d805e32884c9004c066883400303a800a03b9e1a63981ee002807201b805e57295ce0049786000815e7084003002806e000805e115806272b4013002807e708800a01b84560049cad01fc00a01c98e603b800201b8bf201784563b9a02272b90fa2c6848e1a19dee09d807e1a78c02445407f00280ee7869eea78a800201b8bf201795ce4419d3a885818101cc00a63980ee786800201b8bf201799b621781d601c9786026a5a203440730d7807e031406312190f9004c00a00085ea04c98e5000c00a01b805e00499b601880a212e98e6115812e72b8f0e3aa9fa60009e1a0748156001806a201a44278140033c38eaa7e9812e21781d605580029684063002806e0188072034c45672b4073002806e00499b6018978609b98e5018c05e01884b9004c06e0538011018c00a04e401300280625e1806e63980560179e2a56d83ce708838a808854e1519cae2979dee74a85f616983562da81329a1848e447840241c9a6e03480123a94063002806e01795ca573815e00298e601b807201780a212e845672b8132786807e029811a70890c23aa9fa6018961a78a87ba781806a20595fd018c00aa4f9a6e01881ee055407300298e6002806e01795ca57380a212e845672b813201c815f60ca02101cc00a01b805e02884ba1159cae029807e04687ae78187c678a8766708961a4308b8ea4f8ea678ea06e69b406f03b800a01c9b5a2fc805e786815e5e180a6061819e028a93e06284ba69b9e2aa57806e2ab8afa8838e823dd8b321d9876a0468082781419f0029b5a01795ca573818a78a83c2708a0225148b1a153854647882aa11e812246ca0e6a29418b00280a2017819e1324187002815e5e18072760800a0299b5a84c852269b807a086841a11e415f0029b5a03a815e0029e1a2fc9e2aa578aae8f1415f00280ea01c9b5a3b99c220ef800a017819e58540eb01780e9049c00a44340730029b5a11e807203bc00a01780a25ac930103ac4ba028c00a049409f1d98d8501cc00a0d999b66398bf20179e1a075885e01c97860279e2aa579d3a78180820289d820f580c725c9105028c00a020805e57295ce0a6897244183c270895e21eda5e1027c00a01c978666d98e678681d604ba4d270880a20ee80c501cc00a66d9e1a21798e6075812e2fc807278a80ea2b4809e1d981aa8489c220ef80a103ac00a66d98e678681d60179e06212a40e2059f0a453409f0029e1a57295ce2b4809e0ef9c2206a8705027c00a66d885e2fc805e57295ce0289c22077870501ccaae2be8c5e0f6877a8eb405f00280ee5e1809e66d80ea78a98e601c9b5a04b81caafa800a01784be049c34a4c040ef002820278680ee01c847a02799b6639812e01781ca0499c220289e3605781865e6415f00281ca02799b6639812e03b8202786812670880a278d805e0578c3e061d30200280ee02799b636a9dee1259271057c00a2c4aa222264127002820278680ee03a809e66d805e95ca4d678da95e2c6885e22892b903bc00a03a9e2a01c9b5a02799b601783d60f683c27609786708820295ca4d6786a95e78d8b1a153855621788a277b83320c59249031c0c676040eb00280724c08cfa345906901cc00a01795ca5738072)) (q (ReplayFast.packedGroup 6 0x15800a32f811b00d80f101bc05632e8cb2002405b3c284be01593e60028ca63318002260805a00d819e01b82ca131818204e82b20548d55016c05a015811a0028cc612f411b32f84bd016c036046405707080360b8abd2047805a0a980f232f82820c884420154323398959280b42e30b882ef022800d0b8c28201682e27f4873211a82a50b8c05a00083e2aa395750a0ca32016800e089abd227f802695f41f315180a5016c4be32e8cb60478cb2444805a07ca2920c8405b32e8cb232d805a00d84c60a08172046877a04189ba14887d90aec7d604141eb23e8105074c1d21dd82ed015ccc601581e9016c05a0418036131811a1de8171067c036131811a0f38139016c7660028c4a06781ca12cabd200d84c60ab811a016813907ce796006955107ac3ba06b419f06b803604681f205c406f1d9851a0479fd5016caae0169f0d015c4b2002abd20728c4a3288cb60a984ae0eb835200980563b4800e0898a62022a7e5015c00201b8aa2067847a1de84a60159f0d067c1de0ae81ea0b8819d180c60246f460b165a52a47a44bb27f84b9163d77a13c42c365199de1639bb9040c1020b046071658346462460373c85750c7cdf216541030c7833e04092550c7d1d22ec91bd0b0c5762ec84f10adc2ba0b087760ad42df07782de1dd831d002c7d2002810517ec90604142bf0af86ba76e45f7011908115bc04213d41af15b85f606b84fa8328242458862a43d822a45694aa459804219345f715b91623758dd217ac0420c6450f0479251119c2ce28c822506be08a458a1aa0b3856e44b912a459861698b802209d80467c5864a7d180c6454850e3faa0ba90f915606b83324568466279a9f624e8105143c2ce031915215b80468388ce233a915a26f851d0f2c74a041439fa7d81050d8cbaa14340bb22a88c60c0402b0d8801600a80ba4b64117002839e559876a1de83ca5eb407701d8115177c076a3845db01da295175c0764d345cf01d922d172c07655a45c701da4dd058c07605845c301d93ad16fc0764c845b701d90e1113c07611345b301d9a0116ac07693e45a701d8fd1165c0764a4459301d9391161c076488457701d938515bc07644e456b01d9395159c0764e7455f01d938d155c07646a454b01d9355151c07637a453f01d86a114ec0764c5452b01d931d126c076489442f01d91fd0ddc0764ea434b0dd9eb9050ca360508a1203141430478bd2213411f04780c627f849a22aabd20098349047c1420318bc232d842e01d89fe2828a1627c94ea11d82ce0b6811e1a881e1050c0c6285814201d80c6285849a24092fa3298db1110c3ae12d852a1108e1d14ac4b60eb887211297f659545270d8909e1f7452326887dd147ca327e884224b8451b00d84290d2c4de0d245170438105143c62e00044d344faa0a313ab2512ec9e208943d31f481050dcc7ea0c0e2d204142cb00d82f106dc0763128dea029412b2e98001041c0764e0812a04193620dca08a48d412b01d9382010812a451851e01d804204a91464e081064d8869a876851504ad32e041936204a915e48d412b01d93820c693d618a81064d890a2196812a4ed8ba60cf800246da6220fba7fe4f28cea1a58301041d3d601d9382041923612e80764e0861600d810648d82ca19490a20cf91b627383ee4f28a2633a8d7a1349a2d041c10686a93d9041d3d601d938214390a206d914604192365ff93ca195938a553822a46d859a6d7410701d93829dc80764e0850e06d914619590a2166810627c83d24f541b701d938214780764e0850e146aaa64f281b63faa3264f541b701d93828a3816e4288f3682ea0ca3de932e08d92f606d93c5147c34248d451b01d9382145c34646d450f18480350dcc3729dc44bb0d091450dcd3da0dc93d616682da19883d3089800e8518a1e08a8fca4f2437301d99a9041c1063a3435726492890c2c386340837103dc07603d404301d8dde01080464508d225c1830a4f48e964dc832300d84750c2c0763778042011914234c859a0c240b70b68321010c076273830a01d8042189802227189ce26f8dde0f4923a5c180b62408a6a4dc847502dc0220d582f297b833e48692564938d3e02d43d3377a929070c07612e40b700d83d2957a2e697b82f101cc62a9c9404327189ce26f8dde143998e353a852ada8bf201c807648e81c2010938608a80b64e7aa0a4e540b701d938101cc07602d8071143c076143875601c441b28d8419143c4b214345138dd800d143c076273866d12fc07612f450b29b8f21141c04600a801a8dd92d113dc07600d84f6157450327b8a1608944fb01d923913dc076371970692a44f301d93a513bca320e94187814894101dc076165867a06144a31288495139c0020578c4e0ac44cf64f99da07397dd132c4ca133400b002867d138c00aa4044df00286d5078c00a07844db00284e10d3c00a0d344d700295810c3c00a0c344cf002a86d132c00a9f344c7002a17112dc00a52e44af0028f410e7c00a) (ReplayFast.packedGroup 6 0x11ac2160c6441b0d180250c2dfc6954a77a8f442ab1fa8431056ca2689d40fb0c682160c240731dd82b9010c07203e804210340fb152807203e937a4bf8072152802211a936a05682aa0708cc64c3a9264cc841a4d942ab056846a4da937a4bf854a01c802285f821622f8746412930d056d37a4bf937615280720aa83424d9815a486446b01c846a10387ea28d88e6143884511acf7a15293764dea926167936e113e0ca08a83ad0c2c2e60bec3ca0c242ab28a859a008831a1519a7a2e9a17ea1f8b223388c869c18d7103ec3464694073009854a0aa9282421854a273859a8b38f7a85180fa100936e02885824d983221c080720be444706983ca041444389b945510cc3ca22641cb07286c1044c1ca044442f072891106ec1ca06e44170728841103c1ca193420707284c106fc1ca06f41c307281c106bc20606b427309c81ad09bc26e06b410b04281ad102c5fa06b40ff03f81ad100c51606b43ef24081ad0f6c8ea06b41ff07f81ad080c20206b41a306881ad03ec0fa06b419b06681ad07dc1f606b402700981ad0f3c9fe174408702185550f1c64206243bb10c80550ebcdce4e2438f3739059060e14e06043835c194a10dbcdca31d414717b81450d7c7661cb43531d987390c8c7661cc41071f681050c2c7ca04142ff1f381050b9c8ee04142e31ea81050b2c7ae04142b31c481050a8c71a041427323f810509bc8f2041426b1ec8105042c10a041422f1e48105085cb5604141fb2d4810507cc7a604141e31f0810503fc0fe04141df1d4810506ac74e04141a7271810505ec3ee06b407f015845e015846e07e81aa04c821601582a205e81de12d8486430807e3a9417b08582a22ab81fa06a8b6a04c80a601581a60fe8ea67dfa446104826e08b8179069c2160a88aae04c8056123864e08881ca12a854e10441971a583c5040c1025f1419330a9ac60f69535058d0929bc414b03083b504ec8b621a4123640a7de67141176e285327a9410f49391ca0cf8565040deaa1dd9e8103ddebe03cd7de1dd9e95037c2020704093395a061009e1aa009408747486164694027009a26a02180de0b385460248226008859607d80f24078ee641840f383485420ca40df05682ce021a26a0898a32037a1f60a940df06582ce0898a32670a08a1074087003a77a056809289a81a60039f4a0d7808609c80de153838e0db85460088d22165926a27181fe238a1565b540df00382ce151a26a065835e0898a32425a65202191f62798a4e9de8d2666f8571024c026822807207c40778b180f1017c4f20d0925500dc9ca041402315b802200d84f218c80f606b84f60248b5604185da037803613c8d622c880760178b4a2cf810204385b61e39252058410f3f58a9a18c8409040c03613c861e1524093371a17e13c80f600d861e152a08a13e405f024805e37184f682f80f6048955685f826699e94062d2a4d683285720908cd68d184e9017c09213c80f600d859a017861e15282e613e409303d81ae13c8036040859a113861e152833a8228091040c10203d8e8e05684f9040c56a171837603d81ae37184f682f81061d185de300803613c8d6a3598162243810240285b61bf85da886970aab2410317184f20dd856a3008a2103dc2ca13d40eb00981ad024c1921264077435803e37390dd012cb0a2c188a1009c4b203a8cb632f8cc6009804a10eabc6045404b012838212c404b03a8ca233184b20528cb632f802601281f622783ae100a73e01d8092000813a040876a5328105024c4b203a8cb632f8cc6009804a07d847a100a73e3288076024810e163810218b84962178569024c0ea32d80269cf84b21898632175855d012c3ae10080561f481061de876a0ac402703a8cb612cabd204782a60d4814a0128ed22988b8a009800e97fa371012c4b203a8cb6af483520a9811e3318ca201d847a078804a11c826a02080f602484a109ac0ea3318205078c0ea33184b232dabd20a983520478076015800202080930528026140a5fe04094ca1cc404b03a8cb612cabd20a983520478cc602485e60788a622b98416925801a1788386012894e1cc82061549fbd078ebd20d482a602485e69f9801a022840e1788309063c54e156804903dc6aa0c5842d03ac07612c804203d853e81880ea3248cb232e81e240a818d03dc4b209a80f613582a50acd66e11297ad03dc26a12c838203d80f109ac2ca09a8b7a12c8cba55482b22f98ada6ff83660ca8eda17c82e20fbab2d0b8cb7a2f982e228c85110b8df529da85050acca36047a24109aea7212c82ca11d418faf493fa06383d1061c9b206141171f48116041407712c800e504807689a84b20a9a08a47e4077003815a0ac909612c807607d826a0b3800e01e832501dc07601542cb03d84b10acca6e2a2850a12c8bd90aae6ae486428368a8105067ca9a4228cee33741530f88845046c9be41d90a501bc4ca139405b168a67d015c4be016806e0158cc6046413b0bf84460aa4057016806e)))) (q (q (q (ReplayFast.packedGroup 6 0x3128ca633181ce133801a0ed818e00a401b006986e65197fa127a039006ebd69129c61005c08e0b981ea3128126013803200882e20b29fc680b801600680523298cc606e832e073a20e3a08f761ac81f22ab8b322be9ec907ccaa22cc8d562bd83b671841cf65e96ea073984d05ac242979412702381260b981471038031049c03220d8cba10b404f00c840e049802202382e208b82ca07c9fc6331804d049c032008808e0b882ca7f18192331840d039d1760d08555032c2120e689a5013d06258b91e258a9312519403302382720b8822e07c800e7c9804e34b80320898a0a27f91e1013c08e0b8804e09c800e7c981f2348404f7f1808e0b282e2003808a09c822e07c804e03994260328ade979a7e60498422011a6ce427a33aad940cb02382ca7f182e2013942603981fe003808a102822e07c82a615180ca2798a320a5404f7f1808e0b282e207f82720039f260228026102822e07c804e0a9854616a8d2e03289e6a9b8609032c36610883a6366a33a0b4404f02382ca07f800e022827208b8ade979a7e608e8422011804e09e80c9049c9228dcab01030c53e81882ed023dfc6003808a0c382a603084220e9841e298808d030c83228c8321023dfc6023800e022830e0a983e60d9850203a820200981769f9835203183be0498422248817a25182c627f841e0518a72326809201080c205a857e0c5825a12d4317008859618486c63bb8ece16e8d3e4b1430f2b784a50bbdb7a64099c67988e165e8408f023840e32e82ee0c39fc60c582a50c3c2ee1038cba0239fc60a9830e28c835d0bbc08e13b82ee0c8408f103883620c8cc23298cc602382260b6ca160b682ce16c408f7f192522018c4a00882260a98a160b682ce0b5808e024841e105848a79a9da26de99027988b5eabc435f2988422107430f05d830e0d7432f64c99d607397d10c5c3220d7801a3ae42f7010825b187858d06fc47a0cc418b0b98319059c45a01041371a68041048c0ea0c640af461833e479408f06f812100bc696010400700b808e599846e5d984565c68b66001976e0628d6e04c8505023c0065db84e6062402f062802e09696c500bc3ba0629bfe00b9765001c18a0bd9766001802f1129665001c00e023971a11580062b9895602b40070018e7e82a808e5c6845659982f65d9975a3a8893200b80afa0983c500bc08e5c6966611596c6019800639f9fa60bd802e059812e5a28e8238197662978ace5d88136480976a3298a41001c08e5c684565b1966601982f65d98aba001818a14ba1fe5a883c61038c4a02b976a2d883165d6802e2ee8f9e3e89f9a7e98ea2059893204ba8265a28a5e2b3a02203943172b98956a0940af023971a50d943202b8ca6039813692c809e2528479023c2f60f982a60bd808e5d6802e0c5408f023a6090c5c2f65d9818a10d966604c806a7c19f863a88e2624c9f8aab384f60ff42f70bd846e6ff83b90bdc18a5b182f65c6825a11742f70f182f65d88cb210380050bdccd65b1818a10996662b6943650c8b220bd8012039902e7d689be28c9ff6158a05a0da42f706296c6109966604c83e639c8e7e7e29fa60df8806138843a90b976a7b690c25d5855a5bd41375d797625d6876a0f440070e496a203a831a0bd81365c6818a115845e5b197660018e323b885325db83c60519ee216885e25d5843e5d781fe0cb968a0c586aa18d80c62e9858510fc1365c682f6117976611580ea0c68c5631a976a02b9761001d66604d971a0bd84565b180661179766055800604b968a20681fe5d743930bd81365c6818a115852e5b142f759981365c6818a10f844a5b1976603a846104dc3e60ee813502dc0b6010413704d976213e81365d884ea5d980ea0bd83e60a9818a5db8d6e2c18b662b596663268132446975a0b8839104dc4ea5d98b6603a831a0f9818a31a975e07f968a59982a604d800e9de976e35b85074469fc65d644eb0bd818a2db846e59996c604c80660558e2e7df85325db8ada13e976288380e62c584e913eccfa13842f75da82f65d780ea0c68c5631797665d8846e13e42f75da83e603a81fe0c6968a0bd966604d8eaa7e98156001806601a88065b1975a11babe65d98c4e5d844fb13e818a5b184260f9943650c80ea59982a604c8aca0558706389a34e5bd44fb5b1806659940af2c18b865b1818a14c83c602b976d13ad6c6062853213a44f716b973913ad76e0da83c50e4c4f65db975e13a97662ac818a35b84fa5b18ad60e496660ee971a2068b662ef800513ed76e14c818913dcc9e10344eb062ac0211b84e714c96c5138c0225dc42f75a2971a3c39769088c2221dd82f50abc2ae0bc84e28c0421708582e611144af12b83d1135c31a69e88c24f7411b011892204644cb4bd8899130e08a010412302485b204844b32c490bd12bc8d204044a720d8175128c8ca15d44972c18c99123c4023a3447b0779fc20414327051832511de6f201044737f092990c9c21a0a783250bfc3ca09b82fd) (ReplayFast.packedGroup 6 0x1415331a800504ec8ce001412300c93dd02ac0aa00140fb2c98005039cdd600140db2ff8005028c0a200140d7321800502cc0324cd408300c8539013c032001825a0d8403b0ad800702c80fa001856602080b213c802255384c1001c0fa0b38006020827e28c804e00e400702c84f201580d603980da26f892202c8082008830a165858a0018d02342946aa4e8191035c0b202080d604840db02c808204880d603980da34080b202080061628595036c03202c84f202085668988f563cd85ea0dd8576008812214a813a15a821612880da1c097c600597b103ec0b2020827a04840e702c84f202080e6159802255381220ce84c212640d70358595039d066aa5894602c803e02081220ce851e12640b30b8808101cc992519960e01c9629013c122293807a044804e02ca50a86e409f0038087097a2f6110408303982cea438032054816e47291d203985ea4758d3a09d91be40e8a4e0088122192809e46880864cc91c606e83ca069821603e818a269808224b8a0213241bb008893905bc466039415303985ea011815213c837634e800e00c8576876864a8a38022048823e08d92f615a933214a4153039aaa605492be16680e6054816e273a1da192a03208a83ae4b1416f17a92c9054c0e617aa1da192aaa6008858205b8152506940e1b18ef282ba326027416f0398046876864aaa9a28e0088122090816e4d1a0ca06e8f7a08d8d424bd93324ff416faa9a1da192824216081228a3816e0b3802218a86c63bb8ef23cda0ba82b8d961ba897a9b4859a8328f7a4fd82364b5424300c93ea11393e1039c0e609081220918ce296283420d6424700c80e609085ea091925648f925a28a9f763ff8f6600c85ea496925634e923e09080220489c56483933249180620b9a12e493424703982de090c032099859a0ba8a320909fca0918a7a2a542eb126803215985ea0dd84f234e80220ba900e14aa7e20bb856a0b98f7a0c842ef00c900e3c685ea0dd84f234e8576008812219ca7e2365856a25b897a03e84a21c0a5ba1e042eb00c84f233a85ea0dd8d3a15d80220488b3a84b82e615a852a19c93310b9c9ce06282e5039c0e604842e709983ca291846a03e84461668d2e94290d10b8c34604842df0d08121070c0327fa405718c805503ec1a603e407f4fa8033070807e0ad80310b5cdaa02841c3070803109ec33a126414329280a101fc07e0508279077c1de0ae42d33128c310b2cc4a32641cb31281c90b1cc4a932421708583190b0cc4a10b416331284d5010c162010419706580410adcc4a1034087168808501dcc4a01d414305083190accc4a1c142ab31297990a8cc4a1a24297a14804109ecc360c642731148041034c0d2010425b312a2c508ec2ea010422f31285c9088cc4a170420731285bd07cc3a601041eb312a9d9074cc4a0e841cf3548041071cc4a82641bba478041067cc4a8748041063cc4a9a5415f312a655051cc4a975411f312882d03dcc4a98840df0cd8041031cc4a30f40c3353804102acc4a30e40a33128545027c6920104093992815d01fc032103807e0058bd20e2407f00c8206008811e07a8cc23318cba037805603d844a64c96861dd991500cc0aa0278a360e9802600c80220fb81fe0808092011807e15180c101fc092027820203182d6005838a28d83a69a28bca2f58b96003822a010802600c83da0fb8272028ab0e4a39d1a3a382f60ad858e01f8d3e0748146150855a10482de165a52a12191d9051c02283e819e338a96204340a302780160e2809208080c60b58a360e98b96003822a01089fe282802600c83ee0c680220f6827222a8a76136814606380a20cc82f6163810e34f8f5d051c0420088bf22c58c7e3f1a0ae06e864a026814606495f506ecb162c48042008960622baa6e163824a34f810e28982f635f418f1d783b22c74153506862a0dd41471468daa088830500cc0aa00c8093027801611b838900cc02602780aa00583ee008827208087e203185020e28a0a27f8aca11787061258c9a0248a7600c8d1633e83dd00cc2da00c40eb6ee82c22b19e9902ac09e0fb84bd027c09e03a84be28d800e0f880aa211409f03a8a3602780c60f888460a881a605181ae0aa80fe29f8491051ca0a03aa9d641d85f5027ca3605187ea86d88462b7809d051c14603a868a027c0c6027800d051ca36054412b1018041049c75a068889902ac0163d38ade0098a3610880c628289fe027837202a81ae07181a641d40ab0ac8a3602284020d3409f27f8a0a022809e0d4a58a2518046420907611c81ad023c04642940530f38225013c0aa097811100cd90279b97a270c9b7a5129cc100ac27a269401b1858129005c04e00c8016181aaa60c74017005804e0c78031005c126013808e0b882ca7f181460058ae6006802200a8c4a33184c69929ebe5f48bb63299ec100accc66e9401b02381460058ae62988126013803200882ca7f1801a1378cc6a29802a1789f1500ac0220ca401b0b38a5e)) (q (ReplayFast.packedGroup 6 0x28c8142011803a0148057248833241d81ad006c05a346805a007804e015801a34581420e681ca0b0812e0f289a6003807a084401b016806e3458e86016801e01380560058d1634680a2003a1ba0e680260508202a4e801a11d802e07c807609c8b869b380aa21f84b1006c04e18a8dc601a80de11b801a0eb406b02b954e4624057007803a009862a016814201b8d1634680a2015806a024813e043409305b83ad01ac00e86ea3760e6838a371804615f80a6084824e4208526032821a0f2857a067864a36a8d3e1b18fee0d84057003848a08f800a0d782b60c882a20d840430b78f2d007c05a0508dc601b8d16346801e015856633a81ba04e8a2a08b809215f806a02f81ca0b0812e01083ca03385560e689a608c825206140bf33a81ba04e822e79f87020be852a0d68569015c01e06e813a01b805a3458d1a08b809205080462489066aa5824a005810206f4043122812d007c1ba007805a3468d16050804601b8042015856501ac36a01a8372003406b00080ee18c8015015c922419833203f847a0158015010c2de007805a3468d160508dc601b893233a804222a818a15a83ca11182fa047810a0da9632032a6ce0e14043009849a33a8a2a0b7857e0108e523ce8e86155a2b653f823209589b20a389da3d880ce3cc88221bf852a0bf835215a40432cea2623a18555007c1ba003806e01680a23458d1a371806a2798a320b780b602f82c6007815e09689e60168d1a34580a2050818e11b814a165819618780dd007c046000861e03c801e2bc81ce01040f3084964e11d40bf0168dc601a8a3202d816e0b78026345806e03c9eae79e991e7a88cea1dd80be122810d03cc25a11b806e03c80fa16540f3045821d02dc08a0c8406b009806e03c80b60b7816e159906601a8102092aa95040c1c205d8aee03b40b701b80b503cccea06e89ae0b787020568d3e07c406b419aa9609280160c3806903bc0027ab85326e340a7022807a0f4408309682e201a405b00880820168093096806b18c8001016c08201b806a02480f6117800e0ca805a13640930009ece14c9bb101ac082029806e7f1846e1159ece0249e960609cfa8a0806a04c834a03b80f212081e60558e2e7e68cea20240f30788d2103bc0f212284160804083029806e2e582e20b982de02481520d28016020845606080ee04081327e7803a1dd8202120410306c8d6e74040ef7a78d6e0bc40d386c82b9029c14e02980830b7806e140832a1509f1636d808203b8cea02dc23696283ad020c2de35b862a79c837e020867209d40a701b80a67b380ee05781c62b28b7a2dc80b5029c10205781c62b28b7a2dc80b6029405b016807502dc04618780b615080d1040c00214c85366ec95326a640eb03f81dd037c20212d40770378542059407309b830101bc00e0088d0a3408d0e0c284ba01b892e2488ce601c406f3408d0a0088d0e9de807601b8ada0c280ea009825ea4e80a60648e8e163862a16540eb044822501bcd0e340a77a0c28022342806e0c6803aa4e82a6097819203a95f604a81020e082a9040c0469398b12092909e26940ab0bf82ba06a80a903ac42a0ab406f3408d0a08882ce01b8d0e9de830a008803aa4e825e06495f60a5803a040859607f862a03a927a0c192cd097c0260a7820269c83ad044c07a7f0829e044422367089523408a722a08d0e0528221089c12e0ed4223011824a136822610882da22b410302981020f4859605b862a097412f0728281040c1020f4406708080667ac822205c992607d800e674807a04b82d21159b9613f83aa0c99d550b4deb26499ce20a98b667f1a77a7a0834a44640670808172649825a117846e07d9ce26e599d204c80660558e267e285323c39eba7ad8ada0c642a311182a1047cade047831a0c042830b080160f28281001c2d60014143050800505ac2d2001401b006800500cc03205a42cb0b2800505dc03205d41cb00c81ca00142c700180320b142c300180320b0432300c8321058c03205880050edc4ae00143b300ca59502ec0ba00143af00c860101dc03201d800506dc1b6001406f01b80050e9c4d200142b30ac80050aac2aa001436f0db80050a8c2a2001425b00c825a00143a332080050e5c396001439381c80050e2c0323f7437f00c85ce001422f00c822e001422300180320884207081800507ac1ea00141d307480050ded42e001437300ca5e50dac0328a441c700c81c600143630de80050d7c0329e5419f0678005063c00600c818d057c00600c815d0d6e6c600143539718005051c00600c8145047c11e00140f700c80f6001434f38280050d1e222001433743980050cbc032906431b0018032922431700ca3710c2c0327c940c703180050c1cbfa00142f72fd80050bbcbae00142eb31380050b9cba200142e32ea80050b7cba600142cf00c8f8e00142b700ca02d09dc032164425f00c92b1091c03246f424300c93ed08dc0324f8421700c923d06ec03215d418b22c800505bc8c6) (ReplayFast.packedGroup 5 0x4c02a00780e6006807e0b7803e000804e076821e117846e075820a07b81320f580122ab8e7212a9f8a0fc83fa0cd8b6a01d8ff901fc03a00a801e0b7803e000807e0c688aa0218b220de847606d407b100a1a601e4087021802a00782de00f800201f82ce013801a2a280160698d2e03a8332670408700a801e003822a0b7803e000807e0b38b762a2831a22a80e600c82c62c380820cc810e670801a39e4083068a60101fc02a00788aa0b7803e00080e600c8ada2b2801a39e8d2e06989be04380962c3405b471833e491403f18a802900cc02a18aa1aa06d402f04782f900ac03a165852a00a855613c801e003822a00f817a15989ce009849a008802e0b78d3e187806a0008f5e15a803201f402b007802e0168376292803e008858a13c82de006861e020954e000826215980f628c8332136835600a408300b89ce26f8556553856501ac01e05f834d00bc00e021802e021808201a849a13c801a14a80c2292804608e81f228c809202d808a0c281a60ec8d2d024c01e08a82de0088a321598cea02489aa069a27205b9135024c01e28c8566279822a0b780224878556169a2628ad8f562768f360d4856a01f816e88c408302084f1021c05a0dd407f0f8826e0bf81f610c406b04d9f15019c01e02583a5016c01e362806a05b803a00880a20198e8e016406b01f806a123805901acd8a00880a201a407f36280a2016826685fa67a07ea85a0e7405b016855501ec10600582b9016c01e016802613c84c20e5852901dcfce0d1406b007813a36282c208180c67ad405b008806a016827e163801e0b78d8a028807622a82c215a80660078d3a28a82de06987e60db83922c88f2a3fa882235c86fe33880d101dc01e36280a215a818a0bd9eb27ad815e05a406b007805a362816e01a80a20b184f25f1828a0069dc101ac01e05b8d8a12680a20ce8065016c49a362805a0f2827a069826e00f83e20038896049843207a833207d80630c582fd016c27e0ce858e020801e09f858e0b7816e36280a2019805a5f780e2165405b007816e36280a2019815e362846e165852a07480e20c197e1007c01e01f40530118179007c01e09f83ae06e841a007c24600781ba039801a003862a0d08216876808605881220b080b2036817202682bd007c06208d81ba039804e0098216003822a006862a0e382420078d3e3d7848d007ca4a00389ce011850207c89e6487802e08e401b01b805a006aa96419808a007804e0058d1a))) (q (q (ReplayFast.packedGroup 4 0x1c404b007801a008803605b803e00c81ae0039a727f1819a0688ad209a830a0c582a60d985fd010caca0c64037007817200d9a72096846e6e583aa14c806e7ae403700c8ad20cb801a06b800e06681a2023831500cc03200283120f2803e0418036163403f00681f60f8843100cc02a006833e007800a05b91d2435817a502870200392c602d80fa79d4003007802a09682ee189800100bc04a0b2401b0d08029004c01e7929e5a20798f5002c02a00780e601382de00f800201f800a2b281c60c68b76004801a00b81720768cfa11b83e900bc01e06280ba4ce4013007802a0b7803e000800a0718b762de8aca0c6807e00c801204e816e06280ba491833e471801a10082667be40130a4829a0ac83c1002c02a007807e0b7803e000815e039804e004802e05c845e010800a93581d60f0820e001847e0a14043007802a00f807e00b821e0b78002013846e07b8aae11781d60828132039817202880321bf8ade01081463bc864a1b183d60c784a900bc01e00a807e0b7803e0008032013813a05b818a069802e04792460cf91c6006807900bc01e00a816e069818a04e807e00f803200282fa1008059004c01e01f82de00f8002004816e06281a600b9339) (ReplayFast.packedGroup 3 0x13c93e007404b864801d010c16e007403f00293fd00dc00a502403300292c500bc00a4d1401b0029255001c006006809e00ac00a017401b001801300a800a65940070028026495803200d80060108aca2db8c960518c89001c00a0068312435800606681a2003908e1634007002802a007803200d804200f816e001934619680122b4802d010c03e00a801e05b833e00c8b220068312291800e0f8822a0498896227898a1d081f6066a192964810e40e805500fc03e00680322918042066800e06981fa0468061010c03e00681ad00dc01e006802200d816e00c804a0f88042)) (q (ReplayFast.packedGroup 2 0xba8082012908e1d0819a3d1401f00e800e08a805200d804e3d88fce00880420e88031006c00e08a803a001800a014803e00d80da0154017006802201a803e0018016008803a010805a00d801e3f180d603e8031016d70a002403b00e848e009800b002858d007c3f60074057a82801d) (ReplayFast.packedGroup 1 0x2e00080060048025001c02600eaaa6072800600f806600d400300a80020028052011803a00682c6003822a0f8801601080360078bf2))))) (ReplayFast.packedGroup 0 0x0))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z548:=zu 10 1 [11,26,42] (by decide)
  have Z554:=zu 10 1 [8,26,42] (by decide)
  have Z557:=zu 10 1 [14,26,42] (by decide)
  have Z558:=zu 10 1 [2,26,42] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z897:=zu 17 0 [19,25,1] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z942:=zu 18 0 [19,22,2] (by decide)
  have Z943:=zu 18 0 [19,22,50] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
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
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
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
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3289:=zl 63 0 [62,59,55,47,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3386:=zb 6 3 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3530:=zb 21 2 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3568:=zb 25 3 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  intro h16 h26 h48 h70 h78 h84 h87 h88 h90 h91 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u27 := (R u91 (m.sepC 26 (by decide)) 91)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u123 := (R u124 (R u107 (R u91 (zu 58 1 [59,42,26] (by decide)) 91) 107) 124)
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34946 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 61 5 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1068,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1068,Z1068⟩,⟨Z1939,(R (zp false [5,9,18] [] 0 0 (by decide)) u70 70),Z1939,Z1939⟩,⟨Z2807,(zp false [18,27,53] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z176,(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),Z176,Z176⟩,⟨(R u26 Z1313 26),(zp false [17,30] [46] 0 1 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2091,(R (zp false [5,30,63] [] 0 0 (by decide)) u70 70),Z2091,Z2091⟩,⟨(R u124 Z3091 124),(zp false [20,57,63] [] 0 0 (by decide)),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u88 Z398 88),(R (zp true [14,22,35] [] 0 0 (by decide)) u87 87),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1516,(zp false [33,53] [40] 1 0 (by decide)),Z1516,Z1516⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3325,(zp false [29,33,51] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R (R (zp true [21,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1742,(zp false [3,18,33] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,24,29] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [11,55] [32] 0 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1113,(zp false [3,30] [40] 1 0 (by decide)),Z1113,Z1113⟩,⟨Z1990,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z1990,Z1990⟩,⟨(R Z2838 u87 87),(zp false [18,39,51] [] 0 0 (by decide)),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [7,35,37] [] 0 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u91 Z1387 91),(zp false [18,51] [46] 0 1 (by decide)),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2178,(R (zp false [5,54,57] [] 0 0 (by decide)) u70 70),Z2178,Z2178⟩,⟨bk45.2.2.2.2.1.2,(zp false [24,30,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u78 Z498 78),(zp true [14,37,62] [] 0 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u78 Z1559 78),(zp false [54,63] [40] 1 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,24,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3385,(zp false [29,54,63] [] 0 0 (by decide)),Z3385,Z3385⟩⟩,⟨⟨(R u16 Z785 16),(R (R (R (zp true [22,47,55] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1784,(zp false [3,24,51] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2660,(zp false [17,27,57] [] 0 0 (by decide)),Z2660,Z2660⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [28,31] [32] 0 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1160,(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),Z1160,Z1160⟩,⟨Z2029,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),Z2029,Z2029⟩,⟨(R Z2865 u24 24),(zp false [20,27,29] [] 0 0 (by decide)),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z321,(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),Z321,Z321⟩,⟨(R u26 Z1424 26),(zp false [24,27] [40] 1 0 (by decide)),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk107.1.2.2.2.2.1,(zp false [6,18,63] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3183,(zp false [27,29,53] [] 0 0 (by decide)),Z3183,Z3183⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R (zp true [19,28,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1602,(R (zp false [3,5,57] [] 0 0 (by decide)) u70 70),Z1602,Z1602⟩,⟨bk113.1.2.1.1.1,(zp false [9,30,63] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3496,(zp false [33,39,63] [] 0 0 (by decide)),Z3496,Z3496⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (R (zp true [31,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1859,(zp false [3,29,51] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,33,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [41,47] [16] 1 0 (by decide)) u48 48) u112 112),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u88 (R (R Z1250 u84 84) u87 87) 88),(zp false [6,54] [46] 0 1 (by decide)),(R u88 (R (R Z1250 u84 84) u87 87) 88),(R u88 (R (R Z1250 u84 84) u87 87) 88)⟩,⟨Z2059,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),Z2059,Z2059⟩,⟨(R u88 Z2885 88),(zp false [20,30,63] [] 0 0 (by decide)),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z351 u87 87),(zp true [11,37,55] [] 0 0 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1494,(zp false [29,39] [40] 1 0 (by decide)),Z1494,Z1494⟩,⟨bk107.2.1.2.1.1,(zp false [6,30,54] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R Z3263 u123 123),(zp false [27,39,63] [] 0 0 (by decide)),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R (zp true [19,47,55] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u16 Z1644 16),(zp false [3,17,24] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,18,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3566,(zp false [51,54,63] [] 0 0 (by decide)),Z3566,Z3566⟩⟩,⟨⟨Z993,(zp true [35,37,62] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1881,(zp false [3,39,57] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨Z2763,(zp false [18,20,27] [] 0 0 (by decide)),Z2763,Z2763⟩,(zb 55 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 62 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1090 u87 87),(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1955,(R (zp false [5,9,51] [] 0 0 (by decide)) u70 70),Z1955,Z1955⟩,⟨Z2812,(zp false [18,29,30] [] 0 0 (by decide)),Z2812,Z2812⟩⟩,⟨⟨(R Z188 u84 84),(R (R (zp true [7,19,61] [] 0 0 (by decide)) u84 84) u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u26 Z1317 26),(zp false [17,51] [46] 0 1 (by decide)),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2099 u112 112),(R (zp false [5,33,57] [] 0 0 (by decide)) u70 70),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u124 Z3095 124),(zp false [24,27,39] [] 0 0 (by decide)),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u26 Z1520 26),(zp false [39,51] [40] 1 0 (by decide)),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk109.1.2.1.1.2,(zp false [9,18,51] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3351,(zp false [29,33,63] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨Z724,(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),Z724,Z724⟩,⟨Z1768,(zp false [3,18,54] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.2.1.1.2.1,(zp false [17,24,51] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨Z35,(R (R (R (zp true [19,47] [32] 0 1 (by decide)) u48 48) u84 84) u112 112),Z35,Z35⟩,⟨(R Z1121 u24 24),(zp false [3,39] [46] 0 1 (by decide)),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1994 u70 70),(R (zp false [5,18,24] [] 0 0 (by decide)) u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2842,(zp false [18,51,53] [] 0 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨Z263,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z263,Z263⟩,⟨(R u91 Z1392 91),(zp false [20,29] [40] 1 0 (by decide)),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2200,(zp false [6,9,54] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨bk109.2.2.1.2.2.1,(zp false [24,39,57] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z512,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z512,Z512⟩,⟨Z1575,(R (zp false [3,5,9] [] 0 0 (by decide)) u70 70),Z1575,Z1575⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,27,29] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3433,(zp false [30,33,53] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [22,55,62] [] 0 0 (by decide)) u87 87),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,27,29] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u124 Z2668 124),(zp false [17,29,39] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩,(zb 39 4 (by decide))⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1164,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),Z1164,Z1164⟩,⟨Z2041,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),Z2041,Z2041⟩,⟨(R u88 Z2870 88),(zp false [20,27,54] [] 0 0 (by decide)),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z325,(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),Z325,Z325⟩,⟨(R u91 Z1445 91),(zp false [24,57] [40] 1 0 (by decide)),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨bk107.1.2.2.1.2.1,(zp false [6,20,63] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3232,(zp false [27,30,51] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨Z593,(R (R (R (zp true [19,31,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z593,Z593⟩,⟨(R u91 Z1610 91),(zp false [3,6,39] [] 0 0 (by decide)),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨bk113.1.2.1.1.2.1,(zp false [9,51,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3505,(zp false [33,53,57] [] 0 0 (by decide)),Z3505,Z3505⟩⟩,⟨⟨(R Z934 u90 90),(zp true [31,37,62] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1864,(zp false [3,29,63] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨Z2731,(zp false [17,39,57] [] 0 0 (by decide)),Z2731,Z2731⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨Z147,(R (R (zp true [47,55] [32] 0 1 (by decide)) u48 48) u112 112),Z147,Z147⟩,⟨Z1254,(zp false [9,63] [40] 1 0 (by decide)),Z1254,Z1254⟩,⟨Z2068,(R (zp false [5,27,63] [] 0 0 (by decide)) u70 70),Z2068,Z2068⟩,⟨bk113.2.2.2.2.1.1,(zp false [20,33,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z355 16),(R (R (R (zp true [11,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1498,(zp false [29,54] [46] 0 1 (by decide)),Z1498,Z1498⟩,⟨bk45.1.2.2.2.1,(zp false [6,39,63] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3273,(zp false [27,53,54] [] 0 0 (by decide)),Z3273,Z3273⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1655,(zp false [3,17,33] [] 0 0 (by decide)),Z1655,Z1655⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,20,24] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3591,(zp false [54,57,63] [] 0 0 (by decide)),Z3591,Z3591⟩⟩,⟨⟨Z1003,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1003,Z1003⟩,⟨Z1886,(zp false [3,51,63] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2776,(zp false [18,20,51] [] 0 0 (by decide)),Z2776,Z2776⟩,(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 63 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1095,(zp false [3,17] [40] 1 0 (by decide)),Z1095,Z1095⟩,⟨Z1964,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),Z1964,Z1964⟩,⟨Z2819,(zp false [18,29,53] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨(R Z192 u84 84),(R (zp true [7,22,35] [] 0 0 (by decide)) u87 87),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u26 Z1321 26),(zp false [17,57] [40] 1 0 (by decide)),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [5,39,57] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u124 (R Z3099 u123 123) 124),(zp false [24,27,63] [] 0 0 (by decide)),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [14,31,37] [] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1528,(zp false [39,63] [46] 0 1 (by decide)),Z1528,Z1528⟩,⟨bk45.2.1.2.2.1,(zp false [9,20,51] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3359,(zp false [29,39,57] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨Z767,(R (zp true [22,31,55] [] 0 0 (by decide)) u87 87),Z767,Z767⟩,⟨Z1772,(zp false [3,20,33] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨Z2628,(zp false [17,24,63] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (R (zp true [21,47] [32] 0 1 (by decide)) u48 48) u112 112),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1128,(zp false [3,54] [40] 1 0 (by decide)),Z1128,Z1128⟩,⟨Z2017,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),Z2017,Z2017⟩,⟨Z2848,(zp false [18,54,63] [] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨(R Z271 u14 14),(R (R (R (zp true [7,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u91 Z1400 91),(zp false [20,51] [40] 1 0 (by decide)),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2204,(zp false [6,17,27] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z3171,(zp false [24,53,63] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (zp true [19,21,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1582,(R (zp false [3,5,24] [] 0 0 (by decide)) u70 70),Z1582,Z1582⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,27,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3462,(zp false [30,51,63] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [28,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1833,(zp false [3,27,51] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (zp true [35,47] [16] 1 0 (by decide)) u48 48) u112 112),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1168,(R (zp false [5,51] [46] 0 1 (by decide)) u70 70),Z1168,Z1168⟩,⟨Z2047,(R (zp false [5,24,51] [] 0 0 (by decide)) u70 70),Z2047,Z2047⟩,⟨(R u88 Z2875 88),(zp false [20,29,33] [] 0 0 (by decide)),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z333,(R (R (R (zp true [11,22,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z333,Z333⟩,⟨Z1466,(zp false [27,29] [40] 1 0 (by decide)),Z1466,Z1466⟩,⟨bk107.1.2.1.2.2.1,(zp false [6,27,54] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3239,(zp false [27,30,63] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨Z606,(R (R (zp true [19,35,61] [] 0 0 (by decide)) u84 84) u126 126),Z606,Z606⟩,⟨(R Z1622 u87 87),(zp false [3,9,27] [] 0 0 (by decide)),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3519,(zp false [39,51,53] [] 0 0 (by decide)),Z3519,Z3519⟩⟩,⟨⟨(R Z958 u27 27),(R (R (zp true [31,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1873,(zp false [3,30,63] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2745,(zp false [17,51,57] [] 0 0 (by decide)),Z2745,Z2745⟩,(zb 53 4 (by decide))⟩⟩,⟨⟨⟨Z161,(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u112 112),Z161,Z161⟩,⟨(R u91 Z1292 91),(zp false [17,20] [40] 1 0 (by decide)),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2076,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),Z2076,Z2076⟩,⟨Z2946,(zp false [20,39,63] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z362 16),(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1503,(zp false [30,33] [40] 1 0 (by decide)),Z1503,Z1503⟩,⟨bk109.1.2.2.2.2.2,(zp false [9,17,18] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R u124 Z3297 124),(zp false [29,30,33] [] 0 0 (by decide)),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [21,28,47] [] 0 0 (by decide)) u48 48) u112 112),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u88 Z1666 88),(zp false [3,17,54] [] 0 0 (by decide)),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,20,33] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 29 3 (by decide))⟩,⟨⟨(R Z1010 u24 24),(R (R (zp true [37,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1890,(zp false [3,54,63] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2783,(zp false [18,24,27] [] 0 0 (by decide)),Z2783,Z2783⟩,(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [11,14] [32] 0 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1103,(zp false [3,27] [40] 1 0 (by decide)),Z1103,Z1103⟩,⟨Z1980,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z1980,Z1980⟩,⟨Z2834,(zp false [18,30,63] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [7,28,62] [] 0 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u26 Z1325 26),(zp false [18,20] [40] 1 0 (by decide)),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2155,(R (zp false [5,51,63] [] 0 0 (by decide)) u70 70),Z2155,Z2155⟩,⟨(R u124 (R Z3103 u123 123) 124),(zp false [24,29,57] [] 0 0 (by decide)),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u26 Z475 26),(zp true [14,31,62] [] 0 0 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1537 26),(zp false [53,57] [40] 1 0 (by decide)),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [9,20,63] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3376,(zp false [29,51,63] [] 0 0 (by decide)),Z3376,Z3376⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1779,(zp false [3,20,54] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨Z2651,(zp false [17,27,39] [] 0 0 (by decide)),Z2651,Z2651⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [22,28] [32] 0 0 (by decide)) u87 87),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u88 Z1136 88),(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2022,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),Z2022,Z2022⟩,⟨Z2857,(zp false [20,24,51] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨Z308,(zp true [11,14,28] [] 0 0 (by decide)),Z308,Z308⟩,⟨(R (R u91 Z1410 91) u123 123),(zp false [20,54] [40] 1 0 (by decide)),(R (R u91 Z1410 91) u123 123),(R (R u91 Z1410 91) u123 123)⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,17,54] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3179,(zp false [27,29,30] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (R (R (zp true [19,22,47] [] 0 0 (by decide)) u48 48) u84 84) u87 87) u112 112),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1592,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z1592,Z1592⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3488,(zp false [30,57,63] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨(R u26 Z894 26),(R (R (zp true [28,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1852,(zp false [3,27,63] [] 0 0 (by decide)),Z1852,Z1852⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,30,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 44 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [37,55] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u88 Z1243 88),(R (zp false [5,63] [46] 0 1 (by decide)) u70 70),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2052,(R (zp false [5,24,63] [] 0 0 (by decide)) u70 70),Z2052,Z2052⟩,⟨(R u88 Z2879 88),(zp false [20,29,54] [] 0 0 (by decide)),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z347 u87 87),(zp true [11,35,41] [] 0 0 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1477,(zp false [27,57] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨bk43.2.1.2.1.1,(zp false [6,29,51] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R Z3258 u123 123),(zp false [27,39,51] [] 0 0 (by decide)),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [19,37,61] [] 0 0 (by decide)) u84 84) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u16 Z1631 16),(zp false [3,9,57] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk49.1.2.2.2.1,(zp false [17,18,30] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3530,(zp false [39,53,63] [] 0 0 (by decide)),Z3530,Z3530⟩⟩,⟨⟨(R u91 Z982 91),(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1877,(zp false [3,33,63] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨Z2754,(zp false [17,53,63] [] 0 0 (by decide)),Z2754,Z2754⟩,(zb 54 3 (by decide))⟩⟩,⟨⟨⟨Z166,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u48 48) u112 112),Z166,Z166⟩,⟨(R u26 Z1309 26),(zp false [17,27] [40] 1 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2082,(R (zp false [5,29,63] [] 0 0 (by decide)) u70 70),Z2082,Z2082⟩,⟨(R u124 Z2986 124),(zp false [20,53,54] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1510,(zp false [30,63] [46] 0 1 (by decide)),Z1510,Z1510⟩,⟨bk109.1.2.2.1.2,(zp false [9,17,29] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3318,(zp false [29,30,54] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z703 78),(R (R (zp true [21,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,18,24] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2574,(zp false [17,20,54] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 31 1 (by decide))⟩,⟨⟨Z1063,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z1063,Z1063⟩,⟨bk109.1.1.2.1.2,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2787,(zp false [18,24,63] [] 0 0 (by decide)),Z2787,Z2787⟩,(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 62 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1076,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1076,Z1076⟩,⟨Z1943,(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),Z1943,Z1943⟩,⟨Z2809,(zp false [18,27,54] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨Z178,(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),Z178,Z178⟩,⟨(R u26 Z1314 26),(zp false [17,33] [40] 1 0 (by decide)),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2094,(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),Z2094,Z2094⟩,⟨(R u124 Z3092 124),(zp false [24,27,29] [] 0 0 (by decide)),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (zp true [14,22,37] [] 0 0 (by decide)) u87 87),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1517,(zp false [33,54] [40] 1 0 (by decide)),Z1517,Z1517⟩,⟨bk109.1.2.2.1.1,(zp false [9,17,63] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3328,(zp false [29,33,53] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R (zp true [21,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1754,(zp false [3,18,39] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,24,30] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [14,21] [32] 0 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1114,(zp false [3,30] [46] 0 1 (by decide)),Z1114,Z1114⟩,⟨(R Z1991 u70 70),(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2839 u87 87),(zp false [18,39,53] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u48 48) u112 112),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u91 Z1388 91),(zp false [18,63] [40] 1 0 (by decide)),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2196,(R (zp false [5,54,63] [] 0 0 (by decide)) u70 70),Z2196,Z2196⟩,⟨bk109.2.2.2.2.2.2,(zp false [24,30,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z500,(R (R (zp true [14,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z500,Z500⟩,⟨(R (R Z1567 u90 90) u126 126),(zp false [54,63] [46] 0 1 (by decide)),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [9,24,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3386,(zp false [29,57,63] [] 0 0 (by decide)),Z3386,Z3386⟩⟩,⟨⟨(R u16 Z794 16),(R (R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u48 48) u87 87) u112 112) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,24,53] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u124 Z2662 124),(zp false [17,27,63] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩,(zb 38 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [28,47] [16] 1 0 (by decide)) u48 48) u112 112),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1161,(R (zp false [5,29] [46] 0 1 (by decide)) u70 70),Z1161,Z1161⟩,⟨Z2032,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),Z2032,Z2032⟩,⟨(R Z2866 u24 24),(zp false [20,27,33] [] 0 0 (by decide)),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨Z322,(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),Z322,Z322⟩,⟨(R u26 Z1425 26),(zp false [24,27] [46] 0 1 (by decide)),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk107.1.2.2.2.2.2,(zp false [6,20,27] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3184,(zp false [27,29,54] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u91 Z1604 91),(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨bk113.1.1.2.2.2.2,(zp false [9,33,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3498,(zp false [33,51,53] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (R (zp true [31,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1861,(zp false [3,29,53] [] 0 0 (by decide)),Z1861,Z1861⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,33,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (zp true [41,47] [32] 0 0 (by decide)) u48 48) u112 112),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u88 (R Z1251 u87 87) 88),(zp false [6,63] [40] 1 0 (by decide)),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2061,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z2061,Z2061⟩,⟨(R u88 Z2886 88),(zp false [20,33,39] [] 0 0 (by decide)),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R Z352 u87 87),(R (R (zp true [11,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1495,(zp false [29,39] [46] 0 1 (by decide)),Z1495,Z1495⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [6,30,63] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨Z3264,(zp false [27,51,53] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨Z618,(R (R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u48 48) u84 84) u112 112) u126 126),Z618,Z618⟩,⟨(R Z1647 u24 24),(zp false [3,17,27] [] 0 0 (by decide)),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,18,54] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3568,(zp false [51,57,63] [] 0 0 (by decide)),Z3568,Z3568⟩⟩,⟨⟨Z997,(R (R (zp true [35,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z997,Z997⟩,⟨Z1882,(zp false [3,39,63] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2764,(zp false [18,20,29] [] 0 0 (by decide)),Z2764,Z2764⟩,(zb 55 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 62 3 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z1091 u87 87),(R (R (zp true [47,55,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1956,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),Z1956,Z1956⟩,⟨Z2815,(zp false [18,29,33] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨Z189,(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),Z189,Z189⟩,⟨(R u26 Z1318 26),(zp false [17,53] [40] 1 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2100 u112 112),(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u124 Z3096 124),(zp false [24,27,53] [] 0 0 (by decide)),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [14,28,31] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1523,(zp false [39,53] [40] 1 0 (by decide)),Z1523,Z1523⟩,⟨bk109.2.1.2.1.1,(zp false [9,20,24] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3352,(zp false [29,39,51] [] 0 0 (by decide)),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [22,31,37] [] 0 0 (by decide)) u87 87),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1769,(zp false [3,18,63] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,24,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u88 Z1122 88),(zp false [3,51] [40] 1 0 (by decide)),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1995 u70 70),(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2843,(zp false [18,51,54] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R Z268 u14 14),(R (R (zp true [7,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u91 Z1394 91),(zp false [20,30] [40] 1 0 (by decide)),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2201,(zp false [6,17,18] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk109.2.2.1.2.1,(zp false [24,39,63] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (R (zp true [14,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1576,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z1576,Z1576⟩,⟨bk49.1.1.2.1.2.1,(zp false [9,27,30] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3437,(zp false [30,39,51] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [28,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,27,30] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u124 Z2671 124),(zp false [17,29,51] [] 0 0 (by decide)),(R u124 Z2671 124),(R u124 Z2671 124)⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨Z88,(R (R (zp true [31,47] [16] 1 0 (by decide)) u48 48) u112 112),Z88,Z88⟩,⟨Z1165,(R (zp false [5,39] [40] 1 0 (by decide)) u70 70),Z1165,Z1165⟩,⟨Z2043,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),Z2043,Z2043⟩,⟨Z2871,(zp false [20,27,57] [] 0 0 (by decide)),Z2871,Z2871⟩⟩,⟨⟨Z328,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u48 48) u112 112),Z328,Z328⟩,⟨(R u124 (R u91 Z1446 91) 124),(zp false [24,57] [46] 0 1 (by decide)),(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨bk107.1.2.2.1.1,(zp false [6,24,57] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3234,(zp false [27,30,53] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨Z594,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z594,Z594⟩,⟨(R u91 Z1611 91),(zp false [3,9,17] [] 0 0 (by decide)),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨bk113.1.1.1.1.1,(zp false [9,53,57] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3506,(zp false [33,53,63] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨Z936,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z936,Z936⟩,⟨Z1866,(zp false [3,30,33] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2734,(zp false [17,39,63] [] 0 0 (by decide)),Z2734,Z2734⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨Z158,(R (R (R (zp true [47,61] [16] 1 0 (by decide)) u48 48) u112 112) u126 126),Z158,Z158⟩,⟨(R u26 Z1260 26),(zp false [9,63] [46] 0 1 (by decide)),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2072,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),Z2072,Z2072⟩,⟨bk113.2.2.2.1.2.1,(zp false [20,39,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z357,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z357,Z357⟩,⟨Z1499,(zp false [29,63] [40] 0 0 (by decide)),Z1499,Z1499⟩,⟨bk45.2.1.1.1.1,(zp false [6,51,63] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3279,(zp false [27,53,57] [] 0 0 (by decide)),Z3279,Z3279⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [21,22,37] [] 0 0 (by decide)) u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u88 Z1656 88),(zp false [3,17,39] [] 0 0 (by decide)),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 28 4 (by decide))⟩,⟨⟨Z1004,(R (R (R (zp true [35,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1004,Z1004⟩,⟨Z1887,(zp false [3,53,54] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2779,(zp false [18,20,53] [] 0 0 (by decide)),Z2779,Z2779⟩,(zb 55 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [7,14] [32] 0 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1100,(zp false [3,17] [46] 0 1 (by decide)),Z1100,Z1100⟩,⟨Z1970,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z1970,Z1970⟩,⟨Z2821,(zp false [18,29,54] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R Z193 u84 84),(R (zp true [7,22,37] [] 0 0 (by decide)) u87 87),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u26 Z1322 26),(zp false [17,57] [46] 0 1 (by decide)),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u124 (R Z3100 u123 123) 124),(zp false [24,29,30] [] 0 0 (by decide)),(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨Z455,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z455,Z455⟩,⟨(R u26 Z1530 26),(zp false [51,53] [46] 0 1 (by decide)),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨bk45.2.1.2.2.2.1,(zp false [9,20,53] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3372,(zp false [29,39,63] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1774,(zp false [3,20,39] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨Z2647,(zp false [17,27,29] [] 0 0 (by decide)),Z2647,Z2647⟩,(zb 35 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [21,55] [32] 0 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1130,(zp false [3,63] [40] 1 0 (by decide)),Z1130,Z1130⟩,⟨Z2018,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),Z2018,Z2018⟩,⟨Z2851,(zp false [18,57,63] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨(R Z272 u14 14),(R (R (zp true [7,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u91 Z1403 91),(zp false [20,51] [46] 0 1 (by decide)),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨Z2205,(zp false [6,17,29] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨Z3173,(zp false [24,54,57] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R (zp true [19,22,28] [] 0 0 (by decide)) u84 84) u87 87),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1586,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),Z1586,Z1586⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,27,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3464,(zp false [30,53,57] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [28,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1837,(zp false [3,27,53] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,29,63] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [35,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1173 u24 24),(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2048,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),Z2048,Z2048⟩,⟨(R u88 Z2876 88),(zp false [20,29,39] [] 0 0 (by decide)),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z335,(R (R (zp true [11,28,47] [] 0 0 (by decide)) u48 48) u112 112),Z335,Z335⟩,⟨Z1467,(zp false [27,30] [46] 0 1 (by decide)),Z1467,Z1467⟩,⟨(R (R u107 Z2241 107) u123 123),(zp false [6,29,30] [] 0 0 (by decide)),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3241,(zp false [27,33,53] [] 0 0 (by decide)),Z3241,Z3241⟩⟩,⟨⟨Z607,(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),Z607,Z607⟩,⟨Z1625,(zp false [3,9,39] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk49.1.2.2.1.1,(zp false [17,18,24] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3521,(zp false [39,51,57] [] 0 0 (by decide)),Z3521,Z3521⟩⟩,⟨⟨Z959,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z959,Z959⟩,⟨Z1874,(zp false [3,33,39] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨Z2748,(zp false [17,51,63] [] 0 0 (by decide)),Z2748,Z2748⟩,(zb 53 5 (by decide))⟩⟩,⟨⟨⟨Z162,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),Z162,Z162⟩,⟨(R u91 Z1293 91),(zp false [17,20] [46] 0 1 (by decide)),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2078,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),Z2078,Z2078⟩,⟨(R u26 Z2953 26),(zp false [20,51,53] [] 0 0 (by decide)),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1506,(zp false [30,51] [46] 0 1 (by decide)),Z1506,Z1506⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u124 Z3308 124),(zp false [29,30,39] [] 0 0 (by decide)),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u48 48) u112 112),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u88 Z1669 88),(zp false [3,17,57] [] 0 0 (by decide)),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨bk113.2.1.1.1.1,(zp false [17,20,39] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 30 0 (by decide))⟩,⟨⟨Z1042,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1042,Z1042⟩,⟨bk45.1.1.2.2.1,(zp false [3,57,63] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2784 u126 126),(zp false [18,24,39] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩,(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [11,21] [32] 0 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1104,(zp false [3,27] [46] 0 1 (by decide)),Z1104,Z1104⟩,⟨Z1981,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),Z1981,Z1981⟩,⟨(R Z2835 u87 87),(zp false [18,33,51] [] 0 0 (by decide)),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [7,31,35] [] 0 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u26 Z1326 26),(zp false [18,29] [40] 1 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2175,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),Z2175,Z2175⟩,⟨Z3105,(zp false [24,29,63] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z486 78),(R (R (zp true [14,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1543 u14 14),(zp false [53,57] [46] 0 1 (by decide)),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [9,24,27] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3378,(zp false [29,53,54] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨Z776,(R (R (R (zp true [22,37,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z776,Z776⟩,⟨Z1780,(zp false [3,20,63] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨(R Z2653 u60 60),(zp false [17,27,51] [] 0 0 (by decide)),(R Z2653 u60 60),(R Z2653 u60 60)⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1139,(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),Z1139,Z1139⟩,⟨Z2023,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),Z2023,Z2023⟩,⟨Z2861,(zp false [20,24,53] [] 0 0 (by decide)),Z2861,Z2861⟩⟩,⟨⟨Z309,(R (R (zp true [11,14,47] [] 0 0 (by decide)) u48 48) u112 112),Z309,Z309⟩,⟨(R (R u91 Z1411 91) u123 123),(zp false [20,57] [40] 1 0 (by decide)),(R (R u91 Z1411 91) u123 123),(R (R u91 Z1411 91) u123 123)⟩,⟨bk43.1.2.2.1.2.2,(zp false [6,17,57] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z3180,(zp false [27,29,33] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R (zp true [19,22,55] [] 0 0 (by decide)) u84 84) u87 87),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R Z1593 u27 27),(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),(R Z1593 u27 27),(R Z1593 u27 27)⟩,⟨bk113.1.1.2.2.1,(zp false [9,29,63] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3489,(zp false [33,39,51] [] 0 0 (by decide)),Z3489,Z3489⟩⟩,⟨⟨(R u26 Z897 26),(R (R (R (zp true [28,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),(R u26 Z897 26),(R u26 Z897 26)⟩,⟨Z1853,(zp false [3,29,30] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,30,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u88 Z1247 88),(zp false [6,17] [46] 0 1 (by decide)),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2053,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),Z2053,Z2053⟩,⟨(R u88 Z2881 88),(zp false [20,29,63] [] 0 0 (by decide)),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z348,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z348,Z348⟩,⟨Z1489,(zp false [27,57] [46] 0 1 (by decide)),Z1489,Z1489⟩,⟨bk43.2.1.1.2.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R Z3260 u123 123),(zp false [27,39,53] [] 0 0 (by decide)),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R (zp true [19,38,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u16 Z1635 16),(zp false [3,9,63] [] 0 0 (by decide)),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,18,33] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3531,(zp false [39,54,63] [] 0 0 (by decide)),Z3531,Z3531⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R (zp true [35,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1878,(zp false [3,39,51] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨Z2756,(zp false [17,54,57] [] 0 0 (by decide)),Z2756,Z2756⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨Z167,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u48 48) u112 112),Z167,Z167⟩,⟨(R u26 Z1310 26),(zp false [17,27] [46] 0 1 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2085,(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),Z2085,Z2085⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [20,53,57] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u88 Z385 88),(R (R (zp true [14,21,47] [] 0 0 (by decide)) u48 48) u112 112),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1513,(zp false [33,39] [40] 1 0 (by decide)),Z1513,Z1513⟩,⟨bk109.2.1.1.2.1,(zp false [9,17,30] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3320,(zp false [29,30,57] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨(R u78 Z716 78),(R (R (zp true [21,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,18,27] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2575,(zp false [17,20,57] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 31 3 (by decide))⟩,⟨⟨Z1064,(R (R (zp true [38,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1064,Z1064⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2795,(zp false [18,27,29] [] 0 0 (by decide)),Z2795,Z2795⟩,(zb 61 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 6 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1077,(R (R (R (zp true [41,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1077,Z1077⟩,⟨Z1944,(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),Z1944,Z1944⟩,⟨Z2810,(zp false [18,27,57] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨Z180,(R (R (R (zp true [7,19,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z180,Z180⟩,⟨(R u26 Z1315 26),(zp false [17,39] [40] 1 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2096 u112 112),(R (zp false [5,33,51] [] 0 0 (by decide)) u70 70),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u124 Z3093 124),(zp false [24,27,30] [] 0 0 (by decide)),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z406,(R (zp true [14,22,38] [] 0 0 (by decide)) u87 87),Z406,Z406⟩,⟨Z1518,(zp false [33,57] [40] 1 0 (by decide)),Z1518,Z1518⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,18,27] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3337,(zp false [29,33,54] [] 0 0 (by decide)),Z3337,Z3337⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1755,(zp false [3,18,51] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,24,33] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (R (zp true [14,47] [16] 1 0 (by decide)) u48 48) u112 112),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1115,(zp false [3,33] [40] 1 0 (by decide)),Z1115,Z1115⟩,⟨(R Z1992 u70 70),(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2840,(zp false [18,39,57] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [7,35,62] [] 0 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u91 Z1389 91),(zp false [20,24] [40] 1 0 (by decide)),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2197,(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),Z2197,Z2197⟩,⟨bk109.2.2.2.2.2.1,(zp false [24,33,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z503 78),(zp true [14,38,55] [] 0 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1572,(zp false [57,63] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [9,24,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3388,(zp false [30,33,39] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,24,57] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u124 Z2665 124),(zp false [17,29,30] [] 0 0 (by decide)),(R u124 Z2665 124),(R u124 Z2665 124)⟩,(zb 39 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (zp true [28,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1162,(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),Z1162,Z1162⟩,⟨Z2034,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z2034,Z2034⟩,⟨Z2867,(zp false [20,27,51] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨Z323,(R (R (R (zp true [11,19,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z323,Z323⟩,⟨(R u26 Z1427 26),(zp false [24,33] [40] 1 0 (by decide)),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk107.1.2.2.2.1.2,(zp false [6,20,29] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3211,(zp false [27,29,57] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1605 91),(zp false [3,6,27] [] 0 0 (by decide)),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨bk113.1.1.2.2.2.1,(zp false [9,39,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3500,(zp false [33,51,63] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨(R Z932 u84 84),(zp true [31,37,55] [] 0 0 (by decide)),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1862,(zp false [3,29,54] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨Z139,(R (R (zp true [41,47] [32] 0 1 (by decide)) u48 48) u112 112),Z139,Z139⟩,⟨(R u88 (R (R Z1252 u84 84) u87 87) 88),(zp false [9,20] [40] 1 0 (by decide)),(R u88 (R (R Z1252 u84 84) u87 87) 88),(R u88 (R (R Z1252 u84 84) u87 87) 88)⟩,⟨Z2062,(R (zp false [5,27,54] [] 0 0 (by decide)) u70 70),Z2062,Z2062⟩,⟨Z2887,(zp false [20,33,53] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨Z353,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z353,Z353⟩,⟨Z1496,(zp false [29,53] [40] 1 0 (by decide)),Z1496,Z1496⟩,⟨bk107.2.1.1.2.2.1,(zp false [6,33,63] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3266,(zp false [27,51,54] [] 0 0 (by decide)),Z3266,Z3266⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (zp true [19,47,62] [] 0 0 (by decide)) u48 48) u84 84) u112 112),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1652,(zp false [3,17,29] [] 0 0 (by decide)),Z1652,Z1652⟩,⟨bk113.1.2.2.1.1,(zp false [17,18,57] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3570,(zp false [53,54,63] [] 0 0 (by decide)),Z3570,Z3570⟩⟩,⟨⟨Z998,(R (R (zp true [35,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z998,Z998⟩,⟨Z1884,(zp false [3,51,53] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2770,(zp false [18,20,33] [] 0 0 (by decide)),Z2770,Z2770⟩,(zb 55 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 62 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1093,(R (R (R (zp true [47,61,62] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1093,Z1093⟩,⟨Z1959,(R (zp false [5,9,57] [] 0 0 (by decide)) u70 70),Z1959,Z1959⟩,⟨Z2816,(zp false [18,29,39] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨(R Z190 u84 84),(R (R (zp true [7,21,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u26 Z1319 26),(zp false [17,53] [46] 0 1 (by decide)),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2101 u112 112),(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u124 Z3097 124),(zp false [24,27,54] [] 0 0 (by decide)),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u48 48) u112 112),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u26 Z1524 26),(zp false [39,54] [40] 1 0 (by decide)),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2328 109),(zp false [9,20,27] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3353,(zp false [29,39,53] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨Z750,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z750,Z750⟩,⟨Z1770,(zp false [3,20,27] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,24,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [21,37] [32] 0 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u88 Z1123 88),(zp false [3,51] [46] 0 1 (by decide)),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1996,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),Z1996,Z1996⟩,⟨Z2845,(zp false [18,51,63] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨(R Z269 u14 14),(R (R (zp true [7,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u91 Z1397 91),(zp false [20,33] [40] 1 0 (by decide)),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨Z2202,(zp false [6,17,20] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R Z3153 u126 126),(zp false [24,51,57] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1580,(R (zp false [3,5,18] [] 0 0 (by decide)) u70 70),Z1580,Z1580⟩,⟨(R u49 Z2505 49),(zp false [9,27,39] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3439,(zp false [30,39,53] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,27,33] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R Z2677 u84 84),(zp false [17,29,53] [] 0 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (R (zp true [31,47] [32] 0 0 (by decide)) u48 48) u112 112),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1166,(R (zp false [5,39] [46] 0 1 (by decide)) u70 70),Z1166,Z1166⟩,⟨Z2044,(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),Z2044,Z2044⟩,⟨Z2872,(zp false [20,27,63] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨Z330,(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),Z330,Z330⟩,⟨(R u124 (R u91 Z1449 91) 124),(zp false [24,63] [40] 1 0 (by decide)),(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨bk107.2.1.1.1.2.2,(zp false [6,27,29] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3235,(zp false [27,30,54] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨Z599,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z599,Z599⟩,⟨Z1614,(zp false [3,9,18] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨(R u113 Z2521 113),(zp false [9,53,63] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3512,(zp false [33,54,63] [] 0 0 (by decide)),Z3512,Z3512⟩⟩,⟨⟨Z942,(zp true [31,38,55] [] 0 0 (by decide)),Z942,Z942⟩,⟨Z1867,(zp false [3,30,39] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2736,(zp false [17,51,53] [] 0 0 (by decide)),Z2736,Z2736⟩,(zb 53 0 (by decide))⟩⟩,⟨⟨⟨Z159,(R (R (R (zp true [47,61] [32] 0 1 (by decide)) u48 48) u112 112) u126 126),Z159,Z159⟩,⟨(R u26 Z1261 26),(zp false [17,18] [40] 1 0 (by decide)),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R Z2073 u48 48),(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),(R Z2073 u48 48),(R Z2073 u48 48)⟩,⟨bk113.2.2.2.2.2.2,(zp false [20,39,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [14,19,22] [] 0 0 (by decide)) u84 84) u87 87),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1500,(zp false [29,63] [40] 1 0 (by decide)),Z1500,Z1500⟩,⟨bk45.1.2.1.2.2.1,(zp false [6,53,63] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R (R Z3289 u48 48) u60 60),(zp false [27,53,63] [] 0 0 (by decide)),(R (R Z3289 u48 48) u60 60),(R (R Z3289 u48 48) u60 60)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R (zp true [21,22,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u88 Z1660 88),(zp false [3,17,51] [] 0 0 (by decide)),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 28 5 (by decide))⟩,⟨⟨Z1005,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1005,Z1005⟩,⟨Z1888,(zp false [3,53,57] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R Z2781 u126 126),(zp false [18,20,54] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩,(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (R (zp true [7,47] [16] 1 0 (by decide)) u48 48) u112 112),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1101,(zp false [3,18] [46] 0 1 (by decide)),Z1101,Z1101⟩,⟨Z1972,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),Z1972,Z1972⟩,⟨Z2827,(zp false [18,29,63] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z194,(R (R (R (zp true [7,22,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z194,Z194⟩,⟨(R u26 Z1323 26),(zp false [17,63] [40] 1 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u124 (R Z3101 u123 123) 124),(zp false [24,29,53] [] 0 0 (by decide)),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨Z459,(zp true [14,31,55] [] 0 0 (by decide)),Z459,Z459⟩,⟨(R u26 Z1532 26),(zp false [51,63] [40] 1 0 (by decide)),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨bk45.2.1.2.1.2.1,(zp false [9,20,54] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3373,(zp false [29,51,53] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1775,(zp false [3,20,51] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨(R Z2649 u60 60),(zp false [17,27,30] [] 0 0 (by decide)),(R Z2649 u60 60),(R Z2649 u60 60)⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u88 Z1132 88),(zp false [3,63] [46] 0 1 (by decide)),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2020,(R (zp false [5,18,57] [] 0 0 (by decide)) u70 70),Z2020,Z2020⟩,⟨Z2852,(zp false [20,24,27] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R Z273 u14 14),(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R (R u91 Z1408 91) u123 123),(zp false [20,53] [40] 1 0 (by decide)),(R (R u91 Z1408 91) u123 123),(R (R u91 Z1408 91) u123 123)⟩,⟨Z2206,(zp false [6,17,51] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨Z3174,(zp false [24,54,63] [] 0 0 (by decide)),Z3174,Z3174⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [19,22,35] [] 0 0 (by decide)) u84 84) u87 87),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1587,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),Z1587,Z1587⟩,⟨bk113.1.1.1.1.2.2,(zp false [9,29,30] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3465,(zp false [30,53,63] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [28,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1849,(zp false [3,27,54] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk49.2.2.1.2.1,(zp false [17,30,51] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [37,47] [16] 1 0 (by decide)) u48 48) u112 112),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u88 Z1241 88),(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2049,(R (zp false [5,24,54] [] 0 0 (by decide)) u70 70),Z2049,Z2049⟩,⟨Z2877,(zp false [20,29,51] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨Z341,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z341,Z341⟩,⟨Z1468,(zp false [27,39] [40] 1 0 (by decide)),Z1468,Z1468⟩,⟨Z2242,(zp false [6,29,33] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3246,(zp false [27,33,57] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨Z611,(R (R (R (zp true [19,37,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z611,Z611⟩,⟨(R u16 Z1628 16),(zp false [3,9,51] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,18,27] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3524,(zp false [39,51,63] [] 0 0 (by decide)),Z3524,Z3524⟩⟩,⟨⟨(R Z960 u27 27),(R (R (zp true [31,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1875,(zp false [3,33,51] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2749,(zp false [17,53,54] [] 0 0 (by decide)),Z2749,Z2749⟩,(zb 54 0 (by decide))⟩⟩,⟨⟨⟨Z163,(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),Z163,Z163⟩,⟨(R Z1305 u90 90),(zp false [17,24] [40] 1 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2079,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),Z2079,Z2079⟩,⟨(R u26 Z2965 26),(zp false [20,51,57] [] 0 0 (by decide)),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z366,(R (R (R (zp true [14,19,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z366,Z366⟩,⟨Z1507,(zp false [30,53] [40] 1 0 (by decide)),Z1507,Z1507⟩,⟨bk109.1.2.2.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R (R Z3314 u112 112) u126 126),(zp false [29,30,51] [] 0 0 (by decide)),(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [21,35,37] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1674 u80 80),(zp false [3,17,63] [] 0 0 (by decide)),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨Z1044,(R (R (R (zp true [37,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1044,Z1044⟩,⟨bk109.1.1.2.1.1,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2785 u126 126),(zp false [18,24,51] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩,(zb 61 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (zp true [11,47] [16] 1 0 (by decide)) u48 48) u112 112),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1105,(zp false [3,29] [40] 1 0 (by decide)),Z1105,Z1105⟩,⟨Z1983,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),Z1983,Z1983⟩,⟨(R Z2836 u87 87),(zp false [18,33,53] [] 0 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u48 48) u112 112),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u26 Z1327 26),(zp false [18,30] [46] 0 1 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2176,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),Z2176,Z2176⟩,⟨bk45.2.2.2.2.1.1,(zp false [24,30,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z492 78),(zp true [14,35,62] [] 0 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u78 Z1548 78),(zp false [53,63] [40] 1 0 (by decide)),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [9,24,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3380,(zp false [29,53,57] [] 0 0 (by decide)),Z3380,Z3380⟩⟩,⟨⟨(R u16 Z782 16),(R (R (R (zp true [22,38,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1781,(zp false [3,24,27] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R Z2654 u60 60),(zp false [17,27,53] [] 0 0 (by decide)),(R Z2654 u60 60),(R Z2654 u60 60)⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (R (zp true [22,47] [16] 1 0 (by decide)) u48 48) u87 87) u112 112),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z1146 u70 70),(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2025,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),Z2025,Z2025⟩,⟨(R Z2862 u24 24),(zp false [20,24,57] [] 0 0 (by decide)),(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨Z310,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z310,Z310⟩,⟨(R (R u91 Z1412 91) u123 123),(zp false [20,63] [40] 1 0 (by decide)),(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨bk43.1.2.1.2.2.2,(zp false [6,17,63] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3181,(zp false [27,29,39] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R (R (zp true [19,22,61] [] 0 0 (by decide)) u84 84) u87 87) u126 126),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 Z1599 91),(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨bk113.1.1.2.1.2.1,(zp false [9,30,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3491,(zp false [33,39,53] [] 0 0 (by decide)),Z3491,Z3491⟩⟩,⟨⟨(R u26 Z898 26),(R (R (zp true [28,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u26 Z898 26),(R u26 Z898 26)⟩,⟨Z1856,(zp false [3,29,33] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.2.1.1.1,(zp false [17,30,63] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (zp true [38,47] [16] 1 0 (by decide)) u48 48) u112 112),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u88 (R (R Z1248 u84 84) u87 87) 88),(zp false [6,20] [40] 1 0 (by decide)),(R u88 (R (R Z1248 u84 84) u87 87) 88),(R u88 (R (R Z1248 u84 84) u87 87) 88)⟩,⟨Z2055,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),Z2055,Z2055⟩,⟨(R u88 Z2882 88),(zp false [20,30,53] [] 0 0 (by decide)),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z349 u87 87),(zp true [11,35,62] [] 0 0 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1490,(zp false [27,63] [46] 0 1 (by decide)),Z1490,Z1490⟩,⟨bk107.2.1.2.1.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3261,(zp false [27,39,54] [] 0 0 (by decide)),Z3261,Z3261⟩⟩,⟨⟨Z615,(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),Z615,Z615⟩,⟨(R u16 Z1637 16),(zp false [3,17,18] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3540,(zp false [39,57,63] [] 0 0 (by decide)),Z3540,Z3540⟩⟩,⟨⟨Z991,(zp true [35,37,55] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1879,(zp false [3,39,53] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2757,(zp false [17,54,63] [] 0 0 (by decide)),Z2757,Z2757⟩,(zb 54 4 (by decide))⟩⟩,⟨⟨⟨Z172,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z172,Z172⟩,⟨(R u26 Z1311 26),(zp false [17,29] [40] 1 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2087,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),Z2087,Z2087⟩,⟨(R u124 Z3089 124),(zp false [20,53,63] [] 0 0 (by decide)),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z386,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z386,Z386⟩,⟨Z1514,(zp false [33,51] [40] 1 0 (by decide)),Z1514,Z1514⟩,⟨bk109.2.1.1.2.2.2,(zp false [9,17,39] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3321,(zp false [29,30,63] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R (zp true [21,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,18,29] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,20,63] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 31 5 (by decide))⟩,⟨⟨Z1065,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1065,Z1065⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,6,63] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2796,(zp false [18,27,30] [] 0 0 (by decide)),Z2796,Z2796⟩,(zb 61 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 62 1 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨(R Z1089 u87 87),(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1950,(R (zp false [5,9,33] [] 0 0 (by decide)) u70 70),Z1950,Z1950⟩,⟨Z2811,(zp false [18,27,63] [] 0 0 (by decide)),Z2811,Z2811⟩⟩,⟨⟨Z185,(R (zp true [7,19,55] [] 0 0 (by decide)) u84 84),Z185,Z185⟩,⟨(R u26 Z1316 26),(zp false [17,39] [46] 0 1 (by decide)),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2097 u112 112),(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u124 Z3094 124),(zp false [24,27,33] [] 0 0 (by decide)),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (R (zp true [14,22,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1519,(zp false [33,63] [40] 1 0 (by decide)),Z1519,Z1519⟩,⟨bk109.1.2.1.2.1,(zp false [9,18,39] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3339,(zp false [29,33,57] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R (R (zp true [22,28,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1756,(zp false [3,18,53] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.1.2.1.1,(zp false [17,24,39] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (zp true [14,47] [32] 0 1 (by decide)) u48 48) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1117 u24 24),(zp false [3,39] [40] 1 0 (by decide)),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1993 u70 70),(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2841,(zp false [18,39,63] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R Z244 u70 70),(zp true [7,37,38] [] 0 0 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u91 Z1391 91),(zp false [20,27] [40] 1 0 (by decide)),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2199,(zp false [6,9,17] [] 0 0 (by decide)),Z2199,Z2199⟩,⟨bk109.2.2.2.2.1,(zp false [24,33,63] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R Z509 u90 90),(R (R (zp true [14,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1574,(zp false [57,63] [46] 0 1 (by decide)),Z1574,Z1574⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [9,24,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3390,(zp false [30,33,51] [] 0 0 (by decide)),Z3390,Z3390⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [22,55,61] [] 0 0 (by decide)) u87 87) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,24,63] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2666,(zp false [17,29,33] [] 0 0 (by decide)),Z2666,Z2666⟩,(zb 39 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1163,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),Z1163,Z1163⟩,⟨Z2035,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),Z2035,Z2035⟩,⟨Z2869,(zp false [20,27,53] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨Z324,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u84 84) u126 126),Z324,Z324⟩,⟨Z1430,(zp false [24,53] [46] 0 1 (by decide)),Z1430,Z1430⟩,⟨bk107.1.2.2.2.1.1,(zp false [6,20,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3220,(zp false [27,29,63] [] 0 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨Z589,(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),Z589,Z589⟩,⟨Z1608,(zp false [3,6,29] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.1.2.1.1.2.2,(zp false [9,39,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3501,(zp false [33,53,54] [] 0 0 (by decide)),Z3501,Z3501⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1863,(zp false [3,29,57] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨Z141,(R (R (zp true [47,55] [16] 1 0 (by decide)) u48 48) u112 112),Z141,Z141⟩,⟨(R u88 (R Z1253 u84 84) 88),(zp false [9,33] [40] 1 0 (by decide)),(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨Z2065,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),Z2065,Z2065⟩,⟨bk49.2.2.2.1.1,(zp false [20,33,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z354,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z354,Z354⟩,⟨Z1497,(zp false [29,53] [46] 0 1 (by decide)),Z1497,Z1497⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [6,39,53] [] 0 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨Z3268,(zp false [27,51,63] [] 0 0 (by decide)),Z3268,Z3268⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [19,61,62] [] 0 0 (by decide)) u84 84) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u88 Z1653 88),(zp false [3,17,30] [] 0 0 (by decide)),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,18,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3589,(zp false [53,57,63] [] 0 0 (by decide)),Z3589,Z3589⟩⟩,⟨⟨Z999,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),Z999,Z999⟩,⟨Z1885,(zp false [3,51,54] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2772,(zp false [18,20,39] [] 0 0 (by decide)),Z2772,Z2772⟩,(zb 55 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 62 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z1094 u87 87),(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1962,(R (zp false [5,9,63] [] 0 0 (by decide)) u70 70),Z1962,Z1962⟩,⟨Z2818,(zp false [18,29,51] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨(R Z191 u84 84),(R (zp true [7,22,28] [] 0 0 (by decide)) u87 87),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u26 Z1320 26),(zp false [17,54] [46] 0 1 (by decide)),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u124 Z3098 124),(zp false [24,27,57] [] 0 0 (by decide)),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [14,28,62] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u26 Z1526 26),(zp false [39,63] [40] 1 0 (by decide)),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨Z2329,(zp false [9,20,33] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3357,(zp false [29,39,54] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z764,(R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z764,Z764⟩,⟨Z1771,(zp false [3,20,29] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨(R Z2626 u123 123),(zp false [17,24,57] [] 0 0 (by decide)),(R Z2626 u123 123),(R Z2626 u123 123)⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (R (zp true [21,47] [16] 1 0 (by decide)) u48 48) u112 112),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u88 Z1125 88),(zp false [3,53] [40] 1 0 (by decide)),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2006,(R (zp false [5,18,39] [] 0 0 (by decide)) u70 70),Z2006,Z2006⟩,⟨Z2846,(zp false [18,53,63] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨Z270,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z270,Z270⟩,⟨(R u91 Z1398 91),(zp false [20,39] [40] 1 0 (by decide)),(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨Z2203,(zp false [6,17,24] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z3169,(zp false [24,53,57] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [19,21,31] [] 0 0 (by decide)) u84 84),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1581,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z1581,Z1581⟩,⟨bk113.1.1.1.2.1,(zp false [9,27,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3460,(zp false [30,39,63] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [28,31,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨bk107.1.2.1.1.1,(zp false [3,27,39] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2681,(zp false [17,29,54] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (R (zp true [31,47] [32] 0 1 (by decide)) u48 48) u112 112),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1167,(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),Z1167,Z1167⟩,⟨Z2046,(R (zp false [5,24,33] [] 0 0 (by decide)) u70 70),Z2046,Z2046⟩,⟨(R u88 Z2873 88),(zp false [20,29,30] [] 0 0 (by decide)),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z331,(R (zp true [11,22,37] [] 0 0 (by decide)) u87 87),Z331,Z331⟩,⟨(R u124 Z1458 124),(zp false [24,63] [46] 0 1 (by decide)),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨bk107.2.1.1.1.2.1,(zp false [6,27,51] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3236,(zp false [27,30,57] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨Z605,(R (R (R (zp true [19,35,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z605,Z605⟩,⟨(R u91 Z1617 91),(zp false [3,9,24] [] 0 0 (by decide)),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨Z2522,(zp false [9,57,63] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3517,(zp false [33,57,63] [] 0 0 (by decide)),Z3517,Z3517⟩⟩,⟨⟨Z943,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z943,Z943⟩,⟨Z1869,(zp false [3,30,51] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨Z2743,(zp false [17,51,54] [] 0 0 (by decide)),Z2743,Z2743⟩,(zb 53 2 (by decide))⟩⟩,⟨⟨⟨Z160,(R (R (zp true [47,62] [16] 1 0 (by decide)) u48 48) u112 112),Z160,Z160⟩,⟨(R Z1280 u27 27),(zp false [17,18] [46] 0 1 (by decide)),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨(R Z2074 u48 48),(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),(R Z2074 u48 48),(R Z2074 u48 48)⟩,⟨(R Z2942 u123 123),(zp false [20,39,57] [] 0 0 (by decide)),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨Z360,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),Z360,Z360⟩,⟨Z1501,(zp false [29,63] [46] 0 1 (by decide)),Z1501,Z1501⟩,⟨(R u45 Z2312 45),(zp false [6,54,63] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3295 124),(zp false [27,57,63] [] 0 0 (by decide)),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u87 87) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u88 Z1662 88),(zp false [3,17,53] [] 0 0 (by decide)),(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨bk113.1.2.2.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 29 0 (by decide))⟩,⟨⟨Z1009,(R (R (zp true [37,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1009,Z1009⟩,⟨Z1889,(zp false [3,53,63] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R Z2782 u126 126),(zp false [18,20,63] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩,(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (R (zp true [7,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1102,(zp false [3,20] [40] 1 0 (by decide)),Z1102,Z1102⟩,⟨Z1975,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),Z1975,Z1975⟩,⟨Z2830,(zp false [18,30,51] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u48 48) u112 112),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u26 Z1324 26),(zp false [17,63] [46] 0 1 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u124 (R Z3102 u123 123) 124),(zp false [24,29,54] [] 0 0 (by decide)),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u26 Z469 26),(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1534,(zp false [51,63] [46] 0 1 (by decide)),Z1534,Z1534⟩,⟨bk109.2.1.2.2.1,(zp false [9,20,57] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3375,(zp false [29,51,54] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R (zp true [22,35,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1778,(zp false [3,20,53] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨(R Z2650 u60 60),(zp false [17,27,33] [] 0 0 (by decide)),(R Z2650 u60 60),(R Z2650 u60 60)⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u88 Z1134 88),(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2021,(R (zp false [5,18,63] [] 0 0 (by decide)) u70 70),Z2021,Z2021⟩,⟨Z2854,(zp false [20,24,29] [] 0 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨Z300,(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),Z300,Z300⟩,⟨(R (R u91 Z1409 91) u123 123),(zp false [20,53] [46] 0 1 (by decide)),(R (R u91 Z1409 91) u123 123),(R (R u91 Z1409 91) u123 123)⟩,⟨bk43.2.1.1.1.1,(zp false [6,17,53] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3176,(zp false [24,57,63] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R (zp true [19,22,38] [] 0 0 (by decide)) u84 84) u87 87),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1588,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),Z1588,Z1588⟩,⟨bk113.1.1.1.1.2.1,(zp false [9,29,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3472,(zp false [30,54,63] [] 0 0 (by decide)),Z3472,Z3472⟩⟩,⟨⟨Z883,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z883,Z883⟩,⟨Z1850,(zp false [3,27,57] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.2.1.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [37,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u88 Z1242 88),(R (zp false [5,63] [40] 1 0 (by decide)) u70 70),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2050,(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),Z2050,Z2050⟩,⟨Z2878,(zp false [20,29,53] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨Z344,(zp true [11,35,37] [] 0 0 (by decide)),Z344,Z344⟩,⟨Z1471,(zp false [27,54] [46] 0 1 (by decide)),Z1471,Z1471⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,29,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3252,(zp false [27,33,63] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨(R Z612 u80 80),(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1629,(zp false [3,9,53] [] 0 0 (by decide)),Z1629,Z1629⟩,⟨bk49.1.2.1.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3525,(zp false [39,53,57] [] 0 0 (by decide)),Z3525,Z3525⟩⟩,⟨⟨(R Z962 u27 27),(R (zp true [31,55,61] [] 0 0 (by decide)) u126 126),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1876,(zp false [3,33,53] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2750,(zp false [17,53,57] [] 0 0 (by decide)),Z2750,Z2750⟩,(zb 54 1 (by decide))⟩⟩,⟨⟨⟨Z164,(zp true [7,11,31] [] 0 0 (by decide)),Z164,Z164⟩,⟨(R u26 Z1308 26),(zp false [17,24] [46] 0 1 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2081,(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),Z2081,Z2081⟩,⟨(R u124 Z2975 124),(zp false [20,51,63] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z368 16),(R (R (zp true [14,19,61] [] 0 0 (by decide)) u84 84) u126 126),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1509,(zp false [30,53] [46] 0 1 (by decide)),Z1509,Z1509⟩,⟨bk109.2.1.1.1.1,(zp false [9,17,27] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3317,(zp false [29,30,53] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [21,35,47] [] 0 0 (by decide)) u48 48) u112 112),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,18,20] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 31 0 (by decide))⟩,⟨⟨Z1056,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1056,Z1056⟩,⟨bk109.1.1.2.2.1,(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2786 u126 126),(zp false [18,24,57] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩,(zb 61 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (R (zp true [11,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1112,(zp false [3,29] [46] 0 1 (by decide)),Z1112,Z1112⟩,⟨Z1986,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),Z1986,Z1986⟩,⟨(R Z2837 u87 87),(zp false [18,33,63] [] 0 0 (by decide)),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [7,31,55] [] 0 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u26 Z1333 26),(zp false [18,39] [40] 1 0 (by decide)),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2177,(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),Z2177,Z2177⟩,⟨bk45.2.2.2.1.1,(zp false [24,30,54] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z496 78),(R (R (zp true [14,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u78 Z1553 78),(zp false [53,63] [46] 0 1 (by decide)),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,24,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3382,(zp false [29,53,63] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨(R u16 Z783 16),(R (R (R (zp true [22,41,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1782,(zp false [3,24,39] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨(R u124 Z2659 124),(zp false [17,27,54] [] 0 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (R (zp true [22,47] [32] 0 1 (by decide)) u48 48) u87 87) u112 112),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1159,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Z1159,Z1159⟩,⟨Z2028,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z2028,Z2028⟩,⟨(R Z2864 u24 24),(zp false [20,24,63] [] 0 0 (by decide)),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z320,(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),Z320,Z320⟩,⟨Z1413,(zp false [20,63] [46] 0 1 (by decide)),Z1413,Z1413⟩,⟨bk43.2.1.1.2.1.2,(zp false [6,18,29] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3182,(zp false [27,29,51] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨Z565,(R (R (zp true [19,22,62] [] 0 0 (by decide)) u84 84) u87 87),Z565,Z565⟩,⟨Z1601,(R (zp false [3,5,54] [] 0 0 (by decide)) u70 70),Z1601,Z1601⟩,⟨bk113.1.1.2.1.1,(zp false [9,30,57] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3495,(zp false [33,39,57] [] 0 0 (by decide)),Z3495,Z3495⟩⟩,⟨⟨Z906,(zp true [31,35,38] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1858,(zp false [3,29,39] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.2.2.1.1,(zp false [17,33,53] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (zp true [38,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u88 (R (R Z1249 u84 84) u87 87) 88),(zp false [6,29] [40] 1 0 (by decide)),(R u88 (R (R Z1249 u84 84) u87 87) 88),(R u88 (R (R Z1249 u84 84) u87 87) 88)⟩,⟨Z2056,(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),Z2056,Z2056⟩,⟨(R u88 Z2884 88),(zp false [20,30,54] [] 0 0 (by decide)),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z350 u87 87),(R (R (zp true [11,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1493,(zp false [29,30] [40] 1 0 (by decide)),Z1493,Z1493⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [6,29,63] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨(R Z3262 u123 123),(zp false [27,39,57] [] 0 0 (by decide)),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R (zp true [19,41,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u16 Z1641 16),(zp false [3,17,20] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3553,(zp false [51,53,63] [] 0 0 (by decide)),Z3553,Z3553⟩⟩,⟨⟨Z992,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z992,Z992⟩,⟨Z1880,(zp false [3,39,54] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2759,(zp false [17,57,63] [] 0 0 (by decide)),Z2759,Z2759⟩,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨Z174,(R (zp true [7,19,31] [] 0 0 (by decide)) u84 84),Z174,Z174⟩,⟨(R u26 Z1312 26),(zp false [17,29] [46] 0 1 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2088,(R (zp false [5,30,54] [] 0 0 (by decide)) u70 70),Z2088,Z2088⟩,⟨(R u124 Z3090 124),(zp false [20,54,63] [] 0 0 (by decide)),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u88 Z389 88),(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1515,(zp false [33,51] [46] 0 1 (by decide)),Z1515,Z1515⟩,⟨bk109.2.1.1.1.2,(zp false [9,17,53] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3322,(zp false [29,33,39] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R (zp true [21,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1731,(zp false [3,18,30] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,24,27] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(m.conC 11 (by decide))⟩,⟨⟨Z1067,(R (R (R (zp true [38,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1067,Z1067⟩,⟨bk109.1.2.1.1.1,(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2797,(zp false [18,27,51] [] 0 0 (by decide)),Z2797,Z2797⟩,(zb 61 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
