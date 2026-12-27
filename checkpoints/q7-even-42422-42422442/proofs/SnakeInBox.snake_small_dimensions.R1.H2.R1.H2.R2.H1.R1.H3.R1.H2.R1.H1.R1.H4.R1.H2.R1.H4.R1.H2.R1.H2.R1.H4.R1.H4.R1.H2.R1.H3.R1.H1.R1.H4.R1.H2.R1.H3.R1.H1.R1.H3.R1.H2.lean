import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s29025 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94568939978796) (lf 57349) (lf 57349)) (node (lf 92919873962120) (lf 100067102228524) (lf 92919873962120) (lf 92919873962120)) (node (lf 100949364644900102929432590) (lf 8560226073697495678984) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676909) (lf 1099008059235991600) (lf 15906676909) (lf 15906676909))) (node (node (lf 110512261111941) (lf 109964250579016) (lf 110512261111941) (lf 110512261111941)) (node (lf 1369155862660481040) (lf 123158188703840) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 64327135043605) (lf 140749434142732) (lf 64327135043605) (lf 64327135043605)) (lf 16443662549)) (node (node (lf 114909770817679) (lf 8264979093723850162192) (lf 114909770817679) (lf 114909770817679)) (node (lf 69823216705567) (lf 9372026969911710318676) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 140747420958740) (lf 1728667) (lf 1728667)) (lf 3219847)) (node (node (lf 1302559) (lf 918836588766134330) (lf 1302559) (lf 1302559)) (node (lf 15503777927) (lf 140752455336016) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 7010564478907416199204) (lf 16443547845) (lf 16443547845)) (lf 3490127))) (node (node (node (lf 1597579) (lf 131952335323248) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 131954281611376) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412361) (lf 936830091722391564) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485263) (lf 1044942872669356092) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11476787339) (lf 1008919579315667022) (lf 11476787339) (lf 11476787339)) (node (lf 4094058517) (lf 918839889582719034) (lf 4094058517) (lf 4094058517)) (node (lf 680007) (lf 1098992666072973324) (lf 680007) (lf 680007)) (lf 8523833403)) (node (node (lf 10268876947) (lf 8855355968876922372112) (lf 10268876947) (lf 10268876947)) (node (lf 17114325179) (lf 17181696012) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 93469226270762) (lf 1843297) (lf 1843297)) (lf 3293455)) (node (node (lf 15100813471) (lf 927853683625541708) (lf 15100813471) (lf 15100813471)) (node (lf 128107132035269) (lf 7010402333927667777544) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 1153051257985663012) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 1008913529518686238) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 8855274919476792344620) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912858317001) (lf 90163174998028) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722499121) (lf 140753863868476) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 43432789811215) (lf 1080947483117223952) (lf 43432789811215) (lf 43432789811215)) (node (lf 135801968418983) (lf 1008918479602712652) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023623) (lf 1153019370671587342) (lf 2023623) (lf 2023623)) (lf 17181917428)) (node (node (lf 12282224791) (lf 927828394858102814) (lf 12282224791) (lf 12282224791)) (node (lf 1614019) (lf 1099000915631702052) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 1098976176351641650) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162411)) (node (node (lf 319523) (lf 918826693564137502) (lf 319523) (lf 319523)) (node (lf 15772262603) (lf 1098966279136378888) (lf 15772262603) (lf 15772262603)) (node (lf 1080992018976014504) (lf 9002812842170206535722) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3457393))) (node (node (node (lf 13356032135) (lf 113262785380430) (lf 13356032135) (lf 13356032135)) (node (lf 16040419495) (lf 9371864818334892130348) (lf 16040419495) (lf 16040419495)) (node (lf 132506252353737) (lf 1044928579017981964) (lf 132506252353737) (lf 132506252353737)) (node (lf 1153054011731837160) (lf 1153052362060709992) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706439) (lf 864785696119160848) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550600218) (lf 8855355999663247949896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564270233) (lf 1153011674492731412) (lf 14564270233) (lf 14564270233)) (lf 9445881521099734106334)) (node (node (lf 3959676955) (lf 105564660236332) (lf 3959676955) (lf 3959676955)) (node (lf 117111747289221) (lf 129756532932656) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 140753058922600) (lf 7852597349) (lf 7852597349)) (lf 3350935)) (node (node (lf 161630826807302) (lf 864793393640194078) (lf 161630826807302) (lf 161630826807302)) (node (lf 100344827939109294114897932) (lf 1044909887320358920) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429734148749317144620) (lf 134148203708464) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3473791)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102265521373242) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127554691580040) (lf 954857690277511212) (lf 127554691580040) (lf 127554691580040)) (node (lf 131405666967695) (lf 1153035862943596552) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 1044932977064640562) (lf 1957999) (lf 1957999))) (node (node (lf 110512261243017) (lf 113262785462350) (lf 110512261243017) (lf 110512261243017)) (node (lf 133603213631667) (lf 1144024268729729096) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974708232082422267924) (lf 127550328635404) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1040503)) (node (node (lf 114358941237384) (lf 954868683783176208) (lf 114358941237384) (lf 114358941237384)) (node (lf 106115691405471) (lf 122604673794056) (lf 106115691405471) (lf 106115691405471)) (node (lf 1126021966727823514) (lf 1153052356423565332) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3514795)) (node (node (lf 10551960982613777367054) (lf 1144016570135068730) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729796874309) (lf 87970057125896) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 882795691481989156) (lf 7449944167) (lf 7449944167)) (lf 3473749))) (node (node (node (lf 1089541) (lf 107213659291678) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 1008918477992099916) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412305) (lf 91270202834956) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911055) (lf 1044949469739221052) (lf 16040911055) (lf 16040911055))) (node (node (lf 909820593553129611) (lf 1144037463741677664) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 499749) (lf 7822338323837052616762) (lf 499749) (lf 499749)) (node (lf 103367511432038938879508502) (lf 140753326931980) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2056427)) (node (node (lf 14295441557) (lf 8265096187314162008080) (lf 14295441557) (lf 14295441557)) (node (lf 140200551833759) (lf 14161281072) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348688) (lf 140748898172970) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490079)) (node (node (lf 10805780625) (lf 1144026465739718732) (lf 10805780625) (lf 10805780625)) (node (lf 128106595131529) (lf 7674512142180183867400) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 882796790993616934) (lf 132506789404873) (lf 132506789404873)) (lf 3211625))) (node (node (node (lf 1006706695) (lf 13087801512) (lf 1006706695) (lf 1006706695)) (node (lf 33538124849165) (lf 954868685662224428) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085573321) (lf 882795691481792524) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488242360368) (lf 9003074061943710777406) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9731956875) (lf 819742003263946768) (lf 9731956875) (lf 9731956875)) (node (lf 1107986125593821334) (lf 1008919579114340430) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777753) (lf 7674701296663068655630) (lf 1777753) (lf 1777753)) (lf 2089087)) (node (node (lf 88520954929289) (lf 1144001176972279838) (lf 88520954929289) (lf 88520954929289)) (node (lf 46734412161093) (lf 116009885630506) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 127554087092284) (lf 1876163) (lf 1876163)) (lf 3309867)) (node (node (lf 1368227) (lf 819749700784979998) (lf 1368227) (lf 1368227)) (node (lf 15772246155) (lf 7231862342004387381256) (lf 15772246155) (lf 15772246155)) (node (lf 8255266859) (lf 1062942977796046890) (lf 8255266859) (lf 8255266859)) (lf 3375481))) (node (node (node (lf 9740205138888510980100) (lf 131953610481776) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819161231) (lf 8265096202707324796972) (lf 12819161231) (lf 12819161231)) (node (lf 8855446076609906966728) (lf 97859890708492) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1153054011597586640)) (node (node (lf 9346855575561) (lf 7822194185559232315408) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015911211163) (lf 8265069198701746569292) (lf 105015911211163) (lf 105015911211163)) (node (lf 761883) (lf 9002776801278559600660) (lf 761883) (lf 761883)) (lf 9408965512754617893054)) (node (node (lf 1532059) (lf 1144008873553674284) (lf 1532059) (lf 1532059)) (node (lf 8412670170696942895236) (lf 1099000916571226162) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 765702100633337892) (lf 7315693637) (lf 7315693637)) (lf 3227973)) (node (node (lf 12282306727) (lf 954868684722700318) (lf 12282306727) (lf 12282306727)) (node (lf 130306155323589) (lf 7674647250169005228040) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177963) (lf 1044942872669356080) (lf 16175177963) (lf 16175177963)) (lf 107212585435152)))) (node (node (node (node (lf 1335429) (lf 12886147139) (lf 1335429) (lf 1335429)) (node (lf 10994736873683535806474) (lf 12886393000) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8781650092566125297806) (lf 855761998686830604) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735787) (lf 9002866889763781591090) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7379454317793297612932) (lf 123158390112352) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1089971177395601554) (lf 1144026467752984652) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470204565) (lf 17180360716) (lf 134704470204565) (lf 134704470204565)) (lf 17114783927)) (node (node (lf 10134659219) (lf 7527172381168909221904) (lf 10134659219) (lf 10134659219)) (node (lf 140200686117047) (lf 122606955347980) (lf 140200686117047) (lf 140200686117047)) (node (lf 794719) (lf 90170691387428) (lf 794719) (lf 794719)) (lf 3293449)) (node (node (lf 8191075032088930599054) (lf 116561118691412) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485877828) (lf 74770817318920) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 1098968476816998436) (lf 16577798375) (lf 16577798375)) (lf 3391835))) (node (node (node (lf 2483134469) (lf 107214598815774) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898341) (lf 837769597792239660) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388905489) (lf 104464342564876) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946281) (lf 140751447654460) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797105876965343236) (lf 100065759854608) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 958501) (lf 918844288031883336) (lf 958501) (lf 958501)) (node (lf 2023641) (lf 936836692953399310) (lf 2023641) (lf 2023641)) (lf 17114816699)) (node (node (lf 1237015) (lf 9371954874934276915216) (lf 1237015) (lf 1237015)) (node (lf 12953567392) (lf 17181179987) (lf 12953567392) (lf 12953567392)) (node (lf 141302345375905) (lf 114359947362352) (lf 141302345375905) (lf 141302345375905)) (lf 3227941)) (node (node (lf 15100813457) (lf 1008922874964869204) (lf 15100813457) (lf 15100813457)) (node (lf 7969930299079227113608) (lf 87970057420808) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388457) (lf 801734195516145706) (lf 132506789388457) (lf 132506789388457)) (lf 3178861))) (node (node (node (lf 9597689991) (lf 1008913530458210348) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 7527172396562072010796) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573265) (lf 1071946878649925644) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192107217) (lf 8707908152260916215888) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 113809185431687) (lf 8855148803294062952464) (lf 113809185431687) (lf 113809185431687)) (node (lf 34638710399027) (lf 1080980471687282772) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288969) (lf 801728704534691860) (lf 6510288969) (lf 6510288969)) (lf 14093884494345342271550)) (node (node (lf 119307817394313) (lf 12886278296) (lf 119307817394313) (lf 119307817394313)) (node (lf 97926681115943859833552900) (lf 122606955495466) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 936853186835775550) (lf 1892547) (lf 1892547)) (lf 3244337)) (node (node (lf 10773348923200854310916) (lf 8855211861385427648542) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 42336231399437) (lf 7674593206973476683784) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 1098976173398310960) (lf 15906726091) (lf 15906726091)) (lf 3506553))) (node (node (node (lf 92919001325703) (lf 900827140340645946) (lf 92919001325703) (lf 92919001325703)) (node (lf 104465014505614) (lf 927843790034157626) (lf 104465014505614) (lf 104465014505614)) (node (lf 8855446076609906933904) (lf 114354578391052) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16846348531)) (node (node (lf 44531361898505) (lf 837769595913191440) (lf 44531361898505) (lf 44531361898505)) (node (lf 855786745484361882) (lf 9371900864724097204300) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 614427) (lf 1098959680723877908) (lf 614427) (lf 614427)) (lf 141304358904001)) (node (node (lf 12550627475) (lf 112162401091660) (lf 12550627475) (lf 12550627475)) (node (lf 6912811079) (lf 130856044576828) (lf 6912811079) (lf 6912811079)) (node (lf 6778560549) (lf 882795691481890852) (lf 6778560549) (lf 6778560549)) (lf 3424585)) (node (node (lf 127005875314855) (lf 7527172388865490616350) (lf 127005875314855) (lf 127005875314855)) (node (lf 129756131049668) (lf 1044909887320457224) (lf 129756131049668) (lf 129756131049668)) (node (lf 130307900154029) (lf 1062963868517138480) (lf 130307900154029) (lf 130307900154029)) (lf 107215269789712)))) (node (node (node (node (lf 1335431) (lf 113262785134670) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 112163072311372) (lf 11611234443) (lf 11611234443)) (node (lf 44535523156041) (lf 765693303332175884) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194343) (lf 1062953972912341052) (lf 16175194343) (lf 16175194343))) (node (node (lf 1006739467) (lf 139651064529022) (lf 1006739467) (lf 1006739467)) (node (lf 417829) (lf 1080987068085960800) (lf 417829) (lf 417829)) (node (lf 1098995421161226388) (lf 1062957271447273484) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1693418338862825560)) (node (node (lf 1220629) (lf 8855337954478412857360) (lf 1220629) (lf 1220629)) (node (lf 12819325111) (lf 14965669900) (lf 12819325111) (lf 12819325111)) (node (lf 1843423) (lf 91270202916902) (lf 1843423) (lf 1843423)) (lf 3244301)) (node (node (lf 8191210140077751713934) (lf 954873082366558280) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912455614661) (lf 140746615259144) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 7674728330355460833316) (lf 16040911047) (lf 16040911047)) (lf 3408225))) (node (node (node (lf 10000343173) (lf 900827138461597726) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723179) (lf 1144014372453990444) (lf 59927477723179) (lf 59927477723179)) (node (lf 62128917192777) (lf 130852622024716) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913457) (lf 1071986461069115452) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9887797121270329483268) (lf 918817896531591184) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7852236821) (lf 1080973874617516104) (lf 7852236821) (lf 7852236821)) (node (lf 1728663) (lf 78069352497166) (lf 1728663) (lf 1728663)) (lf 17249034477)) (node (node (lf 12282175639) (lf 837756402310529054) (lf 12282175639) (lf 12282175639)) (node (lf 140750441922720) (lf 1004400584444756004) (lf 140750441922720) (lf 140750441922720)) (node (lf 1153045214564843680) (lf 134151156957232) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3211559)) (node (node (lf 123708011454617) (lf 1144037460855996512) (lf 123708011454617) (lf 123708011454617)) (node (lf 8560262142083443753096) (lf 936836692550746120) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080992019110461608) (lf 1062942977795948586) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3342701))) (node (node (node (lf 10134610055) (lf 102266796531770) (lf 10134610055) (lf 10134610055)) (node (lf 129753983303844) (lf 9371846803936382615596) (lf 129753983303844) (lf 129753983303844)) (node (lf 114912724066449) (lf 93461709930508) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419347177) (lf 8781713142954398154832) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 113810124955787) (lf 954855489643642896) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638576115755) (lf 1144046259633373296) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368585) (lf 6567779561946705330196) (lf 14564368585) (lf 14564368585)) (lf 141304358953151)) (node (node (lf 972861642219094152) (lf 131952670867568) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125908377215173) (lf 1071972721200316458) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 1071971071261786192) (lf 1925283) (lf 1925283)) (lf 3391803)) (node (node (lf 1026915284316102818) (lf 918834390145531934) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 59928551661581) (lf 74770817613832) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 114354578489392) (lf 16040943787) (lf 16040943787)) (lf 3359103))) (node (node (node (lf 92918464454789) (lf 1008913531397734458) (lf 92918464454789) (lf 92918464454789)) (node (lf 130854635749518) (lf 109964049170504) (lf 130854635749518) (lf 130854635749518)) (node (lf 1728707) (lf 134148203610124) (lf 1728707) (lf 1728707)) (lf 2007157)) (node (node (lf 44533509398541) (lf 1080963975791640592) (lf 44533509398541) (lf 44533509398541)) (node (lf 1126002723126591642) (lf 8855446074954330406990) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056415) (lf 855765297222090772) (lf 2056415) (lf 2056415)) (lf 141303419248833)) (node (node (lf 10738679956) (lf 131953610391664) (lf 10738679956) (lf 10738679956)) (node (lf 15503794375) (lf 17180647484) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 1071946878650023972) (lf 15638241445) (lf 15638241445)) (lf 3359055)) (node (node (lf 8486322021408760414342) (lf 8855364983772758523934) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 61028197556295) (lf 140746615652360) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175177933) (lf 1062977062656868400) (lf 16175177933) (lf 16175177933)) (lf 1080971122617221136))))) (node (node (node (node (node (lf 90117) (lf 107213927677996) (lf 90117) (lf 90117)) (node (lf 127554691580068) (lf 837764099965665324) (lf 127554691580068) (lf 127554691580068)) (node (lf 131405666967755) (lf 8707800026287440527368) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307497500845) (lf 140753326932016) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 92919001391241) (lf 112163072270412) (lf 92919001391241) (lf 92919001391241)) (node (lf 167133284016144) (lf 131954281726064) (lf 167133284016144) (lf 167133284016144)) (node (lf 102762974726248130400632900) (lf 104457765879820) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443547861)) (node (node (lf 114909770817673) (lf 900825488254631952) (lf 114909770817673) (lf 114909770817673)) (node (lf 174830805049402) (lf 9372026976508780085344) (lf 174830805049402) (lf 174830805049402)) (node (lf 2056395) (lf 1153025968144105492) (lf 2056395) (lf 2056395)) (lf 3252619)) (node (node (lf 10551960965571011592206) (lf 954865385785163834) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8486430125394151096454) (lf 140753462091886) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 9002812838871671652388) (lf 16443547813) (lf 16443547813)) (lf 3539279))) (node (node (node (lf 1335443) (lf 131954482806896) (lf 1335443) (lf 1335443)) (node (lf 15772115115) (lf 139650863005822) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434569) (lf 1062930883167813644) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718443) (lf 1062957271447273532) (lf 17114718443) (lf 17114718443))) (node (node (lf 13624270987) (lf 1144027568137027662) (lf 13624270987) (lf 13624270987)) (node (lf 7852236851) (lf 954868686601748538) (lf 7852236851) (lf 7852236851)) (node (lf 974919) (lf 1062977062656868364) (lf 974919) (lf 974919)) (lf 8255266875)) (node (node (lf 117108257235091) (lf 9371864802941729341456) (lf 117108257235091) (lf 117108257235091)) (node (lf 140200551866527) (lf 116008006680590) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944728738600517712) (lf 855777398426681386) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178773)) (node (node (lf 88521357598865) (lf 954875281389813836) (lf 88521357598865) (lf 88521357598865)) (node (lf 114912455598217) (lf 7674485120582419595272) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 1153052357497307172) (lf 1908841) (lf 1908841)) (lf 3162467))) (node (node (node (lf 13221798021) (lf 1080971123556745246) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350157) (lf 900825490133680172) (lf 33538393350157) (lf 33538393350157)) (node (lf 123709085573325) (lf 801730896981164044) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129454063665) (lf 1153029269497610302) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 43432789794827) (lf 1143997877900525584) (lf 43432789794827) (lf 43432789794827)) (node (lf 855784546461073558) (lf 1080976073640771660) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1630359) (lf 936826793187835918) (lf 1630359) (lf 1630359)) (lf 17181917420)) (node (node (lf 12282159239) (lf 954849992622374942) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 950352991003951142) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 104464342564924) (lf 1892581) (lf 1892581)) (lf 3195179)) (node (node (lf 352291) (lf 927833892818894878) (lf 352291) (lf 352291)) (node (lf 13758980235) (lf 140748226887688) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 882798990016872490) (lf 7449976939) (lf 7449976939)) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 116561320263764) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819193999) (lf 7822347323339725979692) (lf 12819193999) (lf 12819193999)) (node (lf 123709085524113) (lf 1062942977795899404) (lf 123709085524113) (lf 123709085524113)) (node (lf 1085498367919587536) (lf 1153052362329145452) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13892837519) (lf 7379472327789397770256) (lf 13892837519) (lf 13892837519)) (node (lf 94905178115550791936065562) (lf 8265069196502723313736) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1008925627771322520) (lf 765693303735009300) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 9445881521099733975230)) (node (node (lf 1302683) (lf 954857689203769388) (lf 1302683) (lf 1302683)) (node (lf 8412670172896167502018) (lf 129757338239024) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 1071986464424575084) (lf 7047258181) (lf 7047258181)) (lf 3547567)) (node (node (lf 161635054706722) (lf 900825489194156062) (lf 161635054706722) (lf 161635054706722)) (node (lf 114912724082885) (lf 1062924286098276360) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016382146554406048989228) (lf 17180360752) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 107214867202106) (lf 1106053) (lf 1106053)) (node (lf 127554691563656) (lf 1008900885806055468) (lf 127554691563656) (lf 127554691563656)) (node (lf 131405532717199) (lf 87970459795468) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574799) (lf 1062947375842558002) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6198790635083801870468) (lf 116561118781524) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 133603213598867) (lf 954875283403079756) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704738771141) (lf 129749620326412) (lf 134704738771141) (lf 134704738771141)) (lf 17114783987)) (node (node (lf 114359947894926) (lf 1008911879311720464) (lf 114359947894926) (lf 114359947894926)) (node (lf 140200686117051) (lf 116009482878988) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321749) (lf 765702107344224292) (lf 6510321749) (lf 6510321749)) (lf 3178761)) (node (node (lf 86441664369572064459407374) (lf 109964048924744) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 44535120437257) (lf 738665108095467528) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 936838887815741476) (lf 7047274535) (lf 7047274535)) (lf 3359063))) (node (node (node (lf 872488965) (lf 774708756708950046) (lf 872488965) (lf 872488965)) (node (lf 33538393350187) (lf 1080977171541786702) (lf 33538393350187) (lf 33538393350187)) (node (lf 62127843434513) (lf 93469226123276) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718415) (lf 1062963868517138492) (lf 17114718415) (lf 17114718415))) (node (node (lf 42332338626571) (lf 711652313672171536) (lf 42332338626571) (lf 42332338626571)) (node (lf 499733) (lf 9371864826031473524794) (lf 499733) (lf 499733)) (node (lf 1777875) (lf 87970460073998) (lf 1777875) (lf 1777875)) (lf 2056379)) (node (node (lf 117108257235077) (lf 8855391997673941401616) (lf 117108257235077) (lf 117108257235077)) (node (lf 17114325151) (lf 14966587452) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457315920) (lf 10737909808) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522847)) (node (node (lf 12953329817) (lf 954876380901441614) (lf 12953329817) (lf 12953329817)) (node (lf 128107668971721) (lf 738678308946083848) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404841) (lf 1044926379994873894) (lf 132506789404841) (lf 132506789404841)) (lf 3228009))) (node (node (node (lf 2617319431) (lf 100067102187564) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723173) (lf 1008911881190768684) (lf 59927477723173) (lf 59927477723173)) (node (lf 132505178595529) (lf 936838887815544844) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312604388730732592) (lf 1153051259730493502) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 113809185431691) (lf 864777999537651728) (lf 113809185431691) (lf 113809185431691)) (node (lf 1107989974220062870) (lf 1080977173152399438) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510288981) (lf 1153025967741452302) (lf 6510288981) (lf 6510288981)) (lf 14093884496544902529118)) (node (node (lf 88520954912905) (lf 94569275523116) (lf 88520954912905) (lf 88520954912905)) (node (lf 55531042086981) (lf 122606955397162) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876131) (lf 129753110380604) (lf 1876131) (lf 1876131)) (lf 3326251)) (node (node (lf 1400995) (lf 864785697058684958) (lf 1400995) (lf 1400995)) (node (lf 8634004080183119200394) (lf 7674584199774221926408) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7181262891) (lf 1098971775351881770) (lf 7181262891) (lf 7181262891)) (lf 3408249))) (node (node (node (lf 84122371432583) (lf 131954483052656) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040583335) (lf 8855392013067104190508) (lf 16040583335) (lf 16040583335)) (node (lf 8265082710607389065360) (lf 4026925068) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1990771)) (node (node (lf 26939175854093) (lf 8264916043329066860560) (lf 26939175854093) (lf 26939175854093)) (node (lf 138001528610987) (lf 8855365009061525962828) (lf 138001528610987) (lf 138001528610987)) (node (lf 680011) (lf 801722100888240148) (lf 680011) (lf 680011)) (lf 17249067249)) (node (node (lf 10671579283) (lf 102266796441658) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172895966150788) (lf 116012436029500) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 8707628904894762926116) (lf 7315693605) (lf 7315693605)) (lf 3293509)) (node (node (lf 11342766215) (lf 1008911880251244574) (lf 11342766215) (lf 11342766215)) (node (lf 1062963875027697860) (lf 855758700152324104) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057873069) (lf 1062957271447273520) (lf 132507057873069) (lf 132507057873069)) (lf 878288798419763216)))) (node (node (node (node (lf 1597573) (lf 13087801496) (lf 1597573) (lf 1597573)) (node (lf 90068884532266470469812234) (lf 139650191917182) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125265038) (lf 936826793187459084) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192090831) (lf 8560226096787239862322) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7379454317793767399558) (lf 131954281570416) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1089973376418857106) (lf 1008922876978135124) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098997070630109380) (lf 936853181466918924) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16577781943)) (node (node (lf 10403094675) (lf 7600959357463881646096) (lf 10403094675) (lf 10403094675)) (node (lf 12953575583) (lf 5570428940) (lf 12953575583) (lf 12953575583)) (node (lf 778319) (lf 936838893184614436) (lf 778319) (lf 778319)) (lf 3326217)) (node (node (lf 8191210140627843104918) (lf 123158188458080) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135164195684672269221896) (lf 855758700151930888) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 140748494700580) (lf 15638257863) (lf 15638257863)) (lf 3490139))) (node (node (node (lf 4630618117) (lf 878304192522305566) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 105565331488812) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 114359947362316) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 1062977062656868412) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 81000834017446539126980612) (lf 837753103238774800) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 958485) (lf 927851487286640712) (lf 958485) (lf 958485)) (node (lf 1777815) (lf 1044923084010487822) (lf 1777815) (lf 1777815)) (lf 16846315707)) (node (node (lf 10268893331) (lf 92369581178910) (lf 10268893331) (lf 10268893331)) (node (lf 17181450430) (lf 950352990869733412) (lf 17181450430) (lf 17181450430)) (node (lf 1153045214564909264) (lf 127554087092272) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3309861)) (node (node (lf 15101075617) (lf 1080980469002928212) (lf 15101075617) (lf 15101075617)) (node (lf 8560226109437932765320) (lf 87970057519112) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108474212521) (lf 93462515286058) (lf 128108474212521) (lf 128108474212521)) (lf 3195245))) (node (node (node (lf 10134560903) (lf 1080971124496269356) (lf 10134560903) (lf 10134560903)) (node (lf 11611226276) (lf 7600959372857044434988) (lf 11611226276) (lf 11611226276)) (node (lf 132505178595473) (lf 1098968476816801804) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419363561) (lf 8781695128555888640080) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671497359) (lf 105564391735312) (lf 10671497359) (lf 10671497359)) (node (lf 34638710399019) (lf 1144030866470584404) (lf 34638710399019) (lf 34638710399019)) (node (lf 794713) (lf 87970862825492) (lf 794713) (lf 794713)) (lf 141304358985975)) (node (node (lf 720660063086346376) (lf 109962438312008) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 117111747322053) (lf 950367284923760682) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 936856485370658884) (lf 1892515) (lf 1892515)) (lf 3309873)) (node (node (lf 95119098552453) (lf 9371720695450234617886) (lf 95119098552453) (lf 95119098552453)) (node (lf 51132727140421) (lf 765686706665242632) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906726059) (lf 140749434142768) (lf 15906726059) (lf 15906726059)) (lf 3187075))) (node (node (node (lf 110511187370119) (lf 918841538850160698) (lf 110511187370119) (lf 110511187370119)) (node (lf 130854635782310) (lf 1008908583326974010) (lf 130854635782310) (lf 130854635782310)) (node (lf 8855446076609772716176) (lf 127550328537100) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16577880243)) (node (node (lf 44533509398543) (lf 105565331259408) (lf 44533509398543) (lf 44533509398543)) (node (lf 1126004372998078634) (lf 8855446073854818779212) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007643) (lf 801722101559345172) (lf 1007643) (lf 1007643)) (lf 17248952545)) (node (node (lf 12550627467) (lf 113261912719438) (lf 12550627467) (lf 12550627467)) (node (lf 6912860231) (lf 134155384815676) (lf 6912860231) (lf 6912860231)) (node (lf 15906709733) (lf 936838887815643172) (lf 15906709733) (lf 15906709733)) (lf 3457353)) (node (node (lf 12282290311) (lf 8855337962174994251806) (lf 12282290311) (lf 12282290311)) (node (lf 129756332400836) (lf 1062924286098374664) (lf 129756332400836) (lf 129756332400836)) (node (lf 16175177957) (lf 1071971067906097200) (lf 16175177957) (lf 16175177957)) (lf 954852740864573456)))) (node (node (node (node (lf 1597575) (lf 116561320018004) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 113262583939150) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412365) (lf 81367081844748) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735759) (lf 1098982770468175932) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2885787659) (lf 1008916280780783688) (lf 2885787659) (lf 2885787659)) (node (lf 417813) (lf 1144037462869262432) (lf 417813) (lf 417813)) (node (lf 729159) (lf 140750642249740) (lf 729159) (lf 729159)) (lf 2056315)) (node (node (lf 5704425491) (lf 7600977371862391160848) (lf 5704425491) (lf 5704425491)) (node (lf 105015911309471) (lf 14160461836) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827023) (lf 936839992696242214) (lf 1827023) (lf 1827023)) (lf 3293453)) (node (node (lf 10805829785) (lf 1008916277895102536) (lf 10805829785) (lf 10805829785)) (node (lf 128106595147973) (lf 720654014831771656) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 8560172045895129923620) (lf 16040911015) (lf 16040911015)) (lf 3440993))) (node (node (node (lf 11074084997) (lf 918841536971112478) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964941) (lf 864793394579718188) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750363153) (lf 134151156957196) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856716849) (lf 1099008059235991612) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1171471) (lf 927825095786348560) (lf 1171471) (lf 1171471)) (node (lf 7852040213) (lf 1144024269400817736) (lf 7852040213) (lf 7852040213)) (node (lf 1827015) (lf 855761998687109134) (lf 1827015) (lf 1827015)) (lf 16846332141)) (node (node (lf 10671546515) (lf 105563720712222) (lf 10671546515) (lf 10671546515)) (node (lf 17181450400) (lf 116009483075620) (lf 17181450400) (lf 17181450400)) (node (lf 843877) (lf 17181179952) (lf 843877) (lf 843877)) (lf 3227943)) (node (node (lf 123708011454609) (lf 1144046256949018736) (lf 123708011454609) (lf 123708011454609)) (node (lf 1663051) (lf 1044923083607834632) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 1098971775351783466) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162479))) (node (node (node (lf 11208351879) (lf 107214867447866) (lf 11208351879) (lf 11208351879)) (node (lf 15839109284) (lf 7600977387255553949740) (lf 15839109284) (lf 15839109284)) (node (lf 132506252353741) (lf 801734195516096524) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 1153052360450097232) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13892706443) (lf 1008898685172187152) (lf 13892706443) (lf 13892706443)) (node (lf 34638576115739) (lf 7600977402648716738632) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564368537) (lf 738671706776043540) (lf 14564368537) (lf 14564368537)) (lf 141304358887615)) (node (node (lf 972865490711134344) (lf 139649252262014) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 117111478853765) (lf 140752455024682) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 140751448309840) (lf 1990851) (lf 1990851)) (lf 3506491)) (node (node (lf 8412490009117514285188) (lf 1008906382693105694) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939109294114947140) (lf 855758700152225800) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 127550328635440) (lf 15772246187) (lf 15772246187)) (lf 3383707))) (node (node (node (lf 110510650499205) (lf 1080971125435793466) (lf 110510650499205) (lf 110510650499205)) (node (lf 62125695672337) (lf 112163072426060) (lf 62125695672337) (lf 62125695672337)) (node (lf 1990867) (lf 17180262412) (lf 1990867) (lf 1990867)) (lf 958579)) (node (node (lf 44533509398537) (lf 1144014370574942224) (lf 44533509398537) (lf 44533509398537)) (node (lf 9224227823600260169882) (lf 9371954909019137376334) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826971) (lf 936830091722719252) (lf 1826971) (lf 1826971)) (lf 1157564758318907584)) (node (node (lf 1310874) (lf 139650191786110) (lf 1310874) (lf 1310874)) (node (lf 13490512007) (lf 17181696060) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 1098968476816900132) (lf 16443613413) (lf 16443613413)) (lf 3408207)) (node (node (lf 92919941079177) (lf 8855392005370522796062) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929465414) (lf 7674701293364533772296) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177901) (lf 1071984262045827120) (lf 16175177901) (lf 16175177901)) (lf 1144021517400522768))))) (node (node (node (node (node (lf 90119) (lf 12215148696) (lf 90119) (lf 90119)) (node (lf 1044928033423917192) (lf 105564660367404) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912858300559) (lf 8781587002582412951560) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906480301) (lf 140753461166128) (lf 15906480301) (lf 15906480301))) (node (node (lf 110511187435657) (lf 112163273834572) (lf 110511187435657) (lf 110511187435657)) (node (lf 1466419) (lf 139650863120510) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 107756703416332) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 134706416615636)) (node (node (lf 87970662170760) (lf 918839886764146704) (lf 87970662170760) (lf 87970662170760)) (node (lf 106115691405495) (lf 950352988990685192) (lf 106115691405495) (lf 106115691405495)) (node (lf 1663131) (lf 1153049057888632852) (lf 1663131) (lf 1663131)) (lf 3293443)) (node (node (lf 10551960982613777399830) (lf 1008908581313708090) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1646665) (lf 639585914816921608) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 1153019372147982372) (lf 15369543845) (lf 15369543845)) (lf 3375445))) (node (node (node (lf 1597587) (lf 139648916717694) (lf 1597587) (lf 1597587)) (node (lf 8633913990596238000266) (lf 1008916278968844360) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535523123217) (lf 1098959680723648524) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203773452495) (lf 1071964470836232252) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11476885643) (lf 1008922877850550356) (lf 11476885643) (lf 11476885643)) (node (lf 3422855189) (lf 1008911882130292794) (lf 3422855189) (lf 3422855189)) (node (lf 581655) (lf 140753058463756) (lf 581655) (lf 581655)) (lf 2089211)) (node (node (lf 14295408787) (lf 8265069165716397735952) (lf 14295408787) (lf 14295408787)) (node (lf 12819292319) (lf 1071979316391034894) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 936842191719497770) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359007)) (node (node (lf 106113677910169) (lf 1008918476918358092) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107668906181) (lf 1152999579059339272) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584161865) (lf 1153055656032239652) (lf 7584161865) (lf 7584161865)) (lf 3309923))) (node (node (node (lf 882795696851320965) (lf 1144021518340046878) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 59927477755949) (lf 918839888643194924) (lf 59927477755949) (lf 59927477755949)) (node (lf 132505178595533) (lf 90163980304396) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510992464) (lf 1153035866567475262) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9961593089371192508422) (lf 756691608480759824) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1107989974220161190) (lf 1144026468424073292) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023575) (lf 1062927584633257998) (lf 2023575) (lf 2023575)) (lf 16779215084)) (node (node (lf 6715326495144419672198) (lf 1008893188150919198) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1663171) (lf 116009617293350) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 107762877497404) (lf 1925349) (lf 1925349)) (lf 3244331)) (node (node (lf 417827) (lf 1008898686111711262) (lf 417827) (lf 417827)) (node (lf 15772278987) (lf 738665108900970504) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 936842186350624810) (lf 7315742763) (lf 7315742763)) (lf 3506545))) (node (node (node (lf 1122313) (lf 123157517459552) (lf 1122313) (lf 1122313)) (node (lf 16040583339) (lf 8265069181109560524844) (lf 16040583339) (lf 16040583339)) (node (lf 132505178546321) (lf 1098971775351734284) (lf 132505178546321) (lf 132505178546321)) (lf 1153054011731837136)) (node (node (lf 7600770206283894702214) (lf 7527046280379342618640) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 94905178124557991190806554) (lf 8855365006862502707272) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 761931) (lf 6567806583544469602324) (lf 761931) (lf 761931)) (lf 9445881521099197104318)) (node (node (lf 1269907) (lf 1008900884732313644) (lf 1269907) (lf 1269907)) (node (lf 7822338331541218279556) (lf 134155384815664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 765702099828031524) (lf 7047258149) (lf 7047258149)) (lf 3178821)) (node (node (lf 1324114368157466630) (lf 918839887703670814) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130306155323595) (lf 140746615554056) (lf 130306155323595) (lf 130306155323595)) (node (lf 13429720636300764741676) (lf 140750239547440) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 13087801379)))) (node (node (node (node (lf 1138821) (lf 12886147107) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1144008874627416108) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 78068546912268) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503521126143666995278) (lf 1098976173398392882) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7379382255801213173892) (lf 116561320345684) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 837769598262853778) (lf 1008918478931624012) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311307415701) (lf 130849266171916) (lf 119311307415701) (lf 119311307415701)) (lf 16577880247)) (node (node (lf 114359947894920) (lf 1080969473349779472) (lf 114359947894920) (lf 114359947894920)) (node (lf 12953575607) (lf 122606552645644) (lf 12953575607) (lf 12953575607)) (node (lf 6510321741) (lf 90170691289124) (lf 6510321741) (lf 6510321741)) (lf 3211529)) (node (node (lf 88521357615247) (lf 112163072180300) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729259970569) (lf 765686706262343688) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 1044925280483246116) (lf 7449927719) (lf 7449927719)) (lf 3424599))) (node (node (node (lf 2483101701) (lf 878296495940796446) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 1144027566325088334) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 10737811468) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017742) (lf 1071971067906097212) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 42334217707533) (lf 92369178460176) (lf 42334217707533) (lf 42334217707533)) (node (lf 958525) (lf 8855392020763685584954) (lf 958525) (lf 958525)) (node (lf 1827033) (lf 801728704132038670) (lf 1827033) (lf 1827033)) (lf 17114816755)) (node (node (lf 14295408773) (lf 9371900831738748370960) (lf 14295408773) (lf 14295408773)) (node (lf 9371810785588751548574) (lf 116012436684880) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 141302345441489) (lf 104464342564912) (lf 141302345441489) (lf 141302345441489)) (lf 3178789)) (node (node (lf 15100813465) (lf 1080977170468044878) (lf 15100813465) (lf 15100813465)) (node (lf 128107132035209) (lf 747685508200841224) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608430249) (lf 1062940778772791334) (lf 128108608430249) (lf 128108608430249)) (lf 3309929))) (node (node (node (lf 2617368583) (lf 105564660326444) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 1080969475228827692) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858284177) (lf 1044925280483049484) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192107241) (lf 1153052359242137662) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87420906365063) (lf 7822131135164449013776) (lf 87420906365063) (lf 87420906365063)) (node (lf 9076653868811560468630) (lf 1144027567935701070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 9002947934765865107470) (lf 5973385289) (lf 5973385289)) (lf 14093884496544902398014)) (node (node (lf 119307817394325) (lf 12215189656) (lf 119307817394325) (lf 119307817394325)) (node (lf 97926681079912863791333380) (lf 950357389318963242) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 134151156957244) (lf 1925351) (lf 1925351)) (lf 3178801)) (node (node (lf 1466531) (lf 7379472335485979164702) (lf 1466531) (lf 1466531)) (node (lf 1679437) (lf 8560027915313891016712) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 140748897353770) (lf 16040960235) (lf 16040960235)) (lf 3424633))) (node (node (node (lf 92918464454791) (lf 105565599850554) (lf 92918464454791) (lf 92918464454791)) (node (lf 16040386703) (lf 9371900847131911159852) (lf 16040386703) (lf 16040386703)) (node (lf 8855378520966094717072) (lf 104457765781516) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16577896691)) (node (node (lf 44531361898509) (lf 8855211853688846254096) (lf 44531361898509) (lf 44531361898509)) (node (lf 102816351084699) (lf 8265096220299510841420) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007699) (lf 81367887380500) (lf 1007699) (lf 1007699)) (lf 17249067233)) (node (node (lf 10671579275) (lf 12886392984) (lf 10671579275) (lf 10671579275)) (node (lf 1630279) (lf 129756532932668) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 90163980402724) (lf 7852564549) (lf 7852564549)) (lf 3342661)) (node (node (lf 15503532199) (lf 1080969474289303582) (lf 15503532199) (lf 15503532199)) (node (lf 114362968260804) (lf 882780298319200264) (lf 114362968260804) (lf 114362968260804)) (node (lf 15906726093) (lf 140750642249776) (lf 15906726093) (lf 15906726093)) (lf 878304191582781456)))) (node (node (node (node (lf 1138823) (lf 109964250251336) (lf 1138823) (lf 1138823)) (node (lf 10994736881380117200906) (lf 105565599891514) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092016033906830) (lf 140747017928716) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 9002947954557074407474) (lf 16175194347) (lf 16175194347))) (node (node (lf 7379454317793767399556) (lf 131954483134576) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8929061901273685835922) (lf 1080980471016194132) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 972894631594852500) (lf 140750239547404) (lf 972894631594852500) (lf 972894631594852500)) (lf 1144050111280365750)) (node (node (lf 12013707411) (lf 7822320286348798918672) (lf 12013707411) (lf 12013707411)) (node (lf 17114341567) (lf 14160363532) (lf 17114341567) (lf 17114341567)) (node (lf 1040479) (lf 1098968479770247204) (lf 1040479) (lf 1040479)) (lf 3178765)) (node (node (lf 8191210140627843104910) (lf 131954281480304) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485877768) (lf 936823494652559368) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 9002866882067200196644) (lf 15638257831) (lf 15638257831)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 105564056305694) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964965) (lf 954863188104085548) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395921) (lf 127554087092236) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946225) (lf 1071984262045827132) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9887797121270329483274) (lf 105563317993488) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 4093943829) (lf 954873085050912840) (lf 4093943829) (lf 4093943829)) (node (lf 1728711) (lf 1098966279539032078) (lf 1728711) (lf 1728711)) (lf 16846250171)) (node (node (lf 10671562903) (lf 774706007527227422) (lf 10671562903) (lf 10671562903)) (node (lf 140750441922720) (lf 116009482977316) (lf 140750441922720) (lf 140750441922720)) (node (lf 1013431976446263456) (lf 129753110380592) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3326245)) (node (node (lf 106113677861009) (lf 1144030863786229844) (lf 106113677861009) (lf 106113677861009)) (node (lf 8560262138234951729288) (lf 855771899257929736) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 882798990016774186) (lf 132506789159081) (lf 132506789159081)) (lf 3244397))) (node (node (node (lf 11208302727) (lf 1144008874291871788) (lf 11208302727) (lf 11208302727)) (node (lf 129753983303844) (lf 7822320301741961707564) (lf 129753983303844) (lf 129753983303844)) (node (lf 123709085556937) (lf 140748494503948) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 9003056057440805912656) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13892722831) (lf 918826692624613392) (lf 13892722831) (lf 13892722831)) (node (lf 34638710399003) (lf 1080987068757049440) (lf 34638710399003) (lf 34638710399003)) (node (lf 729161) (lf 1098966279941685268) (lf 729161) (lf 729161)) (lf 141304358985967)) (node (node (lf 7969714099905612644488) (lf 116559508078676) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 125907840344261) (lf 1044951123436044330) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 140750643003460) (lf 1990891) (lf 1990891)) (lf 3326257)) (node (node (lf 125905692598437) (lf 837769596852715550) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535388872717) (lf 765686707470549000) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846282987) (lf 104457765879856) (lf 16846282987) (lf 16846282987)) (lf 3219847))) (node (node (node (lf 110512261111943) (lf 927848738104918074) (lf 110512261111943) (lf 110512261111943)) (node (lf 130853293572238) (lf 1080966177365033018) (lf 130853293572238) (lf 130853293572238)) (node (lf 696403) (lf 129749620228108) (lf 696403) (lf 696403)) (lf 16846315699)) (node (node (lf 26939175837705) (lf 918834389206007824) (lf 26939175837705) (lf 26939175837705)) (node (lf 1126004372998078618) (lf 9371954907919625748556) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 104576584825608356753915930) (lf 7010564470111323176980) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17248952513)) (node (node (lf 10805797013) (lf 116560447602772) (lf 10805797013) (lf 10805797013)) (node (lf 5302181895) (lf 17180549180) (lf 5302181895) (lf 5302181895)) (node (lf 16443580645) (lf 1044925280483147812) (lf 16443580645) (lf 16443580645)) (lf 3391821)) (node (node (lf 15503646887) (lf 7822338308443889827870) (lf 15503646887) (lf 15503646887)) (node (lf 1695823) (lf 1071931485487333384) (lf 1695823) (lf 1695823)) (node (lf 132507057823949) (lf 1098992666072973360) (lf 132507057823949) (lf 132507057823949)) (lf 954870333050617872)))) (node (node (node (node (lf 1204363) (lf 123156242301024) (lf 1204363) (lf 1204363)) (node (lf 102815948431499) (lf 116561118822484) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843434573) (lf 801722100888010764) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114734831) (lf 140750239547452) (lf 17114734831) (lf 17114734831))) (node (node (lf 2885804043) (lf 1008918479804039244) (lf 2885804043) (lf 2885804043)) (node (lf 958515) (lf 1144046258962284656) (lf 958515) (lf 958515)) (node (lf 974937) (lf 1044949469739221004) (lf 974937) (lf 974937)) (lf 8523833459)) (node (node (lf 5704425477) (lf 7822338300747308433424) (lf 5704425477) (lf 5704425477)) (node (lf 140200551866551) (lf 14965768204) (lf 140200551866551) (lf 140200551866551)) (node (lf 2089183) (lf 93469226172458) (lf 2089183) (lf 2089183)) (lf 3326221)) (node (node (lf 10805829777) (lf 1080973871933161544) (lf 10805829777) (lf 10805829777)) (node (lf 110514274869385) (lf 639585917098639368) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 8560226089090658467876) (lf 16577781927) (lf 16577781927)) (lf 3473761))) (node (node (node (lf 13221568645) (lf 927848736225869854) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350181) (lf 7379535393577343860780) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843385361) (lf 17181179916) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695761) (lf 140753326932028) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 43431850270731) (lf 954846693550620688) (lf 43431850270731) (lf 43431850270731)) (node (lf 105015642841255) (lf 927853686309896268) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023647) (lf 936826793187737614) (lf 2023647) (lf 2023647)) (lf 17248985325)) (node (node (lf 12282159251) (lf 900806797093830686) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 122606552842276) (lf 1597507) (lf 1597507)) (node (lf 876645) (lf 97867272781874) (lf 876645) (lf 876645)) (lf 3309863)) (node (node (lf 8265006124671624741008) (lf 774711505488019486) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5302231115) (lf 1062937482117349384) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 140748897255466) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3285391))) (node (node (node (lf 13355835527) (lf 12886392995) (lf 13355835527) (lf 13355835527)) (node (lf 12819194023) (lf 8265060173910305767468) (lf 12819194023) (lf 12819194023)) (node (lf 123709085556881) (lf 93462515236876) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419347153) (lf 8781713156148537688168) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10671480967) (lf 1080956279210246160) (lf 10671480967) (lf 10671480967)) (node (lf 34638576050203) (lf 7822338331533634011208) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272265) (lf 7010501419716539875348) (lf 15101272265) (lf 15101272265)) (lf 140204578824383)) (node (node (lf 972865490711117960) (lf 100067102097452) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 125907571875973) (lf 14160461872) (lf 125907571875973) (lf 125907571875973)) (node (lf 8929278100447367282850) (lf 1062977066146562152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244351)) (node (node (lf 1026913085091496068) (lf 1080963976731164702) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100344237589254090412032012) (lf 882780298319101960) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 129749620326448) (lf 1941613) (lf 1941613)) (lf 3408255))) (node (node (node (lf 92919001325701) (lf 1144021520219095098) (lf 92919001325701) (lf 92919001325701)) (node (lf 167129056116752) (lf 113262584053838) (lf 167129056116752) (lf 167129056116752)) (node (lf 1728659) (lf 97860561813516) (lf 1728659) (lf 1728659)) (lf 7852564565)) (node (node (lf 88520417992841) (lf 864793392700669968) (lf 88520417992841) (lf 88520417992841)) (node (lf 4094124077) (lf 8855446078252865290324) (lf 4094124077) (lf 4094124077)) (node (lf 1728715) (lf 1062930883168141332) (lf 1728715) (lf 1728715)) (lf 3162371)) (node (node (lf 1261716) (lf 105565599760442) (lf 1261716) (lf 1261716)) (node (lf 15503843527) (lf 950373883335802942) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 140748494602276) (lf 15906676933) (lf 15906676933)) (lf 3440975)) (node (node (lf 128104447402149) (lf 8855446048566051340318) (lf 128104447402149) (lf 128104447402149)) (node (lf 100948774286038799349235726) (lf 1153025967338799112) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057627309) (lf 140753058463792) (lf 132507057627309) (lf 132507057627309)) (lf 107212988153886))))) (node (node (node (node (node (lf 548871) (lf 13087719576) (lf 548871) (lf 548871)) (node (lf 1044928033423917192) (lf 918828893258481708) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912858267791) (lf 9002947931467330224136) (lf 114912858267791) (lf 114912858267791)) (node (lf 8855504637150434525356) (lf 855781789896507442) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 110512261177481) (lf 113262583898190) (lf 110512261177481) (lf 110512261177481)) (node (lf 102816619585683) (lf 1080973873946427464) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726248130400632852) (lf 114354578489356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2023543)) (node (node (lf 936836693155233928) (lf 927847086018904080) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12953575611) (lf 116007604027400) (lf 12953575611) (lf 12953575611)) (node (lf 2056347) (lf 1153051256911921172) (lf 2056347) (lf 2056347)) (lf 3350935)) (node (node (lf 10551960982613777399822) (lf 1080966175351767098) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729259987013) (lf 666607512983797768) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 855774093315112996) (lf 1892455) (lf 1892455)) (lf 3391829))) (node (node (node (lf 7158066364012550996100) (lf 139651064201342) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 1080973873006903368) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 90170691190796) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718439) (lf 140750642249788) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624500363) (lf 1080987068958376032) (lf 13624500363) (lf 13624500363)) (node (lf 7852154917) (lf 1080969476168351802) (lf 7852154917) (lf 7852154917)) (node (lf 974871) (lf 1099008059235991564) (lf 974871) (lf 974871)) (lf 2056435)) (node (node (lf 10268876933) (lf 8855364976076177129488) (lf 10268876933) (lf 10268876933)) (node (lf 17114325175) (lf 122606956314666) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348696) (lf 1062942981286101034) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473695)) (node (node (lf 123705863954585) (lf 1080976070956417100) (lf 123705863954585) (lf 123705863954585)) (node (lf 119310502109321) (lf 666607515668217864) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282160193960349040712) (lf 91263492030502) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3178857))) (node (node (node (lf 1105927) (lf 12886278307) (lf 1105927) (lf 1105927)) (node (lf 59926672416781) (lf 927847087897952300) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912858316945) (lf 855774093314916364) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488510795824) (lf 1153049060707205182) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 87420906365067) (lf 6346391609265000529936) (lf 87420906365067) (lf 87420906365067)) (node (lf 1107989974220161174) (lf 954876383585796174) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002143725928598) (lf 140747018305550) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17181868268)) (node (node (lf 88520954929301) (lf 1080950782188978206) (lf 88520954929301) (lf 88520954929301)) (node (lf 1613893) (lf 140752454991910) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 114359947362364) (lf 1990885) (lf 1990885)) (lf 3260715)) (node (node (lf 1351843) (lf 1080956280149770270) (lf 1351843) (lf 1351843)) (node (lf 13893197963) (lf 738665109706276872) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 1044928579018129450) (lf 7449960491) (lf 7449960491)) (lf 3252619))) (node (node (node (lf 1188959098322862084) (lf 123158390030432) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16040419471) (lf 8855364991469339918380) (lf 16040419471) (lf 16040419471)) (node (lf 132506252353681) (lf 140748897206284) (lf 132506252353681) (lf 132506252353681)) (lf 1153054011731804368)) (node (node (lf 1187857) (lf 7600833256674315042832) (lf 1187857) (lf 1187857)) (node (lf 105015911276715) (lf 8855446071655795523656) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007709) (lf 765693304540315668) (lf 1007709) (lf 1007709)) (lf 9445881518900173848766)) (node (node (lf 1269899) (lf 1080958478770372652) (lf 1269899) (lf 1269899)) (node (lf 8412634141899923931268) (lf 122607492366386) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 6567806592340562624548) (lf 7852630117) (lf 7852630117)) (lf 3195205)) (node (node (lf 1324114368157466630) (lf 927847086958428190) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130305886871749) (lf 801715504489578504) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429734148748914294828) (lf 936856480001851440) (lf 13429734148748914294828) (lf 13429734148748914294828)) (lf 89620399390736)))) (node (node (node (node (lf 1204357) (lf 12886237336) (lf 1204357) (lf 1204357)) (node (lf 10994520700901422022666) (lf 102266796572730) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8191291231262545068174) (lf 78069352218636) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584176538450182222) (lf 140749434224690) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 7379454313395251101828) (lf 123158188548192) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1089973376620322978) (lf 1080976072969683020) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704738771093) (lf 134148203708428) (lf 134704738771093) (lf 134704738771093)) (lf 17114783975)) (node (node (lf 1543675923) (lf 1144019868133081104) (lf 1543675923) (lf 1543675923)) (node (lf 106115691372703) (lf 116009885581324) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 801730904363253796) (lf 6241820749) (lf 6241820749)) (lf 3227913)) (node (node (lf 88521357582479) (lf 113262583808078) (lf 88521357582479) (lf 88521357582479)) (node (lf 57729796874249) (lf 74770012012552) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 1062939679261163556) (lf 16040927463) (lf 16040927463)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 100066498166814) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416811) (lf 1080987067146436704) (lf 59926672416811) (lf 59926672416811)) (node (lf 62127843418185) (lf 10737909772) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 1098992666072973372) (lf 1974385) (lf 1974385))) (node (node (lf 9887652990688889487364) (lf 774702708455473168) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 303125) (lf 8855446063959214129210) (lf 303125) (lf 303125)) (node (lf 1777863) (lf 855771899660582926) (lf 1777863) (lf 1777863)) (lf 17114816747)) (node (node (lf 954846693886673028) (lf 8855446040869469945872) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 141300197744801) (lf 122609506451536) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345441441) (lf 107762877497392) (lf 141302345441441) (lf 141302345441441)) (lf 3195173)) (node (node (lf 12953329809) (lf 1144027565251346510) (lf 12953329809) (lf 12953329809)) (node (lf 8560262142083443769540) (lf 765699906710355976) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388489) (lf 140748628918310) (lf 132506789388489) (lf 132506789388489)) (lf 3342697))) (node (node (node (lf 2617434119) (lf 107215270019116) (lf 2617434119) (lf 2617434119)) (node (lf 59927477723149) (lf 1144019870012129324) (lf 59927477723149) (lf 59927477723149)) (node (lf 132506252353743) (lf 1062939679260966924) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363565) (lf 1153035866970128452) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9731956871) (lf 8264852992934283558928) (lf 9731956871) (lf 9731956871)) (node (lf 1531963) (lf 1008922877649223764) (lf 1531963) (lf 1531963)) (node (lf 729173) (lf 738678309751390228) (lf 729173) (lf 729173)) (lf 14093884496544365527102)) (node (node (lf 119307280490633) (lf 102265856917562) (lf 119307280490633) (lf 119307280490633)) (node (lf 97926681115941660810297348) (lf 116009885728810) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 17181179964) (lf 1990887) (lf 1990887)) (lf 3211569)) (node (node (lf 1351717) (lf 7822194193255813709854) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 747672308961034248) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846266603) (lf 97860561813552) (lf 16846266603) (lf 16846266603)) (lf 3449251))) (node (node (node (lf 110510650499207) (lf 107215270133818) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040583311) (lf 105565600006202) (lf 16040583311) (lf 16040583311)) (node (lf 8855446076609906966672) (lf 107756703318028) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16443662515)) (node (node (lf 26939175854089) (lf 9371720687753653223440) (lf 26939175854089) (lf 26939175854089)) (node (lf 138001260109995) (lf 8855392030659290234956) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007691) (lf 1062930883168043028) (lf 1007691) (lf 1007691)) (lf 17249067201)) (node (node (lf 12550660251) (lf 109963377836104) (lf 12550660251) (lf 12550660251)) (node (lf 5302198343) (lf 129757338239036) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 855774093315014692) (lf 7852564517) (lf 7852564517)) (lf 3408201)) (node (node (lf 100616656707719) (lf 1144019869072605214) (lf 100616656707719) (lf 100616656707719)) (node (lf 129756332400842) (lf 936823494652952584) (lf 129756332400842) (lf 129756332400842)) (node (lf 15906726061) (lf 1044949469739221040) (lf 15906726061) (lf 15906726061)) (lf 105564056190992)))) (node (node (node (node (lf 1204359) (lf 112163273506892) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 109964049055816) (lf 12550774955) (lf 12550774955)) (node (lf 1712209) (lf 738671705165299724) (lf 1712209) (lf 1712209)) (node (lf 140203907735783) (lf 1153055656971763762) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1138699) (lf 139650862964862) (lf 1138699) (lf 1138699)) (node (lf 499763) (lf 1144030865799495764) (lf 499763) (lf 499763)) (node (lf 1098997070630109332) (lf 936856480001851404) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 958569)) (node (node (lf 7748434236364146507923) (lf 8265042144118633463824) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117023) (lf 6375735308) (lf 140200686117023) (lf 140200686117023)) (node (lf 778271) (lf 140748495519780) (lf 778271) (lf 778271)) (lf 3195149)) (node (node (lf 8191210140627843072142) (lf 139650862874750) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485861384) (lf 1062924286097981448) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577847527) (lf 1153025969217847332) (lf 16577847527) (lf 16577847527)) (lf 3375457))) (node (node (node (lf 4630814725) (lf 107215269904414) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898317) (lf 1008906383632629804) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843418129) (lf 129753110380556) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856913489) (lf 140753058463804) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9887797121270128132100) (lf 900803498022076432) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7852236837) (lf 1008916280579457096) (lf 7852236837) (lf 7852236837)) (node (lf 2023635) (lf 140748226936846) (lf 2023635) (lf 2023635)) (lf 17249034485)) (node (node (lf 10268893319) (lf 100066162573342) (lf 10268893319) (lf 10268893319)) (node (lf 140750441922720) (lf 122606552743972) (lf 140750441922720) (lf 140750441922720)) (node (lf 1153045214564909216) (lf 130852622024752) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3162407)) (node (node (lf 123705863905425) (lf 1080987066072694880) (lf 123705863905425) (lf 123705863905425)) (node (lf 8560262142083443769480) (lf 882793497022201864) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080992019110461640) (lf 1044928579018031146) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3309933))) (node (node (node (lf 13355786375) (lf 1144021519279570988) (lf 13355786375) (lf 13355786375)) (node (lf 15839109290) (lf 8265042159511796252716) (lf 15839109290) (lf 15839109290)) (node (lf 132505178579145) (lf 91263491948556) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363537) (lf 1153049061915164752) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671480971) (lf 927833891879370768) (lf 10671480971) (lf 10671480971)) (node (lf 33539064487979) (lf 1144037463540351072) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272277) (lf 738671705970737172) (lf 15101272277) (lf 15101272277)) (lf 141304358953199)) (node (node (lf 972865490711134356) (lf 123156577845344) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 112713432342661) (lf 1062965521945559082) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 1044949473497514064) (lf 1925315) (lf 1925315)) (lf 3359035)) (node (node (lf 774711505958748292) (lf 105565331374110) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 59928820162573) (lf 7674611221371986198536) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 107756703416368) (lf 16040943819) (lf 16040943819)) (lf 3416479))) (node (node (node (lf 84122371432581) (lf 954870335869190202) (lf 84122371432581) (lf 84122371432581)) (node (lf 130854635782286) (lf 1144016572148334650) (lf 130854635782286) (lf 130854635782286)) (node (lf 1745107) (lf 130849266073612) (lf 1745107) (lf 1745107)) (lf 9224480056519836713138)) (node (node (lf 44531361882121) (lf 954863186225037328) (lf 44531361882121) (lf 44531361882121)) (node (lf 1126004372998013082) (lf 8265096221399022469198) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827019) (lf 1153019371074240532) (lf 1827019) (lf 1827019)) (lf 17248821441)) (node (node (lf 10738679956) (lf 123157517369440) (lf 10738679956) (lf 10738679956)) (node (lf 13893181639) (lf 17181597756) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 1062939679261065252) (lf 15638241477) (lf 15638241477)) (lf 3457357)) (node (node (lf 127005875298439) (lf 8855355976573503766558) (lf 127005875298439) (lf 127005875298439)) (node (lf 61028331806735) (lf 1098953083654209544) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823917) (lf 140751447654448) (lf 132507057823917) (lf 132507057823917)) (lf 1008913528579162128)))) (node (node (node (node (lf 1335435) (lf 123158389784672) (lf 1335435) (lf 1335435)) (node (lf 129205167038635) (lf 123158188589152) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523155985) (lf 81367887151116) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194319) (lf 936856480001851452) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403045515) (lf 954876383787122766) (lf 10403045515) (lf 10403045515)) (node (lf 4094058533) (lf 900825491073204282) (lf 4094058533) (lf 4094058533)) (node (lf 729111) (lf 1062963868517138444) (lf 729111) (lf 729111)) (lf 8523833451)) (node (node (lf 1243039678052057092) (lf 8265060158517142978576) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12819325087) (lf 129756532932620) (lf 12819325087) (lf 12819325087)) (node (lf 1826975) (lf 801734202898137130) (lf 1826975) (lf 1826975)) (lf 3162383)) (node (node (lf 12953329823) (lf 1144024266716463176) (lf 12953329823) (lf 12953329823)) (node (lf 119311039013061) (lf 639585917903945736) (lf 119311039013061) (lf 119311039013061)) (node (lf 15503777959) (lf 1153049058962374692) (lf 15503777959) (lf 15503777959)) (lf 3490145))) (node (node (node (lf 11074183301) (lf 954870333990141982) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 7822257251347178405932) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192721) (lf 765702099425329164) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695729) (lf 140753461166140) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 43431850270727) (lf 1008889889079164944) (lf 43431850270727) (lf 43431850270727)) (node (lf 100617327796375) (lf 954875284074168396) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826967) (lf 140747018207246) (lf 1826967) (lf 1826967)) (lf 140754267570412)) (node (node (lf 10671546503) (lf 918821195603345438) (lf 10671546503) (lf 10671546503)) (node (lf 565315) (lf 1062972118612672548) (lf 565315) (lf 565315)) (node (lf 876647) (lf 855781796473192498) (lf 876647) (lf 876647)) (lf 3326247)) (node (node (lf 303139) (lf 105564391850014) (lf 303139) (lf 303139)) (node (lf 13893214411) (lf 1071944681372106760) (lf 13893214411) (lf 13893214411)) (node (lf 1080992019110232232) (lf 801734196187250730) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3342703))) (node (node (node (lf 11208417415) (lf 13087801526) (lf 11208417415) (lf 11208417415)) (node (lf 11476983951) (lf 8855355984270085161004) (lf 11476983951) (lf 11476983951)) (node (lf 132505178579089) (lf 882798990016725004) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419314385) (lf 1153051262549065832) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 113810124955783) (lf 819749699845455888) (lf 113810124955783) (lf 113810124955783)) (node (lf 94905178124558541550665754) (lf 8265060189303468556360) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272217) (lf 9002749779680795328532) (lf 15101272217) (lf 15101272217)) (lf 140204310388927)) (node (node (lf 1269787) (lf 837764098891923500) (lf 1269787) (lf 1269787)) (node (lf 125908377247941) (lf 14965768240) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 1071984265401319528) (lf 7315726437) (lf 7315726437)) (lf 3277119)) (node (node (lf 1026915284114751620) (lf 1144014371514466334) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947084) (lf 936823494652854280) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 130849266171952) (lf 62129722466349) (lf 62129722466349)) (lf 3441023))) (node (node (node (lf 110511187370117) (lf 109964049014856) (lf 110511187370117) (lf 110511187370117)) (node (lf 167133284016172) (lf 116561118937172) (lf 167133284016172) (lf 167133284016172)) (node (lf 1744981) (lf 1098976173398310924) (lf 1744981) (lf 1744981)) (lf 958549)) (node (node (lf 114908697059465) (lf 7822257235954015617040) (lf 114908697059465) (lf 114908697059465)) (node (lf 1564735) (lf 9371954912317672259668) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 1098959680723976212) (lf 2056403) (lf 2056403)) (lf 3187075)) (node (node (lf 1310868) (lf 900822190256619578) (lf 1310868) (lf 1310868)) (node (lf 13893165191) (lf 1004417078864248894) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 801730897652367396) (lf 15906676901) (lf 15906676901)) (lf 3457359)) (node (node (lf 128104447385737) (lf 9372026940224896368670) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929465358) (lf 7674728314962298044424) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676941) (lf 1071986461069115440) (lf 15906676941) (lf 15906676941)) (lf 13087604888))))))
set_option maxRecDepth 524288 in
private def p29025 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5040c941918a4e1e5c3ed87250fb23c420b6c06b00ee3a62066c13f0199031e0b680c703211e1e78987869e5b04cc09b80269e571e5c794c7db0fb13c9e2fc86c29e4b04640bc4f2382de147c73a82f5027605041484f21825205e278fc2230ab93c760938121004d3c6e28c85369e330ddc1db476f9d2a121a1cbc3970f0e1f5c3b74f1788ea132c2438f159d2a39c2789c7d70fb93c460c284a70d993c162c786e08e531e8439447d18f3e1e843e84ec18a323b020e8c03703a13c0e26c84949d9b0d4c24a4ecb80d21cde39b87d30e15167e2cf859d098d3b2635886910dc51ef62b986068ebf029428447478ebe1ef43a34ec7800e2f2c1548bee842707341094e9d80b2131a73ec33f07b20d42735c1cd0cde0a42734c1cd0cea0a423b5c7950ed530261bc83b6980f16442ae45e18c6217823d1c6310f4530161bd80269807124434245e18b8617825ffc09901d602ba5f4c4d9098d2f5e32685ba97a3010474e47ab8f8e1eaa0b8c17302e2009a38bc7d50e2d1bf637e800884fb1cdc3e9874d04f91ed63e387b485073c2c141456d867e15b42408350940f071c73447b98a060fba3d1c5c30b121e8a0eec1c703b91e8e2f085410f621f4c3d141dd8af207723a1c57f0e83071c0ee470780ba131a1b5c34106d5018603084c68e071c5c3ea874e8e03160c0ecc1c703b11bfe0e38eca8427045476b400797de001c38041df8bce00a638387b8800f001c08a82ab1751001e0148007059e071c76b82ad180d07163e987368053071c0e181c517ae2fa40148bef05560ab45d48c07022a3022014c1c517d2070c5eb81c703be3b245d4400797be071c0038029044e1d0c0ec4029800e071c014857f03ba00fc5f78f05175100a60038ba317fe071c6018703180e30145038bd117ae1bfc0ee8029172a026c1ec82128dff001c3818c07140e2f445eb8c030ace2f7c2bc8c010c7e39f43d886ff0e823c0a5d1c1c7008616140ee4a0798062f7c0e38ed503b22ffc2bc8c01172a0fcc31f83d914be2e8c503826d0cc530163818c0718062f7c2e185c5180a2f5c5e88ed517fe2e541f9826707b22e8a5e8c1c717de0a8c15c8be9175200fc08a81dd0a8e085c14947039806071c2c181d903ba003c0148043007e2e545ff8ba917a21c0c2e28bd717de0a845f48c09842e3b5a5e8cc0317be18bc31f8e6b1802163c2dc4703980615a41ec833f0b06178c3da87030ed20d4423f8bef05423adc5f44007800e1c063808be88ecb1cdc37f87b10bc11cee381873a8e872e542bf824718051c0614b8bee800f3b345d481c7007e3b1c0038bef055a30220f1c5cf0ba21422003cf1117ae3c0c3a187010e721d0437f87650e9a3b345d48bef180607541138bdf055a301c13f862f0c7e39ac600858f03fa2f4473d8eb703c2078c1c2847f09220004003853b069e2ffa781cf0317bd3c467668ba9022a071c12882171dae0a4c787c6750d893c3613f8f0b8e6e1f4c3a641f78aba009c0fb855d004e1a4c767c1430595077e76781c703be00340078f0b052615541124f0b82320bb40be4f098e9a0a02783c1c70b0619bc0ef800f05213c1615c8c09980e1af46044f03972a026c116820e9e031ce477fc7d50e853bf60b482f49df7071c0ef4ef99dda1c5277bc341008616141b34ef58db61bea779c341008616141b44ef18382078a777c1c70af20762776c7d30e813bae25982ca9dd30d041b580271dcf0f0c1f74ee5802e0dec09784e1076d3b8e74c817c9dc3179476fc0b71dbb1edc38dc7950e353b1626c84968427084c3a086ff1d893b6e38c8ed98f8e1da276bc66f0525075e0e381d69dab071c021858503b53b4e3da87318f8e1cc2768c5db014e0892767c583180e0ae45f74ecd85562fba765c5830cde0a4c00781de9d9300fc763c1df0b06301c1568bee940f168c1048a069d8b1c5405b4ec38bc61d043e987b097472e545d1810901d62392760c4d70a693afe3ed87249d7b163c73d4eb98b1e16da75bc66f0d09244e4898eb91d6e10bc20c892692273af475b8919083a244a75ecebd15c2107c5724ebd886e10ac56d4ebb839a05940b482929d7310f4218842515d53ade48d8921084624420f2c04b0b16079275ac67f11793ace10482010af216da758c1671d5f029c2844ead813e028c28447738f861dca2e0c51909ba118c29a40cd819a3aa22dfc5c10a8616fa755c51908ee135c2634ea982c60642744c51b1d113a9e1d2839b098d3a9613a8271064e3a8e2ea862c9d43131c28486710aba1abc34a46b58d6a1acc2ae4e9f82d606641dcc16d004d0ece1dc84af07653a761a084910b020daa2ebc1c70b0a077a2eac5d70baa142274dc4e102b13a660b28167004d3a5e270815a9d2b1e64749c7d70f0d3a460b680a88f030f1c20a4207838e072410347098e121e02747c51b06ee0efc220840e9d1b1aac745c21705ed3a261bb84129d0f0ddc28c8449081d3a1635886e49d071aac3624e81877e0faa73fc51702c21a840c382f38d9a1ca43d087e282bb1a4c2ae415382ba12cc0a942f185e6141c1784e7d8b8a17820b5c13b02d6066273dc5750b6d39e62f685ff0ab939de2f786010ab939d60b781929ce702241da4e718a22132c28585269cdf058c0c94e6d8a1a10d41ee4e6b980a300c31a8bde9cd300fc0ef4e67822a0a42732c1bf03a1) (ReplayFast.packedGroup 6 0x3b3a7e9cfd30d311c8e0f482088dfb1bf439145d78086175a7eac6a50dc53f4e25183909f8b1e6c1084fb39d7e1e5c1084fa58d4a1b82308c6110dc13d6e1de83fa9ea719fc2434f1780820d9a774c3bf081d3b960f482c29d3f0f942844e7f8aee0d8a73ec039007a12523edc1430faf015c26347d5827a009a3e9c5131f491f3e0208ee88f9b144c7e247c783523d6a3e1c00b1dc91efe28f8e9e8f7713847d9419182c206423d9c50b1e2d1ebe0d58f6a8f430c0473f45e18a363d4a0e8c57103a114ae2af85e08a2315a473e41878a2e061a0f0c1c103c10846288852a8387070c108420f8386083a10ac1c304290d3619f834c869f0cfc1a74351867e0d42244c47509110ff628983fc890f11d4243448388ea120a294c5110a511b3628a86cc8317145c0c541838a2e060a0c4c51703111b3e28a86ce8d97145436544018a2610021fdc51307f50ffe28983fe89eb1e8427a470f8f8e1c3a3b3c7d50ecd1cbe3ea872e8f4b1f543d947778f861dda254c7cf09511e563e787cc8f1b1f5c3c647758fae1dd23c7c7db0f1d1d5e3ed87568ec31d843df47938ec21eba3b6c7610ed91c863ca87208e231e5438846fd8fa61bf23c8c7d30f751c7e3e9871e8a831e942a044f58f2613d23c7c78f09e91e363c884f489531e342544fd18d120bce350816105e53f3e2c581e78382079a291c5110a45061628b81848a4b14442924fcd803a0a4a766c4d91d993f2e0b1819b1f5304d40c946d18a2a1b42782c51d1e093d3628c8f4c9ecb13847d44f45833e3d12797c1cd1e5d3c0e23b8f029ec714747b1456d8a323d9201ac0350ad9033628f80cc9d53147c7544eb78b063ada76bc1cd1dad3a1628e8e848f03146c3c0436386820d8a1b4c34106d119de23d8676822f11f408b41db838e076a0fcc1c903f114e628c85388a6b146429a45338a3214ca24cc4770931125623b849487970d141e5436586820d921b3c34106cd103e28d840e87070d0c1c1422583960892208c51b0821103628d840c8827146c20944158a361052374c51d0dd11b8628e86e08dcb14743724bcb800e2f2a149c1cd05250a560e6829485230734148428d839a0a32147c1cd051d399e0e68e66832f147c0cb4e6f8a3e39ba0c9c51f0325065628f81948dc7147437146e78a3a1b9a3dac4dd0f693d7e0cf8f5e9da3072c768416b8a3e05aa099c0271e3a04cc0aa4fc98a3206c423386f30a71066628f81989f8f0de42634fc5830613c41fe4fc386ee11341db4fc1877a0f6a7dfc017025d3ef61df83ee892711dc34184929e0b1a3c78246118d061a043084fbb8bd23dda7dcc51b06ee131a063c51f018d1ed628c84550a691da63da87689f6f15e42dd4fb5826a39d2293c5110a4d3ece232808502aa130c1db4fb18d521a9c2ae4faf8a0e1b123b8c7cf0ee13eae2f98faa9f5b18241394fab8bd215727d4c135034602140aa4f338dd63cca52ec41914b914de28c86f30a6d1f663ed85150fb21b32392c51d0e493e9e348851d0c120c9c3744fa58c8a0fec2ee8f389f47147430d86e1098203547a9419189a61a8418081909f431774361448588ea12120d3c51f09be069c29b4f9f8b9a3dda7cec36f07293e6e0608a469f330d241c84f97886610e42138a4514861c167478a46801300243ca870494031aac500449788ee125a500c32114013b2628e8ec89f2b11d408c84869f271a1c2638f91827228ca7c7c4c302a91de63ed87789f1b163c3164f3d8de63dca500c51d14013b3623b8f3c940b11dc7664a018dd6187437247c18f861f0235fc5f90d7d124e1ac849285e70c0428a82f292970c4450042c5858a28140d5894a9f1719e47a34a0d8dea0cca505c3bf0a11048e091802694130eec2844a0382d226f6094817c858b28144de85191eca137c4a542c38586131416249bd937a252a179c2f3030928063488616937b3e2c5028a011ebe26f47b88a0302c2282c26983350dde283418086a10322142c5048f8982523e227c5ca05061a28027c4c13909b6055a30bc51d0dde185a764c31d1d913e1e08c817e9f0b021474b4f839d3205da7c0ce930f953dfe03b806b004d3df637a833a9d8b11dc76247598fae1d627bdc4750692120a7bcc6231eed1dbe23a850b1ce219fc3b7416d82da054a3c5c7db0f1612a27bbc68b0d1e15727bac4770252125e26d84969ee7146423084dd0a653dc60b4817a9edf142c33f8f169edb1f843bfc7c30efd3dae0b1817a9ed317e47b3c45f07dd3d9637b85369ceb147c1918e749ec71bb429b4f578a3206847ab4f61860a0cc27afc163061d148e26884390a453c7e355831905ea0bdc1448f1e9ebb16542dd4f3188ee3cc27adc03900d63d6674c817a9eaf05041928e6e9eab035c0134f5388a6104a7a8c51f061239d23b1c0d51d1d1cae3b1872a9e9f35341588d109e9b117429a4f4b8a0e1b027a4c2b71b093d1e35586c09e8b147418b8e6e9e871abc356855c9e83147435883230dd13cfe23b84969e7b0d4c2494f3b888e0efc1f64f3987760fc279bc47709253cd635286c08f3f1e843cf4f338a3a1a943924f318252125a3dec5cd0c9a1ef2797c115051902561bd84c68127024c00580949e271a9428e832b0dc52f5e2c7857317ad3c4631186270ab91c9630e86e08c2f1a9437146118c22185c2ae41918a2a0642187c51f061e)) (q (ReplayFast.packedGroup 6 0x56a832c5931cf5418e09c815aa0bf0ddc2064fc592c213c452684db1496125479f83470cf2134c82f8a430872169482c8fc4a0c304dc0aa505f92c20b1482ec08912c23e4474d505b9e7e125433c83471fa541663ca87711fa5415e0d4808502a5415630d86e09f7717cc7dd5053877a1e3a7fcc4b1098a0552504c4c502ad1f0e28283ee8beb0dbc7ad44f18f8613c45218a4b1492142c2658961141204643e28a451ff2121c74987990a4a105c21d842111c217d452347c58a16132c21683490f8917d61df81271e760fbc2fa83689fe33fc424350519e760efc827c3690afa0fba810c1992013035c06e80269dd310b41a490090a492826774896102a60b1403e807114113fe633f8a489e7311141df8ff89dd31f0c2788a431496292473887970ef23ba4470843b20420d1c1a48a450bf23a04523836f209e272c0608f3907f9413e0cd8960a08f40ac36250219492292c265850b1ce2402681187989d0311147404fdb863a1ba2774c1a912c1178630f85e09cdb12941b78183148e02ec77447c389e2290c5258a49149a10e48218a4b149213c45218a4d0a16148c3cd87710f2a16943e18439099625840a980651cd903360418152818f04d406380cd1e393e2e20080ef0c911f0e52584f11486293421c8a490996142c29287991d263e5c4b081a90336272c3e18a4b149213c45218a4d00ca10e4265850b0a4a1e6c3b887950b4a39b61ca84a30cfe1a623e1ca4b09e2290c52684391492132c28585250f321f0c522834920451f0e4708a4b09e2290c52684391492132c28585250f361e543cb87791d7e25841628e6d0b4a056425584ad095e12c47c586a50f8611c41df850902be3f6c05d8f929fb7061c17f8fd714653e2e525850b0996293c37d868903221a647c58a3a8f871a9480487c320a2291a7c9c62b08291f0e1b790528f7716d423283b304160104382c58506d513c62788a4b1492142c2658961109a213c382807f010a01cc47087c31412046478e867f090e3a4c3cc87bb1f0717e422b8ee6941321344278f828f872134427896100fe01cc74c814b02f91eee52284350a491c16524850b09960b142da870502323f6c4268961058a16d452487050f76291427083b706ee291c20d90428f7717e422b87c28e0b2584270870502aa1eec261813511c20edc4e584571f262912382c96109c2142c265884d109e066c0d489cb11c23e4c52284570e0a0edc1d984bb06ee0de41aa8a471f6210a42928a091fcb1dfc3ce4fdb882e3f6a7cdc4a507f91f3e20d8f5a8f8704841d987c306aa1f3a7cbc1191ea53e4e21a84cb0a1614943cb87791d7e3e4c2258a47077a03041fe84a503063e560af817c9f2710d4265850b0a4a1e5c3bc8f930f32258427083b1068e408a7c9c3771f363f92278ca4d12c213845258a491f2e238421f84f12086055c736cf9112c104ce09b813289e3292c5248f9712c2066c4e584f11cda11bc82383770a36292c5268f9711c210fc82184cb0a1614943cd87950f3225842709023068e0ed42d1867f0d323e4c25c8e9a9cdb29242788a4b149a3e5c470843f0996142c29287991d261dd43cb877912c2411c5228a49149a3e5c470843f12c2138428584cb1d8e39b47f2902089e3292c5268f9711c210fc265850b0a4a1e6474987970ef23afc4b0870509e2411c82744f18882291c8268a4f0a3a1a9482984a5030606240af84f105fe0ffc30486e91f2a12dc2845053a09a293c2008fa71465413e5258f9711c2293421f90430996142c29287991d26413a828c3bf0c561032827c96109c2413c810c3b1068e4082827c4c31d3528261d983b706ae0db425a837b1d3228241fe4e6d92c2138405d80c101d2291c1bb840f07620eec1a38e6ca09b182c20083ff094a412e2788182a0930ddc237504781120b12822c6090dd13e5e526896109c206a40428f9720863e440aa5043899604647f64ff58b9a181a7cbc9610352213442784271f2e10cc5238a4501a2032c78e8ff4a0830154101503f8982105280ac6a50dd640520c9c329032540f628186c4872f0d242878397090940ee06087a0a07319d4733503787f63db436540df81be3aa281ac44b200540ce0b1903182820c940c9502f82823aa2816c1410d220ca4163502b8a060fc2814c1f10d261682813c62b0d223e92812c0510119407e344901e8f9b03043e647278efe1c9a04ac05901293e561f286c502fa19e47ca50239d26408633f8482a03f182c3654e799cf20f041f5501d87f6406e27786caa033088417b50178dda1a9480ac691064e1b8a382c0bb01821c12809c4d70a6540462ae8613878a184c206500f8f4a1ea2806c6890d95402605d9008a01700e404650098182291c1df862b0821401e35090058d121b32205c5d508160f2a801c377081d3f961b683771fc940061e183ec9fff0dbc1fe4fe59fca291a7fec03d06c93fee1e085088fab050c3ea4ff98c3e10427fbc6790d893a5674a84829feb3cec0bb83571d313fce2428ff19d261e642934fef8eee1e227f6c50b1fb51f162428e930f32149227ac4f50fc51c261fd86450e121f127f5c13b004d3fa62c083669fcf0efc2064fe5877a0ff27f1c4f107f93f864e58fdf82c605da7eec16902f13f6e29287991d263d4a2a0c5251d2a121a004c0090a813f660f482789faf07a41654ecf83de) (ReplayFast.packedGroup 6 0xcd2008c6ef0d4a252c008851d0c2e12c425b8f810dca3e444258c47838e094a372c3450682142424a833582ea0cd2008c6170dde1a943729133044e0c2c3618011188e44bc6e686ef0d4a1b9436185cd039608940108f90988f0b44623823d049231b2623cc47048635ba899c30b129644cc42c8f90a2670c2c4a5885a8adb06e42b65131985608c46134d8b9b16321c11f8dd8a25f089c16c8c83047608cc70c80111b0d35a61268d68802317342bf80111df5008e01180251eed44b62bf81d8802300440098f76a25742e4732512989ae3c6a893c5910d29449636490a0a247067c7b5512189a6149a308c6110d85447e37286e70d1e3d0a88ec50d0a49446e28691198866149288bc6690812198288ac03f0931444e01f80430929425e26c9096a2230dec1d8510f8a12088411183ca9fbf13bc1fd4f559cee1b0a0cac13b1fbe39bc0b18195025a04fc7aa416b82d6443c0cc87bf0a0a0dfc207510f898604fc207910d878e009a885c4130822130c2828198940b136450251098ba20f2a883c54d0b6d4416096817ea20701b481cc0cf020918463528fbb0c210ee617b903905e1065e09d8197032a04fc1dc51019eee1b9a87fc373001143f606480cf004d43ee0b3816500f301e40368026a1f311640864f799e861b8e3718f790dc943de2eb8204a1eb169c3c98734a1e71a843ec50f182de0652877c4b309860ed2876c08708b20eca875c5550d0942de04390b6a17743ac85d82a505423442875ccd11a7a0ad468750e98dde3e02873c6c121cb141c0be50e38a163fc2870c4650219437e0cf8fde827704ec73750dd842e095a86dc6050d8543662d3806921af1c443d650d5881211ba869c3bd07fd43462fd86c2a19f140c37250cd8c161b427f5c13f1fd5432e069819499eb0a7c67a50c98c121b82863c5a51ac1431622e8538a1870d246aa50c18aaa181a85fc1650796142285ec16502f10f86287834907c142ee669829f199d42e63988718a16f16d423283b29acb17ec12d42299aca08a485b8db304923162114c229047e08f462e50b7846208cc6354d65a16e35b462082371ac942de85b8c3f048635a285bc22d0456311285ac111028942ce2a786849b77378463c82371b753efe0058fbea16300fc857c5831df542b6006801d025d3e0679a86a50c2e1b0c3368f80a153134c85450ab80820daa854c4cf1361429e2878486a103164c2c884c69e93142c2434e17825e05940bd4da58b061a122bac57521012da65b48da51e92383a6d2c2a3054e364a5b4cda51c2e39025b3cb4116d11f663ec852496832d041518b66a14b1a2447d4b699a9a2da46a050a38d560bd2242c34909094286344897aa13f19bc7334b73813a083a5b4c29f1a292d9e15b8d0e968334f41538d1096732ce45b98b3d054e2d9a59ccb4116d20adc59c4b4185460a7c5a04e17853e385a84ec3071d15426e10b82f8a133087c2ae445b88b614e277fceff0e9d2e6e6058b9b01ea32aa84bc37708960eda84ac08902723a5a849c169148d42461ad812d1e053a1674283aea11f00a42f1508d88b617e43dc8f268fb31f643cb508b8bf20faa844c45f0211421e006808ca10b02840135083860a0cca840c5730d8d41fe227861f0ccd41f63489070a0f70a6c16f5079861a283283bc4350876294283ace6702f93a1601e836a86173cd437786a50d8615ec28e816906163a1417b86170b9a072c25b8f7720e70d1428450718c3a1b9a520c191148141be1838332a0db142c2924a3386da06cc5195067898a066282ec1f3004d40767a186e0946725941b68f9b14660db40cf896312d224d4285901d209706444af501d92c6142c73887991d2619fc2438fff82323fbe0b4817c9fc307a41014fc5841201d47cfc081004d16ce2d685b30ab93e6e4008803062a3e4679a86a50dde1b0c2bd86171f3e1b9279ac6ef1e693e062bd8684949f17342ae4a4d84c20b2a524c00d1dc5291e35882f4948b3b6c1a64a438182412c1ff4a3b861a0cca519c963099625924b0c76d0e69188631286210ab921362be83668b2f1b84371860905fe2134200436d92c20db4094859691c30e0c26345978b2e05fa1b6c59712c20db426f8f1b14920db447086f3149a165c1b6896109be3d8c5278689099e29142878a3b023219fc2438e930f961a642d282c5148628cc04490629477165c1b6896109be3d8c5278689099e14d45228fdd147619fc7f086a10a2a143c23a836d02c20c0436687dd1d261e3424183bd0692291c2248a429cdb03047ff43e189063fbc1f04a4b8906272e7c0869891c3292423a859712c20db426f87b50a6a290c20b845b088613345268a470a260dbc7b18a4f0b4a1a2430584a9109f1df43ef901c89531dc425483950262419a426c7830e56061a2cbc36d035a2582278cf9b03050e4e1e183f086db2584278836d1f1228ca1b6c96109e2136c5258129033606a424a8f3f139623842c084d3058a4174521843b04221e5c3cd8ebf0ee23e44521834712c213c40948fc509b62134427815900ca01f4038839306ce3a641b6836f148e146c22285971cda058451d505d858a13c44b0812920b941ae35886e88b2f292c2688fc512c213c426d8477109a213c24a834707260db41b784c7148e11141df840d0a12165c35a506989820eda7e2c96109e204a47e2506780ca))) (q (q (ReplayFast.packedGroup 6 0x47be1db83b123db15dc1b54925886e10cc20e8924872f10bc2d28396a1a71a247b6c60b0da23db48694d7d84623cc46be8fe8a3d704e4041815aa3d30c9c34881391fad20c606d8780905f20bc4188026a3cf04dc0398154a3cb04a40bf4f139e3612c478950eb8a8a43aa801c0d5089a400a8f1c61f1d11478634486a10c1640da7a5cf4b02f5477e26e84490a6947762578534a3b703543158412a3b3143c24249538b4a254a870c08721c13b4e1268ed2a3af06a4790508d8de64232063c19d018d0e5e2668396a2af08b48a14ae595b62b9289dc427227535be01c8d6e8a83142c2a051378566455a5b1c58116c507461e39136832705040c941bf837e0742288c0330a21069609a81a4a36f135c24a5159835a45622b6c4df0ad9124e26c84928eb70b7c3ad87590e521f748db510d882610441bf910ca3ab058c0cd81789ea3148c21c879d0f82192a0d2c1a51ea12fa623b8be887f710841b783faa3a711dc205c5090146102a8e8c1b10b81473e02b839d070547361de913c9f231a847c850cb833a058c86551bf835e05fc4318013004a04bc8df91c58dee44a28dfd1bf062b0c5400851bf835e004c8dd8549237e47143028efb239a1af419d51cd8ab600941498b66a37f06bc431912323763df48df87fca397043408291c981aa11a28ddc1af2321218e0d78f71068208c42ad85490d0a06bc431817ea3230c1c19845bd8aa215242de91bb0b71226e1a0834508be0fb2431d1c9023206ac1a082310026152477d87412322020c19d8331021a0c5420b865d0dee0bfc431889aa393156c012829303562d9a8c8c0130a92095c12d87410106464419851c789ae3cda8d1c459234546fe413880b0d4246fa8e2c341068a0fc28e1c51b2355394e1a082310ab615240bd85070d0a1b12728ce511bde18d472948639fda0c344314fed89a63fb2452c68921e5226e1a083451152229443c8689099e19fc35086cd0fba1f7c7498795214e1a6444e889b238311641f651bf903e208c4058817104e134c28684330d120c043ec51bd8d82141c0bc481b8cfe206a40ac5a51029226e44d88a6a37711948d151b986820d0c27083b4a36f05848dac3010d9a46ce2538184a363073c11a824b1ad50ba61748508a35f1aac3614e7389c20d041a185b51ce546b628e84790686468634891a0a3570d1423c91a982d21aac284508b86820d14845423189b608c28d3c34508f246960b18508a3470d041a1808509c20ec28d0c139098d032e06583c7081d467e0f4831905952d8e2488368967f137c7b144258a36146459f8b6314ca109452b4b63885210ec5294b3f8a36146447588e70842238a59ec1ab14652cde59e8b37047a092c5b14b37966e091459f519d92162b042188ab68c33186430a855ca3370fa477b519983d20b228cbc4f7075a0ea41f64b258c160304592519586d20fb28c9c1cd03960be28a2c04d228907960e081e496df072c1128557004d2cf65b78b5f04822cf28c8c26302092c368c88b19163a08f45865191a3222cdc1218b3ca32308fc1248b5ea31f020c391518d8af207fc8c5c03b03b546263888732a30f15343035149845a45228c2c4fb09f23a2a8c1c3ad011d417610c905ca2bf1b048af86c4a3030c04537517f8b86178a8bec385079a11a28bdc63904fd45e61c28468a17342e405751778e362ffa8bac71b015d45ce2858190a2e30c04511516f8096458a8b6c72f0e9e0a0204ec09d038545ae2e381c2a2d318e42c485a6a2cf01348b15165809a079a785c0051e15458e2c681e6a2c317c42ae515f8bf61bea8aec04d1f9d456e0c8894ea0db132c836515989be3c6a8abc2ab055e36428aac033069a3b6c0585153805a39928a8c6f514493b4e2b5914f1da6178a87ac58921e9452604d9148a1eb159487a914f806239928a6cef706ce00f4105514b87463bda8a4c5c705023bfc0e15147809a451a059c2810e0602ca8a3c58b228b0a04785cf0b03cd450e04d81c2a28306ac0bf513f89be06dc7a64fb3818210a47d98186a27b0dbc21083fc95cb2b94570842115d52b6e2198adaa27710742118ade95b7109c21c8ada95cb106c2168ae4a27303fc239513781b23a421f0c4cd07c144d626884210a49044e089809f004d44ce26882108f47157c3d1505989aa169482c4f91884e182c7c086cb093a128c2928fe507f53e063f087e30efe1e7c1fd849b0a4935f626d8077025605526b1cc6b1ada09346ee4d5f807a15dc1d48366944b174c2bf82510c0d212e2d28a248c2f358c69b863f1abd0cd6128912c846304a424a40118a3a00447c883450c2e12dc3528509068212c437783351f01004600881cd038e072c62382311095311e0e58c469aeb0e142db484b9296212a6b4c57d0b021b1a62acc551bc635f41248c7a9acf35ec1248c7898ab31546c9823f1921315611e824318a931366268d8d191208fc6ed4c4d9ace31cc11e8c4c9acf09241218d74988717fc3614231988608c46df824918b508c6118823318f9310e6b38d7f046e310a11ad1331ad2317411a8c449ad308ec6b451339916363c1198dc89ad744cc11b82491ad544ce6318231189d44be35286c29137169444d4d6f8296022a00cc01900363dda372c1750a11150626585408023185c25b84b10dde1a9428e8f810022072c7c883450682142419ac4950dde) (ReplayFast.packedGroup 6 0x156c3398e4296cf28ec092862f21820a4c096831b0d721af49378b66a183151c860526f88ee05d44b28229161a3b44284526d8ba60892935d22d12ed39ee7f78e7aa4ab073414381f6a49b3ca48024a9b94e60c0454d49319d7605f2480c901060224c28e9c27323a609c273dc957079a05fc73d925502fa096c283816515fa1b0c76b832f2499499e0f4827104e604f425e91d2a4ab39ec0bf8181062225942ef9255065e05f428381650d8a3b5c926cee512ed39ee1e692491cf6499c35e924d0932074c01e820103d225da933d267066539ee92083cd03020c4431786070ba625941149241079a18bc30385d10b9a153477d911300864244257849908e639ec35e840d13362494934c5a51cad499e1868976a4cb082c10085951cf5493635e9241249907ce0f982cca4c715cc7f05261807e04ba92fc1eb0409497606083fca4b7014404552598556390209ec2c3059604f4149525783e60b2a929c42f24a5495668382ab1c79494e21b8916a48315ec2be8498900b0dec1db46118836447218dc57f1df50c4618d81a50622494c9208807100a143408c896b23c622c421a819112f618447f68974a4a741e40d252438c1209e2725c125025a096c12b81d5043e0874725921c9c873b3c0134311863606944bb83111c8641f44c24e4b83ee1a347674e4386020f3437a924312ca17ec3638bd1061a392c72183d9192949462c1874095fb3b1457e524f86fe1052926cec506ce1262308c6f50c223cd218dc31b034a41e44bb524385fa0c3470e4311862226e2850d0e50d853c0e10b8272941b0384013431b834a3c0c18d893709a6143449e842d12962524344907d12721a84506507d8dea420a18dc1a51e0641e418d5041a082082a18dc96f1dd225d4269850d24863cd418d897b214241f2921c80724853ba6269850d1dd13c0e78189370dea478c4a589490d12134c28688ab1fde10d449c86a10fb2492e17f8332941b28343ec5249835e05fa781cf0323c706bc7be4f03a0f23c0a874c44b23c53c0e28690e91d8a3c0c1a09243900a1bd4920896b032225ec308c6a50c2143a6269850d1162201440386f5248225ac0b0819112f643a47a282ff1f6625ca920c6f520dd48ce2f5855c9dd712c47755041a0820232506c2ff141941f6286896b246625ba82ec301200d3eee18683308de309e482e827686230c44378907c9ecb0bfc19b4f458c361a9437086cd9f761b0a18dc6f51e8d06963669249034a224c56a88950636046409480c715a24904486431b8a1a3f2c7a28a830636490a7a2c42d086a2ae47b2890c834b04d47a281a51ebe3f2c17f8a9910d221ac53a8a9d0a1a134c34486a10fb210b421a8a8711f2031c7b25243a4862a9a924c6cd22462652923c41b1595490e26982ff0652229456c46cd8d9a2b549218a832496491c33c92490d9a2b549218a83249619fc923c4d30a1a2ae409c83cd1d2a491c568524ba4861b345418139249a04a4925524d8d9a2b4433f92430d9a2b54541813909a6143429387991d26429c08c924aa0930ed482483b2a49713840ac8089144149267ba8ad0a48f136c09491fd248b39f40ac45978182165a921c6cd1329490621a8feca47f15f4855522b80aa023a74ac42d06923a542924e6b882210541bb84728bab14242ea8e6aa0f714743588eaf05ed39ae31583ca95fb3bdc24c46cd8d9a39aa48cd0a7055641ea3adc42d12311b360d5922b1f121b344fe89fb0a1a134c73887991d2619fc2418349138e42544f946cd83563e244a5923d247e2c0c57e8aaf0d120c04267867f02c21a8436687dd1d26429c155829b0eb548fe286923f0232450291fc4d30a4e1e64749923f03223d4c580523f9ea62ab291ec1ab1ee148ae4ee8a990a1a134c29387991d2648ac91dc315153948ae26981ab245605a47ee8f2102323d4c54a522d861a48e2735c94712f239ac9165239835e0cc2916c94b245948de08c817c9cd739ac3558169060a0bd4144828705ee208c4ac8fc5839607a411182210b663f12735ce6b128d48ae0c88a749cd748ac4bc4e679cce39ac91ac5470aaa181c362522b929648ac9165233885a48c618090f2a45748ac7b84ff78bba3fda915c94b245648b64db89bb130e14340c8522b933a1aac0b48305079a06bc23984d5118226dc21d850d22661e643ba8e931d16259c91589b31ef719fc7bd522b88ee48b4915522f896212cc8cf522d87760ef4284851b135948ae0568c71015a0f7c1228c86a4531694254522783623dc2912c4dd08923c6284dc1690d56426a911cd350a6237c2910c2930599487e349837d1d554876092812d004d486e0b483191d1948666958de30a62376290bce3d0a6238aa90acebf1e52061c2799004a427292c2d28a829497135428783490cfe292a7eac6ed1fa948461de836f23c1483e19086b11d1548363448a84a41707a43ea821904e13a2e0b48e8aa413059c0bd5207868611e4263520582ce029c8f981772407142423b90aca17f007423e90bea403177c32342078a96154c2db8206a3ff47fc6fe865b1c0547fe32f865d1bf147f611884db1fd23cc2099c4b3026546e606781f3237147ee63c8481183528262588a08a3f304dc03151f782ce0f1c05451f5839a072416451f38a0e05ea8f8cdd71bc212046764f8f895e3e3a8dcc37b00c516f604285bd2371)) (q (ReplayFast.packedGroup 6 0x143c2678349204639b2384ce4f131e107c060868910261c244c58f3d2122124c4ca8f6d0602487a384c4771c9e263c20f80c1077a1a2428c83cd070a13541b78e6d0efa1e543d0897d02d21aac0be850918f2265430585a521061c2263cc6f324fe1b0c1b68c790bd2494a727c3cd1fa2264423a850f1c9e262c743897d0d563a142d1867f08ea143c743897d02d2133c34486990f963a4c91b90a69d0b0ddc22484dd1d0a0ebc2c092790d893a1e344851702c20c0435087a1200a02ec3ee8e8707761e32727cfd11322393c7d08994a1073fdc34c4fd19026420c4c5909109263f4490fc97d02d21aac93d896c9fa3135c23b8689101e204c3d08fd112da02ec0988e871f721a34940508389ae11dc7278995101e204c28c84d50b4a0b7c4be81690d5605f4284812d078e0f1490e837f12da1f54263921f0d1a157434191c70afa1b1216fc68902c20c0435090050fba1f7c3ac87950d320ab414e82de9c9f0f3479e86f3089e262c809843113220d248418e4ea50f1cec38c52538796029c1144f7b8a1e3dea913cf71130d48460f48204a193168c7e4c6790d313e8634491c49f3310bc7cc4d53843e38bc1e688b523a206c47e4898b132a16942178fa1131e494c2288d5313213e868e8898b1f92265421785a503620ef41b79211132e1a943768f631f4212c48648708a42347444c5842f2422489c4be4fd3886e03047b6477389061e2474987730f963f4a942c2f70bb7176c1e54d538692354a929c1b124a539b621883bd1cd94a0e26b8f3ea5030f1490f855ca4f7464c18c8f1f05ea0bdc2a6822124f530161a18c04a4ff1bcc868527d8d560bdc74682230c0d49ee1449254a44b486c1b64e559f623952742c44906ee13747429224a4f315f42b983aea4ef0f7c1b652758e2e1c32838c691064e1ba273fc691064e41c21efc437015a177c1ef4d539aa639fc6ab527389421e32937c6910dc149ae1a383daa4a71144760524183ca012c76540d181a2009a903c50502f947d63758ec88d9b1a9437586cd1e65472e2268e8881a31f540f7806d01a20dfc03150d397a21b1272ac6c30d821a0473b4e5382ce1422717c21f132538563bf87889c270ef43bc878f09423d6a57bcaa506022b5a425c7d524e9087e10f856d1095219e2a485510b6d219684085b68fb7059c280813923ea481c3ed8f1c9097087c42581ab0675212e10f8e130dea0694935812715ee4904717884b00e606ac433920910c9212e42585bf1c2938be431806b0f8e007c4324e15879a11cc9298e151c5249447294e1395ee087c0d5926b0dea06941e692411ee205ec79781671c5e3a5c42585bf2396384a729c2a91b39384e23992531c260a5c7144e15879a11cc9298e29055a395257bd26b043e06ac920817b02ce2bdc0388e1495ef087c9359241035605ec0b38e2f1d2e2bda717c1371c2b219c4324af7843e06ac0bd81670dde0cc49208f7124d63cbc17f812702420f3493386f5034a081c71788671d32440c239925315ee3852717c20702f61af49328e530b063a6434281eb24dd385670a82971c5d2196093812110ca009a57bc027026607ac0ad84af23f202ec07089250cfe2bfc8698af6a483490410f5271a4123c72937c54f1d6549ae8a0821ea4cf06ac8f2524183563eea504ca09024207a47ebc2cb05861a341494a09827228247eb421f9336087a8e2c5a514951c160218704a13b0d94020817ea047408c3bd50839ad20d8a4cdc1b3103b1bdc19d43e1807e1d0210fc21f03020c444d8926b117e10dc18a89b9103a26140b486ab060e3a3417b82f5066228cc2ef80ad12ee207c144828712ae3f1433f83e1133520764bb83010d4240140b087dd0eb21a2418687a1017620741618271050a08341724e4982ca0a52378c03f0635087e721821f0cf21bc474186f102d206041888e490c5e087c33c83cd02fa04943558f47065e0bdc17a9083213a399a841d0410ba6072c09690830c0e15f41108f37243a1f542589256a1070a242e98601043a4952820c341235612b479b4b39822a0a4a378ce49043e19e437886c70d8a0cbc28386a702fa04944bb8293058620760f489568de3392410f8679079a41044bb830d12ee05d409683330d72420c30086f10e82094493381e90d1a0b2c25f91d28de3094c4bb8175024a04b440e84770432471459c82c30a12097c13083450de14716092812d0526156c339921d0faa495a841c12d063649ba820c21f0cf20f347248f3f09323b1492084b109660d9c007803d02fa141c360832f12ee0604188862f058e0a4c2a785b70e46255a73dc6930d1a39da2acc54b0ab2181a725d04100ea082a724cfbb12ed1aa63548224843f087c721c1b3238931e68588ef7238d2d9e0b3822492030e8c73e8366843f06041888e7b120246ec3558169024a04b44ab8977060a420c17a82f7039a0a2440f88bf16ce087c4b24b678bbe09ec5b3421f843a392c10f860103ed2d9e0568c750d7a31e2480c31512ee28ec1868b6724d639ec092812d03020c4419889011c86095a480c9650bbe49c47248e0104f62402938d0b10d6e49ba5b3ca3b1cf60f340c0831116ce180409686b924e209443a0830d24e549d61bd8be8a4e70cc40ba81e923a612fc25e82caa4e339ec1e6818106222d9c1868125025a094c721c1cb0432255c0f482c30526) (ReplayFast.packedGroup 6 0x119c22f8f6906021a844c9810d02160eec1df9005010e02ec4c787e113161dfc89e4fa381a2254495892b5255a265c4c690e10a1a1a24269842d0ee748c495740d192a23e8c068929b01a2264c3b98ea5a526262a3b9c6a50b4a10e475289910a1619fc7f6906d0ee604643ce834702ee1f0428283f112da177495f4ea5901e204c352862f0a3a4144223896d220611dc352851d20e207a4313817f025a487474c920501923a92828c80f1026440c82840d181a214848dcc21f13190346956898d086603444c591b913223e1c7f651b9810e203c409851d212225b434891b9246e3a6429b817881a34ab44c6843309a644743cb8779101e204c3528ee9132225b495e898f02f605fc0b38165025a034295fcfa70c894af67d385f4a57707a410050c5887210cc5584fa392a243147d19297132949de3ac82e0a0a311dc93b817720a2142295cc6a5202a41c455c862b24df10845654fa3a56a4ab44c68fa321c343844c54fa389a61bac352842d223a1e5c3bc8fa3131e17d44b6860924dd4ade2be836aa56b069456152b382d2464a958c52108ce4a22957cf7112f94a968e892a4a55b087c56050c58a42119c37690c525114aae20d8d5aa55307140f352a78c121eea94ed29d0309032e06580d09fb71a447ed50cd8d124332952c45d02f6141482752a387e24a860208b62a53f07bc0314e67822a399a94ec131233d4a6e37690c4a50310e410845b1841208042d88efaa49b117c9405051878648727f4c4951fd23cfa514c21f14511f26223905089cf1f24273924ca53318ac23452978dd618742fc845f0cc935f626d8d7c88cf1bcc23385389fab3d8c2588fd4a52b16d437d5293810e43e20f9c14303e54a4690e8ec4a3b70ddc8ed51b9828646e2947c1cd03960bc2946c03f24a11afe37586a50d7d178606a85e0a5171a643448a228f0717f412d472b8f061cac0c15289843e2b0a1e2c3c5081935862df8d61232b1694510416d82ee054c0b6850500ee152c8ca416d82da05da940c08302193d9e2828f66a4ff14140bd527ba1fa041293ccba307e149de2828e9906c20fb2929c4b3233d3a76037810480bb017474e523781920412827d04f07d9489622e8ec0a427117c1f951df86be1262022c361008947761ad80459cfa444c02245f5883217d28ebcf1120e1467e0f48691064e0b2a876c353046141868eb84db025208c40b3816506c2009c7bf9060a0ab12d42844fd38e76458a7e8c35321d938561909092997f110c8ee8fe69097110c29a470982d2142229bd091109648720f9c69103e50f763159070872f10bc65f421f8e120f740d691e5072e0f7438484df035a087c7e88aa3167e14dc5698ad10d120c0470a8ab51ef71354798c5a505bd38562e091df12123f4c5634485846247f4094803d02a50e5e798821f072e48347bd8485242629e2242c21f0e120f747988f7b072e48340d685c123be2a0c4798a8514fa3f4c1808f7114dd0e5e38483dd09be06b429a821f0272055c0ad811900ca0e5c23191eb08ce467a1cbc70907ba06b409c84df02b601940ab81190a1e133c10f8f7b20aa385424283970cfe121c3c28f291ee2487e82e8a9e890b1c241ee81ad043e046428784cf157212143c28f291ee24174553519f942e0e5c5104e159e62087c70a890ea0ab3dec38483dd035a3cc410f91df212a288c5108f711436234c3448fd3060228527e8c70907ba39b60d68f709c2b19fc798821f0e120f7426f81ad0a6a105c70a8ad9197e2aec84a8a229c2b11842278abb159a0d247368e1518f13f1e1a48c789ef71c241ee86f322b13cc61ee87090dda456265fc50f069216943b94c79899e143c24149198d4a41c23e5cc7b17ca03a465f47bb86323f623c4c6931f8d1dde23d868d098d12de2a7855b1e3d0f7610f87091fa2087c38484b70f76246410f8ad70d121c241ee84e10eee133c3c48f6d011204648538e930f961a642d1872295ef2f447a34919843e2a023ddca03159d12de10f8a81096e1c248f48789843e287a25bc21f0e120f742708777154a2b5c57b84b68eef19e433f8f31159d12de35090050fba3a4c3ac816107ba1c2410f84b7159e133c48c44b7950204a47b68a1e87bb087c1ee86a50f762adc21884d5096e2b3c28783490cfe1dcc24185a50f0a2b543bc86eb1cda2a04564869120a912de10f8709079a463c54043dd8f76087c55b843109aa1c247bd81690d56280c567850f069219fc63c848315921e2450f851b15021ddc09c84b707ba02b491244b78776142425b919e9ef7087c56b8ab709aa1c241e68aa515ee1a8480287dd1d262a048c78f7b159d4716348831d20d5463e26d812923fa39f481150838afa0d8a3b9c4d50ee5408e09c81588f77408c3dd503b8252415a6a9c4e1035204a484891e704620d046a95023843e1c247e8ca8123d2287a7d0c3191d153db609c80891d35354e74c91d68f77087c4858ad7043e1c247178acf0d1206a43dd81a5238a2adc6a98f84949706a40bf47bb959e0f345258ab7010a415c3dd8a1e94971a2452585a31502463c50f4e2f835247926a9c13915011c2610f8e2f0e12354a743c6291f61393e37685328ef71a2481d47098e12265c80b896c8e131a24727898f077a030420f87091322143c63c898b1e7a26543058f6d07fe0c043bd896d12fa1dd490d927698f3)))) (q (q (q (ReplayFast.packedGroup 6 0x58441288270ef2424426c8493115a1a1c25384a303061f3405d89af0a360ddc7dc81430faa3a641e387811d0e1422456c1ab062a1f9c269843f04221fa4848830d104a209c3cd8795115a19e434c895b0b4607a439182c300ea084c77148ad83560c543f384d30fd2124c186898902c23b344d485e1135e22b4286915a915b3b140928ecd21222624412882703d2482c16189691df60a4c13d82fd2182358a3f4c30d09a610fc108879b0ee21e544da867f12b607a43f4899f0b4a1a6434384a3027a0e542a780651d651fa618684d3087e08444da895b03d20b0c7f687971d7e26240b08825104e1de40408687094e128c09e81830f9a1a9c33780bb135e1b141388e8f144a44da040c43f1fda046433f84d304221e6c3ca86990b461c8c04080751dc51f9e0d781ab062a22cc46188b109a63ad43f388b725021e6c3ca85a502d20c1435582f705ea1a240d781ab0fd21a6445686790d8a174c917822106bf0d7c92547e7835e06ac18a8eb5116622c40b483050d560bd4143828905ee06bc0d587e70fd222ee1108223249922ce461868909a622cc91b86a106021e8416f9005017616943f188b70f3e3a3c108842711753ad6461868911621fa426988bd1d6a142c73892290f3605a418286ab0f2a22b417a82f70d320a2414385a51f8a22da864d091060a05a435584932436492c77d86c521923f821afc28906be3cfa926c493212207da1afc12d1e6e0d7c92a520b83d2424476281251fae1f5406d920aa48f06ac35586790d8a177430292471465492e35582f7144a498c93e524784f61a5c3255237a452143445c4a0d81b62832914c8c3032222ca8add15b12b5481630292019f5e05f28d1c50507e143e626080629ea307d413c4a439ea2290a870c0c12279422e2ee8644948710a45214f8581823e1282ac1810622269a81dc27b24013e165218f51894a100259fc60304b616141f84a1f877e110482f49cb86421b8a447ca1f111e140c4e580bb135e209c412861f082a0df47d885f30aea19824e5c16109a626a428685250f2e3afc4e5488f9e4e223c50fc4351351223e36185e90bf6223c05d897b135e187c186851b04ee3b44112841502ce4152447c161111e272e9258186911f3c9c2698ebf0f2e149428689a89117140c1f784570a0e140c951817c908f134c0b089a90bc310a428685250f2e3afc3bc84f1877a0304278454b86a60fb2103c6c30d8217cc34240d1a40e0fb2065c3770bc10326064867f1321032628684d3085a14943cc8e931f8e264203bc0d1040e032c0418077227e287a03bd03b01a2081c03580770192032c423854b010604641c280770f9235f47f68a1c8a970e1422f85f91ed2422c1f983c306d2152c78e484781a2081c041806b00ee05dc42388491d31081e44580d10196081c066913f111e2244093812124f5222e06880cb227e081c50f484f8c122462103c17f023240ec103884f01920344093812113962cfc7f6888b24f5272e21c8a82840f272c06880cd0232213c0648385040e47ac26d80cb024e04843e48d7d167e49ea4e5c84f01920e1406580d11396054c08c90e1024e1f248e68d7d887249ba4e5c0d121c203444e58d61824e05fa4e5c1051396105c068817f0232048442390fd167f3fb444649cb81a203244279195070a16fc065913f1ac2355c21c92b88b6307a42d8484f8196117c08644758b4a3d421c8c4d515a22b1c2d2836f07220d1c3e986090c1624645694467a4ee1f72228c9cb090d0326065845108b203448d18085020e415c0939293010a211c7c280c9026511462338ab908a22ad406880cb227e2adc23a8119024e3fb43e48427156511d60668a1688cf119c06880cb010a43e2233c0cb01a2493450b445181a2032c87680d10196220443f90608197034428b80cb207635f426a920515822afc26f8b3f08ce14d423a8ac51586105c2288689157a0dbc3059229109d0e5e33f83969afb032c6be85c1043e2ac2902c0cb043d40ee8f280d0890b0df426340cb819629ec06584850a4235f47f8cee914fd032e24285211afa03447f8888511062afc50c91eb019a12bc08c812702423fb420b842101962af27f8c4d30a1a14846be842d090a3ba47f88ad30d1240ea7f8c5211afa12140688ee923d22872242c5211afa03441c284849afb4ab46be920514f603447f89205246e021495a843302a604648e65237810a1194270815302b6130c8f780410761481606891d182723e1281dcf7124622a8a7f8d03b01a135f67f88d7d14f13fc60688083142d35f65588d7d156a19fc28684d301a2054c08c8ff09afb034409c8d7ca39b3fb453f50e18252054a828c433248d40660b89019004d3f4634384a70946061453d82ff0dd2182431587cf14f93f2621992308ee7203c409898b0ee625427d1d05b24a625427a6cfc90d813a9635286eb1e4d1eee29387970ef23a944c7861f01aa1eea752d1cd0bea02ec9534e798d221a9417f86e90c564af44c74d61870a1bec6b0477388b2021c76683530d020ecc2d68e790b6503464a880d11f461dcc7b8899712fa3a948e88f4d131613247984ea58ee6265c7b8897d06021a8480287e30f3e264c2698fd11322142c2918ea49fa33dc44be82df0b4616947e8898a8ee7265c4c68689043e143421984d30ee53e8e06889511f463dc44cb899512fa) (ReplayFast.packedGroup 6 0x12dc348831d1fb6293417b44b782d21aac8c9808106be1e5c79483910a6e1e6c3ca84d30a423fbc0a581270242053425b81690d56464c2fc86c50cf21afc7c18457180a0edc2d185b5251512de37d8f47188612da35fc67915761a2434c8a170b460c640f482f51d6e080a29bcf7504621a042c0834106a621fc5018a9f20ba2aec35291d687231e743e0879b0f2a1e5c3bc8ebf06be02042698521030206f43b986910a6e1a9441086bf072225f40b08995132219fc2d2843920b21a641a384a709463cec0c2898f05fe41143e943918d7e1a9428e879d0f821e6c3b887970ef205a47f7831d2356464c8498119215a3efc143802700823cec6be8fed072120863b9808106be060429081bd0a6e1a9428e87970ef211dc94b8995104205d428483bb077e263c7d383fa904310e42d2879b0ee21e542698fa28a6f1dcc0c08521010206f41af85370d7e1a943ce87c10f323a4c269898b132a264422c867f0c8e25441a380871e760fcc1d9898f0bba168c21392be8d7f1e6474984d308be17e435f83f30cf20d1c41245378ee60204352835f0d22147423b882102ea14241a283c31316203c29b4821940a262a3b9c081132e06042908081037a1e6c3ca87971e520d7c269905d0ee60e144be8fef0d56208422f85f907e64a8436248218fd216944ca47738f2e3ca482e852110421bec3b9897d02d21aac7a38c43232612de25b868490431e6474984d308be17e47b483f30a060d1c41086c50cf2209632389909043117c2fc83f306a6262a40dc7710f2a136c82d481580e63a6a3f4c6c90d121bec7a64411877e10423b7c6050d89120e2858f52888b0fcc1f7849120790d7e040844506bd11d6269876f15290d7e0c08521010206f41af84d3150623cc21f82110f321e6c74987e70fd229fc285867f09060d1c23a86051013468c0be447589a60204479835f150610fc10887991d26060429081bd0f361f9c3f48a7f0a1619fc24183470f3a1f043cb8f2910ba217c1b6827b1fde29bc0b0905d150a1a940be847523451fa61188f75140a0d1c33c905914f11f9e08c81292399191e285848288eb17742ff85ed0c8e11d47bb860914f21ba450f82ff1f6629f2325c1eb23f10d7e040835f088b06a44b6435f81020d7c3438f3324190d7e040835f14de23cc26984451d4a2a12222c16106021e847d980bb1e7229f21afc1810a4202040de85f909a61aac36286791fde046409490e314fd0c461df844507dd07de2fe8f668103134c2908181035e06ac040862f06220d7c34481f7117225c437a907d13020c043d0905d0fc61e7c186821101e63792324c125025a1f547eb454b8a36282a1afc52103560604040862f06220c541af86f503ee41bc37a8aab108e223a0fbc1f701010d7e18a852103560604040862f062206bc49181f78dea17e4793888b0d8d02060d581af0a420c5404089bb1182415434489790a96261c0b483050d560bd4143828905ee06ac4108823035e2304269822304421924926899d087608443cd879512b248bc1af86790d061a640fb85a31cfa1c8a324d21b02d20c1435582f509a626cc738867f0f361e544ac869903d2168c7f082091d6e00ec18d86c48a97134c0b08301032241747d9850b0fc626b44d9879f07be084421d899c87bf0efc220854a8103134c3f3843f04221e643ba87971e521de475f81ab0c9241743ff808112e625ac183851b0d5605a4745895d0f9a25d423b850907760efc4b8850d07bd02063f3843f09a6084432486890f361e5404087e90c951ffe060904c8fd305a418286ab05ee06ac3f487ff12a616fc34c867905620ab436283351b191ffe0b483050d560bdc111822105ea0a1c1449193245e0d7c33c86830d32168c40a87231cfa07da1afd22f02d21aac17b822304420bd4820835f0d891fa60b483050d560bdc111822105ea0a1c144919303561fa43ff924c8fd3424490d84931df605a418286ab05ea0a1c14482f703d243247e282030402465c8d5464b8102192434487e709a610fc108879d0f821e6c3ca81ab0c961fa434c85a50f9a26623f4c6ab060a05a433c92470fd2492c362464b887e06ac90d8a3304f6192c3e689548fd306ac33f89548c9705a418286ab05ea0a1c14482f71f8a15248d5881b0d0a2d92040c4d30fce10fc10887971e52192482e86890f361e540d581af1012202c040894f061a07a432588ad12fe169434c86791dd63cfa325c30d03d20b0c3258681042624c2325c2c3212211dc7628ecd02ea04941498fd70d4e12fc3ea8eaf23a50206405880909a610fc108879b0f2a260c33f8699129e1694040897e8c930c540d5897b062a06ac26987e7087e08443ce87c10f3619243f48825133e16940b483050d560bd414482f70356209c90d8221044625a413d864b0bba1b1433c868320b249544ad8347025a48bc24a482582d20c1435582f5050e0a2417b81ab104a209c45d47e9835610fc4da87cd9ffe3fb2324c4d30fce10fc108879d0f821e6c3b887950f2e3afc18a81ab035e26240b0830d0fd21f344cf85a51166129c2518183072a02ec077895b0c9207a492148b3933e169418684d30d320ac415982ad12b619e40f488ad19b6126402185851df6481457e48ad858604940968fd70526050c2a7808d1d651f360d583150fce134c21f82110f2e3afc3f484771312)) (q (ReplayFast.packedGroup 6 0xe42064c7791d7e03040c48187094a3f8a061c4d3090500260658183010200240d480c3063a134c06486a523d241c43158a15143605842f088d2863b02040c180cb001206a406186a509a629ec28685270f2e1e643cd8ebf0ef23a4c3ca831d14fe3ba433f8a79214e31e45378119068e05847e886990b462844044881a863b02040c180cb001206a406184d314f6143429387971d7e217c3cd87950ef21a947ba81290d061a044798a6f10ba05847888fd10bc229f4508831d21220ddc04488311e5a3a6a18ecf750cf21a642d1914d0461030e35284d30a42030c8fa8fdb256a1824064850d0866149c3ce87c1241e47a41b6903b11a5032609c919f1431030e0b486a5241e0c84500909320ea19bc91a400981961a940c1808109a614840c081bd063a16c44be80c9131a143429387991d2625b44c8867f090e191c08d811d068e0d2c269850d0a4e1e5c2908951216e4ad4219880d10221a443bc81610a2e0c9c45b907103d2263c304813d077a3d6c70983ff06e60dd4061866b0d460022064c98d0192262a2d8c1810a4202040de80cb0d4a060c2698723092613644b68813131a203c28685270f321dd480a88b723ae263c8288681077a16c2391c31d0102032c0c184d312a226344b6850d131625f429381610f2e3afc3bc8e7925390c760408183063a032a2d8c6c51e6e1774935431d8d4a134c2908951131a1434293879d0f8225b48fa8fdb063a4ad43048fef0232264421985410cf21a5c84586c4863b11dc0b486a5232614748d5831d0d223b3c83d921d1fdd0a1e18c8f511e3d032e0c1808109a6032c14385b10e4621fc2868527111e1e5c3cc8f291d261f4c33f8847214d1c8e2d884d302521c8c2868527111e1e5c7b68f2910491c8e53d8f6d143116c62d8887f0ec614340c88a9f1dd22a8a2d8c5b10a1a463c44745b1a31e29ea143c0cb0306020429086ab050e1bec7a386c30af6280c342866f21364302143c081019606a42d881830e46280c3dd84e102d21aac8c9831905ea0bdc14382890442081c7f7814b024e30148f7865f0cba434c1da47bb94fe134c28685270f323a4c47984350fce19fc5088c79011216d41a3881a8e4729ec50c80890b6a1c8a2d8c0810306032c50181a90f7616c450b8ee9143916c604081830196280c0d487bb0f9a3fbc0a581270b611d8e3b18aba8b63486c2d847cd9fe229e23ddca03120a2ac455f843b0f99032e0c180810fd21484040818301961bec3dd831912d91eee7a386ab0d8615ec0b4927c81971aac0b487bb0302148404081bd0306134c232898d132e25b428686890a4e1e5c79480cb242a1b4405d86091d12263c20d831904ee2dfc5be910e8197134c28685270f323a4c3ba81690d560bfc17a82f7050e032c4c7841b077a254423281690d56464c85b80870b6a0d1c45c88ad132122e623b909109b20edc25d8eaf18091eee04081830f761fa64c6850d12fa06444cb47bb8a4202040c184d30d561eec95a90c504221e6c3ca898b0b4a1fa44cb47bb810225440c08521010206f40c184d3131a25b44c5850d0f7522de22691da915b31e47fb83da911f2a140c88a6e90ff2a845629173157d206e27090ef02b11d8e7748ad28d7f11e48394537846e36f225bc3812051129e0a58208877710fc10843918cf23d221afce990a11060e2698183042239c404083bb03520d7c2fc836121da0e421afc41707e60fbc1df88ad06be0d4c481842915650d7e1af89088777060c0408521030206f41dd84a709a608447388ad12502109c55a8763158d129e04081830776134c25392811329129e1dd84d303060844040898b07be263c2138994877706042908081037a134c0c182111ce2105c2fc8f690a0a05f422289908723242421f8ad086c314dc481843f15710d7e2148ac683071afc35284b7070a0e441af80811d4a060c33c86c50c0a0db48f491950b7e44b4626418389a602041af879b072212dc35f8ea5035214dc1b083bb070a1dc43ca87991d261e5c75f881b232a16fc34c8a1d142a129c25188d31e9205840c18395055603a4644481b86be0e448f486be86c3136c118812906c2206c8d6817d0b4a46540b38165112621fc01346bf87760e443cc8e930f2e3ca41af808109a6148444787d30cfe191c7a486bf104922ce1f883f3077e11c235fc119068e05f40b291a30bf217fc37d92591dae1a1434686be915b10ec2108906911f02043cb8f290776223c1c8835f09b608c409483610682209443f8ee2911f225c82e886c8d7f04e48cc43bb86be0e441dd831d02d21aac17b8fdb0d2204e452643bb8d5612dc1c283910f361e5404084d30a420eec37d8f470d8619e430286bf1fde052c378926487771aac25b8385072206a43cc8e930f2e1de404084d30bf21b1433c8fef023204a40938b631e920fc47408909158e0eec870488b8a92156c342487f80e2408a35fd195251514de21d8439121912de1c887991d261e5c794835f010214dc25b86bf10fe47a433f8a1c90ff134c8f48a1d1e9204648f484d302fa14140b38a1d0c8e0d1c1f885ff0bda1814112836d03b208a235fc4b701020d7c3cb8f29072214dc3cc8e9309a61afc3e9850b0cfe121c423c1191eda209650a905d144520862fc845707d51f4e569905d15451dce23d86848d7f487c55d44b786be0e4409c81690d56) (ReplayFast.packedGroup 6 0x2324bac4b312e90d968fe836486bf06b41af4a838ae20d3c4b0c961037d024e26c809294eb010c88a49dd8dea43424dac0d3205d25e67f584c689df134c34484ef09ca1f624bac0d31d5123e60cd81631e4121ae0cd813501c63aa21fdd01b07f521a630291ae8dcf433c37344f1883e13c223ac00900ed041e5418979020e1ebc4ee4107936a15b454c8475025247544ee90ed150e2cbc53a810711f2134421d821110d21e5a23ac1ab152a1ebc4ee856d153239c43cb84751fba29d4434c4e9247511d62b684751531041e083886910d626d44ba89dc936b2a3c10f85210349041e0d5886910d6031c08389dc8f8f06ac0bd40c782c6031c0bb4107a27e2a648dd8a75001201dc434886b12e6041c0c3c9b51aa647f2083c00900ee3abc33c816110d221ac54a850b03222a7400882ff02fe04643e380c30a821e1420b8ebf030e02ec0834eaf9e6a3dd454e9173152911d608c812908e93a9626083b09d3718148234e87a4fe0fc2161c1cd03920b0a4a9c56312a53a060b786b106460bda73ec19b1d5139e6004821e9cdf0cac07186e90a06141c20a84c30331398e0448e9681bf04dc06f475f9da2174c3af82249caf11bc766847085f707340e582fa9c2711ec149419382c6064a6fbcac3043e27b26dec8cb043e24126c6cc2d01d22ec26c2cedb016d360e1c691549afb14748d04d7782c620dc41a8e989a47027c0b180e49a0719fc0c14c058392072c13a45d58a3a1b542ea492d9c821a5c71b492b853a0ac46bf49098ef23ca47ad84a30d9522f634485228307242445e81ab1ee2060a494c1ab1ec124760048f7091ff10cc29448f79c3a0aa41558d9707c2340a466c313066d116e37c845a8307301446688f711fe242449484d31a4624b482e87e30f3e060c48e9079125524a649488bc9a47252c4844929925215b44844c0591ee3d7c484492b8a1a446449548e982de23a248acffb0ab923a618f8e8c91b306847b5453588f6131a1afc4df0a69060e0c1890885bf0c94602418386be060c4958d23125a22f42b6892909a623fc0d582df0f5e233216fc2df0b4a23dc48a909511b11fce09b80731d2d139e26986890b4a148c273869886bf05a489188cd02f606cc00489288307060c2fc835f0d8e1bd4484435f86be23a42fc817f2162092a1afc60506be1fcc0bf817b0a0a141c1f883ef0ede1fd622b92a08fe70d7c0c1d08d030624a21afc35f0fe624a40d688bc8fe70d7c0c1c183119a066c45e435f9a4618143fa87f302fe05ec282850707e20fbc3b786c3254211541d1839f0df60d7c45e4d6b82d23a326b1c147022204ba691c315121122e60d088b899ef419c37444a188364474250879699c30c1c1124cd599aa334c1598d4c99ab0aac1568cd4813b171404e4607844e181a65ec2d71a860b4416c8d2085af0b4416b8d2298f317f41f94c4f84a2463261fc0ed185908d611a8d6b049e08e461f4c458c6a45fa621c63322fd288e0178a2300d11d2e39f874b03ce00140e14c41821a042c0bd817f00f601bc0894c1388ba304c0bd817f0a0a01041f64c13a44a4a9218bc317002130160a080e316ff058c0cc4b65851e42ea5b1c3251f952cbe09481ab1fb92cb6824847295572aac5968ce105423612596c2b5053e33da555cd931a020a94707435f83560d7a537cbf9071a389a526c3790769290e31c863f1cc528ce0e381c90401288e8c481be942f2e8c3a085790769083e1078a0b9e023bc2502c021003e00540d787ba8fa31d0c12b81d68a47134c2d285230fa21a62501ca031bfa18dc6fb4a038c7618e472b4a018cde0a3a4dac1a920c126be024802b01d201a24d4c56303ca0d343b387388bc3178413182528bc300fc3a1826304ad092e12585e0933f13648ee49899312360c1548e0c93130a5c14c8d9086bf054c0ad8127097212fc09b835e93032cb4597850892ff147c8d34975818e437a4b9c127228125c6269821087ff1de479483fe92b706ac7c441dd80760772048c05503f60242125c24b12b608f411f8c8a92b7092c63a82491ac5092e125824d048231aa2f0c95b0bc231041278d628bc309142f0495b9aee313c1218d8e91c3167c47048bb8d4a1bb436046fd82c606740bd411f8dfa047a3c6c50d086a14a2250c5130a1a414a1fcc4a107f21e32423c6910dd10ffe20083ff0946406a418c42911761e5c418884692b306cc78d4955834239ba4a9c38d0699253e128831a9247039c1b08ab7087a2b52461c62b123122ee3bc8ebf1f09211e294821109ca211a24dc42901921e5c24d48b98dda3c4a45bc4cb1e91191e2658646915b13348ec488f89c2479a254c4d5095121fe2158f8a8f7744147ac4727a51e3c8a373d03f0dcd13a60b08f291d7e1a848da449b818210a43dd821109d2139424d81870e4e4972423c49f0e5520c627485288e57030439583fe904b18ac351481b818210a43dd852905fe1e5c3748ebf0ef2182452147e989960aac15690e28fcf17f41f847d3885203223e6c43b22651eee214852901921e5a3b1c65f0cb20fca391c5fd08ae0fba367c62908291a8e190906a89e73afc79486cf0da213cc8d9466b84ae1d0c12945e1848e31122d8c025002604ba28bc579140d120e0f68208872342c437886c486eb42bc8ef8efa86e7304c07a8cbc863b15e40fe8f5c831319e43d940cb8996))) (q (q (ReplayFast.packedGroup 6 0x20606086ab113e020406083090372030448e83088373004c2a491ab043e22743f385f910a23bec59b408181023dc4060418b89623e92040c0c10942062c06086ab0102227c45340818aae1544316818b0102030440c81b90c1620f445441b98a262cbc8d5418b80120c22040c3090102062c2ab855101820c2c31681bb037206cc45441bb8366229a0dcc0c10bea20620c5c5570aa20304185862d0612060440c802100361bdc8d58081035e22a445380e5164a1fda060c309031603040dc83370dee06ea19bc18b066e21f434481b901820c2440c885b0dee1bd443c887b09a6109c305821110621e5c3f687791e520fec438840110150cde0dc86ef018106ee04088788373062c43740c1831621bc184818b037221e406080810d7d03060c581b910f20c2404080c1031606e443c8819037621c4232889b255621ca0ddc0c1031606e443c8819101610841a08d5b1aaa117c4398349046221da0dcc18b0ada202a060c3090302062c40c8021003621ec19b887110ce169439381bb01ca1fb406081b9196506ee0dd855a8e4f062c19b830910f202042ad4337831621ec18488190e4e21e426980810d7e24ac43986110f2e3ca418a833710fa0bfc866472789ba25622adc55b10f51afe184818103162064010801b01ca1fb40608cb68ab721c443390c6837306e440544238efa1f7c21143098d7e1ca43d7818b1016067c184855b0d561c9a394c6bf0316218443746bf804a004c00d8021105e20dc0c5883312521ff233dc3232195128e20d850d093a128c2928fe51eb517d63058513970646aa26ac4d10bea1de445143fb8c160fea250c6b10a3a1afa22dc6a1203d062e250867b0a2613540c5821f103e06cc22d8816894319ec28984d50316206400484d302c21bd45988d4f059e155c01084a1044a200c694822b1a7512864ee87e70d36128440b467b8cf6144c26a818b1032208c40f842712e21e5c27488071296209a33dc18b1c86222c0d986f71e95144e0c58863068208c426a818103162064010801b01ca1dec2b68513018206ac1a08231059e156c0128293111632d414e8cac8a271fec3fb9173030513560c5881909aa19ec3948e7d1082144c42287d90dea1e8a3ecc42908361fac44d883a8f470d04118883f1cfa210428584cf03561a843448f650fb11dee1a082310ab615243428f348e531ff433dc4d503161bd42dec19f119913560c5899b09aa20a426a87fd103213544208843084e062c0d588630b7a20e443384710b4a355a2dec013004a008400d9095105d144e18a818a89ab448c0c5440189c247ac2de43fd89c235f21fcc471209d0cf60a08b7e85b737346f1822f1c79068e22f8c78831721240c587f110260b6c41b81a3136a217a16dc1a900ed0b568db90b1238d062e16a818b102647a442f418b9032225421588990d42182c80687e30f3e062c4b888908317225440c88990c161a8480687df0ee21f843bf87c105b622043f1872908560cf425283f902c20c04060818a87f320dc0d0903310bd0cf67ad8401110a03043da81a1106d0b6e21584d50b4a0dbc43f42d59032004c00d8a0111320b543bd88371aee06840bd42d591321a2416783410aae0084448842909a6208416a82251a7e39cc40942d589a610a434486a10fca0b3c289833d0ab6009411387e70bf622141de850d0c221f6491887970f320bfc41b87791212217c4bf81410d6e2dfc05d83fd227a0fe444082db05aa16d41498e0d1c16382433d87a2904310a444c86a1059e144c2ad8025104222141de850d0c221f6491887970f320bfc41b87791212217c0a08b7f01760ff41fc82db05aa0a4c707482191320d041a287e710420b3c2ab8021044a10a41a08d3f910234fc285888d1a8708c44094d3f8d421f6489a82ff0f2e217c79481e91f5a1b2a3f3c341068a1f9a500c6eb1cfe217a4c4c4cb1d290b5e6a182d71a7d24ae1a083452381228e3cb8610846b46c411a48a193120ab4495489f8a321afe0b486be90c31aac430488982d20cb243ac1190185206640c888890c3147c0b786be9033206441e88a102d228040bd483d8a3246aa40cc83d113e0d0440c483d90c221d44a588a308fe222c7af8f13107a1bdc8b988a09e271b0419d90e5035616c20eec1ff03b920661188818940302040cf883c8e8f17dc919421586061d1c10a460f87ea183a0aec6910df504f63378a011dae04f4012815c9dd717148ab460f8b8e183a065c119019521fe43f8f9c9db703ac5c44ecf8d424014795912092eb25d478d4eb59d6a0db2762c58b041d3ad675a856d12b9108e1b784230c163f7c8064eb586da28ee37b8a3a9d674acc80c42c78656432a144c68d05120b1a73ec4df0df2256209ac1351cf93abe8f092730fb93aa688990ae91c3018447048e3a0ee239421688e2840f0be4337820694bb06bc19d428f8d160a3a4a9c02f12a506560cf83130329295e52b842114b9295e52b841b14a11e4628486a51d4518363c8860c9aa7136c79b4d27844e175a690c2271a1700ec0eb4b2f8a32147437d4a9d807a213254cca99046708cc68582491a4108ce11b82331a212a661138a990de205fa54cca991a4e08dc6a54a99849e08ec6904a8f87aa2442543ca8f150d2a562bf8a0715f92a3e5478243045a3482547cc2f045630aa543cd1d185a08dc695408d870a) (ReplayFast.packedGroup 6 0x117c77344858a361a4c24246e386860d1454546af8d5e1b8a656c14303de0b2263ccf7f24f5319e095804498cb2bc435142fb82de0c7c17d9020922b1ad448a4c63881e020262cc08121f9314e283915e984b17ec86e4c0788863f9a301c60322c1301611d8de297cf1a943744b839f4a17bc7bb4af18c560204788418982320622577c5fd0cc52586350851512c1095612a8e8295db04dc0ad4add9cd611ba55fc5030a0a0bd224fc5030d81127676b8e4085e713a43cb83bb093e12741794aa984ce0422545c415010127d62f8821b04ad095675b825493472afc4d189f5033e268c7b589f493472a2c6028aa917062bc45f38aed1346060c26984e90f2e0eec83c8aee9347268c5458c0515522e0c5788be715da478c4338aef15ba13447984c059ee22f9c5768abf033e00244fa4beb8356353a276c1a10a7113ae27684ea97cf268c2b68abe97072afc4a58a8a96db17ec74144eb89d640da4b0c45b077a3aba1a8c96106a12d7e18f861f22152d665ac8b5f047a08fc6474b5f9ace37825accd911af6090c6294b5799ae0ae46bd46958cda1a525aac1b501992d4e18d90af0d8d2d46025858b21b12d3e141915c969b12bc25885a08a6f08ec6f1853718f52d2e6db8c73046e376a5a4cdd718de08dc6da4b43845a090c6e34b37871a21fa11dc23b1b9a090c6334b338c3209ca598c7210ea52c761a18345081a0202532c6a90d85296e0e5861894af18643304a5394ae299452d842d14a5186630f80810c312c666dd8b19191e08b46e54b19848608ac6324b1196220aac14d8dce962333b414b8cea847708b41158c90847308e45af8b19046e2d2a11cc23916a2090c5884239845a08ac58e422f847208bc598822d04752cc61178dc90486318a117c245048e08bc62e4b2580760c6a0cbd009032d2c3e26d8ade941304e45044adf8bae2b7a582c22d19d60a746784ae195c233a414d8dc095c30acc14e8ce495bf3aa479b4a838d4e3f343544a4f8a8a151c524cfcd0449291e0fe8eee940303ec077837293bb05a417b49cb8af216e2313c6270d1e1a8a0c5c18b1e3526d6356866d0dd126a64ac817a931344a48ac812e90f3262443c8927042624a243cc879131326a469e898905520ab4687928d1a8126a614c829d052e0a6c6a68d11251a334a4c4cd3d055633424acc50721b524ae1788e6905ed24a64948d11055e334a494c2a90556333a493cf4f055a0aa468a49098a0a49e243cc87919aa3b5c007925090f300fc59c85470e810b5e16b8cbd10f20b4c68f4815826e205236ec5030dba10523b4c569113e1da42f248d588160662466c5ff07e122a60a083252041229e8e38f1725051f6e19187da914718c48bf489f8ad200cc1a6489d9a622ee407a8c329137019c39bc73722dd205e40b870c912b1594732488b8a86461a440c605106521fe015924090fb02047bc862c90f7244c6ad42d997d62f5416c8be68d5f1ab43578f11220121e665e8d3c90ef07240e5827290e707c41654871801e023a433c1b523a1218e1368dae81a70504069819890c311f47094851a3860202424c0f5017121161d18ffc908703ac14047038e060a02420c25d041120fe1238b6c907b15a441dc6350b860f642f14839a50e457240fc2030589206623b84b509564adc841803d076d1d9e2c68ef0806b361401a45418eda1c7405c427d84fa45ba23cc0fd24b50af65a78b4910322ccc28084ff08f611dc23e84b90956207c17b82f905220af41828b43161e209c08c8823007e04bc58287d102b606a407a8209035a060c156847912162d4c2a0838b0ecd208e280847708fa00ec097814b02f5207e5a7847b08fa20e23b3cb4901ea00ac41d8b550096206459981c700d21c2c38681c50ece079c8b785870a762d641a68823103d11e640c8b33038e11ec23c84770e0a3bcc2eb8ba30b6617c412b483b8096206459984771f9e1cf43888069070a0e347798b5290730a4c14b8b4c906700f495b482f8aca162c2d348298c760a022ddc5730cb616ea3bec38d0ef9209e280817c904711ec23c8573149d208602480ef00d1207e1ec8b5690330aa45a748178e2e02c2405d1670e7a1c84062480787160f5446a85b5122108ee1158c8a8473201c11d8c59047231aa11dc24f047636ca403cc751b7208dc6ee47ff887610fc57047fb88ee14223fbcab70012278a3f8c4e101123c623f6c7ed086e10cc48b47ed922210fc56f46df89821b7c20647eb8fd644dc66d82b119fd1fae89b82a9055a337a175c5c7013645bc78081c285d30bac17447e7805603dc03447e58d1a301a3efd1fb18dd1f6e0b78a468fb3157c2c4852b201e169a3d1c6b113951df601789a88c9701c43254037806e2a0a3bdc23f229d1ca62868988803f008400f43518ae20d4204ec22f0139037e0cd80de812300ec04841f3864e07ca2edc0a70bb50a1e60282868e4f13ec3ed46e788561ffa228c4cf08a11b4e3758f448d7f002c725401f803e29221a8c03706a1185e0d583308beb07d416545e78ac60f64288863f0ed2179a2adc56b1cc9155e20d89268a2707640eb8545001a0892250cc25053a3072200c56b22a50fee25c85088707185c1c186350c7235721c1cd350c6234ca19bc4e100fe0552184ce650a7645920ddc385070506e673a84c51e810306195862b01c61b9c73786d319ed)) (q (ReplayFast.packedGroup 6 0x1c5476c8eed228645ac29e85c90b9638fc1a6834f0b1e1434265906d0f2e1e643ce878f1d261f040af864502fa046424386790d82140c7d88791089a1fe20cec38517f203d40a48e3d00660d1c71883b307aa02e438c87151db23bb41a6853d2286373451281518b6a0cd20a4c033048e0f642a0877a80cb32446f180f50066364c62a81bf14461ccc0029174809f32446f1819d009e389c77b8ffd007a357c6c98c5523fa38dc01885650e661c6c5ff81df198e38c407f9024809f06746f18c9100ca0dc424e803b009e043e113831a809f18bc3068e310cb6194471b8e3f009e1c6438d873b0ea6043c140411f81fe023a087c03b01ce03ac6638051011e07ec055c7671b5d013e2c4803b006616f42908bff198e014407f9025011e11ac0fd84071b5e013c0578f0b0501013e01985630b7a2ddc5ba8b7916f6353c0d5814b033605440a48d01098e1a1c41d80ab0f1a1e5c02791690f4e07143b3404f83820cfc268838706921e2c027810f023d20ee2de872f80122792306c0331a7a077c38c87151db23bb43068e370ac60e241a6460d8c9a313c71f85119b9a026c8b5449d86e218bc6f18c55072a1cbc3a7827e872b06fc6c9437180ca32440ce8de30b7a14841b88a251b9a08ec24e8e31072a11ca24ec09b006603e40ef8d5b0e2a38dc77682bb22d638fa1b8cc910066378c2de85211b2631540df87330e362ffc66381df227238c20efc0f91a7a02e2032cc91006606746f18e3d048e15a41ec849d1c621444317806506e2039c05c81df0e390dc671e85691bc6091c01985bd0a4211ac1b88cc717fe1c74014883b0c3e38fa1b8c03b00a2445c0ff808e80cb144424e8e311922067403285bd04b60dc41cac1031a9d0dc671e83d91bc6091c52884d10c5e38c42b4852111ca11ac07587cd07ea331c3cd8409222e1dc471f85a30b8620ec1ca87b106e21832288c49d1c62324471e83d90ad2378c1238033033a16f4290847301ce03fc08180b9198e05fc38c809902323b648aa851109a2142c83687991d26238c24342bb8b1e0aea471c6790d8d12766488e3d07b215a46f18247006606742de852101f2190462180b91c7e1c6476c877b071238dc2c7849d03ba32446f18e3d048e096c30f8a52893b297c12d82bb83fe3eda0cec8e31c4e3bdc15d8bf91bc6238c7138ef71b2631541a0819d1c621274648802b01ea38f420087330e362ffc0578cc7013604046e6817f213a072c020812521f9238e0ce8e3117f2378c64888e31c7a27c43178a8f8cb6194471b87ad1c7d27c66488de317f206744718e3d1c62127401580f50b7a148423483f513e228946e6823b013602bc38a8eed0e3e45ac71f8409198e012406249f199222fe40158de31b2631542b88cb51cc92446648802b1bc603d46c98c550ae244ac05c48e39c6200ac07a85bd0a42091c2b483d901721c6438a871d1db21c7c0148953107638dc71f865508d20fd42048cc700920264062419d893a32445fc85bd082e0424086819d11c624447138ef7057627c2537c0050fcd27c66c9862f082e324471e866507ae3b4c13385c51b9924461c583d5001227c2471c0d515c912766f18c9117f203d42de852111c6127471884730cb619443178e371c7e1eb47138ef71b263154426d16d0ac91eb607a91491b9a00ac1c6856322d22d443d68daf0e2226bc12f8cc6893b378c64880f51222389c77b82bb8afa21346c98f17001e3fbc68082bb093a2aaa3adcd3f08661d6a488c38b151d238e6488bf91bc603d42de8e3d048e350431788e31c6224447138ef71b2645b420049118b7a2fe46a08247005603d41a383d90ad2244405c8a6f0e3a38dc0148655107638fa471cc911bc638f412380f507ae238c488825b071633c26adc3891ab5310e05c8edd1885356e1ea856322a935562af83d91b05350629084731c6203dc1eb8d3f924210e44884d3d87ae0f5471e8a9d1c4d34a61eb83d91c62347e1d18e269a2b099c6634d0f813203a40574cff81ea324267bc5951f6d33c677b8e2699d70e142354cd7810e42dc2da90f6934b0c1c6b545bd934a335c2de4ce9838a3c2236ed1471b5d16f64d286dd064a3f2c2de89928dbb1b744d24ce5998e378c0758c908dbb353c0cf8a808c37186c36e86e099bf29bc71b4cd78342353a571d13b15c610bc5744cd5885e247a060c16301812bd610f8af4951b087c5464beb843e247a4d2cbeb134a33468dc893a934b33445f58d4f128a39e44d24beba2b22fac6a789eb1cf22b02669c9ed15b20c045534cd18366353a65ac0d50e6645dc66349619df245aa305c9a5043e25122fac23f1a21075e68581d7007e054a28ac6930be913ae20e896089531ad465a44238d12182c211836f09d5108e34485150b4a108c1b784a890e71a4c43948d58a3e2352667cbd901d232e265ec84d04b529362f78e770b66293265bc1ed166532d684c82f68fb318c43ec4b1d963a44325afc54321652a0e0718b5e9147157c451489f85de2a0a0c5c6ed0315225601688948ef70f6444f40d3864a034a2b2c5650ef5007e00a801e98cf136c6334649858619220b6c1a902d91c9e0a787268bcf091c2f340c78336031a5cdcb9b1b1a03bc76d468d8d2613043469010974b03ac5d242d58bae0b52345c68b0e490bee7f582fa8bab3b242ea91c4996737940758cca9517) (ReplayFast.packedGroup 6 0x378c1238e37079a228c3d887b7038a1c6c055803b008e0f3402a81fb023e023c66380e7013202d20a4c1511bc6052468f43878b0618621a6c029066b07740a8411f80a2047a15dc3ad0575090666382671b9a06fe2e2908f0e9502762e28ec3013900a671e8d93192200c46f182410ad6011c1e6855b0e5a1ccc39a8eed0e3600a47758bff188a0e1a0a8cde3008e0f345fc8151090e06fc19a8e3101f6324411d834d1c6e0e3c1eb8cc704be21fc6d743d78056026440b89ae869b2fe40238de302a2121c0df8227066a38c4648802b047603ec1e68a471b5e012c1a68e3f04ce331c04c80b10e321cec0f0434d81f618ec141c28322dd0cd6113857f038e011c1e683e91c4e324411d802f01ea174c19a8e3f0ca2099c6638049013202c438c87151db21c7c4a98e370b1e03141fa826510f90cd60238c9101ea0fa4713802f07ae38dc5238daf05bb012c44d41bf890e05445fc8de3008e0f3419a8e3101f6324401580b90e321c5439d870f1dda0d342088e37071e1f9c16e81be8823011c0a884871bc62fe419a8c9100560f3471880fb01721c6439d87151dda0d342088dcd228614fc24e8daf0096079a24ec64d0b1e17342bf81c704da07f45eb8e8f04d621f2208c487008e05446f18bf9066a324401583cd1c6203ec05c87190e761c54776834d0e3e09441338cc70212012404c8eb511d60b7421080c4869b32445fc8e3f22de36bc2888e3f1bc62fe471880fb04a2097c663810908220fdc4734335808e0f341f48e27192200bc07a80b90e321c5439d8ed91dda254c71b83351b5e012c8b78e3f093a37348a1853f03cd0cd664883e91c4e0f342ca81fd0b760e141a6853d22860cd46e6448782a22fe46f18e3d1922091c0158047079a03d405c871d00521c5438c873b1dda3bac6e683cd048e121c71f849d84ce331c024826103c236ba243cc4522de228c2b485671b5e38dc7138e4103fa010c928446b86660db20a8cbf91bc6011c1e68d93005a11ac6488c55122203d471380b907d21c6438a871b1c621cc439d8eed0ea6454c29d853d090e38fc0a8826704c2331c8b28dae890f03d4414446b97f2378c6c9802d008e0f3471e82410ab61ccc38d88491921100601690b911290f5e31c87ac87a30e8477b42bb8caa0aea1b8c643169d0d3e3288ff4867f00bc2b1882121ae45a2126c75b038310d43ff419d8aae2482032c76522dd013e0778280808f3244027838500ca389c1268047074600f46af8e311c6e06744a78dcd0136378c07c8643180a0a043a8874d0f563bb40e1853d0a7e169a0cecd9318aa019471380471abe38dc648804f074638c46f180f90c862132023c0651c4e09340ce80431bc6253c11d8c91009e09340328e27033a010c4a78dcd01362fe46f180f5038e00ac1a08385067e38c41d08e37015e1c6438781c100d215840238e4117a23b8a19fc19d00ca389c0218705009e13640e38341082e0cfc1db837b1dc62f44496433f97f232446f180f500ca389c0ce80430056093402783850b7a0cfc3a9834f0e321c3c3f3804b0e8607f46d7434f817210cc140419d99222fe401580651c4e013c1c28de318aa03d40ce8d931cca15bc7208bd1155619bc498433f80561c6c3888a6f015d0b760158d0f24ea2082126c0651c4e013c6488e3d05ba0e8c6af8d291c6238dc31e824d1bc619a407c8921010e2e8a126ce371c7a38c431e8c911b26093412d866914bd0b7671e80651c4e0d04027838519222fe401582dd038e010c3828de301ea091c19f8cc7069e38c41d08e370c7e157c5a88daf00b63b8c90e80a104ae175a1a7cbf91922013c0328e271c7a0b746f18247067e331c07a80430e0a071c0158341070a0f5c05c87190e1e175c12b87e70142011c90e8ee2867f3244015804f070a343c38c870f135d0b765fc802b070a364c1268de301ea10040cec7330e361c44057800500d101960278c9100ca067401d8de3029238f4087804f00ca0e140ce8c911bc6052471e833f075a38dc2b184170b7a14841ea8dcd01360b7466380ff06e238fc8b587450f5645a216ec5630136077c1e8850d00662dd45bc8bff0e321c5439d8ed91dda45741a781c322d62dcc6d7906d0b9238fc3cb826b0f1e0b7470e43d58076253a19fcde3192238c407c833f044e30148c68a251c6e199c6ad82670132331a19fc3d501f200cc19f80b90a7a158c38a8e371dda313c0a8d1431b9905261c28d290ad21dec12381490ed60cfc0ef80eb0f6e38c404d8cc702a2373218dc09906350e1e71f8d151b9906760328c910066013c1c285bd0a42364c2b8819d1c7a378c62a833f1c620eb471b85650e661cd438d879317fe45a46638e3f01fe0dc632890d4867f00cc07c83d5148a02e218dc0ed1ab5077e0198d85069906766c98033070a34a43bd824d0ed61db43db871d017202dc04d80991b9a331c0a88e3101f2378a0a8c3ad04ce38dc4518e3e80cb0d1c027838519222fe46f180f500ca052471e819d180a28943178a8f02a20eca0cecc91009e0e146f18bf901ea00cc0ce8e370ac6070438c8bff015e331c002809b00d2373438982670f2645a471f41c18f561c3c8b48069104238fc0dfc04b10c6331a0cecc91009e378c1c28bf900ca067420b80f5029238f42bf81c7006616f45bb8b7516f22dec2d1865b144a373404d80af0e32))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5fc3e181830232105c7f647ed862a0604852919106620cd43f684d311f623c447a850d1f910cd6302817b23e605fc36287c31d0e096c12b92a107460e84420928c8383070419a483b89be20a478e4431860a277219ac33515ce10c457947cb9f0e22b23dbc7b71e411c6e3e5871b01de03d460a483982fa17f43e1480591423cbc3f544a980ea20120b9c17305eb1ad40b8802705ea0a2c254482980e22bb23dfc82909860dfc3df48298f02105428281de90431ac40b882f6902f143428589a2900f1814743817b02fe12447d747ff834a24823f3c4330fcd1fe654689da8fdb2fac46747e78a1a43ca153ce071b0e0a9c70d47b7825242443db47d7801224e23e0c977126e22c44bd82f312d51ede4478e988f5b3cbc85e828c8cfb10d433e42e58eb20b923d5c0410ab51e766f28bfd01ea325210ec3e904b505ce0b9801d04391e4651489c48f1f3fbc335803f04a51e2e0d289a6854b361c1528e068ef719e4273476d94b6198a3b5c2471bb11da682589688ecb005c438467d887e27da19fd28d067e054a1a5c34b0cfa191a325c37f0c95065e18981968eb718c46f945e18bc204123a9cbc31a7603d461e421d843a24aa2e4c2ad1179156e77b8cbc837306e42e48e80815708b405544cd899a3e621a1c901108905ae1a1816a8833156c20c433581ce0cd22b8c47d0ae10a6615482988e9700ac687414382864a7a3a4c24710791b8e07b8806850f1b8c143416da0ae05b23a2c3d90ed11cd6114926d04951cce00489ee8e6310a455e472d99de37ac2408e008e3f0ca47e5471d887610d4558433d86520cf238dcba517310b8635082e08e1308648fb47078272055a381c4df20c51b7e03b89be8dbb151488346878a020172334cd2d186203d45da4655937e45c450a44678d42119a322c60d1509171e48785c7119518368c089d68b9725f4180893a8b93099c87841978276065a2e3c30111f9171607980f9170916f607b8c0c8ad727bc10f8ac485df0bbc2b545bb833a24ba2c4c41f086a2b2216dc62b0102072c16d40379a8a00dc688441995ca2b9c579841915f115c60b285088adf1c243af456b9c522fbc1c68e1e8ac33ec433b8e768ab72b6c571453d8ab614f42b04567845a321a2b2c16311110d0e1a1834518c5156e2ad8c0e8ac332e40768dd88ab731ac0798c868aaf00548434541801e0a32202c4050bb514f607c80eb198514ee0bd8f7116cd144659d8b5d047e2c6a1eac3d502fd134660f8c850902323a24ecc6b01ee3762243cc1f053631f2235c40d0dbe0df480e41519eee0542208c233185d0f5e3008b8287ab05f40b181bc84d707f41d6803b245505260a4826a872b131487c41e78b1600140f34387870a11ca04ec63501390d3602987d6867f00ec92841bf809606fa19ac43d0fd90c2676f88a285df0bbc710838f17d90bbe1c4838b17e10abe14c8d7f0536336a14cc299055e33ca09ec1cd02790ba62588ea485b7099435742bb813203a46aa426b999e31aa120c1c7070d08ee28f897883bf3fac0cc40b981f603d464340b585de19d414a40478132011a001c0b5000602e20e1c0e5016e1c1a0dfc02b00d105462d0901c829305245c880eb173d052607780f5181d02de02c80e4813b3c348b74097870a11b2047c38506cd01261c6833e808f00ac07480968063012407880c48053378c0a88029011e38c404e8031007615fc0a48e370c86011c11381db03f636bc648823b01f2099c5a78cc6808f378c0478e31029238dc3218031013a00a40a88047079a324407c81bf1b9a026c05b41bf8afe00ec128826703b6331c0fd86dc82930cd4018cd9318aa378c023808f1c620f340a48dcd192200c407c80b90e321c543988eed1cca14f48ab4149813a023c7188de3008e0f34648803101f202e438c87310e76099c6638261061236ba04ec02902a2027408fc227164a315204ec08f1c62378c71f8047079a047c04e802907aa054208fcdcd0b8e32448a180f90136047c3a4409d813a364a05bc703016902760478e311bc638fc31d8047079a324401880f90e0602e204bd167250e02c2047c151013a00a401d810f005202742bf8151008e32441f48e2700660f3404b8e3f0ca2173415d8e370ac605246e6809b016e077c38c8715070a1cec77681c30a7e023c7788dae811f00ec0e3805503f6166c047826b088e21f20a4c151013a025c71f82bb1c6e00a42bf803b008e32441f48e270066378c128826703b6331c0fd8bff107236ba04bc029013a05440238c9107d2389c01983e51bc60f345bb8b7b015637342e98c4f04a238dc31c846b05d208941318097198e03ac05940ab8136258405b409d8052011c1f48e2718aa027438c87310729027604e8e3f0052011c62a8c9107d2389c0198de3079a2ffc05b8cc7013602aa04ec029008e315464883e91c4e00cc6f183cd072a1cb439981c50e362ffc05b8cc7000a026c6e6825f22c636ba014cde3008e0f3471e834d1c6e18fc2af80291c62324412380f9029238fc04e8daf0b16451c12041498abe228c62187b70006047e38d80b48157099c6e6409d9c7a378c1368cc704c2373416d809c805338f41a68e370abe378c31f802902a2011c1e68c91048e02ac71f811f1b5e162c0df8dcd04ce331c0759146823f07ec162826104ad02ae71e804702a200a41a68c910292) (ReplayFast.packedGroup 6 0xdc162818902ae02ec19c812d02520c4c0ca82a9115e25741a886f512ce0bcc7b0895e86a32d4c68b403786720c4c6a786f508420c4c19c8157017635342488d45216234443448129058a259c01b83510a1a148a210c3130cf21a5c49385171a910ce6189817e83130c4c0c48157017624d47ba8129161e3f74340836d12b62d92189c18905ca24d40d5836c832b06541b6430fa20a061a0cac19524910b9600482c4832b06540d7836c832b055c05d812912ba06547dd8076832b055c05d8129126a06261b68157017623e40ca416d89a622920abc36d08fe2cf40c4815705ca05b4162850b03223d8451e418985ca0c3c09c90951d2e342c0c482c4861f055c16291731ee2257a0abc2e51ebe05b44e6830f0f323a4c49a82c50272138443a8156861f39c416242e5a32228c4162850b03223dac4e4416d9ee23eec172816d058a237c51882f313920c4c19840cb96d2032c55542e5a4720b14285816d0d1210e426582ff21e60c348dd8a3082db0c3c0b682c50a161b247b882e4861f05b40b1830f12b905b60b68421058a142c0c886f520de0ce41868a3088431ebc83c89c882db0b14285816d21be3f7452089d082db0b1429081a514be259c08c8853070a11fc1628fed08761084476816d14cd0b1675a82c488cf18a460342c586da0b140d58964858b25942338a37066a0b12233c965247a0db2222c30108ce401a0cac8031002065205dc0bb1d6a29a20dcc3230371110640b85268177258c1b680bb0f5e273a05dc36d08820db453680bb00123dc451f40bb8d120c0480387e30f3e02ec222818281770c040c8849b05e6205c3d087cd14c629ac05d8a55077e40d2222d1bb147e258c2208a6d23c629ac51a8f7b10ce2952220c94b146905b622387c91e7601040b644258882116a173c1cb21310b2e22287c302f90b2609c85148483280c7028e610c86396a091c6930a9e153409c84db08ee048c58781f505960b241209081103e08a41738a4884831a4c09c847709b607d416584850a32147458682c5103e08042d585ad010610942388b81061a1bea091c6930a9e04e426d84770246090474184970d8a2ce427c859f0591090624980c9024613e43618b2f0976153c6b284f30b560904814449389b611dc09c86930256131c1c085530aa204a4771446d88da37bc6fc86331bf511b6236863d0c6e37fa236c75b1be1116e728863b0c823972220c6390c863962091c4db08ee04e424286930b0e04ac2fd8605024613cc51281f108820b2435e845b0f1242047f48209094e020c236887a88b7089c27d8b2116b62d1c04d820f059e084c0be41238c0a094c09184418c0a17ec064813909b611dc24b8d530f561e2427c8b2f0d81048e09586bb0882136c23b8139090a176c34985530aa21e2426385091fd20e040528122825704e4095444189f626f2208c22b1832120462f43bb848608dc67184811b690cd61868a0885cb1da449a41899252062449342e3849e380a14ccc2d185e08f4613412b89b604aa119c5791d71057e1199131082104ae09592448263117c57740c98192478c4cd813101920a640d786fd088104c606491bf035e49248dd833102320a64171922d05fe311c37e83350a4244943c5815f127204c449f415f82be0b941dd87bb220625321ddc9991ef6260a172c67f09ce25ba0afc17b02ca057c93f8c412006105c7f682e5220a1eec1268e9c85cb205c4d1898309d626aa171c29901922974377922d12f50a6606481af02f605946239209237e25cc63c424d81aa31620e0c1c1049a245c66a892e84230a64155829719b104f630290db12b205f481586c70d4e35a460140c9842228ec064819f02790b0e7d88f54850b16cc10586bf1f3d04f606481ab027a25140648211129606ac4d2813d061a255c77282851372182c4c286050d4241740b0830104ae1f7410682e4827b0844186856d1dca0a140f484cd09a603240d580090586269483c894b127225243fe89470d420eec21f87971e52116c80689410c123f6413980db01c2083410d864b127e143417189430c9204f449e84730b9222f41598cfa827b124c09e929085c7134c1dd87970eae10fc7f687e902323e54171464b8586181450f825b1166074c77986491dc515b606481ab001224ca266c0c90356002426644f389b62e8c88992511aa51226889825a842303240cf8489042224da266c19f1155122610880c9091206cc4bb448980120322108c1ab0191061689189fc8193266c064818522460844220c331066a182a108d1231f7615b44ed41859efa03240c283151f76448c8c88331066a277c33e82ff042214344ec42118d12134c87989d4830b03247dd9123119104c626987e681933eec4cd87ed062a060409880c90ff218144038f7123e605fc3628e87152629cc08c8679068e133c82e8787091104c67be81070fda482421f84d304221e5c75f877902620bcc373919110b62164538896b06620cd417f921509e602ec3048e6b0a0a05e478e864b141d04c63f684d31efa041c21f82110f361dc43cb8ebf062a06048c88a7702c20cc419a82ff152206143e08131094a284c731926715122a5c2d284cc81932bd430288071ee205ec8f9817f0d8a1f0c7438aff1536046433c8417068e4a84267848908821e140648afa8fdb20747be87ed125e1ffc302880702f6)) (q (ReplayFast.packedGroup 6 0x7620edc22703b517ae2f580368bef17f401b4225844e089212dc25b006d1706300803683ab075401b44458bee00da129c253006d0c163b7803685c3181401b41a7834e27b2161c1410f1108be1618036841b0694106890c834f006c0d3420d802206c400881a5041a3dac03b801b128d083603b8c130b8244a44ba820d213a27cc86189f6841b44a446c89fa834b266c0084185a37606bc0648037140a075c39a401180220694579401195aa032401b8305155e0bf40c29123002227f4581830102c211146ea822d1905061656a80c9006e0c1455782fd05fe00a4377832f1606401c3ee87590c2e08bc10682e102c20612117c0c9045d185e06481d6860b041c56a83050c2e26da35acfa1006d1abe47480368d1b486c01b44518632145418c92568037006c5b18106803727b400d86f713f9006e4f686ef13fe041c00d88d112b627ec8a081190a161a2433f8fed08a2105c21d84290b46271c4f987f113f119f609a80d701ba08d41ba91d48c97091465146498c420a846718237183512061508c188563120406480370562092c32486bd055a2d62158c0c9006e120462a84810c9635b4064803704961af41588b588c97192437a86f7019200dc24082290496174c325867b819206bc29d464b8902032401b824b0452174c325827b11b614ec89180091189192e24080c9006e092c11485d3145e14ec8918009138d1926064803718aa12060648701090118f62ca89ca8c5330b41228c368c431884634822b18b5188612182371b61182e3eb898489a31344121822b1719144e9368a6489a32e3c11b8bd28903032489684810a260622240c0c9225a3a0a208c60b0822090c1228c99194e120461143bb96320eec8f884d1045a339c2408dc288231cb412787de87770eec20887de8c1747c4268824719fa388c2408e3a8027004c41d428580260a1217dc01305f5180e0098e548587004c16142e780260b9a17ac01305e905ce00981728bf7004c50645d780261efa2b0c0130ac10546009815088d7004c23545c98026447a11dc0130475077e00981de8b77004c52645b3802624522d8c0130d19161e009860287af004c1eb456d802622a22aec0132041154e00986ae8aa3004c3f2454d80261d1a2a4c0131f5501e600980788a4f004c7f5452380264a4228bc0130f4514560098eb289e7004c87d44eb80261b32273c0130da513360098e7a8267004c09944bb8026487224bc0130fa9044e009811282e3004c0b8449380261eea210c0130c41107e0098fb086eb004c78e436d80263dda1b0c0131e850d460098ee28693004c74c434580261ad21a0c0131d410cee0098e768673004c2ae40278026009a0ebc17f0de2175c74341b59d261f2a00dc1d701062d54064801b146606d40f5801324e1031e00980c68327004c0c94307802620820ebc1b50192075c18343179bf2376c1278c72860f032401b824b036a0cc419d86bd060e0c34402431396ae35b212bc0c904ad085e10b8036861f03e48a4430b86c2248c48542e595c20acc163cb0509410b1612f8104833b0b140ce82c7083e10a457942c78b760b1649282c5084e10ac48f42c5924a246c21f8ae8833b2be40ce843515d50abe2fd803684b31ac4959424d92b200da108c211055d08d60e581c7188e08be114803684033a2c01b415f8026072c8424081a25a0622012c2131e1e2ce2010c01302f605fc0938e988037082428b820080271524009824d01923bec00d802510a200845b78037046a08bc1a08549002609340648efb00360094428802116de00dc040851b068a096435e86b909321fec0ba815e84b3004c12680c90a923bec12bcc55006d093611783411a8508be126822f0a42095c040821f110a204c221835e849b095c1268836845f095c126883704ae08bc44c825710a2223443791731121095e42880210026032401b85491df61cd2126c97f1ed643940cd85b0845f1a9418a80810c5641c442f41978d7a06220cac267031308bc0c3c257006d055e0d6884a819b2a8c54f83491541032e12c8235006d02ee1268104806f00dc16281570176032c4b488af061619ec23a89348197055c05d8f71058a066c0d48009118d02ee0ab8037058a02ec47788af0312231c004815701760b9445740bb806e0b140ca81a90196215c42a8193017639c43cc8e9301860464066887881970b140ca8e2f017639c43cc8e93030e06a4162894b0dde25cc3d68b530195061e0c38475058906560c38037058a25a47cd8474830f00dc0c3819512d1061e1628187017639c43cc8e9310ea292a0c3c1a90dfa4414416882b030d06561638934832706a4187415782ae0db20c4c6a5058a066c47c91d503263ed405d811907221eb45a087b282af055c01b819f062e437c42b885512d2049c0cb415782ae06540c489c8832b0654162800905cb0b140bf811902523dbc05d419582ae25740c4c94b06d9055e01b82c513a6002401b89d312d2055c0c48a610f323a4c162819514b20b948f280ba85cb11fc7e383490f8a427415c8d44832b00dc4b4885510ae1edc05d8195006e25a4447885510ae05e474c8337027228e20cac2c502ae1e647498874831300dc4b481570f323a4c162818901760b9443a817e831300dc4b4812918ce0dd416280091251055e01b82c51ce21e343e680bb14c243b452c403786da) (ReplayFast.packedGroup 6 0x14ec2b9875b161a0b940ba81ab0cf6072c35c832f014e089485181150562082c35f8285201512063218510814f003400e80a70ff604ba218c6f504ad0b968728fef02fa14043af429b84520b94064870121ca10c414d86210c0a1204064829b05ca08a438090e50862090c324429b8c0a08a417280c90e0243942188c5d1b7e0a6c437460584520b94064870121ca10c440f860510ce08ac14d8c1e8c0b207c11482e501921c0487284310c9231aa218c0c90c2e10c4302481f819208a4172870102fe439411b822d1bc60cbc4ee861716210b96064881f01922c6411487af0e0a0eec4d1817f035e060c05682e4894326c4004894285cb0ab41598c1e858f0b9457082c7094208b414d8dd090df339c1168cec90d32d2411682431b85219e3108c7c89430b94250829b18fd21465a4822b18bd2136630884d1911190e58a823d161518de42886370486190c31c8e2c8c6f218c31b8ddf049235e2431cdd9049235ca428c0c910a218e431b8c7090bf08f462445679b8a159c6ec485b82fe47cc38086c486ff0dfc070840e8fe735843f941a58a42069242cc03f02fd1fce3f9883690af05fc0bd8039069121560ce898090a715fc01f81da90a33234628823d18ed21361158c7284a7174c12942e39bc60b8c63d4849810208a2422c65b0495106e20d8fc0905b1b0441686c690830984065483d90e63f840ea83389077176c88480ca9073174c30347d18a1a23fa3cfc7d104510c3e31d830e82af00bc0ab40db835a008201bc0db006d094e3cf80c8845308a41294837869205ea0e6c1cd0cde0ce22e4c3490a1115862e0856088d711ac2e447ed81921fb2416c6a70a9120ae76b8aaa84b7152420f86c2840f14cc2559013211a14648d485db0d5605a41038f468497092c12d454d83d220ac599854d03aa032a415c54f0a8632da405c80b17b9208601f810f07e5207e0c486f104511e0e0d18ef30f051f362fb83f28ecb06c460945c587660ebc02b8d6e89d31b4c39683f281e713a40798c0b01f232aa079c0f3187d16f674487651639001e1b980070f9a16f45ce43df86e63b1c2de85c517390dce1ef8372903b1bcc83f4813847a366a405c23d179117d611e8d988533202c14c82430be9202e14c8d2b04923432403c2af0cc520163dd82509007113c37986649003327c1228c708fc30b841f947dd80963b2c8b747cd8b8a280400345c5940217123c5caa5001227823bfc26702151c26026880a8e0f086c139436186c21ba2161c51f058516f607980ed171d0f7e07883de86e70dcc07d85bc8d4719cc59c4035806600d225fc4ad097e05522ecc1010379144e34882cc88e7472423944e99a6230cc0758cb082ef058c09a819b01ba035c0bb44e589ca242c21b801089cb10d4219890c88db0db4351445b83d209d20bbc37502ed109608b802687bf28041b980e918e10dbe2ec8224866b05bc18f90a2862b0e040a141a788da109431f845a830b09940ef41578ac60e345a840a9843202a2069cf150c8d031e06389bb062a2652063c9952246251c08380c7132a069428580090322489a063c6c900ee26cc0c286c900ee055c06980c7128d034e0c286c900ee058c0ab80d31181061636481a500ee26520abc6c900ee06140ab8946830b1b2403b8f5f1329055e3648077123a261c0c884e9060214343cb849b134e1f344d683df1339031e063807708ea2302063c077123a031c4c38077137601dc0c8850b1365031e03b80c7030a2302063c5210f1501de03b81ab1ee2041c03b81ab066a21e203bc157002201dc0cd800913d901de03b8f71154d01de0d3890d00ee224c06389ec834f055c0088ad9034e27b40b18fa911f20bfc568850b1d9d069e0c8850b0a1a13a45688ac30f2e43b43e68ab882af2b64290835f09be069c0d6820d082e06048f2928915a2055c22a84cf15962ae41b78e6d19a62a9c80387dd0fc2041c749877f24ba1c1c2728f96844f089c2894081844e02020ebc22703ad00de38480368e6b089c39a4489891200da301c603006d0b9e1738036826304c401b413d827a00da391c723006d0bd617a803682e705cc01b47ff907200da3c7c78f006d087610e80368bc3178401b40c9819200da2adc55b006d07de0fb80368ac3158401b456f844e15ba3fec227231514ee113853a8f7b089c3de47f9844e335a3f8c227161d0d3e113834e85ab089c16a47ed98a600da2ddc5bb006d1fa65b680368fcf309401b45878b0e00da1ebc3d7006d095612a80368fcb436c01b47e3844e2d4a3efc9f5006d1f5e1138a4e8fab089c44547cb844e227a3e4c9a9006d1f061138ade8f7f220401b475f844e1d7a3ddc22724d915362a680368f6f089c77741a3834600da3d7c22715291eae1138ff48f473a6c01b47a190d200da3cfc22719c11aa611386a88f133c0c01b466b8cd600da3c1c783006d0e4611383908f0f089c8574785a1ba00da3b8c2271ccd1dbe90280368ed32cfc01b46f1844e1bc23adc227218115661138558899b133401b4759a13600da3abc22723191d1e8c280368e5b089c8964701844e42c237fcd65006d1b9e1138a068da7089c76a46cd844e3b4230bc2270dfd18161138f068c033a3401b433b867600da2f8c5f1006d17be2f7803683a7074c01b45fd844e3bea128c251006d086e10d80368433086401b41d9844e))) (q (q (ReplayFast.packedGroup 6 0x3f45f98e2b1bba039c358863b0056349c017406984be099c6d687dd1c7101261338e38805b012403481dd005901260d18e2300d22fcc3878e3d1c66195c6ee8e39009233140fbc1011a95068e034802d034607763f781888347068c23281f680d301a40dfc1031a9501a6034866301ff0774125406990e200b66d680691c6600b45f98ddd037e331407e80ff0efe06220dfc62f01ce2d3a034c24b1b5a00b40ee8bf2805f02cc14080051fa61d42016c1bf034600b40348385005e388c0fbcef7049500be31780e702ae0e2c719870f1c5500b6017802d04f901a602581bf0c5e039c03487130f2607dc7198157105e09f67118ba31b1d07de07387dd04f906fe12581bf03ee38ca0dfc31b17e6062464581a301ce16d40fe8ef71b5a388c3878e2b02120e2c13381bf0e6e38e2387c65f1c7907de18d8bf3031237740d185a30412097c662810908ca38f477b87f303ed0c6e64581a3010e07fc77b8e331c46352c07e8103198a0c6c71546539c66055c6938e2284fb38e43298e3c83ef388c0248e388347092c0e38873034607dc02185850e8205f4545827d010e01b425d878284fb0f3407388731916377400187190e1e068c02185850e82062422f8e2b1c7a2fcc844827d04be38cc6d6838f037d21ce693921284fb194c0fe8e3904fa36b2438c26103111ac612f8dac8a2f1ac437686c10c9215ec28b47c78f8e38ea437c24b10d3196462a46bf8d7e362a433cbc504922e3a431c7010d7a315235fc6bf047a090c6254851846a0ce2426c225001a17f225fc4771ff23e3c25f84db0266131a425c36d098d20fe1c28f1685b70db416d43fb907e398472f86351bf9066628f816307f60662423c6cd1a4e0fc241fca431c0618c431f8e048f97341c68486311a091b96258906885ab092c16a81b10f951aee227908d0bb6146417286bb065e1b923e5c01310b2137e70b817e85c7137c17146f9848632920d2c6f903491f1e6f08247191d1ed6340868306711bde1218b968deb09141278b8e8ddf041456e46379bba38cc31c8e388c5321345a18b4a8a8f032454380c909420a640bd8f7102ce2012250c4a11a9634d41218c36894312841278628894334ac1238c2e89331c143da8ef288a3032414886f108a220fc0be445185221bdc06486f10d7a05fc8a090df1a4e12641dd84a0852319ec11480c90f960a4408a87ea8523092c064883f0f8e0a44053817b035e067c0648b59065e2c340be854b1d3e42b47df812f01ca00e41ef8d028523092c05380c908ee3b34114883f108e126479b8115025a12b425884b30d721d7c22882910a8e153c37786f50b6e18dc0834847819220fc053847707ce2c3435c85088c6f029c064832f161a31342a58ea31d3e18da3e3c24b0f8e0324114883f8a0e13ec28082ed0ebd1dfe3bf8662904700ec087481f843212ea3f9c65715511fbe12f81088f5b1eb45d480f9170d1eb607d80f5184116262c48ac08e3b06a438e418584ce06123bec32b136916ce0b485b28e0f0c94383477386da1ba2370c19d11390a3e3748847051d18f6019856907b23b82289c1fd0c79137e26f8ca9048a324226fc247048638f21e4c16707921fea16dc2db0dc10cfe24b851284e309d477a8270854f098c1338be682471a0c340812306710a7e24b82cc835b1f94170902a81b70a9c06d8d950546360206dc2b7053e3842009c23522b2004c35e81ad09be036c1258829067d1c0e13d86a88d470ab414e8dce802706b40098f710ee606b43d686a30e061c9c0bd477b9d060092009c1ad114205ec3b98127035a059c7d780130e851dce0d6817e8e67071c0e580ca8e5f4a1428446bf90c631c2354c6a9030622d438e91e48a931b1436085490df51aa645a830b121639c43cc8e930a161afc47e816911e62d8c465835f80123c94061430b86be423418544238bf6493c013435f8a421cca185c8b511e6243448787ef0e3a1aa41af890b0df62d8c010830b1fba223c8de85c70ef6240a185c90f121a0d7c485871d0fde046409481831fda1fcc185435f8e3a0d7c20b84228d532414397871d121a243c344890b09ca2d8c28684d32236232c3cc92311d2623f40b48fdd1e420464354473391b236f2397c5211eae36f2211c4df10961ed4483842312051c760cd81ad1196002448546bf921e242c0c888cb16c623ca354c0c3030519ee35e824a8c931bb4897464390d2214230bc545044918162fd8b1c8adb058c2b645bb85fa1e2a27fc6ab0d5111b63978ac08447072c111846c89eb0db437044b5a35e089a255ce830e023fba240c00d03b510c638e919c86671ccc56b42bb97b231ac6ee8ddb19720aec6eb43319bae2f646ed877d1b4d0cbe24085110486092459a430d865e22ac1998009116a0cc418688b0866722d44cd88be865f448c45a42b182c21a8427a905c853711dc23e9260850b4a343624237850a11dc11b85850ee50a1611b8d2708ee1c1427f830484af095c58d8b1f048a2c5212bc257107e2d7212bc243049e2d8211bc50102fa071c27f847b08ee12d4255803f10460ed450b85790bfa1a142dd86c484570af411b8b1b04562c5211bc237045a2d72129c0a70bda0324586873504520b940b383c30a7606ac12b86b92405082e3af86b918a9029e14d80a722a20ccc129800d129d029e0648c5501920a6c2e984310c0e) (ReplayFast.packedGroup 6 0x1a9453c907107ba1824418847288eb029c4f180df08ea121a06fc0a70026262a06cc13501be475406c8374895b0e447f74487814e2ada239c0a71565119e32c865b066111466ec8bd90716375a212c38d19110fde5f683d917210fd601d824a82df05bc3af431382d2392215ccb59056e0ae41898243182d0eb667f8de286e3003c415433f843208a2198ce2717f20e2c71841df82c6077a191c34908490c6e130820881af035c10c8e908617029c2c484350e610b7610b878e8577029c4a842a5814e2842150c37d08cd0a76123824f0496119477b8de30cbe12840fdc10302020aea0fbc1fb03ee00aa030c13700c10a5e053817b0f920b840bf8e870fda1f0c3fa86fa8523058c0be4227844e0a3e33d8c54844f029c2c18701046a0a3c11387c1095a12c414886bd0df61a04632884685230b9417142278e020a3c3c3800d05223fbc11342919a4e0a3c2c186bd07e2211c34280a70cde1bec1908abe851f065c29b4281828e05f20d5c235002a00348568350826711a42828473082903260a38127241204ca01bc127024200dc2fd924f06e9029e0d580a705220a0406440a7933641bc053428382d205f44318f46850308444508863049509f60158e370c6238fa0d5c99b0355094e0a684a7028e167a027c46f009d06ce15582971622090c60e41ab814e03240b481ab095506be1218247005506ae064819f8de205f2053c0a7019214dc05380c9044e00343f18c54814f029c129824a814f151c0cf81ab019206bc05384510de217b435e801f044a0b1a0d7c1af05fa182a0d7c02b031206bc0d987d70bf909ae37a8be2809f0674027420d8056177c0df863f0661013e02781fb83f61dac64341fb849e2002027c04f03ef37c41218c9e83bb1b14380817c837f32241238316836706bc3c387c70d460a741238c7c835f0034007803f031208942aa82931622091c24341a58786394a058caf10161068e3768538822f045c1528cf8822f045c66e82a11b01045e15a8cf481ff0e04263805f0b4102c61b68be6815f176c8d440938d5a1a2a048c5f3055e3dcc84684d72252229c3e086bb045101a626d809280cf0c9c19f4031804e0d241478116805b0c8c0ef402b805618bc0278031005a019c18581a51c79019e048802b805638e4034804f0c9238640278521006200b410680671a9606842e381690c021c0c6ee406780ce013a048c02b0c3a38e2027c02d0062013c07f830c809f352c018802d009e232c0cd88b480d309940c4404f805a06040de80310e3901265d1824a806300ac71c81951bba33140758c8a8057012401580691bb900ae0278031005638ac1258609005a198c332875703fa2fcc3698c8b0ec61b8c7114069805638ac31d804f005a02c446e404f805638ac6d68ddd0c760124027828317e5013e0488030809337740158e2b01f2322a018c02b1c56322c01880f91bb900c602480311b590126645802b1c56377431d82810ea21d3c39d871722c6000400280ae806306cc645802b1c56092c304802d198a02641fb80ed0e1236b40248bf31bba18ec0278b31006101260e3803b03f60122015cddd00d22fcc0d781a3005a234c0d1806917e6092c30481bf03fa36b4645802b05b906fe01686a90c6e24343758660834701a45f98ddd034606be07a8c8a834706bc0d1806917e637741418dad0367097c0c441af81fe03246ee802d04f60c320d1cddd01fe01a45f9802d198a03bc18640ff8356151a034c189012203fc0348dac81ff092c645803b1bba182401681fb245609ac1c283a31c6618dc711856322d21e4c3aa884304be3312034c091191637743b387390e2e03fc66280eb013201a207fc24b01221d9c0e2874d1bba00ec304802d00a209fc31b81ff2305024612587571c66024434b8e3a818b1e9c059c1c51de10246125803b0f0d01a612580af000600cc1e6914b1c45019e0d98d4a809b0e1495040498b7a235a016c24b012236b40248cc5009a37740338e3922ce1ce439e87170e221c84059863b1c5606fc5f98e2b0092331401680e71916041404c802b135e485c062838507ea01a423440b3809233140338e3922ce1cf4390804d0b1a377407391451916026406283f71c5602cc07f81bf17e503fe6ee8049198a019c71c80e70b1a194c8a240b3809233140338e39009a459c39e872101ce322c04c80c507ee38ac1fa8711005a1d5c5f98105135e011c90b917c812301246628ddd005a039c645809901fe06bc0d18a2719ee38cc0598bf3012206a46a540b380560e347118ef70da60f3405941af81fe06bc0d1c1fd034506be0248067239606246628e39005a28ac1fb8e2b08b2118c0df85db0dde06bc51040ff991601246628ddd00ce38e4016863b0c6e38ac0fe8cf7070a0eb45f987b701fe26ba0d1c0670c6e00b4058c1e9020d019e03388711b59019e6a58049198a0134033870b038a0782033c0b11916040c5f9802b0092331402680e700cd03fe38687170e9502c6058804901fe0422058cd4b1c6602c45f98ddd00923314073810306e238aa058c049198a457439e87110e721c5c0738c8b049600ac04c89af166e0e147118ef700d30f34058404983ee352c07e8bf3191600ac0c48e2b01ce0124711838b00d101266a580fd17e6322c015818901ce01241c28068809306240248d4b0312092c77b83cd1916)) (q (ReplayFast.packedGroup 6 0xf948d4415787d2196c32e815683cb115c06f415788ae337c06f40c5895a377c31f8e3481672f642338dda805f127432e802b0cae18bc12581e5005e05e428380b3018a376c0328dde818b03d46448c8d00cb157c2e1806481672f645f88bf50abe162c0ab80430166156c1c280c522d102ce2e1858b0abe18bc1e680b30bc5055e2c58547016702cc3d8402f8c5e039c22f84651dee037c239849902ae2f645c88bed07ee00cc01741578096169c6ed81571bad169e674916283cb127432e824b0056195c0df81e501be17841c685a708be0a7477b8c848bc32f641238b908b4f05e432e802b037e0e342d380f50a7232122d3c5391bad079601581bf0abe18bc1c2846502f214e4283858b0b4e1e9c3d481c50f4a07942a3cbd917da2e443a48bf48a0f2f3c6d380f518ad1276177849d0262141c2c482ed821210c42be88190c9e02843dd80d509fe1af42ed82ed1e2e3fba176c109086202843dd85d3046a1b942a383390cee1fe40ec82ed0acb2c342844507893a0424403864f032904c62b181310bee2aa40c4449d82f202e628380b90939141e5ec8bef01f22e42166c705256e092a085cbdb18da03a465d40f3821603cc0bc414f8dd20b343224133a07205e2029c17f00a621640bd8507251a1d0c3624105846a015c05d85fb02f211bc37040539ed61b7c11a822902f6185c7b8824b0ba61704029805700d205fc2f08f6b02f21954334406986da0a9a02bc1050d51014e0bd86170496170411485d3101e1bfc28084fb0c8208d40bf80390692014402980570aca0db41a6814f09be2fa4034810b253204ca2b2c17b046a05fc01c83490c2e092c2e086ff0c8213ec2808f6b1ee21fb43268565099a0d34393848f09bd1596322856511ed19060bd86170c82092c38685c102f605fc01c824b02ca004c26f898909ae3b04170867b06863cda386c17b0c2e05a4320822911b205fc2f086df045205e45cd866904ce062c32a45e18bc2098c35442c5858a097c354cb9b02f1006600c84cd0c8919060bf8859251a1d0442c80130b0a471c26f461782d2059c0bf873510b2214c0ed86170311184662a885305c514fe32684e78d4a1b12272c6590ae620e2267c4cf0c8218cc6ef44cf9bb218d47164467871a375a21ec467087912b631a86311bb512665fa8e25071a38d2239cbcf1b520e346d542ef87660bbc06f430388ca037a10acec109310786181875d0e763bc40f0853f000a08520bcc1790f0e3dc20e1cb0d03850d561c680de866f1aac256430d9ffe1f120c1cf470fd219320bcc3550fc60c342398235099e1c8c38e872123ca05e40c18d030e52037a0bcc179111e0cdc1a444cf846a0c3409481830cfe04642398723116e3a4c3cc83550e42133c3548fed0c221394273870c8f0f1c741864355861a1c74354830d0fc608d401086a50a3a47943c3817b05c20c1428085051d0e05fc1f790eb25420d541cc839f10951e1e00a800b102208a408787870d8920463dd87f7844a43ac36247e3861a04e43f14281826e0d24140817a857b0af45be82d316d50e461c8817c88e71aa411a87f708e5203e170824a901b04647b680de90070ddc06f48018c9a00a20c3c21b030d13ae11a84ea89bb137406f47f7864e1f8a39cc02502f9139627287370e4210fc39c47f584ce08a21fcc47709fa140411b904f02f614c408083f88fe713741d74431832a198a053c0a708611fbe05392948e3b029c38e4271814e09c22a4c0a70a911aa605386a888db029c23645bb814e16ea3f1c0a711e50cce05383328fbb029c6fb478b814e1e2a2ecc0a70bb1139605384e48faf029c95a40cd814e033236fc0a70dbd1836053860c8c8b029c32245cb814e172a32ac0a70ca915ae053856a8f93029c6684565814e15921eac0a707a91f1e0538cd282bb029c0ae4793814e2cba3c7c0a7110d1e0e0538834837b029c0de477f814e20423b5c0a710191d9e053880e8ec7029c42e4755814e2b123a8c0a714311d3e0538abc8e97029c4f2473d814e29ea39cc0a715851cde0538ac08e63029c4414723814e242a390c0a712091c660538ac68e2f029c5664713814e263a388c0a714351c3e05389e68e1b029c483470b814e29f2384c0a715911c0e0538ad28df7029c55146ef814e2642375c0a714fd1b8e0538ace8da7029c4df46bb814e2872358c0a713191ab605389928d47029c4b64697814e265a345c0a715411996053897c8cc3029c5524653814e21b2326c0a70df518ee05388968c6f029c4f5460b814e275a2f6c0a713d1171e05389ee8b7b029c49d432d814e0cb22d0c0a715a114ce0538a80893f1bcc361444f8c3e200c227881d0cb219341578533095e1034282849f10c605f22cfc4d1071a190a2c4cd2704510c3e2688b9117b22f541878bf48ac717e429c4547969a302229ccd270495145e23b82371de5126e0b281691dad021604280de890f1414391850507e20fbc779821c88eb140c36140898112037a239c8bb0c921bb42bd8552887b337c32e82ee862310f4934425984b2145a180c53102f5037e05380df156a0c0447c898a81bf037c2438e710f323a4c06180a7060204648ea898a8603029c18080df0fee3dc2180c0a708ea240c4f180df090e2a7c29c8abb05e606441808ab90a1a126c55884730bf20c4229cc0a708ea240c4f180df090e) (ReplayFast.packedGroup 6 0x19c0018ba3101240ac142400380460fa42bf815d020204c422f84590076071c3b280e70102059c0b48175100a076418e80b303f607e406f83cd00522e445ea8bed173e2e9c2f8864d000600cc055809b0e2a1264776859b0db600d45b9833917ee19bc16c41fb83f600a417041fb83f6190c17041fb81be0c741c6862905c102ce18e80df016607e41708643071a18a20fcc4d105c10766040816902ce20140ae8023020204c43b2845f04e10206033808102f9019e011845f0eca019c113815d035204c469381d907ca043c3788a7502fa140427d82b303e70eec3774067804605740d481310eca117c0e381d303e605f400f8fef06a2059432681eb0d46019c76b82e11f5d07ce170802302ba06a4098845f088e116401d87650f0a19340c482190fbe0a6c0e981d5038e0db401281f3004e12ec088851d09c62194470820883e707cc351415d8076071c0bd885902ca02ea098c1310279055e0e38859106d04c63b2802308be0b8c11386f121cd02062bf83e08047008c04087e0818b379c1c68dee8103008c41080d0804700ec04087c302fa008c06292a1251a16d409840c5810202e63dc86c480471d9404087b90f8605f41f783c1017205ec01d81a90086161408481890d8a4a84248812f04ce098c062815d0cda1b940119126818b1ba432640b9810211d41f7408185c2010c087403b838e00ec04084f30e86071c04084f31211020601d81c702f605f40818081129e0fcc1f78ba30786021c03684bb1de502060c4817d0de20b82023c3b501bd00be298864c805300bc023802b0bc2020401480df018a0b8c05c9213053a197c2128c84817300a40628157005e011c04081d908d2037c01585e1049606240fc817f0202480405c90651d7a1b7425581bf8f02089205cc02b037e07ec1c680b883f3055c02382e304961c0429f41d9a056089c3624157808e0b5401740c58052037c0408047005617840fb8451071602e61238c848053011c125808100520bbc2bc80b90b6a076205cc047005e00a408481890056043413384cf017100a6023802f08ca00a425080b98352031a014c081008e092c0c4802b00521edc0628261041900a6023802b0bbe00bc232802908b2062422685db010202e418d80c48173095c12581890af21b9c2fe8793001a267c4d1841121d611ca040c539008f011c114808102ae466c0ab80df008e02e431480b3058e0e341164157808e0204114857f045608e4017845908ca0d3c303875b00521af40f1815700ae05d40fc845b0a8d07e6040802f08b2011c114846508c600a40ab857f0c0e173c3ea834f03b6002c13a81f920e219320abc0470102055c01740b98102011c01781570102196c01780b908c600a402382290a2609c205cc081008e00bc05c815782022a1a05cc0470102196c114831d046609d2040c0470452349c040804704521bc4068408182ae011c114857f046a02e4040830f0b9e107c06f85a90c0d0c3e2b38451058e0e2c116cb91045a2f52040c1570f7a011c2b380b90102037c228830f07160b1e642822d1b850206023822901020c8405c802f008e08a42bf822b047208d485b86070eb6174428480290d7a172401f8ebb058d0c8601780cf0211055e17780b98b12011e01785d3008e02e40ab82ef021215f405086070f760f9c24e85170a21055e0ab83370afe174c42641578052055c2888b0d07ca0ace35c856e82af02e40148157144a1ae42888b0d0ebe193419082211fde05a484985d50ee1055e2e985310a7502e6023802f01720acc232815701be315477b843c8567042413386668173011c017865d05de04242b1825f05d9011e0238b0716122f645c8823f178e00a435c83370ebd011e2b985d3005e011c06f80b90212028413387bb04460acc014864d005e06c408642b3808e037c01785d30172042405087bb01aa0acc43785b509d10ace27285db16ee127205cc5730cb6116430340478ae6174c01783850172042432d8607079a00a435c82b30b6e163c2ca86270a3a1d7c5918b1b16e2011c5a242b38ba6196c2b9860708ba19320a4c3e7093902e60a4802f070a02e408680a10f7615cc1338223036220042b186591dee31520a4c5730ba6052421e8606829300bc3b280b901421eec2b98267044610f43268330817300bc2e981010a7500be0bc83f7075a05e405c8457005e055c1f283e907ee119c0a48507044e15141148239150e2c6435c8e9f031a06f40ba87f1077609ec1598cec84f709ec2d0454786260b1a2a2c5d3014212741124507882e14c490c80f5185d12768d48337161900be0bc8457029202e40c480a1093a1284298802f044e12b627f86c4805f06240bc8149005e12760bc83ad07ed00be12f80b90cbe00ba22bc1790292115c0c480a109fe092c05c849d0a8a155425a81dd0d8a216c0c68531037a1fc4342449d82f2052422b81890142092c255822488af05e41fb8467029202e422b8229161a174c050840508e746a4112445782f20fdc22b846796ba03d458d445782f202e42bf83f708ce08e422b860708e61af40f1849d02f231ac0568a990f5e05d438283bb134512760bc827b01ea30bc29887d688e7119c29b445787ee115c05c446782f202e41fb8a2508af19741d643f7829202e45ec8b0716122e442f0822d00562f542e980a1044a0fdc20291a887ef)))) (q (q (q (ReplayFast.packedGroup 6 0x2b4376806f0176001c82f809f150e06340de80e509c2349c88840bb809e008c5128239045615fc30381e300f202b437680030f56174456e846f080e01bc35e8b190eb600a40b4816502c602ec1fe82950546188205dc1bd150d02b60278023144a01e405680c50a622a1a056c00302f2001c0278023144a08e4115857f0c0e078c0148a87031a01e435e8d2702d205d43d78643077609ec4d180ad18e22c4c58b8437079e0f4c4fd8aad05622c02027c0230052000c0bc818903f6013c050826709fe02ec06681f701ee03ec63a8c770c6612ac0ee816304c61f1c63640cd80f2033429884a0819b02ec062c0790046193205dc189009e028427f86c504ce098c15389b509621c0469384951b49013e03c8023000605e40038b9b0a62013c2c1853e809f000c011807902f2001c5cd8531009e03142828add0c5602ea062c00302f2001c0118079173614c4027851b04ae062405d86a50c560b3428440bb800605e4003802300f200be0178b9a814f13f428b83ea8123008c0018179044e1c6c36080a109fd01e629b800302f21c6c05084b505061eea037c20d04e9008e011818904961ccc03786c30d8e1a9c27f858304b600340ed85ab14ad01be37980230052092c255885b05fa16ec0cd86648047008c2fc802905fa01bc79e86f300f202448094079a106024c14180cc80df000c2fc80230052315432e86590d7a17cc0bc82b900de1afc020823306cd008e2f485f90046043c005800d00f2197429b8283044901e6693800302f2001c03786f3089e13b4072406f805205e41d980c50486029c0ae403584be1c6a011c65b0cb2071c2f485f30052000c0bc872d0dce16ac19c882d0cde2c4415587ac8007008c0378573046a000c2f48659006a16ac19c882d0cde218c03c81b3005101e63ab8210806b01bc01180030cb215cc62a86110a6e3fbc01a400380f221240118003065e2c341058023000601bc2b98079017631542dc86270c9902ee05d81b70575000e011806f0ae6174c001860680f308d4037802302e20cbc5868229051e315417284e50d7206940d48079022a22820d4c02302e20cbc586806f017606c462a822909ca1ae417281751d3e174c11a8573021201a43264171817606a4011806f0ae6000c6938a250c0e08e429b822b03c61af40ba87af03e503161d980df02e206bc0628bde835f0e241c78bdc82e30ecc0e780de81a30ecc06f802901a20a6c0b8838b17c208f45e64171902637a2068c3b301be00a40688171071e17d40624171901600a2068c389071a3b1a037c023017606bc1148c4d0ba601bc06f8c5501a2040c32e8029037e024c1c6817110cd06fe2be83e90c0d034601181af04522c34197822d18aa1ae43af806f01be313435f838901260344084825f01aa0524176841882e300a411e8243171503460d78c4d00de037c35f83890126008c1148b0d065e315435c875f02922a72049c0d10126217c63740d1990a362411f8dd680f700e412e80551dfa045428a406f835e0cbc0118229161a315435c875f00de1164110844d107646a2037c06f035e08a40118b0d065e315435c875f04420ecc08480d5029220ec24e406f835e08a40118b0d065e315435c875f044208d405d810301fa01ec03781710a1206fc0d880d10bfe093c41d40d1846a08a4586832f0ebe088401381710a1231542e980d0837f17e4874883a81a3181c1f380d1022a385432641af804615fc0d78285035e008c11b8537037e11642328a24846f06bc11b8465049108de01186bd005206bc11b857f017606fc22c8a250c0e08e42e881e31a4e0a7424e817507760bf437d41bf835e0ecc1a381be845b06c405d420d8052037c77b8a250b3d073e6f78be1071637a20d7c023039e208c01180030c5228942ee8029035e47fc32e86f8839f008c00180df039e08341c4838d045a0b1c5e584d1144a19745f2824317310b1e4118022845b008c4118028841b008c41181bf8046000c69380290c8628940d7865d1936090c6f641af8046174c08480a1066e0892011c0bb05aa037c011824b045a349c16381ae80470b5406f80bb0362092c0c484ab05c6008c6938757041a07dc080865f08d214fc36e90651d7a06fa16ac0bb0362092c0c484ab05c60a7416a84650c9a1a940ee816710210b56125829d05aa1d5c25581890212028427f87f685ab02ec0d881a905aa062412584ab05c6193435281dd02ce0dbc48c86a285ab092c23284310212021c69042cd84461b32163c389071a07dc08181fb00510a7626c87c08537367411e8dee817708d414c805302f621640b284f301750a1604387fc84eb15fc51286070dba18a2138c3e9256d09ae0a5803905f606f2127c0d5089a0762124cd270765091e213841d0e6d09165f3864c84673cf420b83b300820b3484b830a83f3039c0ce852100261f7421b842b134107662ac87d50eb60ddc744840f0f561ef431585030afa15ec3f98548835f07640fc81af1bad08b618b81af0c963222106c02903f20e2c0fdc26b0dea1bda0fcc1d9035e093c6f541d998de32641228c8482bb325c5ca8c9d07660d52098c44901bd02ce10d822881571e4400489c08127090c1248d708103154c049861d06720db41be87250c36140c134846b0cb60542033c4e101bd00ee66680eb194100d6402848104a100ce2858ff28047) (ReplayFast.packedGroup 6 0xce419d8186805b00a41e885851dee1c140e3802300062bf45d185b50b5a180c20f87930d8a17bc003802d06da193410a803102ea1fea018c0030bde028c1e580e10146148a016c04317463bdc2da85850e0a071c00185ad0c061e4c20f8afd09b2145c75380950222009c05185c88053161438281c7000600a4301802309062e8a014c02300522e8c35e8209005a062412f8006805b008c0148ba304121c145e881c70b0a010c77b803b073200b40e38075006214745f4805f06a101d6298817e8063193423283d4805b08242ce87b5097a131435b83c9005a1a540f782c1064500b625e83c90b3a131400186d70db207ac17a80308053071c2c280430076008c014802d0d8a107c2ce82090e8100b60e38003099a1a8a014c7050086161457e81c71dee00ec28b8023000601d415786b90f2602441cc8be9022200b4298802900ad00b601180430e0a3bdc2c2803b15fa145c03a86b900060abc3c9802d0123000c26c81c718120edc2b0837b022a009c0b387fb0146001e003807b821205e2016c003055e1c140218afd038e3bdc1cc8be9022200b4014c0590052009a016c7051dee0e645f4800304a20abc02181c70076008c02b807b00461c1477b84d91f862bf401d81c7000605d43fd8ba32212082400a802d057e07c42b0407b9cae06f48fb852680eb2bf40e386c509f21a9420f837917d204441bc8be909b2302403d853100ae016403a407b89b2302432684650cae03fc03a81bd05861a8a01dcef70086071c01d881506a101e627d817c80eb06240af805680df147434784c68053044c0518028809f161428b81c700060abc36284f904a6107a01dc1290e0900be5df80f5187100a636087930ff5008e011803d06ca01cc014814b024208d490480268053008c01e836500e608d41a840238052008c1254029953a0e741d1803d1066008c01486a2805b3cfc37e90b4805300a404382ba805308d400184cd09b211dc1578029069a2fa40a08497009e404c35c8eb10451008e01e8003038e145c3828ef722960e7401182af04a200b40bc866b00ea00a435184cd17d2050424b804f20261ae435e85c9005e0f1c0fc853d00760ab46fa403b855a00ea027c1bd092500a628c84f709f213ec28d802910a900be1a884930976063c05181bd0b921ae4809402d8006008c1288ef7007a021c3cf40298a3e14640de402383123bdc382803d038e000c5d18075103e0d42001c0290312092c0118003005e00b436284ff0aae0a740d5402d805e00a40c4824b09561b34016885b00461d5c1fa873300061adc380858307aa0d440ed849f0a6214bc25481f707de0dfc489402f8052092c42d802307ea1ccc0a590e506a21b14038858303b500b617180298046047c014802d0ba6089405286cd00461ae4411832f0ac900a60148228805b008c41186ab005a0cbc5868229189a174c01786bf009e01bc03c86070afa15ec04991c70712037c74280ae80f301bc01786bf0452174c0168c4d161a0cbc355802300060b9429d849d050601ec29783e701260e2406f82030b8901be027802f0d7e08a411085d3161a1aac11a8023000601bc62a8335063e01e42ff864d016206e4145826b05c901e600181c1033a038c0ec404f805e08a41108b0d065e1aac2fc804f00de05bc18f8a830e5d013e379844f040d00be017865d18a900be1148221161a08d40118003009e00bc237806f063e038c0ef803905c901be11485d3161a008c00182e50a76052c0de402f8d5608a42e9804f0c0e15ec03786c0805b008c2b98757065e2c3411485d3005a196c30383e52352008c3ab8229161a0cbc105402d80461d5c43480230eae08a42e985730c0e2c3400182e50a76052c016873520020ea42ab402d80461d5c11485d30a762c3417281750072052c2b98607065e08d400186ab050608842a5802f04ce3e34376802d037900be0118757045208840018223005e409423c805101ca23643f7402f850e1a8a014c823004700a4011800304960cbc58682290ba600bc30385730afa034403c8b2d08de3154258864d0d7220943af40798052092c11485d3004600bc30385730afa0344586832f00f21ae42988f710ebd00be014824b04522c34197820b0052092c017804f87ca013a037c531053100be014824b0bfe08a4011800302f20f7c05082670e6a088c017864d012100be014824b00de0f9c0688229000605e41ef80a10e6a00bc2ff85d3161a0cbc01182830a76236429780b703860ba4432406f805208a4001817907be028439a804f865e1272017c029049617fc1148b0d065e08d41df802f08860a841f6841f02921d7a017c3bf005208a4586832f04960acc0484029809e02ec027802f077e146c03c86b90ae2071c00181790052001c1f680430bf500a60178079009e00a401184430c9900be01480790046000c0bc806f015a00ba05dc1890956211a056c079015a1ae435b8189014212b2056c06f009e01e401180bb015a0e4205dc85b0d8a14c411340ad8006348c005810e80df013c0378079009e0e4435c87b8813f2ec444e80f7185900a63528023009e01e437682270d8a000c0148f6b03361bc41ea40298d4a008c02780790dda089c362819f009e01e437681d7005205a42dd406f8a0a349c1f6404f80f2008c0018179009e15fc51286070f5608e411585d103c6)) (q (ReplayFast.packedGroup 6 0x140298001013e015c0c484a10706028c0ea8c2d1a6a170c32681871aea1644086404b8002027c3a98507003200b407c80050006012c35e8251003a03d41568c3a80970014029800303a607543a980110136006401680f90002027c20b8057046a06241c180a301422ca468c8c2d244603ec025858d0b8600a469783d90ad2024c95487b081f7146465f801b1aea164c2c8823b00ba0392051c0f50c6a30da00eca870039026e04f80a30032026c07d81890962015c3a9864d021b098c5f340fb80a6027c3a980f90cbe082204dc09f0136034e32e87528137027c04d80a38a5a1d4a04dc09f0002001407c8019005a026c0d7822c8137004406980030136094400ecd1d1a320bac616401981f20014029809f00ae08d4204810d0ca2000c0e982510ea609bc33480190146007426e81af03790076137865100061734204801d0e8e04ec7c6862d0b32011a051c3e9005100760518015003a2cac1698b26803b10240ab8173003a03ea0b9c8610526009c33a8eac82af005c02c8fd70519006602b826f0cd219442bf800303a617342048235012e069428c852d02ae3dc47b583f90032017209dc6d50dae07ec34382f6821b065402b40f980ae09b43a9805700a600140fe8001013e00b40bb825f0afe1974543801103a6026c6958d1d00ae016c11a826903da07a43348173034d026e07a8639186900160028d0d04961d4c69582b70d7a34e2002c24b000203d46178c270ea60adc35e8c3a8003014c000824b175603e43a9400197622ecc5c4824300ae00041288baf013600145dd810d175a09b4016863922d63bfc13f400597122ec45d98243000209445d7809b013e07f45d68005005a1634505916a800b196c02b840904de17347c686690d920b4c0f0400197862ef40c48bb1013e015c00082670cbe00b431a801080032ef40c48bb117662e2412181d303aa027c5dd863f0022195c162802d175a04ec23f8bb304861f6429585e70f622edc0e2808f1f9e0f340008005061104ee2e18bb304861f6429581930f622edc0e281e70c7904365dd8bb117662e24121809f04a22ebc5e1809b0b16090c02b865d002218e4016826f0cd20b4c10740fb8276039207ccbb3056e1af45e0409f81e603e404f80fb021903ce079824c834f0b4c00a40f38006014c10a8d251a8e093c61980f3034e026c137826d03fe354468d8d5705a63b12127cd591a62000c02982151a4a30cc0d3809b03fe45ac6ab8eed0e9a45ea10ac24d01e6069c029800304ce0852126cd130552351a10ac25103fe037a0d3c89d021903e65c48bb1021a03e45dc418782ba1d14697409f813e04320bbc2c50311037e0d386630021028e16b82f1002901f611387fe80eb000c10c4071830e008c06f40158cca00540098660806718ac052402180fa01c40518020802b199429081770f163e1c03a80150d161e343cc8e9323ca030c37d4015849a194c010800b002a085437d817f023200ca126c1770a421e2c329920902fe0dd4038887882ef194c0bb424982c6017c0be8213205908fe0e992ba8473187c00840758e3a01d438e817f024e08d40bd8239069108f62c0819284731c7409940c5818a131a0aac067010a0552019c7b3006619e41a381e2846f13ac008423382ce200c0c340e781be47b40b8407580ea21e2046c0e70119025e0738096845f039c675422d81ce0e1a0d2c0e70349022e073808a837b039c23740e581ce03920bcc0e70379043608681788227044c0bc410f821e05e2115c30302f1021e0438178810b02140bc422788be05e2112c45302f1040608081788207040c0bc40d581aa05e20d8c1b102f101b60368178819f033c0bc406b80d605e207ec0fd02f1088e37e8178842b04a425f41838006060a108c5f7090d08360018296830b072c0c2420b835e0b2a019c4cb0065081e286841a827b000c09e41fba51e0c1a0fcc0030c0507de00187ec83e7000c40741ad800606b20f8c0030fc107be00186fe83c7000c3d141dd80061f9a0edc1af07dd076600187be83af000c3b741cf80061d620e3c0030c01070e001833a8383000c35741bf80061e820dcc003049906de0d786c28367000c2f741af80060b820d5c003055d06a600185c0834b0e14238419f870a138a0cec38506c5064e1c28368831b0e142df40df876e037a0c3c3af01bd05c61d880de82df0d6c06f41678896037a0aec3a101bd05261d180de82430d4c06f411f86ae037a089c45901bd043e22680de82170e9406f4109873a037a083c39b01bd03fe1cc80de81ef16d406f4087810e037a078c5a901bd03b61ac80de81d30d7406f40e18b5e037a069c3ab01bd03461cf80de819b0e9c06f407380e6037a03fc07f01bd031e26c80de818b0dec06f40bb86f2037a05bc00304a902c6001822e80ef064c0bc40118006031c03b86a5002600443f287d6815f0df436740ad80061a32052c00307ae44ba051c14b06a1025610b82f88127000c2f2409181be118c0bc408388c2037a03ac08302f1017e00182e109cd006e22a80de802301dc3528003003600443eb8009060a05ec17081070cf214141f88f89068e034c2d0403b80762e4c0768ba0807703c407b8c108063332464980e917f500be085802f01de03d4608402f972603ac5d0402d805e34da014c705005a3bdc0148ba30b0a071c00185ad0d02) (ReplayFast.packedGroup 6 0x14140b284228103027c053822f014600a4125857d0cba023c01e80410e3605fc07185d8809b027c053822f014600a42c0804d0916023c0be848906862114114823502c617ac32e871b0102098c12f879d040a1952053c0290439028e04f8029043a08b2050c1f90c4a029204fc09b0afa0fa4047819d220a14c404780411fde00a4047819d09ae01041b88f3e803300640bf409b8052092a046c581011700840474075881206f200bc017024a0d42037c3ef0a1219c42c340478a3e011a030c167002100a6010802880bf1a94376809e808f14640bc404380aa022a01fc14702f1001e0718006806300c426184b9008e010c26284b30396092c01f8060808f010c0e58007006204fc2618fcb0446038c023805f0e36193c32e841280bf00e4046816702d5011e01880070086038c0e588d90446026c060864d18aa1c6c10c80390a4d010e0038031046a0744293803f0451001e0238021006204fc26184b31f96058c11188d9045200fc02181bd00be08a4003808b011a07fc03840438086011e0188163008e017e0c7817a808f00842ed80310282044426284c3097212cc0b182230a3e142405a80470396017c67240478396236401085db0062131426184b90966011c01c806180ea08ea023c22307be08bc0de865d0cbe092c023803f1a4e035c11d405f8e36017c030803905a208ec110801480c332cc64a405f9982374c0758c80809f176c8848188809308d4100821705ba1acc2a683b880632dfc07180311f96255411181190e261ab437784291fd9011664a8d971c9a43d4723404383560622018c163024a04b411a855c804b0f7c03d4021804a010c01085ab0061008601081af004a010c2a785430eda0622021c021035e02e401081af046a01140f881db07821ed411e804304950116012804501ee00c2022c025004206bc11a80df0c2a1ed401281af0042037c84684eb000608d43ff87cd041a07cc10883ef031200c42188041014e13dc1e18261030a001c0638179010d00c601081af009207c2012c021035e08d409e83ef03e21f0c1e0903d02fa1604026802509ba03343268031032e01a403d40318042082c0d787c302fa0fbc81e81f1009a0094033813d09ba19345af83c10b02073493f81790fb609243514025835e00843e1817d07de40f40f8804d09fa082c2c086850cda04f43c9927f0082358c2638b5f1f7a473c0838025174607ca012c1af008a0c6c06f4021809e07cc2c180c500620f8c0218021004a006c089812100be147c0b180a30a11009601081f300622e8c021804f004a06bc11a804d02fe05f485083510a62058c05485d9020607ac1ca8cad0d45008602781f30b0600c4021806f00c20082037c06709b6064a030c00304320112010c23503e600c45d1802100860184140815880c308d40f980311746013c026837502ba20a40f584a6806307cc062804f0b0606bc11a83f110120e4c0d68e8709ee0efc946853100de1c74118814d02960dd4018866d0d0900c603080310412197c0d2406f835a06bc74385311012013c022806f096212cc247819f022602840bc832b054e2dfa037c1f3035e202402783f107820efc27b8e870726031403780bb020604042c180f5022204945af80d281eb4a3401f8235025e009c3da838102861a8a05dc06f03e6013c0d78809035a3a1c298803f07e20f041df84f7072603142c1823502f2149c05d80d3846a1ed44288fbf0cda06ec26340bb807e08d40698b5e80df06b40d78e870a6207cc404803f009e0fc41e08505072603142c18045046a044c0f28179030a149c07a80bb00de193207ac8510efa1932063c14d02960dd41ca803080bf05e426f404f809e07cc5d181e2809f06bc3638faf060206bc3638faf207a017c11a800303ae05ec1f88041018e1934113865f04961da4027819302f2034e092856d0d45031e0d786c703ca14fa054c17d02fe058c298817881471a9c3424045835e0622012c025037206bc0514025815201140d78025018e3adc1254025835e092c0548045035e00941f881211d6d009606280450b0602a40f2866f004a08d41f183c107860ce405d864d1d6e01bc8898495092e427a062c1af09fa145c1f840a98152126c02240a9835e02a4355873881530114054804d02f902a6022866f004a06bc0018235015220240bd83f10726084c08a909f077e06940818101049606242c1803f251a0b9c18a8026815302a40ee8860815306dc32b865f008a19bc0d7823510120fc40f983930426427c27b8eb70b064a3425d84b70b65028e0df8738808b06bc02240a183ca1932012c1af004a01163bd81d6804b06bc11a80a109ae028c0128ed7008a005c1a840a3837e14c47b840a18cde02842c08684814319bc34281ad119a14c493f409f9e0a35d204ac1c7012a0c6484f407fa3d21cf2039c07f00e5027640183c4812700e4046407380e6009a032c2170029012e23e84fd0a0202a4013403b84ca032a018c137018900b60e08014803b031c24a40198082137a002c03b0061000600e809f000203e400c802d000a012c69a8d19094218bc3a9865f00ca34ca025c4a101ea30dc04e8c28803b0014069809e800b006401680f9000a000404f804b0ea6024c04d801d01ea30ac614916f0b1a193439f86c9035e1d8430781bc8137000c128409380961d4c0088019005a))) (q (q (ReplayFast.packedGroup 6 0x384008407d8466004203dc30d002901e60c1801480e318bc082406f8a9a0042034c1ef0021018e35a801480bb00540ee801080b306ac008405585120052028c2cf0c19013e16785ca809b16c4008404b816e0052023c6190021010e30980108083073c00a403f815a005201ec201002900be12c801480531acc00a40258d560052011c61d0021006e0b48014803318bc326401786320052007c2cf0659002e0368856800f3fbc00a400581e20042000c005001a000406f800f000e002c00882410d7a3dd415d400b8356037a003c005003209cc006800101be006c43b8279043200a4059800f00a6001c00b90e50ee6008c0ce836b001606ac00882410c9a13740d8807110060392011c00d05c2037a00bc00d0002037c014803e801f00a41014001805202cc006801b000a0064139887704f21e2410c80070002033c00b800f00820dd40af8115053e1a8a007c0290166003400d8005003221dc13c8789000e0004067801701aa092c2ee90e502fe1ba40d883510046153c01285ab0c9a003c00280190f1200a41498aaa804b06c41a38655004a047c07880a301561e442198010804b06c40c6807d014602ac21687908047003400d801910ee001413c8001019e0d440bf80fd005202cc3c48007002e035419c8023004a00a412581ab047e16e2012c00f02fe1c740d8882721ca01e42a081450cee131c245819f0215008e0dd8106802f0db42c88551224e1a54322867301b500060038005003209cc10c827910ee003400d80290166008c0128107005e11dc000812102de005c013860500b2013c02184bd0b22154401e834102ea3cfa021c05908ee3aac02e84fb008900be0838029049600bc01fc1f3247d00be006801b0052092c903840d01ca002c170836a804b00a41258007000a0064139821904f2003400d802f033a00942fb85931ae900be006801b000a006413c82730432001c01180290f1221dc059802f00f2439479f817d0a0a00f4072840d098613042c981cd029e045a01ec47700b20174840836d0aa21a52017c0410115000624980510001008e257810b004a1234011817e804b06740c98fe700160392011c4d709b605e2003c005003209e4003829080330064011802903e500660148229001a098c01240058052003400c800504ba08a200cc03d0452097c0124005805e072400680290452097c002835100aa0092002c0290452097c125800d00360cfc0e4803f03da07ac25d80270692012c1ba8193247e006408883e7008600140238109019a01bc2634043810e01ea01fc0290452097c125800d067e0724029803f00f6015425d81d8807f00140a58042805f0bfc017803b82c600d6018817c805f00bc0fa81ed054900be17f81c9001a006c01480b3005e00d40f48645042e08a201ac2ff0caa0d14100402f86da0d8200dc57d0aee037a006c04d02ba00bc0418011001a006c29883830052003401d8841005e006c298804d012205740a480d10196081446c821704ce00fc7b186548037003401a804d005e020c008815d029200a41fd80cb04c2081415d400d80c609c4006802f11b2013404881310016039400d923f02fe14c40a4871a80c7013401a815d029200a40b780990396086400b802724be0aea01ac013005f0204026815d029200a404c821b0432085c01a821d005e097c2028205013615f4138923f011e002c03c90e5234a098c0e580e502ce01a432a864d0f3900be04c804d02920574014802f040a098410e8035010203fc03181bd082a140c053857d0b021b12031c02903dd00be04c8029043a020401a804d042e00bc138824a807f34b45da80ef195d00be07f814901d20104125871b014e439432e81bd082a09943158199005d00d60268121010200d40de802901a205240ae80990432085c0b78063039603fc04f80a9002e05f42fd8bd1007d027e0268121010200d40de80290292057404c8219042e05bc03181cb01fe097c12e84150bae1414022c9bd013d00d6026812102de03b404c808102ba03fc0a480290c5e086c10c821700c6072c12580170cba009c01a81510e36497c06e82630caa0112031c1cb04c20994133820503be018c328824a80c706f4315802f8caa00ba01fcf3f0976018c09f803f124d029e28290ab02f9027e0bc817a813300a41144035806a08a2040c081009a05240148099058a08a204cc029009a05240ae8081040a014a047c4772156209a040c029049601341158113010215f42ee810f045206cc11a815d02920d1c326801106da0264111808e8133098412e8244811f081405587910fa21e643ba82070012270a040c029049615f40d982350452020435282da810300a4026814902ba044c0478223010219149088654810300a4026814902ba043c08081130446092c2ee8229082e0d1c040825d040a028a047caf71fdd0136026809f005208741258229046a15f42e9808f033a00f4020817f02fa0404282809922f202bc3da8f3f03ee12bc7c9409982fe43947f7817d046a00a412582290ba615f42ee821d0446105c1a38225108a194432e84f50fd60264102865501471e44055850d0a521e643ba820707b613bc51640999556073433781f5062502066cb8c951996391c5fe80990801013605180a701020134014824b1fde15f441f408180520674222824a809b01347ba80808153) (ReplayFast.packedGroup 6 0x16f200bc00102f100460078007003e0cca007c00d000e1a5c00286910022003c04d803500de0c9c5f3860909aa188c28e86a500c2014c043805700e221643fa4011801a1c4a007c00d206616f2006c00d001e004403a90330da50046003819b066647a4369400f800a003400780070022066c1998637109e1352008c005012200f4079400f800e1c5c38f870e801b001404d8035001e00ac006400f800a026c2868181000e1c74199809f0d221a9440d400d800a026c01a806f0272019c042815a800f0014008801b0336001c01280510d92003c00980170e3a000c0168e45001a08c4013850f02da029a016c01b0d92004c00c4025800a006c09c8235005a019c0088013002e066c00386a10d92006405386890012134c4b8850d004a43cc387879705fe146c4018f290d9618243bb80370d2607d4242847d009100de00181c3016211d436385750b0600dc02c402d800a004400d8013002e1c740cd80070d92025400c80a70d12002426980970a1a43cc2ba860b05fe0b24041401b802200b40d0801a805b001400386ad0a1a00940c887130b7a0b7c3514011800e004401680430d5a01a42de816320621a8a021c8d9003600b68f28005000e00440188027008641b43cb8f29046a009403480030d4200b4387900d0c1205ec282803702fd00b60038043004a00b2021c013008640cc0534043802614ca016c163026a40c4071870a804f004c00386e300d200942f6886b0e310046904817b02fe05940168127046a0044013402d800a088c003804f00361ab4286803502d90096002850d077a017200dc52100f5001e01680070a42004c03d40078d92001a00bc005006200d404c40078006001c012801b002d00ae04880f2804700f404a80f2804300c40374017811601e2008c06b0265001600b80110086008c002871d00ee0084042817f082e02ac06480548047005c0228023000a008600b80450022010c38e807702fe410c0264011800a004c008804d11f20202008c013008a00ac83687991d260224025806300221a9403f80f30042011a031c045000601a40128063008d0226009804510ea4752005c00b00ad01560518054801706c4005408180fe479200ec095001a007202cc0a901020ad46cf8da300b23682005c00b00a501d6033808920c501be00a80f280430f7400a40018d4a05040b18919067a0ca40378267057a008403a800080bf017c000409580420254000409180020084048408f8002008404740158002008400a408381060002038c02100e20002055c021048e0002054c27d0001025e188800081031f2c000407f804211b203ec0210ad501ee01087c880df008446a406985e60002032c3970001018601090be80bb3e44000405b8042102a02cc63100010156010874e809b00844d1404b80421d2a023c0210e7901160108736808700843984041883a000201ec42f000100d62198000806310dc000402b887e0002014c5a50001008e21c80008033006400040178026001601086b08003008400b8069000a008c033843b000204d40cd80a901e6038c11740238042005c00284c900d21ac421a911d0f2e3ca4011800102c6017480382ff00690016000867d0042000c11a8023002e000403480050d62143421a84d30d1214943cd8795005219e434186810d320aec35185a30282011c19281e90e0e20f2014c00500023cfc35183250061001601080290f361e543cc8e930f2e3ca43bc80a92152016400182350046005c00080690d621dfc3b586ef086a0d2c33f868901861a8c77486470d320aac08e811b02820d1c01580050fb21c4c36583ff0f9e02f434f869d017e43fa014c021015242a422080168047008c11b86968047005c000806911f208dc0088703086a410c8ea401f82c60c9401a401781521ab433e8000802300843aa4001805202a400080a6800b146c03e8061100602040028043009a025a000c0030042004400082310bda01a43a5843520da1e5c79480170f361e542658059046e171c35086890d963ba433f8fed05561a643ec802a802f0044000823100ca0164025804080030084034874b086a143405580010e1e182401183bd09463e042e386cb0da21a6c35082ff00790046054806900de006c022801100d201543c687991d26000c037801700f61baa00bc01b046a005c1af86ba802301a402a84350006019c00880ab0472018440180f302e210340a59206802301a402a878d0f2e000c03780110e161c443c780168023019400d806910621f4c30482ff04e609dc02d80e50022007a02ac021000601bc398875100aa1cf2037c021015201bc23691e5102e1d440c8807f0ea901be034878d0f2e1de40b08ebf09e214340c88435015208dc38b833323ca03cc3818ee900c100a601080a9046e1ab42de86970d6214340c8803f0d45005e00b806500c600a403740ab84720002054c0210a42236400987c8812f14d419c405580ca005c09c805500dd01a60348097046a21640548133106d02a604b805310b208d40368836814f026c31b40a38042200c0338155010a049c073409f80121c3a04dc021043e1cda04cc71d0d59025e111871d036200842368e790b7901d6317807480bf18bc02f40958c5e08b2048c62f22f1023e317809680930b3c91040158c5e06f2008c01500920042045c0950029020e3178d748103)) (q (ReplayFast.packedGroup 4 0xc0c08001000e029c005807c801b00140018e790002001c006800f23ca230c381400f800a000c73c91e50dd600360068235000a000c0098e792412026c01a850d0a521e64749835f1fda059408c807302a5003600280030026026c01a850d0a521e6473c8007001e47940068702801f00140018013013600d428685290f3239e4006800f23ca1baa007c6a507ba0002006c1b50009002e26e81311c9d000e00685bd0016003400180070b8e1e0c000860b001e17b403b8f75025208c409586810d06048c00e808d08420272007c00500160034053860b006a0194369880d1fd9003600080c10002001c31d80d90d2d002e00385210016236403e400b802622e42de4001800223640008521000e01f40068fd51ec6068c0c584dd04de023c11a800a801b000400981b1001e1d9c290800700fa19240d981a9005e1a9480b86ed014a0db4304800d0c15003e0008521000e01f480b870a801b00141de803102c21cac25285968003003411a8223014e000400280350d461c7403b817f20861baa006c005002a00c4079800d000e066c34b800d065600ea006c005001a39e4000860a801b00840024001800a001c007800d0e2e1c2401a8001013d003600280410022003405380018446000401f400d801e0044006803f000a010400b82230012) (ReplayFast.packedGroup 3 0xc0c080070002003c053864900f900060028003000239e40bf40018016000c000851b00220034004927f23e605ec28082350026005406a8056802b01b401c85c8802700142908022801b000c0c08001000e029c03e801300060604003807d001606a4053805f0dda00a40068001036200140ba86a5007a146c11a80a50142108423d805b0a123efc201809306e63002008c1b30352000c0c080070022029c03e88bb0dda1a94946823505b608a2009c62b0315004600480528017002c007c521001e0064000800d0d4a0f74351400f801a001c34b8001204e00043b180328017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29025 : (runProg 6 (evenMask 217) (s29025,get4 s29025 0) p29025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1954 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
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
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h60 h64 h70 h78 h87 h88 h90 h94 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u26 Z1417 26) 28) 60)
  have u32 := (R u60 (R u28 (R u26 Z1426 26) 28) 60)
  have u20 := (R u60 (R u28 (R u26 Z1428 26) 28) 60)
  have u12 := (R u60 (R u28 (R u26 Z1429 26) 28) 60)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s29025 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4062 u12 12),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5315 u20 20) u27 27),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2021,Z6869,Z2021,Z2021⟩,⟨(R u126 Z2778 126),(R Z7683 u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z183,(R Z4556 u32 32),Z183,Z183⟩,⟨(R (R Z1224 u20 20) u23 23),(R (R Z5667 u27 27) u32 32),(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨Z2175,(R (R Z6991 u64 64) u70 70),Z2175,Z2175⟩,(R u126 Z2978 126)⟩,⟨⟨Z388,Z4854,Z388,Z388⟩,⟨Z1588,Z5859,Z1588,Z1588⟩,⟨(R u109 Z2324 109),(R (R Z7264 u64 64) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3320⟩,⟨⟨Z724,(R Z5004 u12 12),Z724,Z724⟩,⟨(R u107 Z1830 107),(R Z6672 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2556 113),Z7436,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4106 u12 12),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1082 87),(R (R Z5378 u20 20) u32 32),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2054,(R Z6911 u70 70),Z2054,Z2054⟩,⟨Z2827,(R Z7777 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z232 65),Z4656,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1313 26),(R Z5709 u32 32),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2216 43),(R Z7025 u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u78 Z486 78),Z4879,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u87 Z1613 87),(R (R Z6100 u64 64) u70 70),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2435,(R (R Z7323 u16 16) u94 94),Z2435,Z2435⟩,Z3388⟩,⟨⟨(R u78 Z807 78),(R Z5029 u12 12),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1875,Z6740,Z1875,Z1875⟩,⟨Z2626,(R Z7485 u64 64),Z2626,Z2626⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4236,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,Z5460,Z1108,Z1108⟩,⟨Z2076,(R (R Z6934 u70 70) u88 88),Z2076,Z2076⟩,⟨Z2856,(R (R Z7796 u64 64) u94 94),Z2856,Z2856⟩⟩,⟨⟨Z309,(R Z4747 u12 12),Z309,Z309⟩,⟨Z1401,(R Z5763 u32 32),Z1401,Z1401⟩,⟨(R u107 Z2238 107),(R Z7127 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨(R u107 Z557 107),(R Z4930 u12 12),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6344,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2505 49),(R Z7351 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3517⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5200 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1924 109),(R Z6777 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2680 u124 124),Z7586,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4488 u27 27),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1187 87),Z5487,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2092,(R Z6966 u70 70),Z2092,Z2092⟩,⟨(R Z2888 u88 88),(R Z7847 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4803 u32 32),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1490,Z5792,Z1490,Z1490⟩,⟨(R u107 Z2277 107),(R Z7201 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3258⟩,⟨⟨(R u45 Z634 45),(R (R Z4956 u12 12) u32 32),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1775,(R Z6478 u88 88),Z1775,Z1775⟩,⟨(R u49 Z2524 49),(R (R Z7391 u16 16) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩,⟨⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R Z5258 u32 32),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z1969,(R Z6824 u88 88),Z1969,Z1969⟩,⟨(R Z2756 u62 62),(R (R Z7658 u88 88) u94 94),(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4078 u12 12),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5321 u20 20),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2032,(R Z6873 u64 64),Z2032,Z2032⟩,⟨Z2787,(R Z7700 u94 94),Z2787,Z2787⟩⟩,⟨⟨Z187,(R Z4564 u32 32),Z187,Z187⟩,⟨Z1293,(R Z5679 u27 27),Z1293,Z1293⟩,⟨Z2179,(R (R Z7004 u70 70) u94 94),Z2179,Z2179⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4862 u32 32),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1601,(R Z5996 u94 94),Z1601,Z1601⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7291 u64 64),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3337⟩,⟨⟨(R Z749 u16 16),(R Z5011 u12 12),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1849,(R (R Z6715 u16 16) u70 70),Z1849,Z1849⟩,⟨(R u49 Z2576 49),(R Z7454 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3712⟩⟩,⟨⟨⟨Z35,(R Z4192 u20 20),Z35,Z35⟩,⟨Z1096,(R Z5392 u20 20),Z1096,Z1096⟩,⟨Z2058,(R (R Z6918 u16 16) u70 70),Z2058,Z2058⟩,⟨(R u87 Z2832 87),(R Z7782 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z244 u70 70),Z4708,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u28 (R u26 Z1318 26) 28),Z5726,(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u43 Z2225 43),(R (R Z7033 u64 64) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u78 Z498 78),Z4889,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1617,(R (R Z6246 u16 16) u88 88),Z1617,Z1617⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7331 u16 16) u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3465⟩,⟨⟨(R u78 Z814 78),(R Z5035 u12 12),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1879,Z6758,Z1879,Z1879⟩,⟨Z2660,(R Z7532 u94 94),Z2660,Z2660⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4276 u20 20) u32 32),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1112,(R Z5467 u32 32),Z1112,Z1112⟩,⟨Z2080,(R Z6939 u70 70),Z2080,Z2080⟩,⟨(R Z2865 u64 64),Z7813,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4772 u27 27),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1410 u92 92),(R Z5769 u32 32),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2242,Z7146,Z2242,Z2242⟩,Z3211⟩,⟨⟨Z596,(R Z4936 u12 12),Z596,Z596⟩,⟨Z1742,(R Z6402 u88 88),Z1742,Z1742⟩,⟨(R u113 Z2509 113),(R (R Z7365 u16 16) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3524⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5210 u27 27),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1936 109),Z6786,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2699 49),(R Z7601 u94 94),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3858⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4498 u27 27),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u87 Z1191 87),Z5494,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2096,(R (R Z6971 u70 70) u88 88),Z2096,Z2096⟩,(R Z2892 u88 88)⟩,⟨⟨Z354,Z4807,Z354,Z354⟩,⟨Z1506,Z5818,Z1506,Z1506⟩,⟨(R u45 Z2301 45),Z7225,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3263⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4965 u12 12),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1781,Z6528,Z1781,Z1781⟩,⟨(R u49 Z2528 49),(R Z7414 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3635⟩,⟨⟨(R u87 Z967 87),(R Z5271 u32 32),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1981,Z6833,Z1981,Z1981⟩,⟨(R u126 Z2762 126),(R Z7668 u88 88),(R u126 Z2762 126),(R u126 Z2762 126)⟩,(R Z3976 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4083 u12 12) u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1065 u23 23),(R (R (R Z5353 u20 20) u27 27) u32 32),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2046,(R Z6893 u70 70),Z2046,Z2046⟩,⟨Z2815,Z7710,Z2815,Z2815⟩⟩,⟨⟨Z191,(R Z4572 u32 32),Z191,Z191⟩,⟨(R Z1304 u90 90),(R Z5686 u27 27),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2201,(R (R (R Z7008 u64 64) u70 70) u94 94),Z2201,Z2201⟩,(R u107 Z3044 107)⟩,⟨⟨(R u65 Z434 65),Z4868,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1605,(R Z6052 u70 70),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7298 u16 16) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3357⟩,⟨⟨Z772,(R (R Z5015 u12 12) u32 32),Z772,Z772⟩,⟨Z1858,(R (R Z6722 u70 70) u94 94),Z1858,Z1858⟩,⟨(R u113 Z2603 113),(R Z7459 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4208 u27 27),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1100,(R Z5443 u27 27),Z1100,Z1100⟩,⟨Z2062,(R (R Z6924 u16 16) u70 70),Z2062,Z2062⟩,⟨Z2841,(R (R Z7786 u64 64) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4739 u12 12) u27 27),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u28 (R u26 Z1322 26) 28),(R Z5753 u32 32),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u107 Z2229 107),(R Z7062 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3147 109)⟩,⟨⟨Z512,Z4897,Z512,Z512⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R Z6289 u16 16) u64 64),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨Z2481,(R (R Z7337 u16 16) u88 88),Z2481,Z2481⟩,Z3491⟩,⟨⟨(R u78 Z818 78),(R Z5042 u12 12),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1885,(R (R Z6767 u16 16) u88 88),Z1885,Z1885⟩,⟨Z2667,(R Z7567 u88 88),Z2667,Z2667⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4352,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,Z5473,Z1128,Z1128⟩,⟨Z2084,(R Z6943 u70 70),Z2084,Z2084⟩,⟨Z2869,Z7833,Z2869,Z2869⟩⟩,⟨⟨Z333,Z4780,Z333,Z333⟩,⟨Z1467,(R Z5775 u32 32),Z1467,Z1467⟩,⟨(R u43 Z2247 43),(R Z7177 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3236 u64 64)⟩,⟨⟨Z609,(R (R (R Z4942 u12 12) u20 20) u32 32),Z609,Z609⟩,⟨Z1756,(R Z6416 u94 94),Z1756,Z1756⟩,⟨(R u113 Z2513 113),(R Z7371 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3547⟩,⟨⟨(R Z906 u20 20),Z5218,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1950,Z6800,Z1950,Z1950⟩,⟨(R u113 Z2713 113),(R Z7641 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3863⟩⟩,⟨⟨⟨Z175,Z4520,Z175,Z175⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5656 u27 27),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2100,(R (R Z6976 u70 70) u88 88),Z2100,Z2100⟩,(R u113 Z2930 113)⟩,⟨⟨Z360,(R Z4838 u27 27),Z360,Z360⟩,⟨(R Z1513 u94 94),Z5827,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2310 45),(R Z7236 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3299⟩,⟨⟨(R u109 Z663 109),(R (R Z4994 u12 12) u27 27),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u43 Z1792 43),(R Z6590 u94 94),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2532 49),(R Z7427 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3654⟩,⟨⟨Z971,Z5277,Z971,Z971⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z6851 u94 94),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2770,(R Z7674 u88 88),Z2770,Z2770⟩,(R Z4012 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4096 u12 12),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1071 87),(R (R Z5374 u20 20) u32 32),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2050,(R Z6904 u70 70),Z2050,Z2050⟩,⟨(R u87 Z2820 87),(R Z7772 u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4588 u32 32),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u28 (R u26 Z1309 26) 28),(R Z5698 u27 27),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R Z2206 u110 110),(R Z7018 u70 70),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z459,Z4872,Z459,Z459⟩,⟨(R u87 Z1609 87),(R (R Z6056 u70 70) u88 88),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7308 u16 16) u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3375⟩,⟨⟨Z776,(R Z5023 u12 12),Z776,Z776⟩,⟨Z1864,(R (R Z6730 u64 64) u70 70),Z1864,Z1864⟩,⟨(R u113 Z2613 113),Z7468,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4220,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1104,(R Z5453 u27 27),Z1104,Z1104⟩,⟨Z2066,(R (R Z6929 u16 16) u70 70),Z2066,Z2066⟩,⟨Z2847,(R Z7791 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R Z273 u14 14),(R Z4743 u12 12),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u26 Z1326 26),(R Z5757 u32 32),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2234 107),(R (R Z7109 u88 88) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 Z3186 126)⟩,⟨⟨(R u107 Z548 107),(R Z4926 u12 12),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1676 u88 88) u92 92),Z6308,(R (R Z1676 u88 88) u92 92),(R (R Z1676 u88 88) u92 92)⟩,⟨(R Z2485 u110 110),(R (R Z7341 u16 16) u88 88),(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3500⟩,⟨⟨Z822,(R Z5050 u12 12),Z822,Z822⟩,⟨Z1889,(R Z6773 u16 16),Z1889,Z1889⟩,⟨(R Z2676 u124 124),(R Z7574 u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4470 u27 27),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1146 u70 70) u94 94),Z5480,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2088,(R (R Z6959 u70 70) u88 88),Z2088,Z2088⟩,⟨Z2877,Z7837,Z2877,Z2877⟩⟩,⟨⟨Z341,(R Z4793 u20 20),Z341,Z341⟩,⟨Z1477,(R Z5785 u32 32),Z1477,Z1477⟩,⟨(R u107 Z2270 107),Z7191,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3244⟩,⟨⟨(R Z615 u92 92),(R (R Z4948 u12 12) u20 20),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1771,Z6438,Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R Z7385 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3591⟩,⟨⟨(R Z931 u90 90),(R Z5250 u27 27),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1962,(R (R Z6820 u88 88) u94 94),Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R (R Z7654 u88 88) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3880⟩⟩,⟨⟨⟨Z179,Z4536,Z179,Z179⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5663 u27 27) u32 32),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6980 u70 70) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2946⟩,⟨⟨Z369,(R Z4845 u27 27),Z369,Z369⟩,⟨(R Z1517 u94 94),Z5843,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2320 109),(R Z7257 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3310⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R (R Z4998 u12 12) u27 27),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u107 Z1818 107),(R (R Z6599 u64 64) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),(R Z7431 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3680⟩,⟨⟨Z986,Z5294,Z986,Z986⟩,⟨Z2008,(R (R Z6855 u64 64) u94 94),Z2008,Z2008⟩,⟨(R u126 Z2774 126),(R Z7678 u88 88),(R u126 Z2774 126),(R u126 Z2774 126)⟩,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4064 u12 12),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5316 u20 20),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2025,Z6870,Z2025,Z2025⟩,⟨Z2779,(R (R Z7684 u64 64) u88 88),Z2779,Z2779⟩⟩,⟨⟨Z184,(R Z4558 u32 32),Z184,Z184⟩,⟨(R (R (R Z1226 u20 20) u23 23) u32 32),(R (R Z5668 u27 27) u32 32),(R (R (R Z1226 u20 20) u23 23) u32 32),(R (R (R Z1226 u20 20) u23 23) u32 32)⟩,⟨Z2176,(R (R Z7001 u70 70) u94 94),Z2176,Z2176⟩,(R u126 Z2989 126)⟩,⟨⟨Z397,(R Z4859 u32 32),Z397,Z397⟩,⟨(R (R (R Z1594 u23 23) u27 27) u32 32),Z5865,(R (R (R Z1594 u23 23) u27 27) u32 32),(R (R (R Z1594 u23 23) u27 27) u32 32)⟩,⟨(R u109 Z2325 109),(R Z7271 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3322⟩,⟨⟨(R Z746 u16 16),(R Z5006 u12 12),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1833,(R Z6708 u64 64),Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z7442,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4108 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1083 87),(R (R Z5381 u20 20) u32 32),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2055,(R Z6913 u70 70),Z2055,Z2055⟩,⟨(R u87 Z2828 87),(R Z7778 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z233 65),Z4672,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1314 26),(R Z5711 u32 32),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2222 43),(R Z7027 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u45 Z3125 45)⟩,⟨⟨Z489,Z4882,Z489,Z489⟩,⟨Z1614,(R Z6134 u94 94),Z1614,Z1614⟩,⟨(R Z2456 u64 64),(R Z7324 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3412⟩,⟨⟨Z808,(R Z5030 u12 12),Z808,Z808⟩,⟨Z1876,Z6742,Z1876,Z1876⟩,⟨Z2628,(R Z7487 u64 64),Z2628,Z2628⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4240,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1109,(R Z5464 u32 32),Z1109,Z1109⟩,⟨Z2077,(R Z6935 u70 70),Z2077,Z2077⟩,⟨Z2859,(R Z7802 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z315,(R Z4750 u12 12),Z315,Z315⟩,⟨(R Z1407 u92 92),(R Z5764 u32 32),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2239 107),(R Z7139 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩,⟨⟨(R u107 Z558 107),(R Z4931 u12 12),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6350,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z7362 u16 16) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3519⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5201 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1925 109),(R (R Z6778 u16 16) u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2682 49),(R Z7598 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3830⟩⟩,⟨⟨⟨Z139,(R Z4492 u27 27),Z139,Z139⟩,⟨(R u87 Z1188 87),Z5488,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2093,(R Z6967 u70 70),Z2093,Z2093⟩,⟨(R Z2889 u88 88),(R Z7850 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u87 Z346 87),Z4804,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1491,Z5797,Z1491,Z1491⟩,⟨(R Z2294 u124 124),(R Z7215 u88 88),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3260⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4960 u12 12),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1778,(R Z6480 u88 88),Z1778,Z1778⟩,⟨(R u49 Z2525 49),(R Z7392 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3620⟩,⟨⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R Z5268 u32 32),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z1970,(R Z6825 u88 88),Z1970,Z1970⟩,⟨Z2757,(R (R (R Z7659 u64 64) u88 88) u94 94),Z2757,Z2757⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4080 u12 12),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5322 u20 20),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2038,(R (R Z6885 u16 16) u70 70),Z2038,Z2038⟩,⟨Z2795,(R Z7701 u94 94),Z2795,Z2795⟩⟩,⟨⟨Z188,(R Z4566 u32 32),Z188,Z188⟩,⟨Z1299,(R Z5681 u27 27),Z1299,Z1299⟩,⟨Z2195,(R (R Z7005 u70 70) u94 94),Z2195,Z2195⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z4863 u32 32),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1602,(R Z6042 u70 70),Z1602,Z1602⟩,⟨(R u45 Z2330 45),(R Z7294 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3351⟩,⟨⟨Z750,(R (R Z5012 u12 12) u32 32),Z750,Z750⟩,⟨Z1850,(R Z6716 u70 70),Z1850,Z1850⟩,⟨(R u49 Z2579 49),(R Z7455 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4194,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1097,(R Z5399 u20 20),Z1097,Z1097⟩,⟨Z2059,(R (R Z6919 u16 16) u70 70),Z2059,Z2059⟩,⟨(R u87 Z2833 87),(R Z7783 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z251,(R Z4734 u12 12),Z251,Z251⟩,⟨(R u28 (R u26 Z1319 26) 28),Z5731,(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u107 Z2226 107),(R (R Z7056 u16 16) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z500,Z4890,Z500,Z500⟩,⟨(R u87 Z1618 87),(R (R Z6260 u16 16) u94 94),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7334 u16 16) u88 88) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3467⟩,⟨⟨(R u78 Z815 78),(R Z5036 u12 12),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1880,(R Z6764 u16 16),Z1880,Z1880⟩,⟨Z2661,(R Z7534 u94 94),Z2661,Z2661⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4322 u27 27),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1113,(R Z5468 u32 32),Z1113,Z1113⟩,⟨Z2081,(R Z6940 u70 70),Z2081,Z2081⟩,⟨(R Z2866 u64 64),(R Z7814 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z330,(R Z4774 u32 32),Z330,Z330⟩,⟨(R Z1411 u92 92),(R Z5770 u32 32),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2243 43),(R Z7151 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3232 u64 64)⟩,⟨⟨Z602,(R (R Z4937 u12 12) u20 20),Z602,Z602⟩,⟨Z1748,(R Z6404 u88 88),Z1748,Z1748⟩,⟨(R u113 Z2510 113),(R (R Z7366 u16 16) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3525⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5212 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1939,Z6787,Z1939,Z1939⟩,⟨(R u49 Z2700 49),(R Z7603 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3859⟩⟩,⟨⟨⟨Z172,(R Z4500 u27 27),Z172,Z172⟩,⟨(R u87 Z1192 87),Z5495,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2097,(R (R (R Z6973 u70 70) u88 88) u94 94),Z2097,Z2097⟩,Z2893⟩,⟨⟨Z356,Z4808,Z356,Z356⟩,⟨Z1507,Z5819,Z1507,Z1507⟩,⟨(R u45 Z2306 45),(R Z7227 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u126 Z3292 126)⟩,⟨⟨(R u109 Z657 109),(R (R Z4991 u12 12) u27 27),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1782,(R Z6578 u94 94),Z1782,Z1782⟩,⟨(R u49 Z2529 49),Z7419,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3639⟩,⟨⟨(R u87 Z968 87),(R Z5272 u32 32),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1990 u110 110),(R Z6848 u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2764,(R Z7669 u88 88),Z2764,Z2764⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4084 u12 12) u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1067,(R (R Z5362 u20 20) u27 27),Z1067,Z1067⟩,⟨Z2047,(R Z6895 u70 70),Z2047,Z2047⟩,⟨Z2816,Z7718,Z2816,Z2816⟩⟩,⟨⟨Z192,(R Z4574 u32 32),Z192,Z192⟩,⟨(R Z1305 u90 90),(R Z5693 u27 27),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2202 u110 110),(R Z7010 u70 70),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u65 Z437 65),Z4869,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1606 87),(R (R Z6053 u70 70) u88 88),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7301 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3359⟩,⟨⟨Z773,(R (R Z5016 u12 12) u32 32),Z773,Z773⟩,⟨Z1859,(R Z6723 u70 70),Z1859,Z1859⟩,⟨(R u113 Z2604 113),(R (R Z7460 u64 64) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4212,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1101,(R (R Z5444 u27 27) u32 32),Z1101,Z1101⟩,⟨Z2063,(R (R Z6926 u16 16) u70 70),Z2063,Z2063⟩,⟨Z2843,(R Z7787 u94 94),Z2843,Z2843⟩⟩,⟨⟨Z270,(R Z4740 u12 12),Z270,Z270⟩,⟨(R u28 (R u26 Z1323 26) 28),(R Z5754 u32 32),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u107 Z2230 107),(R Z7063 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u107 Z542 107),(R (R Z4921 u12 12) u20 20),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),Z6298,(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R Z2482 u110 110),(R (R Z7338 u16 16) u88 88),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3495⟩,⟨⟨(R u78 Z819 78),(R Z5043 u12 12),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1886,(R (R Z6770 u16 16) u94 94),Z1886,Z1886⟩,⟨Z2670,(R (R Z7569 u88 88) u94 94),Z2670,Z2670⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4356,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),Z5474,(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z2085,(R Z6944 u70 70),Z2085,Z2085⟩,⟨Z2871,Z7834,Z2871,Z2871⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4789 u20 20) u32 32),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1468,(R Z5778 u32 32),Z1468,Z1468⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7179 u16 16) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3238⟩,⟨⟨(R Z612 u92 92),(R (R Z4943 u12 12) u20 20),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1768,Z6422,Z1768,Z1768⟩,⟨(R u113 Z2514 113),(R Z7377 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3550⟩,⟨⟨Z921,Z5221,Z921,Z921⟩,⟨Z1954,(R Z6806 u88 88),Z1954,Z1954⟩,⟨(R u113 Z2714 113),(R (R Z7642 u64 64) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3866⟩⟩,⟨⟨⟨Z176,Z4524,Z176,Z176⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5658 u27 27),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2101,(R (R Z6977 u70 70) u88 88),Z2101,Z2101⟩,(R u113 Z2934 113)⟩,⟨⟨Z363,(R (R Z4839 u27 27) u32 32),Z363,Z363⟩,⟨(R Z1514 u94 94),Z5828,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2311 45),(R Z7239 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u109 Z664 109),(R (R Z4995 u12 12) u27 27),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u43 Z1801 43),(R Z6596 u94 94),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2549 113),(R Z7428 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3656⟩,⟨⟨(R u87 Z979 87),Z5281,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z6852 u94 94),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R u126 Z2771 126),(R Z7675 u88 88),(R u126 Z2771 126),(R u126 Z2771 126)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4100 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1072 87),(R (R Z5375 u20 20) u32 32),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2051,(R (R Z6905 u70 70) u88 88),Z2051,Z2051⟩,⟨Z2821,(R Z7774 u94 94),Z2821,Z2821⟩⟩,⟨⟨(R u1 Z200 1),Z4604,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u28 (R u26 Z1310 26) 28),(R Z5701 u27 27),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u43 Z2212 43),(R (R Z7021 u64 64) u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3105⟩,⟨⟨(R u26 Z469 26),Z4876,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1610,(R (R Z6066 u70 70) u94 94),Z1610,Z1610⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7314 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3378⟩,⟨⟨(R u78 Z804 78),(R Z5024 u12 12),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1866,(R Z6732 u16 16),Z1866,Z1866⟩,⟨(R u113 Z2614 113),Z7469,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4224,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,(R Z5454 u32 32),Z1105,Z1105⟩,⟨Z2067,(R (R Z6930 u16 16) u70 70),Z2067,Z2067⟩,⟨Z2850,(R Z7792 u94 94),Z2850,Z2850⟩⟩,⟨⟨Z300,(R Z4744 u12 12),Z300,Z300⟩,⟨(R u26 Z1327 26),(R Z5760 u32 32),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2235 107),(R Z7110 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 Z3189 126)⟩,⟨⟨(R u107 Z551 107),(R (R Z4927 u12 12) u32 32),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u94 94),(R Z6314 u94 94),(R (R (R Z1677 u88 88) u92 92) u94 94),(R (R (R Z1677 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2490 49),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3501⟩,⟨⟨Z823,(R Z5053 u12 12),Z823,Z823⟩,⟨Z1890,(R Z6774 u16 16),Z1890,Z1890⟩,⟨Z2677,(R Z7576 u88 88),Z2677,Z2677⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4472 u27 27),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),Z5481,(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z2089,(R Z6960 u70 70),Z2089,Z2089⟩,⟨Z2878,(R Z7841 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u87 Z342 87),(R Z4794 u20 20),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1478,Z5789,Z1478,Z1478⟩,⟨(R u107 Z2272 107),(R Z7193 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3246⟩,⟨⟨(R Z616 u92 92),(R (R Z4951 u12 12) u20 20),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1772,(R Z6448 u64 64),Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3595⟩,⟨⟨Z932,(R Z5253 u27 27),Z932,Z932⟩,⟨Z1964,(R Z6821 u88 88),Z1964,Z1964⟩,⟨(R u113 Z2726 113),(R (R Z7655 u88 88) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3881⟩⟩,⟨⟨⟨Z180,Z4540,Z180,Z180⟩,⟨Z1217,(R (R Z5664 u27 27) u32 32),Z1217,Z1217⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u60 (R u26 Z2950 26) 60)⟩,⟨⟨Z372,(R Z4848 u27 27),Z372,Z372⟩,⟨Z1518,Z5846,Z1518,Z1518⟩,⟨(R u109 Z2321 109),(R Z7259 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3315 u124 124)⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R Z5001 u12 12) u27 27),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨(R u107 Z1819 107),(R (R Z6600 u64 64) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),(R Z7432 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3682⟩,⟨⟨Z1018,Z5299,Z1018,Z1018⟩,⟨Z2017,Z6857,Z2017,Z2017⟩,⟨(R u126 Z2775 126),(R Z7679 u88 88),(R u126 Z2775 126),(R u126 Z2775 126)⟩,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4074 u12 12) u27 27),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1038 u88 88),(R (R Z5317 u20 20) u32 32),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2026,Z6871,Z2026,Z2026⟩,⟨(R u126 Z2780 126),(R (R Z7686 u64 64) u88 88),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z185,(R Z4560 u32 32),Z185,Z185⟩,⟨Z1254,(R (R Z5671 u27 27) u32 32),Z1254,Z1254⟩,⟨Z2177,(R (R Z7002 u70 70) u94 94),Z2177,Z2177⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4860 u32 32),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1599,Z5978,Z1599,Z1599⟩,⟨(R u109 Z2326 109),(R Z7286 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3325⟩,⟨⟨(R Z747 u16 16),(R Z5007 u12 12),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1837,(R Z6713 u70 70),Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R Z7443 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4118 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,(R Z5385 u20 20),Z1093,Z1093⟩,⟨Z2056,(R Z6915 u70 70),Z2056,Z2056⟩,⟨Z2830,(R Z7779 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z237 65),Z4676,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1315 26),(R Z5712 u32 32),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2223 43),(R (R Z7030 u64 64) u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u78 Z492 78),Z4884,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u87 Z1615 87),Z6160,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2457 u16 16),(R Z7326 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3460⟩,⟨⟨Z809,(R Z5031 u12 12),Z809,Z809⟩,⟨Z1877,(R Z6747 u64 64),Z1877,Z1877⟩,⟨(R u60 Z2645 60),(R Z7488 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3773⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4252,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1110,(R Z5465 u32 32),Z1110,Z1110⟩,⟨Z2078,(R (R Z6937 u70 70) u94 94),Z2078,Z2078⟩,⟨(R Z2861 u64 64),(R Z7807 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4768 u20 20),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1408 u92 92),(R Z5767 u32 32),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2240 107),(R Z7141 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨Z559,(R Z4932 u12 12),Z559,Z559⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6366 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z7363 u16 16) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5203 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1930 109),(R Z6781 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2688 49),(R Z7599 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3831⟩⟩,⟨⟨⟨Z141,(R Z4494 u27 27),Z141,Z141⟩,⟨(R u87 Z1189 87),Z5489,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2094,(R Z6969 u70 70),Z2094,Z2094⟩,(R Z2890 u88 88)⟩,⟨⟨Z348,Z4805,Z348,Z348⟩,⟨Z1492,Z5798,Z1492,Z1492⟩,⟨(R u45 Z2299 45),Z7216,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3261⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4961 u12 12),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1779,(R Z6488 u88 88),Z1779,Z1779⟩,⟨(R u49 Z2526 49),(R Z7411 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3632⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z5269 u32 32),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1972,(R (R Z6828 u64 64) u88 88),Z1972,Z1972⟩,⟨(R Z2759 u62 62),(R (R Z7666 u64 64) u88 88),(R Z2759 u62 62),(R Z2759 u62 62)⟩,(R Z3934 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4081 u12 12) u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,(R Z5326 u20 20),Z1042,Z1042⟩,⟨Z2043,(R (R Z6889 u70 70) u88 88),Z2043,Z2043⟩,⟨(R Z2810 u23 23),(R Z7703 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z189,(R Z4568 u32 32),Z189,Z189⟩,⟨(R Z1301 u90 90),(R Z5682 u27 27),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2196,(R (R Z7006 u70 70) u94 94),Z2196,Z2196⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4864 u32 32),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u87 Z1603 87),(R Z6044 u70 70),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2331 45),(R (R Z7295 u16 16) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3352⟩,⟨⟨Z752,(R (R Z5013 u12 12) u32 32),Z752,Z752⟩,⟨Z1853,(R Z6718 u70 70),Z1853,Z1853⟩,⟨(R u49 Z2588 49),(R Z7456 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4196,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1098,(R Z5402 u20 20),Z1098,Z1098⟩,⟨Z2060,(R (R (R Z6920 u16 16) u70 70) u88 88),Z2060,Z2060⟩,⟨Z2834,(R Z7784 u94 94),Z2834,Z2834⟩⟩,⟨⟨Z263,(R (R Z4735 u12 12) u20 20),Z263,Z263⟩,⟨(R u28 (R u26 Z1320 26) 28),Z5739,(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u107 Z2227 107),(R Z7057 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u78 Z503 78),Z4893,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1621,(R Z6270 u16 16),Z1621,Z1621⟩,⟨Z2478,(R (R Z7335 u16 16) u88 88),Z2478,Z2478⟩,Z3488⟩,⟨⟨(R u78 Z816 78),(R Z5038 u12 12),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1882,(R Z6765 u16 16),Z1882,Z1882⟩,⟨Z2664,(R Z7535 u94 94),Z2664,Z2664⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4330 u32 32),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,(R Z5469 u32 32),Z1114,Z1114⟩,⟨Z2082,(R Z6941 u70 70),Z2082,Z2082⟩,⟨Z2867,(R Z7816 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z331,Z4778,Z331,Z331⟩,⟨Z1412,(R Z5773 u32 32),Z1412,Z1412⟩,⟨(R u43 Z2244 43),Z7161,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3234 u64 64)⟩,⟨⟨Z604,(R (R (R Z4940 u12 12) u20 20) u27 27),Z604,Z604⟩,⟨Z1754,Z6406,Z1754,Z1754⟩,⟨(R u113 Z2511 113),(R (R Z7368 u16 16) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3545⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5213,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1943,Z6788,Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R (R Z7604 u64 64) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3860⟩⟩,⟨⟨⟨Z173,(R Z4514 u32 32),Z173,Z173⟩,⟨(R u87 Z1193 87),Z5498,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2098,(R (R Z6974 u70 70) u88 88),Z2098,Z2098⟩,(R u113 Z2921 113)⟩,⟨⟨Z357,Z4809,Z357,Z357⟩,⟨Z1509,Z5823,Z1509,Z1509⟩,⟨(R u45 Z2307 45),(R (R Z7229 u88 88) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4992 u12 12) u27 27) u32 32),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1784,(R Z6586 u94 94),Z1784,Z1784⟩,⟨(R u49 Z2530 49),(R (R Z7425 u88 88) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3641⟩,⟨⟨(R u87 Z969 87),(R Z5273 u32 32),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z6849 u94 94),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u126 Z2768 126),(R (R Z7672 u64 64) u88 88),(R u126 Z2768 126),(R u126 Z2768 126)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4088 u12 12),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1068 u23 23),(R (R Z5363 u20 20) u32 32),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2048,(R (R Z6900 u64 64) u70 70),Z2048,Z2048⟩,⟨(R u87 Z2817 87),Z7721,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z193,(R Z4576 u32 32),Z193,Z193⟩,⟨Z1306,(R Z5694 u27 27),Z1306,Z1306⟩,⟨(R Z2203 u110 110),(R (R Z7015 u64 64) u70 70),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u65 Z440 65),Z4870,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1607 87),(R (R Z6054 u70 70) u88 88),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7305 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3372⟩,⟨⟨Z774,(R (R Z5017 u12 12) u32 32),Z774,Z774⟩,⟨Z1862,(R Z6725 u70 70),Z1862,Z1862⟩,⟨(R u113 Z2605 113),Z7466,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4214 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1102,(R Z5448 u27 27),Z1102,Z1102⟩,⟨Z2064,(R (R Z6927 u16 16) u70 70),Z2064,Z2064⟩,⟨Z2844,(R Z7788 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4741 u12 12) u32 32),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u26 Z1324 26),(R Z5755 u32 32),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2232 107),(R Z7066 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u107 Z545 107),(R Z4922 u12 12),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1674 u92 92) u94 94),(R Z6302 u88 88),(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R Z2483 u110 110),(R (R Z7339 u16 16) u88 88),(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3496⟩,⟨⟨Z820,(R Z5046 u12 12),Z820,Z820⟩,⟨Z1887,(R Z6771 u16 16),Z1887,Z1887⟩,⟨Z2673,(R Z7571 u88 88),Z2673,Z2673⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4366,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5475,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2086,(R (R Z6945 u64 64) u70 70),Z2086,Z2086⟩,⟨Z2872,Z7835,Z2872,Z2872⟩⟩,⟨⟨(R u87 Z336 87),(R Z4791 u20 20),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1469,(R Z5779 u32 32),Z1469,Z1469⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7186 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3239⟩,⟨⟨Z613,(R (R Z4946 u12 12) u20 20),Z613,Z613⟩,⟨Z1769,Z6430,Z1769,Z1769⟩,⟨(R u113 Z2515 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3551⟩,⟨⟨Z922,(R Z5247 u27 27),Z922,Z922⟩,⟨Z1956,(R Z6809 u94 94),Z1956,Z1956⟩,⟨(R u113 Z2718 113),(R (R Z7652 u88 88) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3868⟩⟩,⟨⟨⟨Z177,Z4528,Z177,Z177⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5659 u27 27),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6978 u70 70) u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2937 113)⟩,⟨⟨Z365,(R Z4841 u27 27),Z365,Z365⟩,⟨(R Z1515 u94 94),Z5831,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2312 45),Z7240,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u78 Z698 78),(R (R Z4996 u12 12) u27 27),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u43 Z1802 43),(R (R Z6597 u64 64) u94 94),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2550 113),(R Z7429 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3672⟩,⟨⟨(R u87 Z980 87),Z5286,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1996,(R Z6853 u94 94),Z1996,Z1996⟩,⟨Z2772,(R Z7676 u88 88),Z2772,Z2772⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4102 u12 12),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R (R Z5376 u20 20) u32 32),Z1076,Z1076⟩,⟨Z2052,(R Z6906 u70 70),Z2052,Z2052⟩,⟨(R u87 Z2822 87),(R (R Z7775 u64 64) u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u1 Z206 1),Z4632,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u28 (R u26 Z1311 26) 28),(R Z5704 u27 27),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R u43 Z2213 43),(R Z7022 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u26 Z479 26),Z4877,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1611,(R (R Z6068 u70 70) u94 94),Z1611,Z1611⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7320 u16 16) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3380⟩,⟨⟨(R u78 Z805 78),(R Z5025 u12 12),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1867,(R Z6736 u88 88),Z1867,Z1867⟩,⟨(R u113 Z2616 113),Z7474,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4228,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1106,Z5455,Z1106,Z1106⟩,⟨Z2068,(R (R (R Z6931 u16 16) u64 64) u70 70),Z2068,Z2068⟩,⟨Z2852,(R (R Z7793 u64 64) u94 94),Z2852,Z2852⟩⟩,⟨⟨Z304,(R Z4745 u12 12),Z304,Z304⟩,⟨Z1397,(R Z5761 u32 32),Z1397,Z1397⟩,⟨(R u107 Z2236 107),(R Z7112 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u107 Z554 107),(R Z4928 u12 12),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1678,(R Z6316 u94 94),Z1678,Z1678⟩,⟨(R u49 Z2491 49),(R (R Z7344 u16 16) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3505⟩,⟨⟨Z828,(R Z5193 u20 20),Z828,Z828⟩,⟨(R u45 Z1892 45),(R Z6775 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2678 u124 124),(R (R Z7577 u64 64) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4474 u27 27) u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1185 87),Z5483,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2090,(R (R Z6962 u70 70) u94 94),Z2090,Z2090⟩,⟨Z2880,Z7843,Z2880,Z2880⟩⟩,⟨⟨(R u87 Z343 87),(R Z4795 u20 20),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1480,Z5790,Z1480,Z1480⟩,⟨(R u107 Z2273 107),Z7194,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3252⟩,⟨⟨(R Z617 u92 92),(R (R Z4954 u12 12) u27 27),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1773,(R (R Z6458 u88 88) u94 94),Z1773,Z1773⟩,⟨(R u113 Z2521 113),(R Z7388 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3609⟩,⟨⟨(R Z933 u90 90),(R Z5254 u27 27),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1965,(R Z6822 u88 88),Z1965,Z1965⟩,⟨Z2734,(R (R Z7656 u88 88) u94 94),Z2734,Z2734⟩,Z3882⟩⟩,⟨⟨⟨Z181,Z4552,Z181,Z181⟩,⟨(R (R (R Z1222 u20 20) u23 23) u32 32),(R (R Z5665 u27 27) u32 32),(R (R (R Z1222 u20 20) u23 23) u32 32),(R (R (R Z1222 u20 20) u23 23) u32 32)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6983 u70 70) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u60 Z2960 60)⟩,⟨⟨Z384,(R Z4849 u32 32),Z384,Z384⟩,⟨(R u26 Z1524 26),Z5853,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2322 109),(R Z7261 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3317⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R Z5002 u12 12) u32 32),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨(R u107 Z1827 107),Z6606,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),(R (R Z7433 u64 64) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3683⟩,⟨⟨Z1019,Z5303,Z1019,Z1019⟩,⟨Z2018,(R Z6862 u64 64),Z2018,Z2018⟩,⟨Z2776,(R (R Z7681 u64 64) u88 88),Z2776,Z2776⟩,(R Z4056 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4076 u12 12) u27 27),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1039 u92 92),(R Z5319 u20 20),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2029,Z6872,Z2029,Z2029⟩,⟨Z2783,(R Z7697 u94 94),Z2783,Z2783⟩⟩,⟨⟨Z186,(R Z4562 u32 32),Z186,Z186⟩,⟨Z1292,(R Z5676 u27 27),Z1292,Z1292⟩,⟨Z2178,(R (R Z7003 u70 70) u94 94),Z2178,Z2178⟩,Z2999⟩,⟨⟨(R Z401 u70 70),(R Z4861 u32 32),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u87 Z1600 87),(R Z5994 u94 94),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2327 109),(R Z7289 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3328⟩,⟨⟨(R Z748 u16 16),(R Z5008 u12 12),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1840,(R Z6714 u70 70),Z1840,Z1840⟩,⟨Z2575,(R Z7453 u94 94),Z2575,Z2575⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4120 u12 12),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R Z5386 u20 20),Z1095,Z1095⟩,⟨Z2057,(R (R Z6917 u16 16) u70 70),Z2057,Z2057⟩,⟨(R u87 Z2831 87),(R (R Z7781 u64 64) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u65 Z239 65),Z4696,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1316 26),(R Z5713 u32 32),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2224 43),(R Z7032 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u78 Z496 78),Z4885,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u87 Z1616 87),(R Z6244 u16 16),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7328 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3464⟩,⟨⟨Z810,(R Z5032 u12 12),Z810,Z810⟩,⟨Z1878,(R Z6755 u94 94),Z1878,Z1878⟩,⟨(R Z2651 u20 20),(R (R Z7503 u88 88) u94 94),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3793⟩⟩,⟨⟨⟨Z88,(R (R Z4274 u20 20) u32 32),Z88,Z88⟩,⟨Z1111,(R Z5466 u32 32),Z1111,Z1111⟩,⟨Z2079,(R Z6938 u70 70),Z2079,Z2079⟩,⟨(R Z2864 u64 64),(R Z7811 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z328,Z4769,Z328,Z328⟩,⟨(R Z1409 u92 92),(R Z5768 u32 32),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2241 107),(R (R Z7144 u64 64) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨Z592,(R Z4933 u12 12),Z592,Z592⟩,⟨Z1731,(R Z6400 u64 64),Z1731,Z1731⟩,⟨(R u113 Z2508 113),(R (R Z7364 u16 16) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3522⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5204 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1931 109),(R Z6784 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),(R Z7600 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4496 u27 27),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u87 Z1190 87),Z5490,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2095,(R (R Z6970 u64 64) u70 70),Z2095,Z2095⟩,(R Z2891 u88 88)⟩,⟨⟨Z353,Z4806,Z353,Z353⟩,⟨Z1503,Z5807,Z1503,Z1503⟩,⟨(R u45 Z2300 45),(R Z7218 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3262⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4962 u12 12),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1780,(R Z6500 u94 94),Z1780,Z1780⟩,⟨(R u49 Z2527 49),Z7412,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3633⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z5270 u32 32),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1975,(R Z6830 u94 94),Z1975,Z1975⟩,⟨(R Z2760 u62 62),(R Z7667 u88 88),(R Z2760 u62 62),(R Z2760 u62 62)⟩,(R Z3974 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4082 u12 12) u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1063 u23 23),(R (R Z5352 u20 20) u27 27),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2044,(R (R Z6892 u70 70) u94 94),Z2044,Z2044⟩,⟨(R Z2813 u23 23),(R (R Z7704 u64 64) u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z190,(R Z4570 u32 32),Z190,Z190⟩,⟨(R Z1302 u90 90),(R Z5683 u27 27),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2197,(R (R Z7007 u70 70) u94 94),Z2197,Z2197⟩,(R u107 Z3042 107)⟩,⟨⟨(R u1 Z408 1),(R Z4867 u32 32),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1604,(R Z6050 u70 70),Z1604,Z1604⟩,⟨(R u45 Z2334 45),(R Z7296 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3353⟩,⟨⟨Z755,(R (R Z5014 u12 12) u32 32),Z755,Z755⟩,⟨Z1856,(R (R Z6719 u70 70) u88 88),Z1856,Z1856⟩,⟨(R u113 Z2602 113),(R Z7457 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4206 u27 27),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1099,(R Z5408 u20 20),Z1099,Z1099⟩,⟨Z2061,(R (R (R Z6923 u16 16) u70 70) u94 94),Z2061,Z2061⟩,⟨Z2840,(R Z7785 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R Z268 u14 14),(R Z4736 u12 12),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u28 (R u26 Z1321 26) 28),Z5743,(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u107 Z2228 107),(R Z7060 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z509 u90 90),Z4894,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1661,(R Z6272 u16 16),Z1661,Z1661⟩,⟨Z2480,(R (R Z7336 u16 16) u88 88),Z2480,Z2480⟩,Z3489⟩,⟨⟨(R u78 Z817 78),(R Z5041 u12 12),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1884,(R Z6766 u16 16),Z1884,Z1884⟩,⟨Z2666,(R (R Z7538 u64 64) u94 94),Z2666,Z2666⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4332 u32 32),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1115,(R Z5472 u32 32),Z1115,Z1115⟩,⟨Z2083,(R Z6942 u70 70),Z2083,Z2083⟩,⟨Z2868,(R Z7822 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u87 Z332 87),Z4779,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1466,(R Z5774 u32 32),Z1466,Z1466⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7173 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R Z3235 u64 64)⟩,⟨⟨Z606,(R (R Z4941 u12 12) u20 20),Z606,Z606⟩,⟨Z1755,(R Z6414 u94 94),Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3546⟩,⟨⟨Z883,Z5216,Z883,Z883⟩,⟨Z1944,(R Z6797 u94 94),Z1944,Z1944⟩,⟨(R u113 Z2712 113),(R (R Z7634 u88 88) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3861⟩⟩,⟨⟨⟨Z174,(R Z4516 u32 32),Z174,Z174⟩,⟨(R u87 Z1194 87),(R (R Z5653 u27 27) u32 32),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2099,(R (R Z6975 u70 70) u88 88),Z2099,Z2099⟩,(R u113 Z2928 113)⟩,⟨⟨Z359,Z4812,Z359,Z359⟩,⟨Z1510,Z5824,Z1510,Z1510⟩,⟨(R u45 Z2309 45),(R Z7234 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u109 Z660 109),(R (R Z4993 u12 12) u27 27),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u43 Z1789 43),(R Z6588 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),(R Z7426 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3653⟩,⟨⟨Z970,(R Z5276 u32 32),Z970,Z970⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z6850 u94 94),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R u126 Z2769 126),(R Z7673 u88 88),(R u126 Z2769 126),(R u126 Z2769 126)⟩,(R Z4010 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4092 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1070 87),(R (R Z5373 u20 20) u32 32),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2049,(R Z6902 u70 70),Z2049,Z2049⟩,⟨Z2818,(R Z7732 u64 64),Z2818,Z2818⟩⟩,⟨⟨Z194,(R Z4586 u32 32),Z194,Z194⟩,⟨(R u28 (R u26 Z1308 26) 28),(R Z5697 u27 27),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨(R Z2204 u110 110),(R Z7016 u70 70),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨Z455,Z4871,Z455,Z455⟩,⟨Z1608,(R (R Z6055 u70 70) u88 88),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7306 u16 16) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3373⟩,⟨⟨Z775,(R (R Z5020 u12 12) u32 32),Z775,Z775⟩,⟨Z1863,(R Z6727 u70 70),Z1863,Z1863⟩,⟨(R u113 Z2612 113),(R Z7467 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4216 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,(R Z5449 u27 27),Z1103,Z1103⟩,⟨Z2065,(R (R Z6928 u16 16) u70 70),Z2065,Z2065⟩,⟨Z2846,(R (R Z7790 u64 64) u94 94),Z2846,Z2846⟩⟩,⟨⟨(R Z272 u14 14),(R Z4742 u12 12),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1325 26),(R Z5756 u32 32),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2233 107),(R (R Z7067 u16 16) u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 Z3185 126)⟩,⟨⟨(R u107 Z547 107),(R (R Z4925 u12 12) u27 27),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1675 u88 88) u94 94),(R Z6304 u88 88),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R Z2484 u110 110),(R (R Z7340 u16 16) u88 88),(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3498⟩,⟨⟨Z821,(R Z5047 u12 12),Z821,Z821⟩,⟨Z1888,(R Z6772 u16 16),Z1888,Z1888⟩,⟨(R Z2675 u124 124),(R Z7573 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4368,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),Z5476,(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z2087,(R (R Z6950 u70 70) u94 94),Z2087,Z2087⟩,⟨Z2874,(R Z7836 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u87 Z340 87),(R Z4792 u20 20),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1471,(R Z5782 u32 32),Z1471,Z1471⟩,⟨(R u107 Z2269 107),(R Z7190 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3242⟩,⟨⟨(R Z614 u92 92),(R (R Z4947 u12 12) u20 20),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1770,Z6434,Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R Z7383 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3589⟩,⟨⟨(R Z930 u90 90),(R (R Z5248 u27 27) u32 32),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1959,Z6812,Z1959,Z1959⟩,⟨(R u113 Z2719 113),(R (R Z7653 u88 88) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3875⟩⟩,⟨⟨⟨Z178,Z4532,Z178,Z178⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5662 u27 27),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6979 u70 70) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2942⟩,⟨⟨Z366,(R Z4843 u27 27),Z366,Z366⟩,⟨(R Z1516 u94 94),Z5838,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2319 109),(R Z7247 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u126 Z3306 126)⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R Z4997 u12 12) u27 27),(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨(R u107 Z1815 107),(R (R Z6598 u64 64) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),(R Z7430 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3675⟩,⟨⟨Z982,Z5288,Z982,Z982⟩,⟨Z2006,(R Z6854 u94 94),Z2006,Z2006⟩,⟨Z2773,(R (R Z7677 u64 64) u88 88),Z2773,Z2773⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4104 u12 12),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,(R (R Z5377 u20 20) u32 32),Z1077,Z1077⟩,⟨Z2053,(R (R Z6908 u70 70) u94 94),Z2053,Z2053⟩,⟨(R u87 Z2823 87),(R Z7776 u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z231 65),Z4652,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1312 26),(R Z5708 u32 32),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2214 43),(R Z7023 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3119 45)⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4878,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u87 Z1612 87),(R Z6086 u70 70),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7321 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3382⟩,⟨⟨(R u78 Z806 78),(R Z5028 u12 12),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1874,(R Z6739 u94 94),Z1874,Z1874⟩,⟨(R u113 Z2617 113),(R Z7482 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4232,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,Z5458,Z1107,Z1107⟩,⟨Z2069,(R Z6933 u70 70),Z2069,Z2069⟩,⟨Z2853,(R (R Z7795 u64 64) u94 94),Z2853,Z2853⟩⟩,⟨⟨Z307,(R Z4746 u12 12),Z307,Z307⟩,⟨Z1400,(R Z5762 u32 32),Z1400,Z1400⟩,⟨(R u107 Z2237 107),(R (R Z7117 u64 64) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u126 (R Z3205 u110 110) 126)⟩,⟨⟨(R u107 Z556 107),(R Z4929 u12 12),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6336,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),(R Z7345 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5198 u20 20) u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1918 109),(R Z6776 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2679 u124 124),(R Z7579 u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4476 u27 27) u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1186 87),Z5484,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2091,(R Z6964 u70 70),Z2091,Z2091⟩,⟨Z2883,(R Z7845 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z344,(R Z4801 u27 27),Z344,Z344⟩,⟨Z1489,Z5791,Z1489,Z1489⟩,⟨(R u107 Z2275 107),Z7200,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3255⟩,⟨⟨Z618,(R Z4955 u12 12),Z618,Z618⟩,⟨Z1774,(R (R Z6460 u88 88) u94 94),Z1774,Z1774⟩,⟨(R u49 Z2523 49),(R Z7389 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3610⟩,⟨⟨(R Z934 u90 90),(R Z5257 u27 27),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1967,(R Z6823 u88 88),Z1967,Z1967⟩,⟨Z2750,(R (R Z7657 u88 88) u94 94),Z2750,Z2750⟩,Z3883⟩⟩,⟨⟨⟨Z182,(R Z4554 u32 32),Z182,Z182⟩,⟨(R (R (R Z1223 u20 20) u23 23) u32 32),(R (R Z5666 u27 27) u32 32),(R (R (R Z1223 u20 20) u23 23) u32 32),(R (R (R Z1223 u20 20) u23 23) u32 32)⟩,⟨Z2155,(R Z6990 u70 70),Z2155,Z2155⟩,(R u60 (R u26 Z2962 26) 60)⟩,⟨⟨Z386,Z4853,Z386,Z386⟩,⟨Z1572,Z5856,Z1572,Z1572⟩,⟨(R u109 Z2323 109),(R Z7263 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3318⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R Z5003 u12 12),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨(R u107 Z1828 107),Z6608,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),(R Z7435 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3684⟩,⟨⟨Z1031,Z5309,Z1031,Z1031⟩,⟨Z2020,Z6863,Z2020,Z2020⟩,⟨(R u126 Z2777 126),(R Z7682 u88 88),(R u126 Z2777 126),(R u126 Z2777 126)⟩,(R (R Z4060 u12 12) u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29025 ok29025)
